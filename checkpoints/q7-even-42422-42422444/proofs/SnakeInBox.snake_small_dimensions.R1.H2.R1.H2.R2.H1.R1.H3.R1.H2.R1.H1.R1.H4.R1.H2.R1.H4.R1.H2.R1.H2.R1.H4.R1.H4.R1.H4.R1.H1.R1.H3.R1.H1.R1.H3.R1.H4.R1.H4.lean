import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38359 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 7674539171474529533974) (lf 155653)) (node (lf 102815948431523) (lf 1117012562409111563) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 7896044232040197341236) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603338648727093284) (lf 134705073422430) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 106507) (lf 9059926040) (lf 8191210137324945391642) (lf 106507)) (node (lf 1466419) (lf 963869282075574296) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 8412679167994082541622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 7674593206973476683784) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 7674737338654227218470) (lf 1237015)) (node (lf 8120639543) (lf 125352782102552) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530389) (lf 8855464086054305038408) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 7453160222693544607756) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 1116994971498381370) (lf 936856481612562500) (lf 1351717)) (node (lf 15235342531) (lf 125352782102556) (lf 15235342531) (lf 15235342531)) (node (lf 1794139) (lf 1117012562812010586) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 6051225691885624573972) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3359063) (lf 7453232285785140805654) (lf 1335431)) (node (lf 1351106279510409228) (lf 1080990363466727526) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311039013063) (lf 9150503893848021368884) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112161729912970) (lf 117656804573208) (lf 7453250307880231714852) (lf 112161729912970)) (node (lf 1387139475112869908) (lf 1116992771199516696) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14966989007) (lf 1116992771602710582) (lf 14966989007) (lf 14966989007)) (node (lf 16175194343) (lf 7674674271766769500168) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346057) (lf 963869282075574283) (lf 7453340383171314171946) (lf 48929945346057)) (node (lf 1414162721943142426) (lf 963869282075574300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232641372183) (lf 981896877409255500) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 7453223273088327909388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1026919682631049378) (lf 1080973871060746312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311491) (lf 7896026213243641315372) (lf 125907840311491) (lf 125907840311491)) (node (lf 999919527894007962) (lf 1103483072902791176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 6272640663966070390804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 7453340372176197894166) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 136347898544139) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175256455500821782538) (lf 981883683269722164) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7047274597) (lf 6789077433839769534472) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219409) (lf 100064618266652) (lf 7453340379872779288612) (lf 5436219409)) (node (lf 34638441930791) (lf 1080973869248479256) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 963872583295090746) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507124990128) (lf 7969885227341442498568) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590957989897410068490) (lf 837769595577647158) (lf 909823888732012592) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 900822184887795740) (lf 34638576148527) (lf 34638576148527)) (node (lf 8191327264458147414166) (lf 8855419056655101018196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884494345342271550) (lf 7010555458514021908492) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1035927981531652230) (lf 1117004867103031372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172896167501956) (lf 918828890439909420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14967038159) (lf 1103486372243030036) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 7010591491709087449108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3424627) (lf 6272640667264605274138) (lf 319495)) (node (lf 12819243183) (lf 810742494416699416) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920055308) (lf 7822320307239519846454) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121032777) (lf 693629116385280008) (lf 8121032777) (lf 8121032777))) (node (node (lf 46732801122323) (lf 126453166161948) (lf 8781442903887011250214) (lf 46732801122323)) (node (lf 105015642841239) (lf 1117009263874179096) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 9150503904843137646664) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 4228112407) (lf 1116992771199516683) (lf 972878681561825336) (lf 4228112407)) (node (lf 1548473) (lf 963886874261880860) (lf 1548473) (lf 1548473)) (node (lf 12691900403601495457864) (lf 8486529212276024311894) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195149) (lf 8781559983183671934988) (lf 3195149) (lf 3195149))) (node (node (lf 7046897701) (lf 116557561708628) (lf 7046897701) (lf 7046897701)) (node (lf 7896134315035445444742) (lf 9150620983040286703660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13060754226330580041762) (lf 1103490772168654896) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 6272631657866327261206) (lf 155659)) (node (lf 11745452195) (lf 1035953267681312868) (lf 11745452195) (lf 11745452195)) (node (lf 48933166948361) (lf 7527172400960118521908) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099008066820260036) (lf 5682227753418909384712) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1155211) (lf 98965106622488) (lf 909811794104107034) (lf 1155211)) (node (lf 3959873587) (lf 1080962874132037656) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 963870384271835190) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 7010528434717234380808) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 7969903258232626429990) (lf 84023517438318590189256710)) (node (lf 66524279119897) (lf 1117024657037197336) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510599237781) (lf 9150620998433449492552) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 6125012663782550487052) (lf 7986667575) (lf 7986667575))) (node (node (lf 6778363941) (lf 918844284475113544) (lf 7969930297422576746566) (lf 6778363941)) (node (lf 46734412128323) (lf 1117024657037197340) (lf 46734412128323) (lf 46734412128323)) (node (lf 1558297154224209946) (lf 9150666049822886068324) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522841) (lf 6272631656766815633428) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3342681) (lf 6494019608349008805910) (lf 1597579)) (node (lf 103915460059301) (lf 1117019159478976523) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 8412670159695316156468) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 7010429355525432049672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 125353654517784) (lf 7010555471708161441828) (lf 81605370723245044590002182)) (node (lf 101716973740197) (lf 963872580610506776) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040714443) (lf 8486403096093294919738) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 7305766411889671651336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846101) (lf 1035926879402246196) (lf 7453313364872084783152) (lf 48932092846101)) (node (lf 105015911211163) (lf 1080962874132037660) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748167) (lf 8855473095452583051340) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521802424) (lf 6494001588452941152268) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1026919682631049348) (lf 109960223506504) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377215173) (lf 819749698637578284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810645) (lf 1103496267042521096) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 7305658332095684329492) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 7674728322658879438870) (lf 11074084997)) (node (lf 3288719403) (lf 100059182235672) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 1026919679543509044) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 7453160220494521352200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812127763) (lf 109960223064092) (lf 936838889426518052) (lf 1812127763)) (node (lf 34638307581975) (lf 963882476215304216) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948559) (lf 9150611983537613340730) (lf 16174948559) (lf 16174948559)) (node (lf 974947) (lf 7674755336560062316552) (lf 974947) (lf 974947))) (node (node (lf 119859250946186) (lf 918834388870463542) (lf 7969849224932702535736) (lf 119859250946186)) (node (lf 12819325111) (lf 1116994970222805020) (lf 12819325111) (lf 12819325111)) (node (lf 9076798001593970114710) (lf 8855464092651374805076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7010591487311040937996) (lf 3162371) (lf 3162371))) (node (node (lf 2617548809) (lf 981901276059746388) (lf 2617548809) (lf 2617548809)) (node (lf 98530627489893313900199942) (lf 954857687458938924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967087313) (lf 134700107366420) (lf 14967087313) (lf 14967087313)) (node (lf 3522869) (lf 7674674278363839266836) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7969741122048971030554) (lf 1368199)) (node (lf 16040452267) (lf 963864884028997656) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 8855337975369133785142) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906660523) (lf 6789140484234552836104) (lf 15906660523) (lf 15906660523))) (node (node (lf 46732801187861) (lf 136348770959388) (lf 7453313359374526644262) (lf 46732801187861)) (node (lf 135801968320663) (lf 1035945568885194776) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 8486457146985404858440) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 2886000675) (lf 900822189384204346) (lf 8191246185913173721150) (lf 2886000675)) (node (lf 1597507) (lf 1080980466318344220) (lf 1597507) (lf 1597507)) (node (lf 12691900403601361141784) (lf 8855473100950141190230) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326221) (lf 6051207677487115059220) (lf 3326221) (lf 3326221))) (node (node (lf 7046832137) (lf 1035945571099918422) (lf 7046832137) (lf 7046832137)) (node (lf 8486466157489704943750) (lf 1116987274044571692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789603) (lf 134702523285560) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7969903248337021779988) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7231862349700968775702) (lf 548899)) (node (lf 1417261) (lf 1080989264223535204) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8486403092794760036404) (lf 57729796874249) (lf 57729796874249)) (node (lf 1099008066820014244) (lf 6493884492663606050824) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 102263909990424) (lf 6494001601647080685604) (lf 1155085)) (node (lf 12148170899) (lf 900819985864507416) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 981884782781349942) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 6789194527430081380360) (lf 15906480301) (lf 15906480301))) (node (node (lf 100065692762246) (lf 819754097556504628) (lf 972868785957175334) (lf 100065692762246)) (node (lf 16711622839) (lf 819749693805658140) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 1117002667207360584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 7010456379322219577356) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413499043) (lf 981894678989979720) (lf 972886378143219782) (lf 99517413499043)) (node (lf 55531042086981) (lf 6862999537914772619308) (lf 55531042086981) (lf 55531042086981)) (node (lf 121510733373595) (lf 1080990362862747750) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 7231862348601457147924) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7010591492808599076886) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1117024658043895920) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 954862085505450036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1108016365720846502) (lf 7674512142180183867400) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 136348502523928) (lf 792723701350400036) (lf 1695879)) (node (lf 103916265447573) (lf 1116994970222805016) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092566125297862) (lf 8486421110491804434490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252196339615170568) (lf 1080962874132037643) (lf 7453340386469849055280) (lf 84628054252196339615170568)) (node (lf 846779546229620890) (lf 900819985864507420) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 119311441649815) (lf 1080976069211586636) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007229) (lf 747674510937079820) (lf 2007229) (lf 2007229))) (node (node (lf 88859811120685952352403462) (lf 981896878281670732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 7896107278036934131756) (lf 117111747289221) (lf 117111747289221)) (node (lf 52232909938767) (lf 1103478675124649996) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 6494019607249497178132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 936831192845123606) (lf 13221601413)) (node (lf 3154468903) (lf 116553869918232) (lf 3154468903) (lf 3154468903)) (node (lf 8043708269824413548682) (lf 9150666023434607001652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227529) (lf 6051225685288554807304) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 116553869918219) (lf 6789167522324991524902) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 1080976068271767576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948553) (lf 9150666026733141884986) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 7969930263337716285448) (lf 811059) (lf 811059))) (node (node (lf 1279038238836817932) (lf 963870384875814966) (lf 7969885253729721565240) (lf 1279038238836817932)) (node (lf 105015844192430) (lf 963880277192015900) (lf 105015844192430) (lf 105015844192430)) (node (lf 48934106603545) (lf 1035944470984310868) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326211) (lf 828739304229896204) (lf 3326211) (lf 3326211))) (node (node (lf 7046832167) (lf 1035944471588290644) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827025) (lf 1103483074781839396) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 7453340371076686266388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 765696606027989018) (lf 1677860873)) (node (lf 8781505959783715651750) (lf 1080958476085461016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 9150503894947532996662) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040681643) (lf 738665112659066888) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136283283) (lf 819749699241558060) (lf 828753597881057318) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 1026940568519524376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 8412679177889687191624) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 5682272791614206427148) (lf 2007253) (lf 2007253))) (node (node (lf 12013838499) (lf 963872583899070522) (lf 8191327250706466537534) (lf 12013838499)) (node (lf 5570617411) (lf 1026938369496236060) (lf 5570617411) (lf 5570617411)) (node (lf 14564384969) (lf 1117010363788755030) (lf 14564384969) (lf 14564384969)) (node (lf 3260687) (lf 6789077440436839301140) (lf 3260687) (lf 3260687))) (node (node (lf 10920940896786848186376) (lf 1117010364661170262) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729259987013) (lf 7896026217641687826484) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859779) (lf 1103496271069052996) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 972858890352525332) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 6494001593950499291158) (lf 1204357)) (node (lf 26941055082509) (lf 125352782102535) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 7822338320538517733428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 57731273252903) (lf 7453115184498247565320) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 112159514787864) (lf 7969741127546529169444) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 981884780365135896) (lf 12550824099) (lf 12550824099)) (node (lf 7449731143) (lf 9150620988537844842550) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 792708308187611144) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 954862086109429812) (lf 7969786166841337839658) (lf 13745439023113)) (node (lf 34638576050203) (lf 1116987273641295900) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 8486466156383682871372) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 693631315408535564) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 1035937872303685643) (lf 999913473465630800) (lf 125906229502117)) (node (lf 97926681115943860034904068) (lf 8855247897879028072492) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 999920078253867210) (lf 1103463281693196296) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 7969732111551181389844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 7969822184643240591382) (lf 4630585349)) (node (lf 130303739076749) (lf 131949851967499) (lf 130303739076749) (lf 130303739076749)) (node (lf 972891882211803272) (lf 8855401024664405458996) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9076870067985174806694) (lf 5682272789415183171592) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 94567328481308) (lf 7453313358275015016484) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 963880277192015896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901283135817486237712) (lf 8855392020763685584954) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107185) (lf 8191237149027105013768) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437539397651) (lf 98965107228724) (lf 882802290967740464) (lf 32437539397651)) (node (lf 1548469) (lf 1026920777309929500) (lf 1548469) (lf 1548469)) (node (lf 122609976533143) (lf 8486466160781729382484) (lf 122609976533143) (lf 122609976533143)) (node (lf 134156258083004) (lf 7231889365801174908940) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 127005875364007) (lf 1080976068271767563) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 900814491930394668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12913288357382309134366) (lf 1103473178103300116) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3457325) (lf 7305703368091958116372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 6789140494130157486106) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 126450682527768) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 8412553067204515938358) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047258185) (lf 7010456377123196321800) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013756563) (lf 117657073008668) (lf 7305703377987562766374) (lf 12013756563)) (node (lf 105015777091751) (lf 981901273039798296) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107603027) (lf 7896125307828606435400) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 972852293282758664) (lf 2007267) (lf 2007267))) (node (node (lf 156132597465100) (lf 1035927978913873974) (lf 909828286778523704) (lf 156132597465100)) (node (lf 12819308721) (lf 109959619084316) (lf 12819308721) (lf 12819308721)) (node (lf 66526426865737) (lf 8412697199984778100822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 7674728317161321299980) (lf 3227913) (lf 3227913))) (node (node (lf 3825606693) (lf 1117009264881107028) (lf 3825606693) (lf 3825606693)) (node (lf 127008023060679) (lf 8486529189186280128556) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777873) (lf 1103492970520854566) (lf 1777873) (lf 1777873)) (node (lf 3506491) (lf 7674728321559367811092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109960357789828) (lf 3359103) (lf 8191183115727181119514) (lf 109960357789828)) (node (lf 11879702701) (lf 837768490630152216) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 8855392018564662329398) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723052202) (lf 7010510420318724866056) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 116560313360530) (lf 954857688331354156) (lf 7305793449980110340134) (lf 116560313360530)) (node (lf 3825655861) (lf 119855223881752) (lf 3825655861) (lf 3825655861)) (node (lf 1531272257522515988) (lf 963880279876485192) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147495) (lf 6493929530858903093260) (lf 8121147495) (lf 8121147495))) (node (node (lf 15235080355) (lf 1080966172666970123) (lf 8191246189211708604484) (lf 15235080355)) (node (lf 14161584323) (lf 1117012562409111580) (lf 14161584323) (lf 14161584323)) (node (lf 16711885013) (lf 9150621008329054142554) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 7453160227091591118868) (lf 3195157) (lf 3195157))) (node (node (lf 10994520702001000833034) (lf 1035947767908483083) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535120453641) (lf 8855256909476329340980) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603338648727339076) (lf 1103500669249847366) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457353) (lf 6789095455934860443670) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 8191048005539336503318) (lf 286725)) (node (lf 11611234467) (lf 1117012563684425818) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874309) (lf 8855274923874838855732) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497681061) (lf 134706147213416) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 221195) (lf 1879244811) (lf 8191246166121964421146) (lf 221195)) (node (lf 3691421747) (lf 981883680853491736) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 8486466144289054965814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7969741112153366380552) (lf 1941709) (lf 1941709))) (node (node (lf 47830836387863) (lf 1080958476085461003) (lf 7969885243834116915238) (lf 47830836387863)) (node (lf 66524279136281) (lf 1080990361923141656) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510330785989) (lf 9150611991234194735176) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800631) (lf 7674521151578461880332) (lf 8523800631) (lf 8523800631))) (node (node (lf 3557072931) (lf 102263642112058) (lf 8191327254005001420868) (lf 3557072931)) (node (lf 14161633475) (lf 1080990361923141660) (lf 14161633475) (lf 14161633475)) (node (lf 52232909840411) (lf 8855473108646722584676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3178841) (lf 7674593214670058078230) (lf 1597575)) (node (lf 97318390292645) (lf 1080990361923141643) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 918833288486420532) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 117657073008664) (lf 7969759141945038684196) (lf 253969)) (node (lf 11363446580124630417428) (lf 100064014286872) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16040730831) (lf 7822320309438543102010) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 7969822176946659196936) (lf 16175194319) (lf 16175194319))) (node (node (lf 48932092846103) (lf 963869285632622644) (lf 909820590197129258) (lf 48932092846103)) (node (lf 105016045559979) (lf 981883680853491740) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151174) (lf 8855464088253328293964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437720) (lf 7969732107153134878732) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1026915284114751620) (lf 1117002667811340360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182403) (lf 8412535047308448284716) (lf 125908377182403) (lf 125908377182403)) (node (lf 1810651) (lf 1103489669972656136) (lf 1810651) (lf 1810651)) (node (lf 3408169) (lf 6494001592850987663380) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 7969849206241004863510) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 136348771008632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416455883) (lf 8486529193584326639668) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 7010438362724686807048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 100059182235659) (lf 882795693897973796) (lf 1204243)) (node (lf 34638441930775) (lf 1117002666804314136) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178595533) (lf 9150566947541339553850) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919390896) (lf 8191246156226359771144) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073868947) (lf 900819990092513334) (lf 936845486496284720) (lf 120409073868947)) (node (lf 69823216705591) (lf 954865381221548060) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798002144061571222) (lf 9150566961834990714964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040505) (lf 7453277316283856453644) (lf 1040505) (lf 1040505))) (node (node (lf 8486322024707295297670) (lf 112159515197516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8412670155297269645356) (lf 1630279) (lf 1630279)) (node (lf 122610245099727) (lf 1103489670777962516) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424565) (lf 7231952420594004721684) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3506547) (lf 6789149501329412243482) (lf 581639)) (node (lf 16040468655) (lf 837764092583575576) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082885) (lf 7896107283534492270646) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960227) (lf 6125057697579801018376) (lf 16040960227) (lf 16040960227))) (node (node (lf 29139004497941) (lf 131950724382748) (lf 7010591501604692099110) (lf 29139004497941)) (node (lf 100617327796375) (lf 116556688949272) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 918844283602698312) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 1116992772475125814) (lf 999900279326097464) (lf 6375596055)) (node (lf 1548465) (lf 981901273039798300) (lf 1548465) (lf 1548465)) (node (lf 12691760790363645214744) (lf 8855464093750886432854) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244301) (lf 936825695286984716) (lf 3244301) (lf 3244301))) (node (node (lf 7046733833) (lf 981902375571374166) (lf 7046733833) (lf 7046733833)) (node (lf 8486430125394151096454) (lf 1035922480751755308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 1103496269726875696) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3539277) (lf 6493992586751244533782) (lf 548875)) (node (lf 12550791339) (lf 1035953265466703883) (lf 12550791339) (lf 12550791339)) (node (lf 57729259970569) (lf 7822320306140008218676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099008066820260004) (lf 6051162634893771505672) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1269899) (lf 98965375057944) (lf 8191327230915257237530) (lf 1269899)) (node (lf 12282405043) (lf 1116991671687872536) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 8412697182392592056374) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 7305676339897124077576) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546404981246148614) (lf 94566456066059) (lf 8191264187117543702566) (lf 84023517546404981246148614)) (node (lf 8120639513) (lf 131949851967512) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 1035937873914544200) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 3557072901) (lf 954873081225707592) (lf 8191291226307494019142) (lf 3557072901)) (node (lf 46734412161093) (lf 131949851967516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1558295504352788506) (lf 1080989263351119972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 6493992585651732906004) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7453277321781414592534) (lf 1335443)) (node (lf 95119232770189) (lf 1117019160754192486) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 8486457135990288580660) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143297191) (lf 7231790284410349322248) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 126452897726488) (lf 7305703376888051138596) (lf 1433739)) (node (lf 101716973740181) (lf 1026922976333217816) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966972615) (lf 8855337977568157040698) (lf 14966972615) (lf 14966972615)) (node (lf 16040911055) (lf 7453340364479616499720) (lf 16040911055) (lf 16040911055))) (node (node (lf 48932092846089) (lf 1035926877187244043) (lf 7969822198936891752496) (lf 48932092846089)) (node (lf 855787295844221098) (lf 1116991671687872540) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610110881991) (lf 9150621000632472748108) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905573990584) (lf 6789149493632830849036) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1368103) (lf 109960491941960) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 9150422824656682041388) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810637) (lf 1103500665089097736) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 7453232284685629177876) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 882787997316579350) (lf 13221568645)) (node (lf 3288719399) (lf 102258473926680) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 8855473082258443518004) (lf 14698520779) (lf 14698520779)) (node (lf 8121032807) (lf 7674521149379438624776) (lf 8121032807) (lf 8121032807))) (node (node (lf 10134659219) (lf 109960491499548) (lf 972867686445547556) (lf 10134659219)) (node (lf 65424633159703) (lf 981896874993221656) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 1026922978078392378) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 7969903241739952013320) (lf 974931) (lf 974931))) (node (node (lf 981886983751221386) (lf 954863185621057590) (lf 855785091249979448) (lf 981886983751221386)) (node (lf 12819325103) (lf 102263037575196) (lf 12819325103) (lf 12819325103)) (node (lf 1777753) (lf 9150611997831264501844) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7453313345080875483148) (lf 3195139) (lf 3195139))) (node (node (lf 7046750245) (lf 981901276328181844) (lf 7046750245) (lf 7046750245)) (node (lf 98531217785703672605851654) (lf 8412679162496524402732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827037) (lf 1103512760522489876) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 7969822183543728963604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3408249) (lf 8191102050933888303130) (lf 1630343)) (node (lf 12819226791) (lf 981879282806915096) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 9150485880549023481910) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906463915) (lf 7305649318299359805448) (lf 15906463915) (lf 15906463915))) (node (node (lf 83417800140907063963435012) (lf 9060728860) (lf 7674674288259443916838) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 1080981565829988376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 8855392028460266979400) (lf 14698569923) (lf 14698569923)) (node (lf 1108019663920054450) (lf 7453151215494289850380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6644097059) (lf 918836587893719098) (lf 7674755366246876266558) (lf 6644097059)) (node (lf 4765294659) (lf 1117009263874179100) (lf 4765294659) (lf 4765294659)) (node (lf 14564384981) (lf 9150621006130030886998) (lf 14564384981) (lf 14564384981)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 7046897673) (lf 1035945568885194763) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 1103492972131467326) (lf 1892579) (lf 1892579)) (node (lf 3342661) (lf 7969930269934786052116) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 7453223278585886048278) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1117018060974129252) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 8855337974269622157364) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 7010393326728413020168) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 109960223064088) (lf 6789149506826970382372) (lf 42334217805837)) (node (lf 12550856883) (lf 918834384642424856) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 8855464076158700388406) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999))) (node (node (lf 117657878806662) (lf 837768496066019380) (lf 1071947978162110502) (lf 117657878806662)) (node (lf 16711622837) (lf 954857684640038940) (lf 16711622837) (lf 16711622837)) (node (lf 9002984002601856041108) (lf 9150539935839179931724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7231817308207136849932) (lf 16577781943) (lf 16577781943))) (node (node (lf 125905692565667) (lf 1026930675263766600) (lf 999907975907491910) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 7379508371979579588652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245066907) (lf 1117019159881777254) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 7305649324896429572116) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3539291) (lf 7231952421693516349462) (lf 872488965)) (node (lf 103915728511117) (lf 1117024657037197323) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 8043744285419708792884) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071983720075411622) (lf 7969660047360073564168) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 136348770959384) (lf 7010591500505180471332) (lf 1695919)) (node (lf 101716973625493) (lf 102263037575192) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 9150503897146556252218) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 7453367386077380771848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028832560971784) (lf 1080962875944468532) (lf 7969849220534656024624) (lf 10330573028832560971784)) (node (lf 1548475) (lf 954863182198259740) (lf 1548475) (lf 1548475)) (node (lf 122609976631495) (lf 1117004866230616140) (lf 122609976631495) (lf 122609976631495)) (node (lf 1941725) (lf 6494019602851450667020) (lf 1941725) (lf 1941725))) (node (node (lf 100617059360931) (lf 1026932871938015243) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907840311429) (lf 8412616112101741101100) (lf 125907840311429) (lf 125907840311429)) (node (lf 69825364451415) (lf 134699570495500) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375405) (lf 6789167512429386874900) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 972859989864153110) (lf 11074183301)) (node (lf 4228243499) (lf 117653515763736) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 1080962875072053300) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 6125012661583527231496) (lf 7584161893) (lf 7584161893))) (node (node (lf 10403111059) (lf 116557561364508) (lf 7010528451209908797478) (lf 10403111059)) (node (lf 105015777091763) (lf 1117004865827602456) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080978823360118984) (lf 1080966173606936634) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 679987) (lf 8191291192222633558024) (lf 679987) (lf 679987))) (node (node (lf 156132597514260) (lf 963870385144250422) (lf 891813888269008952) (lf 156132597514260)) (node (lf 12819341497) (lf 1026930672914726940) (lf 12819341497) (lf 12819341497)) (node (lf 66526426882121) (lf 9150666041026793046100) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 7231979437793722482700) (lf 3514795) (lf 3514795))) (node (node (lf 3825524745) (lf 1035944469373550603) (lf 3825524745) (lf 3825524745)) (node (lf 127007083520195) (lf 963864886713696300) (lf 127007083520195) (lf 127007083520195)) (node (lf 14832836817) (lf 134701181108260) (lf 14832836817) (lf 14832836817)) (node (lf 3391803) (lf 7969849205141493235732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899151881) (lf 3187075) (lf 7453277323980437848090) (lf 4899151881)) (node (lf 1450033) (lf 1116987273641295896) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 918834387998048310) (lf 130306155323589) (lf 130306155323589)) (node (lf 15235375275) (lf 6272640657369000624136) (lf 15235375275) (lf 15235375275))) (node (node (lf 117110136283269) (lf 819749699509993516) (lf 8781478932684030279718) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1035947767908483096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 8486466154184659615816) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 6051207673089068548108) (lf 2007221) (lf 2007221))) (node (node (lf 15235063971) (lf 963872584167505978) (lf 972881980096708670) (lf 15235063971)) (node (lf 6644359235) (lf 1035945568885194780) (lf 6644359235) (lf 6644359235)) (node (lf 16711885015) (lf 8855464095949909688410) (lf 16711885015) (lf 16711885015)) (node (lf 3293455) (lf 7010438369321756573716) (lf 3293455) (lf 3293455))) (node (node (lf 1400875) (lf 117656804900950) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8043600170231632674868) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859747) (lf 1103500669115629636) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 999880488116797460) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 6789149499130388987926) (lf 1335429)) (node (lf 1351106279510458404) (lf 125353386295396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455614661) (lf 7896125296833490157620) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 94567463469188) (lf 116557292929048) (lf 747687705076613156) (lf 94567463469188)) (node (lf 12550824083) (lf 1026920777309929496) (lf 12550824083) (lf 12550824083)) (node (lf 7449862223) (lf 1035927978309894198) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 7231952413996934955016) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 31337759301653) (lf 954862082686615563) (lf 792726999885283370) (lf 31337759301653)) (node (lf 1414164371814629418) (lf 94566456066076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232775721031) (lf 9150548943038434689100) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 6125057699778824273932) (lf 8121032793) (lf 8121032793))) (node (node (lf 125905692565637) (lf 1035937874786959432) (lf 999917871512141912) (lf 125905692565637)) (node (lf 117111478853827) (lf 9150395803058917769260) (lf 117111478853827) (lf 117111478853827)) (node (lf 999920078253867162) (lf 1103472077786349576) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473693) (lf 8191093040436098662420) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3293535) (lf 8191183113528157863958) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 131950724497520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9150548929844295155764) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 6051207670890045292552) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957261) (lf 98965106622492) (lf 7674674287159932289060) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 981894675969933336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220432) (lf 9150539925943575281722) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507191877809) (lf 882780300735184904) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 98964502642699) (lf 7453376415266868084784) (lf 50031738724379)) (node (lf 1548461) (lf 1080963973643681820) (lf 1548461) (lf 1548461)) (node (lf 135804653068439) (lf 8855401042256591503444) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523735103) (lf 7453250294686092181516) (lf 8523735103) (lf 8523735103))) (node (node (lf 819750800901554310) (lf 1080976070084001868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 8412634126500250615852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 105785658223678075989245982) (lf 1103475377126588436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506477) (lf 7453277320681902964756) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7010501423015074758682) (lf 1105927)) (node (lf 7449600047) (lf 131948911755288) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 8855274924974350483510) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 7305604282303086018568) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 125353654517788) (lf 7453277330577507614758) (lf 14161240211)) (node (lf 105015777091735) (lf 1026937269984591896) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619411) (lf 8412634141893413404744) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 999873891047030792) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 1080963975187660854) (lf 7969930289725995352120) (lf 2080595991)) (node (lf 1564857) (lf 954875276826345500) (lf 1564857) (lf 1564857)) (node (lf 48933972287513) (lf 8855419057754612645974) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 882782499758440460) (lf 3260681) (lf 3260681))) (node (node (lf 3288637449) (lf 1117009263874179083) (lf 3288637449) (lf 3288637449)) (node (lf 118211393151171) (lf 8855464070661142249516) (lf 118211393151171) (lf 118211393151171)) (node (lf 122060556402896) (lf 134701315325990) (lf 122060556402896) (lf 122060556402896)) (node (lf 3211583) (lf 7969876226739257507860) (lf 3211583) (lf 3211583)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 828747000811290650) (lf 109960357789828)) (node (lf 16174686383) (lf 900818886352863256) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 9150539923744552026166) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757540335786) (lf 7231871349203642138632) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 954862087049461892) (lf 963864887586111532) (lf 7674728331454972461094) (lf 954862087049461892)) (node (lf 31339772813337) (lf 1035953265466703896) (lf 31339772813337) (lf 31339772813337)) (node (lf 1531270608053633044) (lf 9150566955237920948296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147479) (lf 6789077436038792790028) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013887651) (lf 1080966174479351866) (lf 891820485338775620) (lf 12013887651)) (node (lf 15235326147) (lf 119855223881756) (lf 15235326147) (lf 15235326147)) (node (lf 136903762026697) (lf 1035947769519194202) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 7674521155976508391444) (lf 3227925) (lf 3227925))) (node (node (lf 10994520702000933650442) (lf 1080983764853276683) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333745223) (lf 9150404814656219037748) (lf 57730333745223) (lf 57730333745223)) (node (lf 1603338648727339044) (lf 134703462809670) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490121) (lf 7010456384819777716246) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 693636812966674454) (lf 548869)) (node (lf 12550774955) (lf 119855828156506) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 9150422829054728552500) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 9328361496) (lf 7674755346455666966554) (lf 352267)) (node (lf 3959857203) (lf 1026919677798285336) (lf 3959857203) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 8855401025763917086774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 747672311913824264) (lf 1941677) (lf 1941677))) (node (node (lf 47832447000599) (lf 1116987274648551468) (lf 891803992664358950) (lf 47832447000599)) (node (lf 3825639449) (lf 1117019159478976536) (lf 3825639449) (lf 3825639449)) (node (lf 117112149942421) (lf 1026930674659786824) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 675616916899020812) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894275619) (lf 102263037575179) (lf 972885278631592004) (lf 55528894275619)) (node (lf 15235375299) (lf 1117019159478976540) (lf 15235375299) (lf 15235375299)) (node (lf 1558297154224275530) (lf 9150621013826612281444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 7453178241490100633620) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3227993) (lf 7969741119849947774998) (lf 1204363)) (node (lf 97318390292621) (lf 1080990363735162982) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 7896161325630509187124) (lf 119310502125705) (lf 119310502125705)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 119856096296984) (lf 765702103586127908) (lf 385041)) (node (lf 1387137825643986964) (lf 900822184887795736) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13893198023) (lf 7896107285733515526202) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 8191183105831576469512) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759285257) (lf 981883684142137396) (lf 972870984980430890) (lf 31337759285257)) (node (lf 105016045559963) (lf 1026919677798285340) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038939215151126) (lf 9150611993433217990732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437688) (lf 738667311682322444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1026919682161262724) (lf 1117002666804314123) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 8855256905078282829868) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 1103490769484300296) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 6789149498030877360148) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 94560953008152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893214411) (lf 8855464075059188760628) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243913) (lf 7231799291609604079624) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 100064886702108) (lf 891802893152731172) (lf 1543675923)) (node (lf 31339772698647) (lf 109959619084312) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448521) (lf 981886981804605498) (lf 14027448521) (lf 14027448521)) (node (lf 132507124760752) (lf 891787499989942280) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 102264984453258) (lf 900819990360948790) (lf 972874283515314224) (lf 102264984453258)) (node (lf 11732412989545260630046) (lf 1026922976333217820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076770979996205891734) (lf 981901275455766612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040497) (lf 7674638245168773726220) (lf 1040497) (lf 1040497))) (node (node (lf 3288653861) (lf 963886877550231636) (lf 3288653861) (lf 3288653861)) (node (lf 56630687899719) (lf 8855392013067104190508) (lf 56630687899719) (lf 56630687899719)) (node (lf 122610177982670) (lf 1103500665894404116) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473717) (lf 7305739396888977145876) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3539315) (lf 7305658335394219212826) (lf 1122439)) (node (lf 11745452199) (lf 900814488306286616) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 8412616117599299239990) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960171) (lf 6272631650169745866760) (lf 16040960171) (lf 16040960171))) (node (node (lf 46731190542357) (lf 136348502523932) (lf 7231952430489609371686) (lf 46731190542357)) (node (lf 105015642742935) (lf 981902372551442456) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602707) (lf 7896161336625625464904) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 100064618856502) (lf 1071957873766760504) (lf 6375858207)) (node (lf 1515697) (lf 1026937269984591900) (lf 1515697) (lf 1515697)) (node (lf 103972048106303450790821912) (lf 9150611998930776129622) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260685) (lf 972854492306014220) (lf 3260685) (lf 3260685))) (node (node (lf 3825606665) (lf 981902375839809622) (lf 3825606665) (lf 3825606665)) (node (lf 8486466154191170060422) (lf 9150666019036560490540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 1103500667773452336) (lf 1876195) (lf 1876195)) (node (lf 3178821) (lf 891794097059708948) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 6789140491931134230550) (lf 286739)) (node (lf 12550758563) (lf 1080989263955099748) (lf 12550758563) (lf 12550758563)) (node (lf 57730333810761) (lf 7896107282434980642868) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099004218327990436) (lf 6124949611188743929864) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1400971) (lf 100064618266648) (lf 972862188887408666) (lf 1400971)) (node (lf 12550840499) (lf 98964502642712) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 8855419040162426601526) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 7453250292487068925960) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 94567329153068) (lf 909818391173873702) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 136347898544152) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 9150666034429723279432) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 6493947545257412608012) (lf 16712130775) (lf 16712130775))) (node (node (lf 6778429477) (lf 963880280480464968) (lf 936857581124190278) (lf 6778429477)) (node (lf 55530505183301) (lf 136347898544156) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610379350219) (lf 1117018060370149476) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 6789140490831622602772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3440987) (lf 7969786155846221561878) (lf 1597587)) (node (lf 130303739125925) (lf 126452897923174) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 8855392017465150701620) (lf 119311039013001) (lf 119311039013001)) (node (lf 135805189808295) (lf 7305577260705321746440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 126450682494987) (lf 7453277329477995986980) (lf 1695883)) (node (lf 99517816152213) (lf 1035930175722176536) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040714439) (lf 9150485882748046737466) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 7969849198544423469064) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330428896601853558792) (lf 1035926879670681652) (lf 828759095439196208) (lf 10330428896601853558792)) (node (lf 855787295844221082) (lf 98964502642716) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610110881943) (lf 1035940072937799756) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007277) (lf 7231871351402665394188) (lf 2007277) (lf 2007277))) (node (node (lf 3691372583) (lf 963882479503720524) (lf 3691372583) (lf 3691372583)) (node (lf 125907571875973) (lf 837764097147093036) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 134699302060040) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7969741118750436147220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 4228259887) (lf 109955994845208) (lf 4228259887) (lf 4228259887)) (node (lf 14698537163) (lf 9150620987438333214772) (lf 14698537163) (lf 14698537163)) (node (lf 7047274569) (lf 7969669054559328321544) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403094675) (lf 112159514787868) (lf 1071946878650482724) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1026932871938015256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579145) (lf 9150620990736868098106) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 8191264170624869285896) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 954863182198259723) (lf 882806689014251576) (lf 981886983751221386)) (node (lf 12819292335) (lf 918844280247222300) (lf 12819292335) (lf 12819292335)) (node (lf 48934106603593) (lf 1026937271729553492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 7969822179145682452492) (lf 3227907) (lf 3227907))) (node (node (lf 3825606695) (lf 1026937272333533268) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 8486466138791496826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967054545) (lf 134700241584150) (lf 14967054545) (lf 14967054545)) (node (lf 3408183) (lf 8191183112428646236180) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3449251) (lf 6494019610548032061466) (lf 1122313)) (node (lf 16040452263) (lf 1026915279751708696) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849485) (lf 900819989488533558) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040878283) (lf 7453223270889304653832) (lf 16040878283) (lf 16040878283))) (node (node (lf 83418980732527781374738436) (lf 9329164316) (lf 7969822193439333613606) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1117010363385823256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 9150539933640156676168) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7674512144379207122956) (lf 2040053) (lf 2040053))) (node (node (lf 11208532131) (lf 954865384644313146) (lf 7969903271426765963326) (lf 11208532131)) (node (lf 5033730115) (lf 116556688949276) (lf 5033730115) (lf 5033730115)) (node (lf 119311441764553) (lf 9150666042126304673878) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211535) (lf 6272568606372032331796) (lf 3211535) (lf 3211535))) (node (node (lf 10920940896786848202788) (lf 1080981567373705302) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 44535120453701) (lf 7527091336166825705524) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 134702925938750) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 936830093333495828) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 7969732112650693017622) (lf 1106053)) (node (lf 26941055131661) (lf 1117018059967332363) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 9150485879449511854132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029942616135) (lf 7231754255613330292744) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 109960491499544) (lf 7305658340891777351716) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 954863182198259736) (lf 12282388643) (lf 12282388643)) (node (lf 6375989323) (lf 9150611981338590085174) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 7453277314084833198088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963870385950048390) (lf 900818890580885556) (lf 7010555475006696325162) (lf 963870385950048390)) (node (lf 136351858475188) (lf 1026915279751708700) (lf 136351858475188) (lf 136351858475188)) (node (lf 9003002017000365523092) (lf 954875279644983372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7453178237092054122508) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229436579) (lf 1026930675532202056) (lf 1071965570348154950) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 7822230229749414133804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245001371) (lf 1117024657439916144) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 7453223277486374420500) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 7453313350578433622038) (lf 1409359877)) (node (lf 130304007577741) (lf 1117024658312331376) (lf 130304007577741) (lf 130304007577741)) (node (lf 972888033719779464) (lf 8412679166894570913844) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108012517094375590) (lf 8191020976244990836744) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 113261375733894) (lf 9060728856) (lf 7231952429390097743908) (lf 113261375733894)) (node (lf 103915996881045) (lf 918844280247222296) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418185) (lf 918836587021303866) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7674728314962298044424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1116991671687872523) (lf 7305793455477668479024) (lf 1269787)) (node (lf 12685107381) (lf 963870381587218460) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631447) (lf 8043744303011894837332) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941693) (lf 6789167508031340363788) (lf 1941693) (lf 1941693))) (node (node (lf 127005338427555) (lf 1026932874555457612) (lf 127005338427555) (lf 127005338427555)) (node (lf 125908377182341) (lf 8855337969871575646252) (lf 125908377182341) (lf 125908377182341)) (node (lf 12913288357382577635406) (lf 1103464382010146836) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3391789) (lf 6789194534027151147028) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 6272631660065350516762) (lf 13221666949)) (node (lf 7449468971) (lf 119852807454744) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 1116991672091082804) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 6272586614173472079880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013723795) (lf 117656804573212) (lf 7453250308979743342630) (lf 12013723795)) (node (lf 101717107957927) (lf 112158642372632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1116994970625966138) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 936823496263729160) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 156132597514252) (lf 981884783653765174) (lf 8781541992974418231352) (lf 156132597514252)) (node (lf 12819341489) (lf 1080973869248479260) (lf 12819341489) (lf 12819341489)) (node (lf 48934106505241) (lf 1080980467258097748) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 7453340366678639755276) (lf 3178761) (lf 3178761))) (node (node (lf 7046897703) (lf 1080980467862077524) (lf 7046897703) (lf 7046897703)) (node (lf 118211393167559) (lf 9150566939844758159404) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 1103478676869480486) (lf 1810649) (lf 1810649)) (node (lf 3440955) (lf 7305793440084505690132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 7453313352777456877594) (lf 79791760533807327459983364)) (node (lf 7583703085) (lf 94566456066072) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 7896161326730020814902) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723248842) (lf 6494001586253917896712) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 98966046916740) (lf 837764098019508268) (lf 7453340380972290916390) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 1080983764853276696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 8855401035659521736776) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 981886982677020730) (lf 7674737355146901635140) (lf 11476983971)) (node (lf 13356277955) (lf 1117010363385823260) (lf 13356277955) (lf 13356277955)) (node (lf 136903762043081) (lf 9150612001129799385178) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326223) (lf 7231799298206673846292) (lf 3326223) (lf 3326223))) (node (node (lf 90067113590792198824411146) (lf 117657073336406) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852103) (lf 8412535051706494795828) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 134703328591940) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 6051225692985136201750) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 7231871356900223533078) (lf 1597573)) (node (lf 1351106279510458380) (lf 125352782102539) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502125765) (lf 8412634130898297126964) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214782563847118798886) (lf 630578721601978376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112159649513604) (lf 116553869885451) (lf 6494019616045590200356) (lf 112159649513604)) (node (lf 1482805) (lf 1035927976698888216) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 9150666024534118629430) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 7305739390291907379208) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 48929945346069) (lf 954862086377865268) (lf 7453313361573549899818) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 819754091852234780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232775720983) (lf 963882478899740748) (lf 52232775720983) (lf 52232775720983)) (node (lf 8120901689) (lf 6789140486433576091660) (lf 8120901689) (lf 8120901689))) (node (node (lf 125906229436549) (lf 1080973870792310856) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571876035) (lf 810742499382820908) (lf 125907571876035) (lf 125907571876035)) (node (lf 999920078253801626) (lf 1103473177297993736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 738671709728833556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 828744801788035094) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 136347898544135) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99739700883462732043010058) (lf 963869284760207412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 6124994647185017716744) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 98959536390155) (lf 7969822192339821985828) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 1026930672914726936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716465226540187664) (lf 954865384040333370) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057660081) (lf 7453376393276635529224) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85231410240267290920763402) (lf 98965375664180) (lf 7969885249331675054128) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 1116992771199516700) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 9150548947436481200212) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523604031) (lf 7969759128750899150860) (lf 8523604031) (lf 8523604031))) (node (node (lf 1035923583015338118) (lf 1117004866834595916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 8855355984270085161004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070935) (lf 1103478675661520916) (lf 14967070935) (lf 14967070935)) (node (lf 3522861) (lf 7969786154746709934100) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3359091) (lf 7453223280784909303834) (lf 73735)) (node (lf 11879702699) (lf 136347495137304) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 9150422830154240180278) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121098345) (lf 7453178234893030866952) (lf 8121098345) (lf 8121098345))) (node (node (lf 7748434236364146507923) (lf 126452897726492) (lf 7969786164642314584102) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1035944469373550616) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 8486421118188385828936) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 1071931485487693832) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 1080963975456096310) (lf 936849884542795832) (lf 4228112411)) (node (lf 1564849) (lf 1117004865827602460) (lf 1564849) (lf 1564849)) (node (lf 66526426865689) (lf 9150566962934502342742) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 891789699013197836) (lf 3326217) (lf 3326217))) (node (node (lf 7046832165) (lf 1117009265149542484) (lf 7046832165) (lf 7046832165)) (node (lf 127008023044291) (lf 9150611975841031946284) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 1103483075587145776) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 882786897804951572) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13422895238) (lf 100064618266635) (lf 7453340374375221149722) (lf 13422895238)) (node (lf 16174686381) (lf 918833285130780696) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 954863185017077814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857051963562) (lf 7305658325498614562824) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 954862087049461892) (lf 981879286095626284) (lf 7969876236634862157862) (lf 954862087049461892)) (node (lf 66524279136309) (lf 1080989262411497496) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531272257522401300) (lf 981894678385999944) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147447) (lf 7010438364923710062604) (lf 8121147447) (lf 8121147447))) (node (node (lf 15235113123) (lf 1116994971229945914) (lf 7969930296323065118788) (lf 15235113123)) (node (lf 13624729795) (lf 1080989262411497500) (lf 13624729795) (lf 13624729795)) (node (lf 16711885001) (lf 9150666044325327929434) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 7969669061156398088212) (lf 3162391) (lf 3162391))) (node (node (lf 102816082665643) (lf 1080983766665396314) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 819754096684089396) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134550210374361710628) (lf 134704133898320) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162443) (lf 7231817313704694988822) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 6125057705276382412822) (lf 155655)) (node (lf 102816082649251) (lf 119856096591962) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745221) (lf 837768495193604148) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497435301) (lf 5534653800828964536328) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 614411) (lf 94567328481304) (lf 7969903251635556663322) (lf 614411)) (node (lf 3557187619) (lf 1035926877187244056) (lf 3557187619) (lf 3557187619)) (node (lf 8707854109071898083468) (lf 9150548930943806783542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 6494019600652427411464) (lf 16175177957) (lf 16175177957))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 7674755353052736733222) (lf 84022336846697872777953286)) (node (lf 8120639541) (lf 126452293746712) (lf 8120639541) (lf 8120639541)) (node (lf 121510599237829) (lf 8855473093253559795784) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 6051225687487578062860) (lf 7986798647) (lf 7986798647))) (node (node (lf 3557138469) (lf 102263910547514) (lf 999906876395864132) (lf 3557138469)) (node (lf 1613893) (lf 126452293746716) (lf 1613893) (lf 1613893)) (node (lf 1558297154224275482) (lf 1035953267077333092) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 6125057704176870785044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3277145) (lf 747680008495218710) (lf 1335435)) (node (lf 130304007577771) (lf 1117019160485757030) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013061) (lf 8043735278220454035508) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726941383) (lf 6789068426640514777096) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 125353386082328) (lf 6789194542823244169252) (lf 647199)) (node (lf 1387139475112755220) (lf 954865381221548056) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14966972619) (lf 8412616119798322495546) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 828737105206640648) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48929945329673) (lf 1026919680415924276) (lf 7305739412282139934768) (lf 48929945329673)) (node (lf 105015911276699) (lf 1035926877187244060) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511405016791359471638) (lf 1026932873683042380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521802424) (lf 6272640659568023879692) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8412526040113556504708) (lf 1117002668079775816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 9150404810258172526636) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 1103492968507588616) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 7010510426915794632724) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 7453367393773962166294) (lf 10000343173)) (node (lf 1433647) (lf 98959536390168) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 9150611980239078457396) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161895) (lf 7305586267904576503816) (lf 7584161895) (lf 7584161895))) (node (node (lf 1812111379) (lf 102263909990428) (lf 8781559996377811468324) (lf 1812111379)) (node (lf 30239992635415) (lf 954875276826345496) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178595529) (lf 8855464078357723643962) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506990543024) (lf 8781541966586139164680) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 119857170497674) (lf 918834388602028086) (lf 7453340390867895566392) (lf 119857170497674)) (node (lf 96114251522628260181950494) (lf 1080966172666970140) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076798002144061472918) (lf 8486529211176512684116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 991345) (lf 7969786150348663422988) (lf 991345) (lf 991345))) (node (node (lf 3825524773) (lf 963886877818667092) (lf 3825524773) (lf 3825524773)) (node (lf 56630151012419) (lf 9150539918246993887276) (lf 56630151012419) (lf 56630151012419)) (node (lf 14967087321) (lf 1103503964429336596) (lf 14967087321) (lf 14967087321)) (node (lf 3506485) (lf 7453313349478921994260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7453232287984164061210) (lf 1237127)) (node (lf 12819226795) (lf 954857684640038936) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849541) (lf 8486403093894271664182) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906660555) (lf 6493992579054663139336) (lf 15906660555) (lf 15906660555))) (node (node (lf 46732801155093) (lf 136347495137291) (lf 7305739406784581795878) (lf 46732801155093)) (node (lf 135802505322647) (lf 1026938369496236056) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 8412670170690432434248) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6789068428839538032652) (lf 1859763) (lf 1859763))) (node (node (lf 2885984291) (lf 100064887291958) (lf 7969885257028256448574) (lf 2885984291)) (node (lf 104466222612656) (lf 1035944469373550620) (lf 104466222612656) (lf 104466222612656)) (node (lf 12691900403601495359512) (lf 1026938371241181270) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293453) (lf 5682272796012252938260) (lf 3293453) (lf 3293453))) (node (node (lf 7046897713) (lf 1026938371845161046) (lf 7046897713) (lf 7046897713)) (node (lf 8486466157489772093574) (lf 1080958477025542188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 7674755343157132083220) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 7010501420816051503126) (lf 548883)) (node (lf 6862972516324592599178) (lf 1080989262411497483) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852041) (lf 8412616116499787612212) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074083391570215076) (lf 6272523563778688778248) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 100064886702104) (lf 6272640672762163413028) (lf 1663115)) (node (lf 12148170915) (lf 837769590141796376) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 9150566945342316298294) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 765686710423339016) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 819754097288069172) (lf 7969930279830390702118) (lf 118209782145171)) (node (lf 136901614297269) (lf 810742494416699420) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002018649834406084) (lf 1080973870188331080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 6789095450437302304780) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528894341157) (lf 963880280748900424) (lf 8191327255104513048646) (lf 55528894341157)) (node (lf 55531042054213) (lf 6715425585324827770924) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610379350171) (lf 9150666050922397696102) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7010501419716539875348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3473755) (lf 792716004769005590) (lf 1597603)) (node (lf 97318390243469) (lf 126452293746699) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819716) (lf 9150539922645040398388) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108016365720846534) (lf 7453151213295266594824) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 131950455947288) (lf 7969786163542802956324) (lf 1433735)) (node (lf 103916265447589) (lf 1080966172666970136) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040845519) (lf 900822188511789114) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317645164718) (lf 855758702970912776) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10330573028832560988180) (lf 1080962875676033076) (lf 7305766433879904206896) (lf 10330573028832560988180)) (node (lf 855787295844155546) (lf 837769590141796380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804250415303) (lf 9150666036628746534988) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007261) (lf 7453232280287582666764) (lf 2007261) (lf 2007261))) (node (node (lf 6912663591) (lf 963882479772155980) (lf 6912663591) (lf 6912663591)) (node (lf 125908377247941) (lf 7822320301741961707564) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826911) (lf 1103475376589717516) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 747678908983590932) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 7674755344256643710998) (lf 11074117765)) (node (lf 7449485359) (lf 112155286536216) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 1035926878798266420) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 675614717875765256) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013707411) (lf 116557292929052) (lf 6494019617145101828134) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1035940071326973976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 1035930177333149754) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 909801898499457032) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 954863185889493046) (lf 7674737348549831868472) (lf 15944730714125)) (node (lf 105015911309487) (lf 954873077803057180) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426882133) (lf 9150621005030519259220) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 8191183108030599725068) (lf 3260675) (lf 3260675))) (node (node (lf 3288653833) (lf 1026937272601968724) (lf 3288653833) (lf 3288653833)) (node (lf 98531217821735768226848774) (lf 8855401020266358947884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1827033) (lf 1103478676735262756) (lf 1827033) (lf 1827033)) (node (lf 3424567) (lf 828743702276407316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795333) (lf 3506553) (lf 6789167515727921758234) (lf 1677795333)) (node (lf 16040583343) (lf 1035922479140667416) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 8855355989767643299894) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040878251) (lf 7969732104954111623176) (lf 16040878251) (lf 16040878251))) (node (node (lf 83418980840614172431630340) (lf 810742500255236140) (lf 8191183122324250886182) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 117656200593432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8043744303020015894674) (lf 954873080621727816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 666609717644263436) (lf 2007269) (lf 2007269))) (node (node (lf 11476967587) (lf 954865384912748602) (lf 909831585313407038) (lf 11476967587)) (node (lf 5033746499) (lf 981902372551442460) (lf 5033746499) (lf 5033746499)) (node (lf 136903762043093) (lf 1080981566769725526) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 10920940896786177097736) (lf 1117010364392734806) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933166964805) (lf 7822239241346715402292) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 8191327227616722354196) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 738672809240461334) (lf 1138821)) (node (lf 24741897609229) (lf 1117018061242564708) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527523827993837576) (lf 900818889976905780) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61029942616103) (lf 7305541231908302716936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 112159246352408) (lf 7453232293481722200100) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 963870381587218456) (lf 12282388627) (lf 12282388627)) (node (lf 6375989319) (lf 1026920779055136822) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897103) (lf 7969786148149640167432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117659959222406) (lf 900818890849321012) (lf 7453277332776530870314) (lf 117659959222406)) (node (lf 1531963) (lf 1080958476085461020) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834291348) (lf 8412679180088710447180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1117028512710705334) (lf 8191048000041778364428) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99517413499013) (lf 1035937874518523976) (lf 972891875701358672) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 7896017206044386557996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 120410684874907) (lf 1103458883646619656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 7674584206371291693076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 7674674279463350894614) (lf 2483101701)) (node (lf 103915460010125) (lf 131950456062064) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819656) (lf 8486466143189543338036) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720617126) (lf 666607518621007880) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140957193) (lf 9329164312) (lf 7305739405685070168100) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 954873077803057176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396576851988690042896) (lf 7896161328929044070458) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129454063665) (lf 7969876220142187741192) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 32437673631771) (lf 1116991672963498036) (lf 7969876242132420296752) (lf 32437673631771)) (node (lf 12685107373) (lf 981884780365135900) (lf 12685107373) (lf 12685107373)) (node (lf 118211661586583) (lf 8412679184486756958292) (lf 118211661586583) (lf 118211661586583)) (node (lf 1810621) (lf 7010528436916257636364) (lf 1810621) (lf 1810621))) (node (node (lf 127005875298467) (lf 1035940071326973963) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167502018) (lf 9150485875051465343020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12913148743045081579550) (lf 1103472078591655956) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440941) (lf 7010555462912068419604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 6493992588950267789338) (lf 13221798021)) (node (lf 4228243495) (lf 125351036682264) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 7527109351664846848054) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032805) (lf 6789095448238279049224) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161207443) (lf 117653515763723) (lf 6789194543922755797030) (lf 14161207443)) (node (lf 101717107957911) (lf 963886874261880856) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 7822338331533634011208) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 8191327221019652587528) (lf 2023669) (lf 2023669))) (node (node (lf 1279038238836817932) (lf 1026920779927552054) (lf 7674755362948341383224) (lf 1279038238836817932)) (node (lf 1564861) (lf 1117002666804314140) (lf 1564861) (lf 1564861)) (node (lf 66526426882073) (lf 1117009264277127252) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 7969849200743446724620) (lf 3211529) (lf 3211529))) (node (node (lf 7046750217) (lf 1080980466318344203) (lf 7046750217) (lf 7046750217)) (node (lf 127007486189767) (lf 981879285223211052) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 1103483074916057126) (lf 1810641) (lf 1810641)) (node (lf 3473723) (lf 7453367392674450538516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9195012228) (lf 3416479) (lf 7969822186842263846938) (lf 9195012228)) (node (lf 7583703057) (lf 819754091852234776) (lf 7583703057) (lf 7583703057)) (node (lf 121510062301325) (lf 8043735279319965663286) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723248810) (lf 6789149491433807593480) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 116558232961156) (lf 918828887084204043) (lf 7969849215037097885734) (lf 116558232961156)) (node (lf 1515577) (lf 1117012562409111576) (lf 1515577) (lf 1515577)) (node (lf 1531272257522516036) (lf 9150548940839411433544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523817079) (lf 6272568601973985820684) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013854883) (lf 1035930175722176523) (lf 7969885260326791331908) (lf 12013854883)) (node (lf 13624713411) (lf 1080983764853276700) (lf 13624713411) (lf 13624713411)) (node (lf 14564368585) (lf 1026940570264436826) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 7305586274501646270484) (lf 3178773) (lf 3178773))) (node (node (lf 10994466657705893576714) (lf 1026940571136852058) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874311) (lf 8486322028001467220020) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 1103496271203270726) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408201) (lf 6125012669280108625942) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 7305658333195195957270) (lf 1204359)) (node (lf 1351104630041640972) (lf 125353654730852) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 110514274869385) (lf 8486421107193269551156) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214755541699262988326) (lf 5534689829625983565832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828891447050372) (lf 116557561364504) (lf 7010528450110397169700) (lf 918828891447050372)) (node (lf 1387139475112869924) (lf 1080963973643681816) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027448519) (lf 1080963974583681078) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538181550126) (lf 7453313342881852227592) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 31337759301641) (lf 963869285364187188) (lf 828755796904312874) (lf 31337759301641)) (node (lf 1414164371814563866) (lf 900818886352863260) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48934106488855) (lf 9150566957436944203852) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 7010501415318493364236) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 810742502000967812) (lf 1080973869248479243) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289283) (lf 7379517379178834346028) (lf 117111747289283) (lf 117111747289283)) (node (lf 990912328639266970) (lf 1103478674856214536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522845) (lf 8781388850795878055956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 7305766419586253045782) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 136348502573176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175202411205714526218) (lf 9150566944242804670516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273498697) (lf 6493929528659879837704) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 98965375057948) (lf 828752498369429540) (lf 5435957257)) (node (lf 1499191) (lf 1035937872303685656) (lf 1499191) (lf 1499191)) (node (lf 12396716465226405969936) (lf 9150548933142830039098) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507124990160) (lf 7674737322161552801800) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 85232590831888008332066826) (lf 837769595309211702) (lf 891809490222497840) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 100064014286876) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571270) (lf 963886876946251860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826438225983) (lf 765688909446594572) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1035927981061849222) (lf 1117004865827602443) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070927) (lf 1103483073708097556) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 792714905257377812) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3391859) (lf 738675008263716890) (lf 188423)) (node (lf 11879702695) (lf 8455946264) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 7527172402059630149686) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584161865) (lf 7969687068957837836296) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 126450682527755) (lf 792724800862027814) (lf 1220629)) (node (lf 135802102669479) (lf 1080980466318344216) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 8855355999663247949896) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 6375596059) (lf 1116992772206690358) (lf 8191327247407931654200) (lf 6375596059)) (node (lf 12685090993) (lf 112158642372636) (lf 12685090993) (lf 12685090993)) (node (lf 66526426767385) (lf 981902374967394390) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 7674755338759085572108) (lf 3178765) (lf 3178765))) (node (node (lf 3825508361) (lf 116557293273172) (lf 3825508361) (lf 3825508361)) (node (lf 127008023109831) (lf 1026915281496997932) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913040483) (lf 1103489672657010736) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7674737328758622568468) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13422895236) (lf 117656804573195) (lf 7969849208440028119066) (lf 13422895236)) (node (lf 131953275027628) (lf 954862082686615576) (lf 131953275027628) (lf 131953275027628)) (node (lf 8117504253868195217548) (lf 8043744286519220420662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 7453232278088559411208) (lf 1974509) (lf 1974509))) (node (node (lf 116560313360516) (lf 1026915282369413164) (lf 7453376409769309945894) (lf 116560313360516)) (node (lf 3825655833) (lf 1117018059967332376) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 8486529204579442917448) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 7231799293808627335180) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 1116994970222805003) (lf 8191291225207982391364) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1117018059967332380) (lf 14161600707) (lf 14161600707)) (node (lf 1117012018962530504) (lf 1080983765792981082) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211543) (lf 675621314945531924) (lf 3211543) (lf 3211543))) (node (node (lf 11745468587) (lf 1117012563415990362) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 7822257255745224917044) (lf 57729259986953) (lf 57729259986953)) (node (lf 1603336999258325028) (lf 134704670769240) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 7453178242589612261398) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p38359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4842d991090b9e442a1e3c15d0106018412b93171d2a445c8158f43063205a406480b7006607ec3d687ab10ce21d43a687810f421db4009810d036202a41b483c70a32184c244913b07d301ac1f4531784ae05740419313262b0c640b492c983f61eac43a87db25914c4e0e78e8c9fff3ffc987d067257b39740e790729fff3ffc041815d261e05740418257257a445c815831902d203240a09311a54e07ea95ec257039e05740418e8d1c920c6496480c9257a05027ffd31120ce0b247ff531181060574986930fa1b643548108f2f049a0c640648215028207e4953d2a70f1d4c36164902b039e39223efc83d0fbd4c260e69308a61743d489881cf1d554c260e98e94a60f44a40e78e9ea60b4c0c81082c321d14c0e16482c12069200e3f088028f1721cc3c55301805a0efa97fc02f077d4bf60b681a2a5f70f642a25287a50e07ea03dc065009201ea97cc0c1091e02a23b8c771015149660449258a5ef1d1c6bf52f5a4f20262979c04525e3022404e5289a5120442977c0672512044a03fc04b00fd4bb635a84b8a5ab01a4254826d25a94bae04580b4a5d3134436352e78b9e1512972c7ed0ea9214e42f88528fff21d43ff52e380e62be2969c25d25a516ee39f85baa4db02a49368108a5c3101425b52df899e1b1a96ec15d010603241649280a5b700cc04c52d9891601741b783f907954b5e40684b8a5ab023c05a52d3811a02d2968c4a9259f019c05a47758eea02a2966c73f068d4b2e94188108ed71dac054485f90ee217c36a51e180a64782964c31906894b1e02e8039081601d23eec8570fb9497613083508e97004c054925d0e954b1641e87b0a5871d0c5a552c180ce14b408947e990ce1fa295fc16f04811fd63f087f4a57b1f7c41e8790a4f349e405452bb809e08ac95cc16f033d4ade3b680a8a4bf0c64054925f02794ad613186bea4d705b493552b38e86362a958c06702214abe02e80b7012a01d4956d2830ec54aae064810683eb0c640fa524d80d24932954c08503e91f4e43b87d2a54f215c3d752a590261f843b452a383ee02543b3c7b1107a1d9a950c089045e496294fc25f03754a763e287a590b61e9294dc06524e9496e033925a8ea71d4c40e524d84be49320a5c08b02954a6693787ac8ee71dcc054481790ee205a94bc28505414a56142831ca527133c3615291850a0a7a0a5c0cd02954a3e144834306391de63bc88750ead4a3602491d2a517128c05a5289803201da93fc28524fd4a1e054925d0f551ea643987a8a50b219c3d0528390ce1d62940c05f015249b4086527f853e48c418e47d190f61f423b0c8750ec149f62fd81a98daa06a4422527b90ea1eaa93cc76b10e61d7a93bc089008a026a3b7c76f01511fc643387f0a4eb011c03b5273808e472a938c08f093a02d2937c8670f0149b63c088670edd494604492508efb21cc3be52538152494c3aa526b84d601a416c81baa4d3215c3c7526788360eea932c04523a5498e0ad8106a4c309ac178478d90ea1e323f6c8730fd9497e3c6925d90ea1db20a4c08b0291496e0658110a4b3013c04d52578efa21cc3aa525590ea1de20d4c87b10b906860d0801b0351494e439876aa4a3013404d524f80d209ac926c16d0375492e034826b02da06f2924c01d005e067a8dbc04b236d491e5f4874517c90536045814ca48b12ac2e252438956176a920c6f1074a16b42875231a4621f4291fc6f10ade1c9a91ec17702f21baa91dc6ed0af61c8a3a9c75310dd48e609d81528f8321dc3e052378de60a2c15c52358e1e1bb41888726a467479401847cb90f61f2a918c87b0f7d48be26c84f8a45b0414167486190c21b52915c799103321b440c5229905621ec3ca47258dda1c923c3c7530f0d489e03985551c99489602981a2a447133c35f52218b0e0c7490fc83110821f6290ec87b1055486e37687228a47148c90cc815104321ec410521784de02d290ac2a124271e643e1c86d0f8548463a18bdea41f09ec05a520d89b6161a905c1050a494826133820ea40f1bbc30487330a1d48162a6920389ae13da900c019005a0ee28ffc17102de0cc28fec16f0452083a8e2c37d238947ee06580f4a3f347e431d864f1a5547e6697863d1a5147de8fb8ed107ee3b028fbd1ef1daa0fec75f51f581ea00ac0d251f3866e0cc28f8c33b0e7147be20683f51d8947b603583e30e220f828f5c7f30f07215c3c151e9866a0a3415b51e7815a02c401851e582e205cc37545418e22150403584a507c5478e03584a507c1478615980f4a3bf01ac391870b0e1a0fa28eec6bf0d8e476e13191d9895e02d28ebc0d109dd47562d584828e531c2c39451d380ca01da03cc065085601e241ac8731069474606580f6a39f16ac243472b8afa1caa8e6c6ed0e55472e032807aa39312dc3f688731019471e13186aea38b023c25284508a8f151c3708540a387175c39c51c18b921ce28dfc5cb0e7146f62a185410e2246ea8dac08f06ee46d28ddc49f00d6106c1ba83e2a373019424f842307c546de032842900f146d6231849d08a146ce24f842307c146c627384e90dd21b6c15b91af833a065401851ad82ea083a8d5c86b108f21dc42351a98db61a448d3c5ab0e71469626280b490f321ec43c51a381b6051a8d0c6e50dc218d4317826d0375467e27084e3006146760ba82650385) (ReplayFast.packedGroup 6 0x7340b4887725363b3a8f7c37507d121de124835b1e963f1c10a80b9029e00ec43b51df86b607349329306a28316b439c5131895a0dd41f1511786d60f2a839c49f07d108fe25680b4847708fc39a823a9fff13343634e95833e05cc33d487b86ea0ef201ec03d02ce21de04a876703ed1ea6124887b1e5e085405c887725363eac0a7803b012a1d7c3d481f702ce369e946909684730dec1bc86ea846f08e411b487ba4ca21de73f81e9221907e61ad809a81531f2c3df409b81520afc0fc809b226241cc88b8253063205740b4886790ce07ea43ac14f05e5026e0fc809b038a073c850928d1d191e3e4368112813707e404d80a9057e1e3c0e281cf20ba4a3472e4873819647823c7c169049621cc3d787dd039e47f43c78eaa90e707ec0fb8319042a3d5204dc1f924ca026c74a81d72281026e0fc9265013521b638a82ec813707140e78e6d1b4e013c04d42f3818e1e82175c2eb0dc60bca0fcc0a9057e419c87a90d521b60c64129886d1e5e08540fc87af0fba47f2436d0f521aa02a415f906702ba0c641298fff10cf1ebc3ee834490cb020497a45418a82150a3d0c2530f4107d604281f490c702fc97045bb893616ea430c25725b9217604092ae90b71bb48ef485980a647d242bc08125b5215620791ee8e571bb4395407580ba01d209ec08302790266040809883ef02140fb413f810604fa0a0c08302810f3603183cc8797018c1e540958102025221fc087087d0f2603183c887a3018c1e843cf80c60f3a0d8c0610361043602f810c8213017c084410b80be042a083c05f020d10f6043843c8883021c22040978102025a0fdc08503f507e604281f88e471bb4391484980ce49d2420c86d10c11f3e43687ce904b21b442447b590ee1ed23cbc8770f2d1d36433874c8ffb219c412477b90ce1dea3b5c8730ed51d2643987488fc721cc3fe47c98fc61f223dec7e30f791e9e3f187a68f3f1f8c3cf47898fc61e22418c84110612076420881c9013210440447fb90821fea3cec8410f39214642d8854900f216c40347f990b61fe2425c85b10951d4643d87508fc321ec42845e18fc2178241fc7e1107d20a63f0882890271f8440947eb8fc21faa41ec83d10b120e642b8838904f215c41347e790ea1f9a36ac8650da9210e43186d48ea3217436a45e190861782009c75100251d3e3a780128e9b1d3400947498e92004a8fec31902ba094c1a251e98192017c93151e380d24a7a8d9c70b247546b6386923ea347023490447298dda1ca28cec08d23f9448603591b288a3023c228409f8112027a305c6ef0c150aee37982ba837701a40dd41c380d2070a0dfc069037d06f603481bc838301a40e0420f811a083a83ec08d23591446378851087c701ac1f1411780ce045a03ec06500f9028604480a0822b019c08a411380ce044a304c6ef0c11184637786108c1b1bbc306460f8dde183a28bc6f10a2d144e37885128a1f1bc428745158de2145215cc6f305710af637982bc856f1bcc15b47278dda1c9a7ddc08b2345051e0458146828b022c0a243e580d60f921f3c06b07cd0f8603583e09e871c2c90d4deb8de647a2415c37d23c501e602580788f6301a48ce4237846e1ce2088c26f251502a6054811121ea44840b4907d010644c4125925b1fa21ec47aa80b9042a00ec0a792a28f6337ac97c4111815220ac944811120e6436c88b8f430106057412b831902d207ec3d8883d0f223eea088c11126264352088c11120ce073c72e4111a4b60934033815d06324a9c088824d02d2030c3d081cf261f38bc0a78e18a54f02147978fab042a031c0a781f9254e04f2986c5f100614c2e3418738a5f3019c088801901354b263e287b990b61ee2944c0a92057019c08880192511027633f86c68137022404e809b20564af634892ab867608f2944c089013a026c34885ab06761ce436c867aa277068c3468738a057022404e809b0d2208dc8d34fbba562020c06180cb027a053c7dd482b8eb202a23d5c69104791c8e2ba870d0e451e86042815d06324c4409e4077808a019c03b475980ce4a22054c0a90eb243d4898878f838a1db694690c08eb31d6483990db222e40ac041815d0632095c0b482c925911d6693287590eda07143c0d28d21411db63b6928d038a404a3b6c76d038a474c024905c8edb0b240b08169010a093418c92c88eb3093403290d520ce4084797808502ba0c64064821503f21ec441e8791027a053c93a8faa8b631a4423e434782ba018416492aa81534c2c1a385b121b6435473f90672042021418c815d01921e3c0a0813d017a0174042824d01223ffc3d688670eb21e04054910b0f42042426d85850b9e17444159109220e21ec207879500ea00d40ac40a98f5621d43b687ad10ce1e040544fff810a3ffa3c7c319010a09343c788570f5e3ffe0fd81f902ce084492c90968fb7022404d47a18242173c88445b1a61a4af412b808302ba4c549899116868f4c2c7ff8347261a436c86a8e7f20ce4084797824d010a0c6402e80bd02ba0324019821503f21eb43d5886710ea1d643c0876d0152442c2e785d12212441c090840f00e902a605e805d049a02a497c85b1220e042409083c78bb244221a3d30f26163ffc041815d078e436c86a8e7f20423cbc126831900ba032410a81f90f5a1eac43388750f021f6c955810d068e)) (q (ReplayFast.packedGroup 6 0x39b60af815d208939763b087ee9c5f02fc05b80bd1e8937663be875e90ef1bcc37781a490eb17ac33a487390e644f4204913490e70fcc1fe913690cf034c95845c38b8613942cc47af81a605122c9c5931f751ea627285a30b7a16623c0c0cd02891dd60d081a3051e0ae23b6c3750a724b5a1e3c0bb007e116c04c409b8d024b8201ec1450292036c2cc40118136004401e90d480c309fc05984d2807b1e0474683652239004601e806100e20f1c008929b1cb9004604d8011078e4c9c3b643c7a64e00441e38e5d20ea4a346ec43c7a64e004401e809b078e0d742ec8867251a49943ba88730f510f1e04d835d00c2026c00883c701764c9c433928d10ea1ebc0e38f2090eb0044993926510cd10b6216807c8edb0d743b647afa2ae02ec7a5476da536219a313d2dd0d5d18862f9930c83f700b406780d107d2188431386ea80c30184008809b2632026c0308011007a07ec128816906ba0d9493d81d3228d0d161b1836524a2013411a822f25e24c242d686f11c9107ee1ae836502d21db47e383650eda05a4128831903f61ebc3ee815d068a0afc81593028edb451c0928fd080c300441288169007a026c030876d10ea39741b2835d10cd21d643a8f8506ca41d409485d9210d21ce8a3812922d9018604d801104a205a4030876da5361db472e48679d3e09440b488671d551db61ae927b1d55018604d801102d2018401e83c706ca1db472e8e2f1d3e04a476585cf1d9a0d740af848f10e63aaa3b6c09b00220d9494688770ed937660e3905c90ef026c008887586ca4a34932835d04a21ea43ba8f5510ee43023bac1692082071c98a43c782d23b248428fe724ca0d747af887522d502961c0837f0dd500460528e7f1bb200f404d8011017e02dc8838f2f253e049c1e340118136029473f803d1cda3eac99390e90256047c88490210196044c29890ff262200f40528e7f264e43a40959109023e408404d8e6d1f56032c960910b022614c487f849720ce057c28c805d21ea021412988730eea00443fa83c89cdb04941b290e89b4f0214129925e90e702141298319250d029694d80a4858316ac23e40a581364a3484b8fab20ce059c9328f2f10ea43d201ec09b1b4e00f405282c11d1a02dc79d81c925424282160d123014b369c16080a526390d1e11991c2814b00f416080b7014a369c04d8e6d202642240b4831903f61eb493783471e0207240e98f2110e63d2a809d01321130d747aa501382d20d947e3c1d320813e5611c83b89cdb0b046d3809b0392074c85c4e4986c61ce23d0c49f07c50b066d382c11cba4a3482e81cb21110b0604d835d05810bce21083e685830b0404d8da702d200f4052836525363aac4338e9e8583369c0b4809b007a029416082f3264e4a343d480c70f42451c0e390c085e73aac1798e2e8f533e540e38fc6858305a416083650f52392470c8f551e96474c0e380492629392695080771cd91ea60b48e49253205a49509277042207dc3d6926f0f520d1c80952999eaa4a647804e4982d23aac724929986320d1c94c81fa807b4c8c01e8da7264e44760e9911ca64f0d9404d532585160ada991c03d1d1a448e6d387818f02072c891403d81360d7401e532189560fa28b7c025256100f601e916f263a369a98fc02b01e94c760eb9088a6370d7c39c531986ca074c83a53178066101422d807523fb4ab404b516f807a369c0eb916f1b4e09440b4831903f61ebc3ee809b007a07240e990b923fa0d94820d0411e954c5679088751f2942e6950836521714c3e341867aa08321d47e3403d81360d7401e50358bca1822809d035038e404a01ecda7013600f472e928d06ca1db682e81c720e900f66d3809b208209440b482c1007a3aac18c8875262a07ea01ec251007a1db40b48875251a4a6c7ca42c1812209440b4814f05823aac987927b863207ec93d87ae85830b0494d8fd0858309440b4831902ba07ec3d787dd06ca47f41a282c11f8d4c563d78e2f24f71f748fe5041a62a369c1288169010a01848208eab1c320c640ae808903f61eb493d926f256e0d1c24492cf1c9141066d3825102d20214030809b00ca49947aa831902ba07ec93d92b7091202d44488363065d1ea682087a9228d4c566d3809b04a205a413c8365262a3d547a58867863205741608866a62b4a8493b8e6d9cda071c74f53058d7a1ce2886c2550edd369e6d38e7f01360d9487481eb221947f61b291fd057e496c982531389221daa988c3ff221943d61ae90f4a53f3eac928804d253e08cc9884da781360d948748da703c24432988c2350e714c2607b80ff019e0ada983c6af25f317ac33d51298ada137492050db86d60f22856c6a3016907e628c81128137026c86d81f9225242b498452f580ae0ee28f4c113005a0f82856c09b21b607e489481c7251a42b243bc14f00791ea616291e885cf12bc43b409b81361ea40fc92f485c30b9c17086eaa5eb073488e51d984de4762970c5e50cf54b762f58634a5b719fc33d409b81361ea40fc81cd20e94b5e25583e0807b085c01e52af850a0c6a953c45b012d1ea683387a921a94a8e24f83e08e9f04243c1874ea53f11dc978528986ea0ee293ac02f0775498e8f281a2a47f1bb439c477782121df43bb52098ed64b5a8fac02b034d477e27a80ec90ef09bc357409b8f52026c8ef81d1039e) (q (ReplayFast.packedGroup 6 0x4dce384922c9f6f0a24045888b114a0a8409d87bf1ece3e0c3e882c906393e9e0128017062603d405580270376474c17b916f011e022c2d1934f0b3a167c2d784d506a24dcc45b83431f4e38a40e783651f6d4dce144936f124627d415083430f8e3dcc714881d024213e29b8c4d720b7154427c49f19302416c474813b1406168c4c0905b11d204ec5018963011e022c9a7859d0b3e27c42d784d509be2774459936f8e1204142a880e50a4a4db690c84f8a6d713e49b4c2a120af1f2440f4f07811202340458f0720aa085482b536789be167a9afc2b30629416e0478017011a009c9af821120b64d8e04d81a2a0b74d8c9af808b26ce0d6c82d5367811e02340c493658136285a9b1d36312c54d7e9af8908a6c70d0c5215361859238e40e48ff4a6bf0cec044808d06ca1a14120535d8ca617ea9adc87704854d663458240a6af212c2fc53558312288a9a9c301060e24427abcfd3029e3d5a9a8c74311d944de3799136a69f023c045934d89ca167a956c03300ea4ab442b534b81520b3a9a4c74312cd4d1e3a984f8a68b1c34393497b8e8e25ea92bc26502ea06f2083d2c724ae041a9a1d34102da478c389825f034609fc0cf86870bc618241ae83630516392437582b905de140c8e8534184be4cea99fc051013d4cf60bd817d0dd54cee0b681bca6730324842533783d24cb48785335844a027a234c5ab08d21ce2999c4ad07cd4cc612e8223265f05bc107512f86ca0d6c897532da65a3a640e990dea65b079c0e681e51d094cae3a187471b214ca63a393158e86343a988c4c50bb549f6033927ca5c3422405a808b06613ba622b84551dd14aa63868573243549f603585468ecf08543b3526d80a603ea3b3c0950ece4aa28efc04323bd422604682670169421e8e286830ced1de620484f500ea1de4076508580be49b283ac05700613e162f68f5f8e261baa7a5c4ab07cd22b625288ac945f0d24149832a945328a432e8653188d28a662886571889288e2ef85fa941718744f5c7e11089274e42385fa936f177c93e48df8b521ce23cdc5a90a1d111e387872481ff13942cd40f981fe006407c421d843a1e7446f80830102055210eca2f0f76282c3cd89d30e8a288c10e8446933348ac0ab44479f0a28a436392e91e96133c4cc8447100a26dc2b98819071648144f5421d81020214139827d04391e6e46f8083010216a47af879b02a9282e505867f1445408637286089f8f137c2874a0b8e8a28ba4fcc579258125de2be92c0920319fc39c48ad86fa0f8a223c8ad088e2402495c68f0e7122b64cc897712563e1451486ed105f1a1439c4447933225dc223902101be27e4505882f115a274a417c50f210e20bc3dc932a915b0e3c98a84fd0ab622b24fcc99912ee24ac7c28a290dda28bc39c868725c125de2d4907513a524ae223902101be26647c28a290e6e24ac370870d0a1e27ac4e984d70a9a4c5427c492b81be3e145148081010a1c9c17b82b1125625dc3e287bf0f721f447e38901030e087a4bbd297054e25dc0c39088888f40847c28a290dda4c4422389010d2227e44e9850d23e127e6988844712021a444cc90751f0a28a437690850e71111e4cc902101be0e1c988932913a641d47c28a29262a481427d89eb09b2111c4fc532981be0ebc50588df26524cae04080850312087a994c08301024c9e3dd81518f3a0542991c2a50da217fa98ec6870d8d4c461c38081010e26dc810845f10161e7c06f808302ae237a1e0c5e90326182a1dbc3b7003a0f02981c37707714b7690d86df0c154b5e3e4829ea10b020c0408fc7067a4212810cf851452266496e89d320ea1bb4043808325ae3cbc4fc93030e724c444db844713d6135c2a6931509f2237c0749020a6331b9c30753159ebe206a223c70d09ca16f43d4853f088e110c1f153118106021c040838b08be202c3cf815511bd4c0e4cc92dd13a641d4043808325ae3cbc4fc8081260626dc1c5845f100a2064902867f13d616f43d485db261b12742695303945e1a24970c74514454b5e96e89d325ae41d683a85ab0b4620b44db89f911be20641c584d909f6039445652dd8b52144484392d7905e3d7e51787451ebe288a960c5a509be144294fc44b0f514a661468330a50f205c42385f90d9e13da93dc4df0a2949be38a8548a4bf1c541775207875245b626e8512a2d70ea428b51578dca182c304805706f20ee28a3c4dd0a2144de19c8738a26b0ce415c5123875e183a88ed231252d442e10291f2a213179433a51078b4e112c2cc50ff8752481a87ac5e90061421e041808709aa137c84350d58fce203a85cc5e90bce00c27e3c083010a0cdc19e8fc6843b08744805097866e1ce2844c3371201421e2c589f89e97021c0408f4aa10b1f6449588df0f3a42060748156a0eb020c04385a30b5227e479789d2a0cf1f443ca5041840a19da815c5e50c15408619c892aa02708141954fd184fa1b0a7e3c97712563eae14283209ebf3d7c3768a291f0b1d0c5174f5f8cfe3d7c7a289009ebf021404087b9043a09cc40380870d8e3d2e259845d099e26da7a2c68b23e13cbe26c858a9e43099c19483509d9b00640cf4ecb8b4e167a755c375083a0f82429c8530c393a7e02892f09d1b0acc02981a49cdb3a340ad8e6c9d1b3a347fd816321013a360b0815d02ca400a73fc03d2005) (ReplayFast.packedGroup 6 0x244683c9003058a41aa479c0ab004e06ea462c8cd12c6041c8b780ad011e00a404588c51222160409d893d12a623cc2bc85a90e4e1c2c1f489670b8a16cc73f908b0a3e420a479c8c5027623cc04780890052005c046808b129e24cc2d589490126026c4ab83bf1e2524ce49e88c5126623ca49ec573268924ce4b3813b0b0202b4044808b12a617142d98f17012639cc4a44911820e023c04589550b4616742cf86e10b9e1c9a466c8cd269122fe2d588be919b041c744891126a23e0c37889330b52233439c49338e8e3e0c044808b0cfe27f409d86831376024c1808f0e919b1cd419c87430e8e022404588cd126622fc4e180931e664d4c7874933811e022400b808d011627f4499813b05fa3a54787821720b123363a18747011a022c46689fd126604ec17e906e919b22fc46682fd12792336044808d011641bc79a809311992446744891126a227843a1810722de023c0458f370f5216742cf89f50b5e13549b788b69e6f1d0c7398a07138604ec0558089004e022c0498f3693c31d0c4f04f3783763c22739c08f011a026c0448029002e1a0c73949119d1216ac2d189109e133c3c77882c51e113c4e1c88f1292231d0c476874312223cce09d8a0692231d0c8b780ab0112009c04581bb06a2270c04989109e4f0e44421c843103a13da786c81d10853c1e343873893e319ec33e867f0d5d04b635086c0820f04b44f881071cbe3a263a1890c917f1a2445f4e73890a120c26583bc9cbf1d1c4fb8e598e8628ea72ac5770a1d394e2fd8a1f90961f124fbc33b0112023413e935892d30a0c07182a0925b0a0c1504107825a27c4083892c928b1c4497d492d8e86261a492c5a90ad6451a34ec69d107a1dca083c107111f023c046809a820f084401380170346223c083916f025a27c4055808d124a24b43a18351143e062484f492d8422009c00b81a3015606ec046808b125a062446d895723a6168c4fb813b26c24182496c08d214924961088027002e068c0558351124a195c4ab8343143d2496044808d213e3cdc10c83652229223e1b2888e92233bc478482c91e21223e08387370e6608440448025002e009c1ad89110632248c44788e092231cdc3998211004a005c01389111e0e223e8f0888f033d041e8b7812d13e2084400b836523a6041c4928911122e3c1a492c0ab004e06ec046808b20c241b40e78e54820f005c8e983650156009c0dd808d062a1bcc4928107125a251473981db219d25160e481c51d0d24b6055802703760234847909d039e3992083c92506c21ce400b91d306b60d940558027037608440448025011a47840d1913b0c0e1a1c496815d128a04e44b48e531dc6383c7938ef71e7e3ce405e82c90232041a729c08d0116053c0498f6d1f420b244a4496981120234799814f1f61251604688e30cba09d488d492d811a445486981cf1d1124961ad83650422022418c8923122e2382491c21704263d0248bc08f002e02340139362919b233409d89b092230224045821704263c32470cf1f042a42a245fc08f0112133c24148a381120234045813b01263c1c78682131e15223e0478017011a009c04d867b03461b9c15d412d8156009c0dd831322de04b44a288bf1226228c44780e31221228e7c180170626474c470888b1122229409d88a3124615e448b4923802e474c0458ff71c72075c8024917802e474c17b80ad0052022c48b892320d2147c42d906492470b240e4927e922f022c72982c906b63962489c56f12ed23867c1808b01c6244c492813b11c2041408e8119124615bc72f48e181163fdc71c81af00e624b48d98916917f009400b80f50156009c0dd91d3118a221445f857912ee236408285a9244e232c8b591b311b60694470818d035e401a4a2c12d004a005c18980f505ee45bc046808b128a23144638885117e0a2415087bf0f9615e44b488d912ef1c3490d4969851225a24a2c12d1f06009400b831301ea02ac01381bb05ee45bc4a289771f6e22427c1c08f011616949b34977928a04b40128017062603d405580270376474c8b789770af216a48a38973020a3dac70f81cf06ca3dba4bbc945025a009400b831301ea27e47c14945825a009400b831301ea0bdc4a0888f12220a1415087c70f0e1e747d38153026604ec039895512ee25127d3c54b2582054c09d8954825b0c4c17b891d025a2504488894f050a0a843e3879d103a2314447808f0116054c09d89550b461ea42cf895309aa416a7b6cf6d06b63dca48ecfa7123a222c074889e923b0394071891c9f4f221445f80e711a504b60968025002e0c4c07a82f722de023c046808b113e25bc469891d05120a843df87cb1f061ea44e389698e1204147b682ce825b02ac01381bb22de25a4463828905ee0c4c45f82a10f8e1e1c4428025002e03d48e9808d01160d6c0968073119615f49ba937692d3009400b831301ea02ac01381bb23a60bdc8b78fa71122244c14182a10f8e1e1c1b2835b025a01cc4b4857d26ea3dac0e78f6ea6eb4dd409082c91f5904b60968e290592388a7d3c025002e0c4c07a8fa71f0745bc17b83130156009c0dd8fb725523e0a9bbcf6d1ee54dd671481211fa53e0e144808d01164ddc15087bf26ea3db408282c913ca04ec7c14f6d9eda0c647b3537781162494491813b020a3d9a9bac2890f961f4418e813b13ca)))) (q (q (ReplayFast.packedGroup 6 0x10448c84371a312104c8c642c7858e01ac1b88fdf00d601941e8ce2d08223f921b8c2c700ca01ac7168fe31fca104c2e68fe0858f0b1c1fc83ff07fa3fc47f685cd1fe50b1e0328e3500ca0b1c165c3fb1c6d0b1e0328e330b9a41cc71842598c3609643b787f107a2003c1b9837125020b2c163871f0ea221a23a9c7530e3d00263f987f10f061dbc0048108a237007c00a913701e944563e287a503dd44061f88eb4a1a7178c3054f538dca1b7c2a2486f9ea63a123fdc7fb10dd18de4588743116918ce31b86df0c65433e2d69146a1531a448f850a5a14a104c1fe9152a14b45441ff9160a13f112c33a509d804600543448687077542561b7843ca11f056c99c508b831e1802841c06b00ca3a741fb8ea6a0e701ac0328e3707ee38b2836c06b00ce019472783f71c8d41ae03580650c9a0f1476250698d0e1822832c5df0bf14186035906107f210147ea506180d6019471683ed1c55397672e8096a0bf1c3c1888724a0b70fe41fb8edaa0b31c3c1878f02a093147c8035033a12a076c86c4fa18e1a3e82801c1c503923a5a800c89114453ff60e781271f153fde71f811d1c493ede034806700ca3edc71e8fbf824e3daa7dbc06900ca048408e8e229f4f0a0c0c685df14461c1c0d44fa180d6019c26e85449f2727440d7894a9ef304844504f758e1e1c9a4a8c9e9035e25427b6c01f002a03da7b3c125023240da7a9c1c51d313d263e082a09e830ffc8284f3f80d601a41ff81d7220122ee0e88e66910322ec4404f3981ce4a5c3e3881d26e13cde7df8e2503ae3e8a79ad057252d3cce14982f49e2f22ac44983c511413c4e13e81a29e23073c0e490a69e1f1a3c0cc9319056d3c2678482ff05f22222784c88d060a243a781c06900ce0a2c1784eff80d601a476fc5e30c693a5603580651d3a073c8934e898e624d6a73fc75b0fe60fe41e4800500e938e633886730c5d2d9637286e902fd28be19b832c944b14c408949fd86d60fbc1e449f5808a472a3c8c4ad07c51d9e35585eb0c5d07d6235800d86ee1142001d23d0375000618c8215000604f4000800d0ecd000e3c89269258a1d940fa8003012905062c1814093e3059412d92cc8ecf09243b3410d82b60324086477380be058c3b949e586b60d8419549e189ce0e161c286ea939716548e249bb80aa0eec1df850b086d26c61da80530c1d26be2b885db24fa46924cdc11305e926261998a2e923324644c48a5701ce2d924c4c0e301d22b6a48cca85164a039461448819102226c07488889177246445d80e7119d246607280e3123125ee7c98f990a3e3da24bac0670226009405a49738126232a4b7c3330e71259e26e895d8e2a1baa4abc43520e610e24a7c38f09fa206c40f884b0f9217fc36882a292831b2c366936a922313942cc88ad0a9123f6225848491f7178c30448f99012213247ac60b0c12015c98148f38bca07fc33b48e98e2a14fa46cc29101e20aea469c39d075a00c2465c159245613ea463c019260122e6047808d25f1229608388b91149231673b90e507e6439a45cc9570e49229645280ab004e06ec00889f7020e22e44ae8a25118a28d245cc7471171231618081af21e122e645280ab004e06ec0838a2b12c606bc87882ff11652296452801113ee041c45c8a250c96193451a872b134122e632e88a5020e197c3238a2b0e56266a452c01113ee023c04688b90e16231432e88a4918b023c04688c4917300444fb8107011e023439288b9118b28d432b809b142122e63a381070e4a023c04688a58ca64d9244cc5fb11234b5c4274887908a1c1c0d787e10c390b0e044808d0d1e0664121401180220b0c4c0897b00220b0c4c08941060202ac01381bb020e23d48b78089117e231c4b580931df63cac16483511e91221688f8f51042a44b2161c0111282041c8b7808f004a005c045893d118e25cc161857912de03dc44884d701ca04149b78f671ef216bc2c185d50b3a25d2161c10711310046083916f118a0b0c49e801111f6226445c808f004a005c045857901ee23e444384d701ca04149b78f671ef216bc2c185d50b3a23f2008c10722de004449e88d9011e00a40128017011a026c4ab88db0e4e15e42be88d301ee221446591cb077a04141c78f751c8a04948194011820e23cc49e916f114a160409d80111133255c39340118116022478480930af215f42ea85d90b9e244400b91cb011e00a4046808b013639cc00883bd135e2264082894e914b041c479893d011e0234045801112ae1c9c2bc857d011e023404d916f011200a400b83bd11d216ac2d185d313ca26c44528105129123a673988e892af02b4055808f011a1b7c38589f091d345bc0448025002e03dc47489e5139626c4452809301ca041476f48e9811e022c2e7859c919b03949b842c3918a2334083890911d20b0c2d5895714063e0c739495791d204ec2d58909011e022400b808d004e022c04d86831ce6285c8ea867b0de2132c2f58739134e28ac19c863f126e069c0c7905e858745bc055808f0112023404589c10126026c4ab8a0302763c3c77882c306a23c424abca17138202ac0448029002e3e0c4ee83bf06a2290c1c883431ea5255619c82b692a706243004853835e214a4a7c089011625244d889890b0638e480084051ff925264a48f0308aa3bfa4a4c45708b24122499c70b0e49) (q (ReplayFast.packedGroup 6 0x21fc15881190bb2233a43fc06510fe226c467d0831d41226e43f810300ca17642e88ea324fa3a9428d88a090ff040c1ff83f900d642942ec915c8fbb058c2908108820721fc081806b0fba454c20885d9229d21fe081806b214a1f76081806b06ca1f7443f913d082644fa43fc7dd020601ac034887f0826225e0e7910490ff01ac03481cf220521f623191b510d34b041dc47dd820617643ee4861802a1f6c97885d508f711ec8f847dd86ca01ac03487dd220a073c89f47dd88223cfa3bbcfb9080a102c8c64477881637ba157c5a70905092e0e490aa8363005401082af033d040e035806505623a74081806b00ca06c476080671c8e0314034806b00ca39f40338e47003e173c761836506b617640b18e931d523afc12580c10592123c43092811cb621f443f8869028906c6032806b07d6008c00a81b109e213d475883b90b56449c032806b1b4a3de20d8c06500d6037c00f81b108ee051c72d447780ca01ac0338e47023a037c0d887771c2e152c6d2801525e21f6c34887dd08ee225c4f1813b212e25c244bc691219e272409d909712d911de035806508ee11e475f84011d611f7646a90cf119d1dde032806b00ce391c06287dd1cb6056c3bb81688fbb007c0a341b18a9601ac03392c1138a16f42a3410380ca01ac7ed8ebf0206215476041698076053c0764141804600542d492d6820701940358fdb1d7e0ac40338e47018a3a746d283eb0046005444b8105020617542e78ec306c21ce40a086910d1e0eec1e84141891e01a403580651cfa06c40a0824b04ae44ba0a0c89b00d201ac0328e7d015e016c01087710ede49a43ee928502d23a2c10783170cd6199475e8ec7028227c472d83291d51226e0358065010a021c745866b1d7906c6035806501820d94749416982d2094483581b0912f01940358fdb1d3a175444d857906c2225a44dc06b00ca3a746d288b11ef20fac035806511363ac43a3909d115d226e1c383d0912f01940358da507d6225c2d583d1224e1ce244bc89b07d601ac0328023002a225c1dc838b1d613f7e90d86e10a213f6e032806b00ce391c2e885d91d8614747604ec98c123786372851487a301ac03283d11fb63ac21e8ce9b1d760fb476a42b19bc20f44158806b00ca3b2475885d91fb73afc2018ec49d93019476485d91d363aea764c5d907e20fb47644fd580d601a438886349d370fdc8804de19bc2102c2028e9b056201ac2ec918c9bc33a6c1e8806b1bc23ee689d91749daf1a1c47d4e9b87fe0fe41f983d11bc2460241fc5b7107e1e1274ac33905750f461588fe307a20ac474a8e9b07fe17647f64e9b80ca17647184e9587a201941fc83f71c6d0f4603580651bc23a541e88fde9d2b3f8c1584de18bb20ac2439c81f05971f2415342c78f0a20fc2dc42b185620fac011801f002a16ac2d483b9059603dc16342cb803e005407b806b00ca0b2c71684091fa90b2e1fe83ef1c550b1e03580651c663f841f98fda85630b1c15885af0bb50ac61f582cb1d2a21cc1f983ff07fa4d248c28ff126020ac48e14873859601ac03488732206104c88248739d360b2c74a83eb00d63b5c7dc88731bc20ac48af4ed7839e0b2a74ac2cb1d3601a474a90ed039e44aa74ac06b00d20ff474a90e6859701ac0328ed700d601948ad8ec11b560b2c15883eb1db20fc475b915fa6021ce28adc2cb05620fac8b7930107d645bc8398738a2a30fec2038eb0859701ac03282ca9ef30d8439c4e9b80d6019474d8f79059738b41658e329ef33a6c7bc83ff07fa3fc27bcc2c70b5e49f403580671eee3de47f04e9b9d3601ac8a882b121494546158806b00ca3b5e74e8ea307f63a9a74dc3eb00d601941b28ed722a23a747518da107de3a6c98091c2a2a301ac8524f798a3a3de276bc06b259a3b5c1fe83f922b53b5e8a8840f229d27b6035806526064bea32dc52113da196c4f74e359c6a45dc209917a9c6b102471a4eb987e60ffc1fe9184858f0fac1638eb91dae463c1fc83f307fa457c97c91830b9245f28afced7231e0ff41fc82c71d724ce48af82b122b5457e1638eb91dae463c1fe93390ba20ac48af5359831e4d4e1539351943e180299cc3eb07e60ff49a4933926054d268398df2a6730ff41ff83f307d61ce49809184a6070ff41ff83f9232d463e75c8ed700d60dc475c8ed70ba2463a980c0b108e64274269518f80d6463c20991929daf3ae403580651dae47dc762806b00ca4bee8fb8ed900d601948fb83f51da90ac600f8015056203d297cc023002a143496bc5ab07714b3603580651d3a3a8c1fa8ea09daf3ae42e88ed6a58b3b141f78ebaa3233ccc760516f80d601948b78eb1080e3b128b7c06507de0fec75d50738046005437886ef07793b5e032806b1d863b5c1fd8eda9d730b1c035806520e645bc2e68ec31db60fc47f18eb8a2df0b1c839916f23224b141f680651fc63aea962c2c720e645bc8c88ec980ca3b5270dcec908b2386a8c8c06507ee0fc47f18eb4a2df41cc163806b00ca3afc8b784031fc63ac28bfc74312c945be839806500d63b12839d07307e6102c202806b22de17348c9516f80d6173c8c55073858e173c839513b882245ea893c023002a0ef434683b8a0e741cc1fc8fe30bb245fa839c06b22f23f8e2858f6c9e673adc1f88ed89c6b102c8c848698e2a3cca1b8c371081e) (ReplayFast.packedGroup 6 0x1d143a38c549fff21cc27e4fe398621d0c6174fa198a61d0c6284f618e862a327abc6f70dfa2ff2000c24d00013d5603693369b4f05746d34f11808641aa744c6fb1ead196e31d865a9cff1cb47444923817e39fa470c92311c107ee25681fa9e1f12cc78748618d0a21820b4c0c702d13ae60e98f109d370ffc74d4e359d7238d247ec5a711f9259e37889669e2b02ec9534e7384c202d272ac4d726dd28963448ffe941f02ec98b45bb82ca16ea42ec03310b927ee2d48e5493db05dc7f1499f891627b2479c68511e525e62d58e729263034c51249038c76288a42bc6872055201605b88568f670a3486743238d024422133c26706451cee2b78fa085870cf4161445d84ca41f210ec9310106021c0408085100a19fc34286811206283c0c7821f0f661f448af897908ba087479d8f150cca0ca47b0873b1ea9087622e867f100a1a045078931043a021c04286851206063c229899f2142275e027809e933f117433f88050d02283c4988081010e02143428903031e087c3d987d122be25e40418665041a463c863905d0652430439dc73b1471117633f88050d02283c498821d0102021c04286851206063c10f87bb1012117c1c6899f0722275c22e87b3243a020c33590551e1645bc2d785950b1227ea82ac66b0cfe20143408a0f126208740408087010a1a14481818f043e1eec404845f071a267c1c889d70f661f448af8979243a1cd404191830b5e16244fd859520aa47fc8c7c04f034d460e0438081043a0214481821f0f76202422e916f89663b8a8afc083010a3eaa771c73313652696257890b84d202d2405c4ab0a563aaa0aac28305f605540719214900b1a043428931100a202c3de874512152016498821d0d020204043845f100a1a1422980f90142269448c839111a2038c44e4805810e020410e845f070e1a143998083010a201428b879b24a2137c7dd8f150cd63c2a485c081010a242c50e89b9831e087a4d2c08701020214771866b1dd5201610e8087010215dc2bc868113721a148b789a5096a0e3422e8805104a457a4d2c747134945be328864f1349457e300818f22bd26e63a38a14936715dc2ed48f782da06ea10ec681043a1a0c4d9421d843a1a0c33f89b8843b087434288f6843b0204042818f043e1edc3e1916f0da2177c14f821d0e8e0bdc4999182a2df0214040818f043e45bc3db51838d0626fa47bc68311ed45be41290d4a2bf1d1c483515b85260bb289ec0e726e143560c6935c8e4f1ccc28786e10e4d24c633f90d5126144ee474925aa25f15b4287512b8a1e4406370921aa1ab1d1449d50cf866a0caa852c64126a9420e12f81c0a0ff19040c4907383de288c836c8470f4541ae27a80eea06700ac00c81a49fc70b540df4fdb82da06fa7eac6e70c693ee62f286810c153de637482f09ecf0a3419a832c879b0dac1e64f5789ae3d5c2a7936c9eaf153c26b85269e833d5c83f4f3f8b521442094c1291c3d3cce57e8ad107222b7a78bc7150e260f92787c3f90eed3bfe38985e30c5d3b7632e86471a110dc61b891f690ab0dc476a88551db10dc698183709d8f197c32e8d029d7b353c1c88d2a9d5314cc9224ea5808e4742747c16f03453a2e2d184df0b35219605d849110c9396e37582391c8f17bc0184e1786ea4a8a505caa3151a0bf458649ed86da115421e49e386a20ccc198424ba066073c12549e1867a3c3a4e8c6830be2112433a49ad935a2c3c0c68b14935b061c0c48b2491bb168c0a3489b803a278414580f490ff032c16b92b090c3081411e465b8bbe288c34a8a0a8c6f01443ed44699c66047c7be41038802116c05d848d06d6040c8e489fc84b3204425b41038802116c01f80bb0aa20e4c86a84b680b7019c081805b04b211a41fe83ff20a511a603380651c9a0fec72742598bb2019c032805b04b241b472542598206016c03383f91e81016e081825907e60fe41ff805b2302176444d43d18b5a145212cc89b0bb20962158c6db0dae152212cc05b07a102c626c84f680b7016c44d887f02060ac4058811907d611a42bc825901be019431b909d260224942e7865b1da518de1f59073023211a42838f7888d3008c00a83bd08d2178c77f8fd50e4215fa234c06900ca096423486190bb23a02234c9d101ca237212cc0650bb23b52058c89b0c6e15e443f889b0c6e1c841f58103004600541de8eff0ae63c5a02dc05b11360fac08183f707f241cc03288611c39016e081889b056221fc06f89e300b624942e780b107ee0fe40328ecf20b6115c29089ac81630244259868323a9016e158810310fe226c4f180bb01020fdc24683f907d641cc2a580df016201a4032805b004624942bc8e850b9e416c0b1852113de096476e846908a2160433885b71d1e20e4128877093c70fac83980230122278c00a83b908d30d8423449e387d6449c0118015077212cc8ea49c98b2a051a4b8c5d30e710c8e191919c92db0fcc8c048a189de1baa44dc10313da040c44d82b10232174493e88a10a42040c1ff83fd2335226e08189ed0562226c08e81030a3e01ac03388a111ab17442a348cf8dca18d244dc06502063ccc08183eb10fe27b40328dab260205047bc487f8562019443f889b119e046408e8ea2919f226c081806700ca39041fe903891370ac443f80650206019c44d8e4107f217647b3489b80ca))) (q (ReplayFast.packedGroup 6 0x76c0e28e76a9f73a9c89681cf21e153e638a84e9052e1baaa7bccbd252230c2474c8e90e2a53d637482eca9e72a0c2d98a80a9e3410c08c8eac9d23435c75c8e90a9df52c402d94ed8e8626a2996d32d03d6079c0ea8e74a9d7033c06886eaa91b1bdca4654e7a9ce435c0eb8e90a9d31d0c66954e783a207a473b54e5869602d2a71caf90ab633f2a70d4e329c2156c2a68aeea9c734fc571855519dd532ea65854f0aba2b92a70ccf90aa22b12a6fc26304fd53766b785531a1d536e2558436a9b3155c56f54cb95b2155c69a54c9a99653242ad855119ed535e6a98b090aa235b2a6ad4d50ab2157453254d5975e157c53354d38ab2157c56b54d18e2218c2a67cac10e8a2b12a66ccf50e8a33e2a65cd3d15c2155467654c99586153457654c7a6a20a7aa62c747193d530e5fe8303151953061828aa0a97f4ac42a254bd8dee1bec6b754bb8dee1bf464f54b9894e176aa5bcbe1031e3132a5ac37507c952ce2688436a963016c4d1520b8b66482aa57c86b0e3d52b60829038a9571344a5254a987b215c421a54a78ae2176aa52c57128ed528e3898630a417136c905548587225212a50c0e7129d527e3a28c16a93b1d14618549b97ca063c628549990961802a4bcd110e8a3432a4ad48f1b01524e0c48b94a9231c3c9cb548f8e8a35f2a46c7010e06321aa45c7ff101d52263859396a90f519c60b5485871e3382a41c30717ea0c0c542548187ba18ba448c8910bf551fe38886eb1c8f17b4723547da7b200c2a3dc057077600bc0d154798ada451a10dc273043551de1ec842ea8eb1a24243547389ce17b49e9547189ce3e12a37c64f15bd51b682b84faa85f50bc3df546b831e517aa34cd4515f2519e14182fb27413c3678684faa8cb1dc441c85b6a8c70a0c17d80e70541518602991f4a8bf06345ce545d871e3452187c70f061e1c92816c1192059516e344923ea8b3063c10f92c9a5920a9aa2bc7bd109d51565f582ff14f5514e0d7907ea8a306bc30e44c1898202d211fc06b047d513e01784eea89b4a6c218544b8c7e288aa24c18f2759511e11c83baa88b02941f45443a5ae18029b5c28309b24daaa20c04d01f550fe0738ffea87b09b4001543b81ce4da2a1cc60900ae067aa1bc4e7235d50d606b8114a867139c3755431a4aa1fbaa17d21d0b0d4f161418187278950b64698608a8570b641955429875a18329d0c0e72741509e0b68634a84b0e2c90254238bc65072a0bc711282d50861ec8436a83f178c306541d87b24d82a0dc68721a550663438610a82f0f6431a541581ce2b0aa09c01b005e0ee27afc6ef0bc63d7aa08c1f30122087aa07c2750435503692d91bca817016c449540980b62452a03d3fd065550161f0863299371bdc37e86f91935500e12e827ea8030cb4197808d27f94ffe045808d065d4ff614c829b00614fee059827e9e0f1bbc78353f98dde0a642f486eaa25715ec8954a0b8612282a9dec1f327794fde140829ea7eb1a1c91f53f386920a4c4cd53f1830e0a7a9f7c6350c624fb625683e0a7d709b431a52cd8d1a4b329f4d1e5033d4d2626d9348a7cf49dc21948918d9a22429f2c68b212d4f8e50f8a22a7c31ccc35f53df812605529eec25f0d814f6e016801d01e94f6638985ef0dd54f5e37886890b5a25ba9eac6e706554f4e38886ea9cb71c4c72d506da0da07b29e8c69304e61b0a9e7c84b21494f3626c84d71ab94f2e34586bea7931b8c39253c781ce13e29e2c2f9053d4e4e9c98b2ca787015c1de528787224a1a9e0cba917a6041453a53bf812605629dec135065d4eee0728a8ca7731b5c36c862ea73b16ac9ce53b789a21b129dac82514454da69b484fca6cf4d9c42653b381262caa9d8cc230e8630829d7c2830e0e1d4287ac6110c160ecc87a498b80b6262a9d6c283053d4eae50f82a6a56b4ad436353a98e260bc29d3c4e511d14e962cb86eaa747039c52653a1a6d244f29cfc81f0f1204ca9cec4cf0bb54e6e40f8789025d4e6638883d90a7d23e626686be88bf117c47c85fea72f15f490d539585ee1c929c9c74316550e161c18384a7230be47ff538fa1a618cc3628eff24994e363e3879d02a54e2e376896ea713024c22f538789a21afa9c2c74318914e0e0c78093043d4e063e482a4a6ff0a0c152537d86660a4c1a4832ca6f70b34054892ca6db213442787c9103a4db41525379893a176a9bbc23d04824dbe02792f0a6db1b4c27d5367903a13f28c1c49d23054d960c68a22a6c70e4490153618e2218ba9aec42f009610da9adc14723e5466e8cd8f2ea27744ec2a35355a52e0a841418c58a69316cc2c25339867648fa99bd3370e8a1d0c6a953379aaa1d1c6ab531786162a32981c01d03494c062738030a5f716ac91f52f989f64b5e40e884ca59b0e9c47d52a785de4a160698146a50321ac3e0881705421b4c27c52458bc648c6385862ea44f0414913521581d2039c52f520980620a6c42ac4e90dd50dc61b8885490e721cc27d51f789d2043c93751d5818248228cec7c31059466e9149080a31f1b5c39c518389521b0a8b7cfab24624a42884c38f2409433e265857d0bb5431e17e892ca1830ecc850c19b0c1d41f626683a70865372e5c480e91aa528de6e38dc10e7e372a518ca310e8a1d1c51f4a31946e1d0c518506b84d21b0a82ec7430e8e314a82acfa12057) (q (ReplayFast.packedGroup 6 0x572c84186c0aa274a74a89417784d6493c0dd817712a958be295882aac5b09ac001562ba9d600c29f5d3eb0c5d49d600d9274ac530a3c15b56278d1e066486956258d1e182ab11c5ad075e143aaafd55f0061437e2728382a16306bc14482cc90df42c44378e70a163437c0e781c92161437e84d81db21bd43861df85770775094612a825104924382746c16d1d19588637885a50e71587e49285a90ad6587602a850e8a47480c26b8522ac370d0c144831aa74b4e9419851198bd64462b0cc68d0c21585e026809eac2b0334068859aa25f137489742c1899e0b02b09c6a110e958463a28b0cac1f35ac58285511a9d53d637094f4a14f09ac0dd41e7893e0f9a0ecc1d903ce583c89681c521e1079e0f381dd0396435a0f3d0a703a2424a0ecc1d903ce07840ea909083b3583c0e381d921bd3a469968e90ac1f42c484d81cd217d58362d68516ac170e342fc56098af2486ab02c01d2395360e6c19604ac0f061c0c48c469747581c5fa81871745581e0c68189171d360e32586570cba360a9f4c04927d15816b028d890c8e3612b02c6410ca6363ab01c6591b11580650b8909031e24da01bc03700e957fe76680f4abfb00cc04a55fb8e862c02afcc747161557de3a18747171557d60648108a67b4cf410755f3865200f2af8c4a700193fce7f98f7eabdf1d0c52f4ff39fe614847f255ed8b02051aaf5c3bb005a03d2af4c51f0ac5579e20d8e1687970dbc24983caabcb00cc03a55e3961a57863a28b08abbf024c53955db8032576a18ec2890639577696987b313120c529e0d3c1012631cc56a81051a39576e01683baabb329743a38a5a8fd71fac3b4417582ea09940dd55d781a6044aaeac4a506fa0fa2ae9c1a125fa0a2c186833900a60ae2ae8c1e31c45561634095848d3f126c34f52ab8d164aaaae7c7350d8d3b2e2258ecaab9b032c08a55cb84da07027a4c0e71e914de62df93790b31572619994e50f664b4c1b355c781d224b2448c6c91121571614182fd27414bfe02b92ff034d570e02b81a6ab8306dc0cf55bf87ae18baadec335057556ee2d484d1136556e6189872aab6b56d45df55b78bda0f7431a55b58e862f02ad9d39f09f956c62538450aaa31ba43718542906f1bccaa8478d8b6e04fc3c68836ab5f1a0c91f55ad8bd618c2ad5d1830d4619d2ad4c7370a21568e19c95a2ab4f13a42a255a5861a48daad1c30d2649568602b8f46a43f487c2c3559f80ce50040698030ab3b186c30b9152ab3716ac724559981824bb2a22d23d037d0b7e4f683e9288a00bc16f81beab2f058c28e952cab2b125c4fe5593891a147c4fe40ef8efe49540775591811a099405a558f89260dbc1e4417d841e05f433a558d81a627223bcc0350ef1562e1ab8738ab130dac1f784f50725561e24e846525e200742284e079e0a381c0eb8ef4ab0b179433b47f7902e1fda41dc5eb20811f7e3ef883aab0701a403386e70dbe0bc24f5c9eb0c3d5606345827d0d8155fe37886eb0a020aea809c33720253c0e3898f029bc3378430750418d0a4102abec3a911f555ee3159500a19f16ac867465b8dfe196a491c48d1245446633f9118a1831a4486051238d1a448a430c33710c123f634188fcaa97168caa543c18d1e0f02a9ac3352a693f1e2d28fc6a6eb032c0894ffd82324dd2004c05f001112060e48ffc88ff1204399847eaaf3101401c8074aaef0124919557584f202d2ab9c055240203daab8c8470c0155be0749296aadb0cf439c556b80aa0ee2ab4c2910571559e91c9213252d48ae26c80e509f248ac91c4ea388d23f2c75181192071559633b845d0c71558ea9f827ea32338d48c8551f821e1514a8f8542aac3043c178555fa9fa542aaaec5e707461822000c0b90001549ea938610aab71b9c36f82ee8c5318a4375555989b213eaaabc7130c69555602a80faa8671c54a195553a1963b640e49110aaa30a2c7c2554f995e157c559554d8d4a54fc361554b8b7a03faaa4d0bf1ea2085c88f55478d0e40d2aa2c7c910e21c7a0c5c18b252154be1d184e10a294466350867690ab1c4442a50a3811602341984f47811e54ba79ecf3d22323d1c10b90ae9e7b428c10982191e79428e79182152145550ea7e895caa8318cca68882a92bb13944ae5405a9a25012a9fc25d04c619daa99c5e50d0e434c35093310ced215ea998856aa7b097410755058bca182ca989504825b1a1c096553b8d0e182a78ac03f1e294c5e3a19316a8731b9c0b89438aa730bfca9bc30517f554d614682b89c9b4df41ad8f67062911a6234812502363932a99c6870bca23d4a8e4ecd80563b32a98c0570c1154be1bb8030a62f0c1c98b552d818a0422a95c27d048954a63778738aa4f0ee42f3860a87070e0c228552582da548e08982f0a86f1bbca8d86ef2a1650daa90c26b0379547e25583e2a11f1484847551d8bca1a1c191867b02de541aa8dc28b12b91e3e3c782eaa9e353c47e955198e2653f43755517806a01d2a8ac64b1a153ae61ba95029d233a447348eb92125544e0c381ecaa23061c948550f85e2466606b86eaa327464c82d9198aa1b0fdc2088e9caa171c5442a55098c161b9c15b55078cf61a9410755058bca19ec95c860aaa070a3c1488030a9fb0a54a814e91a9fa3a42a81c2970061540613681bc8d971b2c27b54ff91b20aec1478030a9fb) (ReplayFast.packedGroup 6 0x5a9e37786f302da0692b52cebd1b095a8e00d92f0ad43015c1df52ad816e4ab2b4fc089116e090ab4ec0bf081e12f4b4dd2cb00e95a6695284b8ad2f133c1db564d80a25932b49c70b2b5b1a84ad6568fa10a0024a7dc00f079150e673190bf21e207247534e639cc6075c0e58e689cc7424c0f18e7696cf420c0ba911883bf077c84d81eb1cc5077e0ef81e11d092c9e52c8b6701ce2c9a9ddd32d29ce53ea90ad21527762cb279bd439034121be79b886f1c6e073c7d748bb81b20512437d68f03a2388a3a5c86f2d261d2c45d569589ea0fbc55b569390de07740f181cb1ce95a4633f953f0d4a1b02af8c13b2441462e1fc83ed1d7544be47a83b68b1b119c2c695f0a043006c01783bc9da73b4c1ff918a9cb313749e94a118e8e39624dac09301d20562493c4d70a9e13e248ec4d901ca13e248bc3a9204227ea46dc3a9225d04e64478138914716a42bb916a8273228c09c891d142104e63a38138916f005c01381a49147223c48b8017004e022c4fb81a711b6228cb45937d06b622da47fc5771e7d22de0558017004e474c0dd8e90914727dc4478017004e245c0d388db117e22dc09c87431145236e00b8025122e03d44fb888f117e04e404483650cae249c45488db136a23fc18480e301263b9a4e3d1c30d8d245eb4889c7122e568a4e3c9c702715a4674381390022271e4fb82c3123a1974508491d8cae04e245bc08f004a005c0458f8301ee168c2cf86e9212222dc19c95a5020e0ae245bc08b011e168c2cf86db116e23be34291f0916f022c04785a30b3e1ba484880111f061b94370859d0ba2173c012954b0226005c45b835b05ea474c4479690916f168c045808f0b3a0094aa581130b3e1b84374909100223e0c48e85cf002e03dc177835d0272005c013819f116e23bc2ab855d138d23be044808d1f963cf418488ee916f1d0c45b56918272023c0148017011a009c4bc867d077e55ec21c83710cae265247cc68911f15a3e0eb81e91f454c1e10b82151f15424619990a29ccb27dc7324fd58d0a22e2708c6e30dce18ba230c09308c1278e98386788eef0ffc3bb413993c604e24b8c9710d8d278e82f89e3020e24cc45249e38156417c046808b2d16278c3718e108e97075c0f481e3212104e6046888f142e19043298a2b223228d209bc13702721d2a733c2932145399651a8745148538461ad8724938739944e18e0b042638424e1c215042e399a486c6e31fa923b62d1859e9147261c50389c3121a228c47648bb9176398ab46c50b07795a2e046808b25330ccc1974e87811a022c19a92989ccb383c73282191d0d43d634690f4a22b44541515689915a1e8424156878d1a1822b42c33911b15a0e2f2802d040a0a6c820809b23e612a40a18450a1431a3c1da90a0ad03081419b92f1048559fe6f5953500a658d29f0d3e10bb559ae6d6966b1bf9515e11094570bfd59f61828ae0ac835904617565d87f21014b2e567b8ae259e62de85daacef29dcb3aca9501d22922b39c9f7002159c637686f10afd59be3a18c52acdb1d0c585565dacba37eab35c3f91bf559a606281630211599e3a3830b1511591e3a18a8aac830e4461055ef82ea5342a49c2110341351e36e8731004e023400b8089214639fc008410b818a042a5b0c6d1053d27363f688228943152caf784a11a8e15744e696410dde1cc4378872d0de6599c932928d00fa591c48c8b612c7e02cca4995750489524e37786f10de626b40719492accf57bc25081271b59591e9468dd29a8f351cb2355ef8dda1bc437995ef2ccb2b8454580e914b957be3798f612bde1bc43a18ae2acc71d0c56255ef81d257ba972d2e52b1d4c36232930cacc32a243a28a8c939b1bc44e689c4acbf08144c4563f8e5e26bc05a4d478dda1bcc2ae80e701ca2caa5b0c6f10de658fc6a3855d16c2038c612565d9bea015cb26565b8fda1f92b2cc48d2caf4724ac7565588ea3a7a9d7c5df275d594e05d958f08ae3972b28c1612a5955e605f95789a8f1bb43798d46ac9f1bb437886f327d633b26a3cc3b0dda1bc46a38d3cac9b1bbc378887aac971d146c649af8b8226bab24c64315f9591e37686f10de630bc57080e316d559165b580e71655590637886f31239273636b86db00ce01ac2a244a18942273437686f12c8234f24e6c6ef0dda1bcc4e68c3b1a8f039c57649cd8cae14fe2ae8ae68943152c4e686ef0dda1bcc25086410cae196432996452c8e14fc51480e7161114fe36b86d907b218bc36d853f095e15143548d46ac8f1bb43798b0501ce3132b22c6ed0de64faea0a8c148943152c4e686ef0dda12842ad855915fd12862a589cd0dde1bb437984a1188e039c57f44a18a962734377855d09422af42a589cd0aba192c37783d915f512863778abd0db61b5c2a5853f0a8a1b644e784a11a8e4fac37786ed2c8713446c14d4780ce1bc4379891d0169273e21b935d23a5273637786d90dae1bb437886db2c8e273c6a589cd0c96198432e8d472c8659146a456478db21b5c37686f10db6190432b86590ca6353c4ec89dd19da354c1ec96458c5e14fc25786a90169590e37786f119ce0f646a356418dde1bc432b8d36ac7f1bc4379963d9502294c0748ad6ab13010cac443df87be151ab1dc71305e958e634296378bd619dab1ac205041a068ab19c5ad2b5d51463839450ac63))))) (q (q (q (ReplayFast.packedGroup 6 0x155ca56540da81a1e6ab9bc7cb10290b0626785ab0d120b0431b8482a6c70e449ab936291bf1bc446f5357a6ae206a882c64d035e4412b6fc39109ae03944b95189adbe4622b70c33b2dc15cd626985daae6703a427e573181d2054ab97c5fb143e4eaab96cd7f02762e2ab95c7110a895ca63c792b0ae4f061c0c48c44ae4b13442bf568d874e41a2a69cd3f0aba2bba93ec67b0cea09a43574ce599ca154ca694ce5a4fa155c2ae8ce4a4fb2adc2a78ab8a01316b42874ef780aa5a32109d00904263bda72dc4df1f061bc4492856b0b7a552c3d4961f019a49f41bb854124b61ebc89d82931cb622b2b91cecd24d95036a0685daa7a7178c9e957218a8a032ca5f53ab850a0a92481d3ab12055c7e0c693ab21a94f8e32093e3054d5b2617782f104d65b229e4c31327922552b8ec579239921fe26e91470a1e01541dd802d06f60dd42a292b110fe259aa1bc28b286d5c6e34086108f471e8c0f7571989ca441ab8bc48d09711fae01f83930fd6025a5b0c18f108e1f045b085faae2b49a43728ecaae27039c5e1571188d218c296dc1a1034a1a2c95f41df8c424b6a0e3c1df038d1ae635c8738aa871b9c14b829511a641a236ac5df0e0a1b52a63c285298d4b6637790c12a8523f62f292690d1a184447e804f04561f6a823c3a72c31400631e90009d7301ac75c4eb39d6a115c75950299292411a804c0910426402410c90289cbb02ec0198e5d25b1029605283e0ae1f006c01580f6ae1b00ac017941321ea0ef2b85cc090722302ab84c2b324d92c9e593970901ca03a4543570995ba038c615570781d23ffab82c9cd0ac55c0e8e284312e0312742284779818e1de2980c0d126015bfe24f8546a6b70814b41935aadfb1a1499c547d85f218ba41bc28b106e51f2b7dc33b0d165882b7cc04d25e15bde05283e4adb7195c68253198e661cdcb6d9319057550e633d8243095207d20efd43903aa077a0e3d43903be074c0e38e70a13f1a0c84f49d1805e083c13489d08c5f063431782a6adeb17cc93456f3805600640d156f1a1721832b77c685040a0cdc12156ed85aa1c7a9e8d3d103d9469e34491a6ab4b0674777550ba6fa26241a480d324ae0bd271cc67f2c2644648e28e3890771a8441d54818d1609f436350ad8d4a42b24e9c9d30f4550a638486570a9e249c1808752a0eb183430886e70e6a0aea2fcc3910bf10ec61d883d0940f178ca144a058d4223e244cc3392b46014cad245ed85160adc92f8197021e00c216ad0750dee1b3436482d51aee17b46208657031a0c1c44c462f943e17f22f6c6f70dfa3244ad186f50dee1bec6af86f91af60b542f6862f0bd65342317c6f70df235ec2f586f70dfa324437c8d7b036e0a2c3798a070df6357c502950b0062065cae945ed8bda520216ac6f70df235ec37e8c910df6357c16a862f18814d0e3058735264918be5038a0526864bda16ad6ed0dee1bf464886f91af6178c3778a070df6357c50286f5060e2be431783d919fa198403987471afe506c76b928d05aa3a9ab76c6f70df235ec2f186fb29a2357a83ac6f72dda1be43508d7a85ab0b540db950b20e95bb637b92f6add70f6476f53438516178ca1b941a96d31bcc19c828b2b460c34ad2836705da014c9a14b2996d203940738b2896d32da40718c2cadd35b9c5b180e3184d5b9e07280e7164540de04784a701693dee5c480e318a13a8e39a83669c97132c8e741259d463dec81b81251c953a8e7518e31023e3f22751c11b02323a82720cea302525b947b881271c815b96090811d1c4d5b8e37086e905dd24ae377892aadc309f41b356df9fb210147604ee580d23b92b6ec0e91e6a13f2b6dc3a3076a1434a7f56d98b4e55b6379956cadaf0e94b0656d58ef603b2b69c28327415b4634282050cf549a6225930e9007065c07982ba88d31b9c36f82ec825311a4091812b02511e4e24781650ed51d960668146800b123c05d84570b0604fc3c9926910061d9421e8005012d5b3e0cf96cd86725692b62c6af095219eaadec4450d0621d2777c28d2b793b960b690749c0b0dd41f041e19c0a0784b624e059dca381477756cb88c6134a973c25d25cd5ace0ba924d048508fe131823e9c0b078470281eb2d655b2691e81bcad8f12a413196b483f31fc40fc83c8a22f12341f69116ad8b38140f48eee8c5b119c39c46298c4a18b437546238c4618a2b61c49104b61dbab60c48b096d4a2e131928a801300241e456bf902612dab5ec3ed21b55aee3c287f5079d16e628d95950b7220e43f952e7844609fa91bc4ad07d147560b096b89dcf0cf491b4ee189160db421f41e19dde3b8477381e125cd3b86777928d1dc207741b28ee4a373108cb0291b88d6b1ad48ea519981aa4662b5cc08504a61dba890c0a5224141d611c9074ad5f012cb5756b78032472ab5ac06501695ace1b28ee6ad63012c8e946b781821adc25e56af87d6472ab56c6890d815aae02596a9883e472a973d28d1dc1447688e92949fcf4b9c2a44fd99fb23adc1fc917c9fb30fb41f98ed09df30adc91b8eed80a603da297c52f0a521baa109ceed042e084c77c4eed9de608548054b13a42a2b8a587d4fd24bd29165228eed1626039c5874eed81c603945ca4a4594ce29140748a609dd33ba47ec4eeb9dd63f9c22c8eec9dd7116c22a8eea82f300bc0bc953b077d) (ReplayFast.packedGroup 6 0x28c4a58806b00d2019400f8015121a28fca5985710aee13442a589ef13b210cc45884d7070e480c40a88212c76239407b90e101ca0d741b28fc0a1c3019403584d1086652cc0118015144a4c74870563b8e0201a4033833f0e7a58ec292810512bd5f0e2d18900a4f7169493d502da05a3ef2be0ce3d038a38eabdfc06900ce402c80cc1c920313cf64e18f3d0242084abded6090af21b8479f57bb8b021142bdcc6e90a2924462de8910af6f22d42ab89f2915f22bc3a288b4a96701ac03294b2a2cf459c82257b580d2019474b97b3a1ba075c8a240a3814601d27e6cf711f8a14847e6526f80d601a40338f7924dd413637482b89d8301ac0338065134622c44f78a270aaa0f14760811f20995ec6345956c936716a44d957af8b52176abd6c1db1d05410e8b39042af570cd48d355f1841a0cc2a1ec4df1f754cf626d95f09e1f3c3c6c286591a113c3e32686411a0525b67878ed512da4632708c6e70dc61ba431a943d1c211dd602b8774a31719d433d826926793c3e787918b1d893b2634683af0b5a3b22bd4c3a72d0d43fe36f86e10af643fabd3c0e5124d5e96bd081bea7f31bbc9fc9208af471bc4a758505246502a605482d0af4317a40b6860aac074bcc93b85b18b5616c2763c5a30b5213ba686cd0d0cae3b1c3308d009a1b5e84b018d0caf43194c763579f894a437c415579d81260782b1ad6132c695cceb9980e92e9d5a3e3a18cf88017116c01f83ed06d6445cb2d839480135a3c0058008ad775aec084449989320f3abcdc33706553d4e38a85451ea61ba48b452a59a5e194c69246f78df61bda04cc48b08ae12dc95280989e77021404080871e755e662bb955f8b52145a8b8d19f0a2945a6a19955ea11f020c8475167a2d2148428e9166a2d345a428f9170af2f3634bcac7451b11413e13681ba872f13d40218396a0531d0c3a38d309e031bac275c4ed09d600c24a4c94920523c0422d904eaeaf1794bab927caf271344a265791a4da5554307578fa7021b52bc6c4791d3d4106b6884a9208153662a794d8934b02344d2578b8a3a4e3a193c327117517f62ef818d0bf945063789140af130ccc19557818c82195c5c245c3af020f8c45686790e66170ab15c065008e58aaa2fc18928bd5e1e02583beaf0b13942a15215ac8a1d0c90a9336af0730f42a78c30af0317c4227867caeff2ca452d80e915115df637286670b3d5dee5c6874517115de672a8d6caeef35b43a28d70aeeb5dd4bbb8aa10a9e2a5abbbc5510aba321abbaca9518ea155c63d46b589221ad2983d30703c15dce6c98d950c763632bb8d1eb271d4a7694e81f0aedf133c31b536787224d9c2fc503f8a36147481f4f0d8dc61b9c3184637890618dc23e47f781d2135c1c88f0c882b153490287f7082906a6b0585df03515db6254800cac1718fc2ef960aaed7138c07a45fd8c8217f279ad21b0a963cd43925545aa8a4a5abb4d4fd006217cc4b35767895211427b9ce2902423dcabb2cb6d0ab22d62bb1c1bd24ae097c11d5761a42a2c4c5b680e318615d7e01280f4aebb03e4abb80f481bb043c06e575b8e62506c2f183a329d648cabacc13b2ccb5994ab757578d5a21d2a16c3c128595d4e09d84d9243f487c18e5067a0ce4a3a587c0ab29fa2c3ab74cc07169603a465e52618106160c24a94648003053c0004fefa4025552587c71524c22c3a5ffc5d12ea52a0eb748ad901d22a0a525cbff149629e27e9cfd30e7a3fba5ffc0e301ca2ffabaac4dd0f353cd617b8f34aea713748de879aae631e7491c4f359e6a48bab32c7c70f3a5cc2b22d6652c8a03940718c2eae935d244924f7b9ef62c22ba8c6e7052e50b265cc2d70a89292e65c8b4301ce292a65cc0e901c62a9a601ccb9168e03a46014257abb61452129c25704a6434282bc4fd20ae4eaaba7d05705495d360a2954aae9714b43d780feae931e04aa5573d828a167a37bc6fd0dee3222b72c1232dc9542e14b950aa3170fdc8c54e598de239629bcc5a326f156662489598ab5719fcad5400182ba00027aac1cf1ea942562499094adef115477056d98b525cf2b65c6d92ded5af624696bcad8f1a44b6c4225844a500a401c33d1005587e04796c6abcb02dcaf252ab84fa4aaaadbc7112b6d565e08e9596ab2b146caca559180d25642903c56d240d532634594c8ac271a0481a55fd8cfe584aabbc4dd2c3d226e38a889aaa9b0194abb508f892e423aa87c2972a1d541e33f95069ffb01b47fe520b8e02482aa35c29d28d53d561398f54aa371bcca8d552b8cfe5532a64c33b2a55339667294c8a2570ea489553d9852a4f62afac37506fe145241fc83f2a59385e4158e170905242e33a867b095a242aa00c333280148ce0299232a71f056cafa5189842a57f28bbc49d2d950d561aa87389ef31b847bc469d82ca1cfc34e5175898e1a1c35383d7271d3f668ba8fd907fa0fd41f78eb4a2eb45dc8ba840908023afa8bad175081e3ac28bbd18922ed5bde36f86e72ded4d5e2d5868d09960e9c23e426b84d60702933c5df0c7a153c9ab51ad86ea499a43fc56f10fe46b2858c70721615d1e345827d25b654aaba2c70b248a3b7c869826d11ed4d5e9ab9202ae871ee411051ef887247bc21b57418b261512b9fc28926e55cf62bc8510ae774d5c8845739905616c284bc691212d51462ef9450a95b)) (q (ReplayFast.packedGroup 6 0x40de00a93f89f9b0054bb44fb7802a48ca7d3c0152eb53e8e00a9400961f0054587490b802a242a7c9c01528593de600a97508223005408841df802a077a7b8c0152de13db600a95429e8f005481b4f13802a5c322f6c0150bd93c2600a93009c8f00547234f03802a51fa760c01526313ace00a92d8906f005441b4e73802a42b2712c01524e1385600a95a09c2700549454e0f802a485a704c0152c7d28fe00a95189463005485c4a2d802a4822513c0152bb9288600a940694370054aba4a13802a5722506c01523b5282600a8f4693ff0054a1b49f9802a53924f9c0152a0527be00a94fe93d30054a7e44c1802a13024f3c01527f9277e00a90f491a7005446949d9802a4b4a4eac0152111271600a92e0937b005473949b1802a47624d4c015241d268e00a91dc933b00548d74999802a46c205ac0150169265e00a91a4806300540184993802a467a4c8c0152341263637997aa931703a40728a7a93070e4455a497dabae0bba4b2c6912ad9257e41586388fef338467b8d0916ae1c142ef87f692b70b6c08b403d807a16724acd287295d254634893389297287c852494789b2039cba793c686130c2417e8a909287133ca40493f887657f249cc1f322dd24be48e80e5133124a62f59564923f4b5c9b849158056513a487c13b0126055a194c0151d96441c225867f0652476433c4905840a4f54b6848f18876117a475c3b513621452472c09f267e2326027971a918323041948eca91831a0c22592690cf217ac17348b5a20e1b942d3844b24d257cc2ce48b199da521468148af8dd6188600a86209157505467648a78b4e4c2a449c689239d0b6616c8174911b005404494410062467c444c39f201122060db94a28e77466408947279d6638521abc1990d1e54221a0c199048906b6346812482831a0c092c5ab226d03ee14182a2815f5ee415d4069851206b41a082cc80cb28fc15d405b8aba03949b340239f4638940e48f8a804303dc15d401f81ca3daa00ac06500d2016c996801500b60bdc39580210046007a033cf3103d63832010c01f0602016a00fc01f00b60bdc0348067004201ae1ae82ea804345fc4af401f802a016c17b872a802b016c07d801f002a0c040354015857e0bdc7848339015e0bdc0348065002a00849968f13038d02be9fa872502821b7c834406b803e008e449805a803f1c9c07d806b00b60bdc0578065003e0054010802312be22343768f09067201cc8d38947024a0d4449f96e11182051497888f1041e024c7098e090632383a092d5352e3a3db2011c02320be22c2011c06700b60bdc03482eb06ae1cec033805b05ee01a4175834901f601ac011905f0d0e3c1c4be88e511be168c4ec89ff0ab648aa011c0fb00d6016c17b806700d23de40328023003e005407a81290b9e17642ea926f024a59c48d383bb20c21454440473b80ce016c17b80692b063de407d801f002a1bcc19c90591e06546cb668ec101ee1424480472780b61d0c18588b481f701ac02d82f700d2019c032801f002a222451888af114e48d482c82eb0af203ec39d872701ce17642ea8357024a48fc893906091270bfc458488980b60bfc45741b1871e177cb9d412f81260882035d4ed00b6268c44982ff060a250c82c891480b7016c03589050e8626a40358a31025e15dca59412f80d624143a188eb03625edc45a89f3003e00544ef80f72f4e039440f87890f3e04bc0a98105026a25949be96cd13063ce449c41b180d606c42b8963a836353bc035c889127a2224395940b0362262c02d898d1112007c00a806b20b2250c08280f700b6019c7b880e5119101ae4c5805b131a01ac0338065003e005407d94091c82039c2e78fcc911306c402d831106264aa4444898d1316250ca0496d32815222695481b106260c442be94891156252c497891f1252243c0d7888892973e4c4e28889129524be0d8831106264aa445594890afa005400f80fb00ca039c49789510aa238cc1b281cf2f6924be0348fb71f5922ae2be94b3115d1cee497874512711c9e4ea874513bd06c60d8872b036216a4895857b246a26f48d9873b015e019c032801500420c4c0d2872713d225645048929115622240c681051c765bf40e7827f2f7d1c9e18981b10b5244ac2bd9235137a264439d8727114f256c3a289648e4f06bc393888913ce243448f488980d2019c00f8015020a409407a8fb68e4f222448688a68363016c4ce805b0af248d44a185a913de265c4c881b113262434a048313226e427439341b1a7ea1a1c8e692dd067606c24f7c70b2c11264602d899113de26748d98a210e8a28b24f7c4d52db2037c02d8991133a27ec1c385a9225615ec91a86cf2b7227bc3a28a1b2e3e24e24f7c95b141a24bc320947c933b26743a289a893231cec02d89bd131a136c4c885a513de446c4fc49ef937a42742bc8fc6937b15eca594905a9625f142bb8904921b19047d34905920a0e1ca58806b00ca28c42688432920b2764be2854b121a289ca58857113de480c40d884b20fa26f448297c714252416a58890d144e5f144ec854b0ae227bc901881b109641f44de87b91462134498e948104e624147dc81810442024c472507d80d60194be48a1320fa28c2be4c64120c95f1e2ef86410bf15f16a58963ba96628c2870c55124053f0637786810e7128fe3748f3e921b) (q (ReplayFast.packedGroup 6 0x51fe2d4907ca87f0e84b435421a4ae57ca98ad4eb01ed4bae06b82ee9dbf178c76f837527dd3b764c9850e9a6f1c6499b460d91a61832353c6a725d64c54a1f8d371dba502645183a90aee27ec270929b12ad34de3539315287e16a497586ef0272178c34096132812557469b84ff147d50262f181390d02584cabe955d281206dca10543f8b524bac377813911b613742b595771dba1e6c2f183a3147d4c5635393150cba192c9805315a5d61a04975963f262a434c0ce81952b72178c38992eb0dde53acb6653158d4e1974325930125d61a04353865d2cde4bac86985e303021a9ca8c86610cba1c6498a95a1266e18241c3947f287e59b2ad0c13921a6178c3048057073a27a496695a0ac7f19743538661262951fe2a7855d28fd58ee2d9852286831a3c1a0495f8c1a1844372895eac3b04e430690750bce17a496e4f938d1e3e4aaa1c6df0dce1b9437793752d9113062609543086557ce0de825f0479546632e830b060e2a2276ec6610e323b743258d06a8ff197457554218bc60ed4a0a52f589a25202354c57128411a9e97586870d4e4e1c26886a325e91a9e97586a90d4e1a1c36385a927ab1bbc72452f58d0e4ad4a3f4d3780320ed497a95188d534bac3548d36a74f192c66e52f5aaba1bbc09c86090dca1b7c9ea46a9899204e42f186a901691a9eaf989431a6e4bac76b85e325ea0dd477f86a7274d57ce9758d370dde04e476b941b00ae57cc0168379106e4922af9c5e325ea488e3509222abbb1bbc2f294f8ab93495ca808676ab7304e44698a310c11568638a86ef02721794b0994f91f261bac1d695052572437c2548676ab0712b44e753dd837a54049ee5575837a540447946a98e261aa40dc8630aacb48dc35f5543abaa11faa8fc7152a3d4bd6343906925ea182aaa0d5a32d9a03c44ce55198272184430583b51461545603d807f0c214b66ac08111a9020444b7044c3898602d269bc7430cc2545229fd2d90a7e34daa87d50f1a72155c56e550f8aba153c57455038b461ce2a7fc02f003a068aa72c65729c94bae97594eea9fb1a8c4d454ef8cae1d0ca7246498c92361aa76ce8b094e52baa72c64b1b0d534e9ba82ea99ff195c3308cfe82fb05f433c54b3ab4622640d154af89be1694b9e80cd0b3d501e16d82f0a5d752bc97584d1280d4e9e09c93a72b0152c688c86a12b5a560422e54afa89e4baaa51c6a7274d525e5c08bdf0126349aa42c3d70b8951fe09c80b4a8fb0cecba354078e86501aa27c67f0d421afaa1bc71305da0bbc0dc8974a85f0c2c1838a84a85b1bc426f86eaa82b1bc44c98a3e898f131c05a44b187ae12c21a7c34f0169503639686c6a35f0ae48d78ef8a817575c7b342db85160b6c08980cb05714b7607992dca8131c4c9f7955709c20dd43cd4241847a069412054078cc25b6aa00c6e50c4a1522911c68924450eeeabb83baa7fb587428853f982721a2426789a327394fd639986c087770eecbaa53d59f6e14529d3c6a901694e8e2af8cf8a697534c2a7855715c54c6624f80a4a6031d0c6c852eb8cae4a2a953c29306924a9c9be52e1821e3d4a96fc5bd274d46668cc9296a5bb03c401852d98aae153c56d52d38e2609841319710a5171d1c9595287abae0bd2910c1b72aad46be06582f0a24f543ca914a2189ae03a4ba784f892bf1ccc28748ab89ce3c0a43cc0cd01ed1fde4fc8a208dab47748638c6b16ae32b41448d1106861c0c68186d50fee33ecb7d974915862edc67b810510f2305417d934b289121e665686d5108316a437892868fef0a241a1813b251e1f643ce874119ee16cc26d92208e83249406f81528dab2d5c144834319da210467d928b182a22ac36a9127054a1efc3e8928f255e04d40f9954b2e2a44643fb46d5a51630548d7884119f6168c19d868b0e721b6436b86db2516305414483430e06571c3df87c910f21f2c3e882cd251e06ac09a954b0b3633dc2d784d70daa1d04684869312bd4a2e4208cfb127f168c379928690830a24381813b09b24a3c3ea87d9108220c42ef8f2f127e3422937c4d928da4a5a863d17f0e86431a919c68925bd476e26e85a923b5485e2b59754a3b724942b5940ca18f476c8ee92330de232bc5ac85a924de4b4c67c8925242e037c0a987990f86431c94552d38aae2b12937c5a90de22d6468286fd158a49bc3e089692517305c943c339120148ce6778d05246649c62ae8ac4a4672d6467786fd24de1f0440b95c7182e1bcc19c8ac501ca13f41c89232a4df21ac32b871ea467469c6715217826a04ecaa58cfca41f113c33a45418a8e15041ee88aca41305d4aa052038b5625928eed329292d476e3a18c6ca3b31d0c68251b18d561ab405a47678d561d9c252887492bf257c43a41a5809e06928d7c2fb1585095e7dd81470eca095a8d2c68b11bd4686141900099ff192c67f429b853652fa8cfd29709b6466609d942ea2ff0c041858a90a2e313747814e1b829e217270cc1870312303a393c7271c36115422d8e1897d70c1417f8beaa2d333640828c5ea2573b6408f9052a24f449c60a477585521dd2893c18f176d446e0d78faea1eb262c9d150b98fb611fa856d70f057542760a387652de63bba844c57f1bfd005600a97a2a0fb00548b849a5802a2692830c01525d53d4e00a8f529e03005478044eb802a13aa82cc01522d1) (ReplayFast.packedGroup 6 0x19d40a088f483cb42640f28ce506ca0c342bf8d0d0daa3b648a281cf22223f6c0ba88f70bd609b433e814110560edc8c841e5867207941ab81950bca1a04ab190030c59079684c8ce5308615fc68691611db207940e9914522220d7492693412ab6608a8bec269041d18b6b0986810bca0ce4379809b0c5a44ba86ed0af238e5b142f891e6a15f19dc33c808f0c41426619c8313239a1c9437182b900a603dc0a085d524025bf4b0996f2a007468c1b34f0d95821d1c5614eb78d0e470c98e4471a30a45f42088eb680431bcc35d930508e2464424f83e71e1a0082737d099200639bc0e790aea1334374bd69098ac7f01541de4021a546127c1f38ed70041490e19c84c9016a0d440128ef8a21f0dc492183e0a05b443c0e7902ca21f3eb408c90248d7b1aec35e86f30c66443cb1f92a30dbe41a401052d993ee4b62887c6bb263218ca87ed0fd1d0511c623883b6a1fb43f4202910e842f424c795821721a10736c2881cd03a63a5ac28ce8303ca4372881d1031d05613e76c90cb2aa6076c8f19144b09b44ac8b05823861a608a927d24d249e0d9ac25d6cd113221e49be5849805a007407b5847880a4a8c8cb43038e8e1d0c64f8d6f06062c2ac22c7470e862f9a881d0fd07e6440ac21c3392fd20a2cc0a58418eee4772a03c33905161c4c176828b0e26501ac11c3390de6608a7b1c74518d125b601a803303c11dde3bb896c9eb33d6420284111eb53d667b1840b1eb14b1671a92c4b07f176c1b8983d89563812c1dc30d1d0e041a4c8c6e50dc22642c1cc1750e9555fe18683391e965b2cbd787172afd60de15985152bea1b8437283e507c24fbc05988f6b06b0d943a558338e2e4792c18d27300f601fc057582f8e8a34cac16cd651aea16cc6c643b18a160e7c1d8582b861a0ce44f78eef020d60a6939807b0579609e19c924d2c52478a750cea11d4e45741fc9152b04b4b7415c5823ad9a3be438994eab043041464a581f9a7a041463d581d8e8a2c02c0dc74515dd60663a28ae2b02f02cc1a85815856e0ae402991d08c4b1894178580187525f2cabe941f0e660accc005813a2aa43cc30c9164b0230e3ca219108ab9b57349398e4eafd75fac15e580f903e1e24c06c0730261602e25a841587161052c04c3131265601e31d93678bbe4d9abc9c4cb273a1a244d14ea98b52145c3cd95bb1d525e4ac02c55f0aa62b9ac01c181043d60060ca907cafff1b3c27d4243811a02241214e5ba252396c90b57fda562151ab4fc68b011a5a7a6f0cd4d0a9e359a39ac7370e6a37824f0d52f015e0ed44f742c383320b0c19e89e1056e0e741d689f2aff71d9419857f9af325f440c8806487630ec415c57f78b52236abfaca510a9e294abf9c18d27595fc614f86cd0e3d5fbe4f982b6afdb178c72c57b1874627cabbfd0832b961b0abbed24f02ea1ecaa00c5a32f612ca6bbf8b2915bd4b4e93983f31d4d43d64c590f5163d0ec637483b084bf097c96950c78dbe5002787c719218d33fe67f8f0ea31302dc8c44f13804e3c4a0bcc16d02f159761f5965c93bf50fc4ef48818bde22024b4c2fb12d1224e2678892920b0cdc48256818e665df2a1fc5e7287d04de0418136944f27e45135439a87219da2f6c33d0bd9226e016889a90ff1c3443f48378de620da77cc28b1df11ad612786b494273a1c509478d82be1e3281ac68d2069397622b8e5c9e27006c7894779824e1de20bcc01b02f116e624b85b8800b057c002565d88225972b07c6852d01543ea87960eab3f4ffcacf55058d02541259cca9b01c62ce2bf5c05526115fa6ae68115052244d2bf3c68d0c155f96bf2854f0aba2aa2bf2caa70aae32dabf1c2392fc301541df57df871e0e3456357dd8946134aa23c6f31006511aa5fc71107b213742b694beafb75f444fd57d98ab2157c57157d78e864d2a781c6f309ba2494abb80f11e055f562a78d6ea0a70464829573d805a0f74b9e43b1851e4b741d889f2afa70d0cb9f57d187560e6c96e899311fd5f26287851709c24b72600c343180158762b897c8a8475bac8279422aa3304e4a8c54ad860252b2117c22f013d54661d495192c3952b61858a9e86070c0ca5657cf822a57342718f3eaf9b195c6a44e118de604e470857cb833a281a708ce1107a627cabe4c4e50b7a4e62a6cd4d91a7615745755301a60218f46c557c785065c329b0c3d90782178cb75904f26c1316e1418c5aaf8b15b48b657bf874a121abdcc3ab00a6145abdbc0f500620e6c83e57b5a45e249c6af4357867a0d5abd5c6dd1c215e8e31e8ae6aed31b9c14782912eb7234c83457559a9a157458057519aa2157458353e7abaa4f9aba7c0cd1ddd0086017802d003a068c0104327864e1e0415c54798e220f642b684dd2e4251e2ba3c02d2e7b139ca5f573b8dd20a44a5f542786020c2c551469d89361a72776c2b705725bcc77650ad851e42b24c8d42713215cb636785fe8fef0ccc3fb56eb8e225baab8fc0f91f195c462de91daae1b03a49b456f1a7de0f840ddc0b3037554361da83a3006145c649293db0775453e34891409d7f1d0c64f4eb1ae5a334a74dc6f122e11dde3bb8e9b1d62100c75f4ea1aa1a3a841ff914eadb7015407b56d981f20782b38c38b2e0d59be04980e903c158fe35f95e70c6557ce2d1973cab43157c2ac8adaaa3306540ce899313f5)))) (q (q (ReplayFast.packedGroup 6 0xc4cc1d830d0bb20aac36a87810eee552c8e28ed120e90aae155830d307227920d6c313138e34341868021067206b449282bb1dde0edc14886d525623dc20d6c313138e343418680210c520edc92d81ad0daa3dc67608ebb87a23aec20484011da93aee75d840f23013b462f591b12bde19f2760c5d12dfe134a0d6c35b055606b47b389e509ca4de410590608c530aacc1d830d00420ce446c9577242e3a6c31449c786721bcc33f89c69a0753546814eb99d76430c0ed91389a072f1c2ad8a72877b00b41de49e19daa43240ed914292533b044f04629a4ea41d2311d375309911ce2f1954288e30c34ae9940687a311c41e88403080a3b621e8ced10816465a030d1d91a05008619c802100c216a4c1843a386ca48ca113c5a91201018619c80610de624042d4802083771a84afe9209223106b63b28f66815f1a84494406180c206b418991dc80c3018405781950376050493a41bb835a02bc15980212abe00840d680af061a47fa057c061015e06ec7dc927508e604920ddc061015e00840d6802f003660ac285850d307d02be030802f0056006c0d6983b062600847b88d0d015e06ec96285a92546443a0ddd1852322611c76c40af8376176405741bb835a018400d8021005e60ac280828f0de618a40108061051e06b400d85ef005e60ac9e0817f0e96089ca014061835a0c4c186806103760f441d18d0d0daa3c34994862d2efa31ac67b81051c9e409c0e78365205d0f4601081ad30760c4c1869685022a54349fa41bb804206b4030983b0376015c15989931e7e06ec030805707460f4434281a2837706b40dd830d0a0d06ee01081ad061a0ce40dd801d01e60aec37186e72de25eaa0ddc1bb067200840d6983b28fe5a14030830d0de628240188e4706ea0e7cbd582bb0a1a3ae40ba86230cf93ae61b8863309461744b9a41bb804206b418680610672142c15d8eb9003a141c37386e32f564fbc0dd8eaa9d7360ec19c82bb061a3ae4bd58507837e60d21d1c061004206b41d183b530764b74c15860713263cfc1e8c0210a0e44da030c1ad30760c4c186802120065a1408a905127ea06b4010983b20060ce4a3f83d1035a0084801830d201216a489b80af20ea1a140305075837e1d2a057c1ad067200842d480af05560c4cabf8776a0a341d40798f70a01300840d69003061a5a1408a8313283e41449fa43d187a2402407990b9278118a6314912aa1731a442ec8777105642e29facd0d0daa3c349948eef18d633dc08290172b9a076c0e4902f23c6409a828c1ad06ca4fd2825d051080a412a9fac1ad20060ce4010983b27ea51fe37484e125ba0aea9fad00300420ce49fa80f30b5202ba9fac1ad20060084c1d86f328fe0aac9fa87330a1e17643bb86290e954fd6010879b278300842849136a49b1d0c9e05003835a60ec01082b328fe006400e90030a263b1c28b5003835a0c4c010830d0b5260dc80151ff8b5260dc895c5d90eed06b619c982903594266895812b0246393a4f9d37d0692185eaeb82ea835b06b44aa86e30dd2568c92641ad835a210401044678cfe237a0d6c021067206b42338057296645a44f993f488cf00840d697e906721bccb099541296245a4b7994ff028216a4927909901e64b749288e8f0c42185c233955b1f8e55cc36a909d23fd55ce3bb80612775556e280983288cf16a4b098d0d1322143c2ec877708ce3c32aa0d71d004106b601081ad29664fd444783a32a814fd60a0947a835b00849fa9613296653fcae9940707ca400c0d654b3804252c637994ad8d0a39ea9fac28b2d9a1bcc91a870f0a12140437591e52dfa1794a5953058dc61ba4926c1c706721bccc13962d06cd45fe9828e76a2d33a1c00841ad8f361b8427086e51f8e0ce42d49099055a03c407986f3224e05b48f385c52e6a06b40d14467a2fe119c8b4903ca2ff45fc17f8c6aa487492c9a08366a2ab2bb457b85b31619229674388a49ec73d8c63649f3832a0e8c4f950fb8e8e52b24f9c9f33049426682685149d03493c9dd4e7b8b5247c242bce831cee048c71e411f823e43b4090901a823f04ac08f90248d7739f41f78e7a8c2f20ac9f6867c8c2b185430b861922a91856873861521e5119e8ae914d08b63d420f2c1e51d02102487d41e5881e100473d402180fa0ce437981e51202119cad1802127ea1a84ae5874a8043079423386bb30764f2419c8fb92b4619fc13e80210d7b39cc35f4021a15a478c672857f00421b5414686bd19fe613a35dd3c919ca15fc7dc95a306725fac4aa8deb057a1b8c36a93092962464400e83e488cf0ce437981e5120219fc23383650bae1b1a233c3390de60794480867f2132119c9fa86c706ce1a949214467a132079496c984306721bcc480867f04f60d74998924d2232556c2bf934126661aec17583710daa584c42b84672a39493619c924d0e4a4cbc0a086e30dbe19ec47a8eecaab7561433b86e71dd9502e74790ae83cb0ce40f295a3215a502c2bf8ce51f723434c27540b83ca4f22982d0e707f243aa0f2c1e50de64264c25924d2efa15fc6728365260a1a044b78e4d2c2623740a09200a60b34348888ed9039e451284cc28d06724262926c28d06720c4c84cd53500a603dc0a080cd2ae658d419850038bb261024add6c50ced18b64ad940a83cb07940ca81990bca1a04316820f04d2) (q (ReplayFast.packedGroup 6 0x3ae4310912a977f0e4468d4b779a822efc76893cd09f2206c4258f2712a64294b5243bb8e8e3bc41dd8b77031248bc5e24f279e4e2dfa80bd017024239c2793cd75199244c47934a3194625d6a794c0931e514016b79940a9e4f04ec8024d419e4e2bfa00fc1af020a007a5bbcd5b1a825e9c5bb517399fe45828aac00d2c25454626597009d3703cc74d48d9a8f252fc39b88d8925f04ec4974b6996d22c228a6d81f15c12286450860ea28b4f3427d5143a2a64b4c8a65141a9b647ba4e8c9d1161143861c890e09e77265c21848b19e7622c21a8c3511a5d443e8878eeea2732f1c689809316d53c9e5508ab105122a845698b0515da2b8438385df09ae3c9a898d8211ac944ae335817e977f2efc5f08bc7300e2f72828c4d920a144960188f090196150a887d60f009a5bba87ed3071f11228611c88a0a1bb013407b50c988665c9421a46178c2e0cb2863ce730ced42e6857808d0c42483c0184edd81e203cc379803104723b7275cceb925b94236257927ca10f1bf44ac50718d06450282dc6a10bd65072829c54b0a8e3392828c39125f217e2825ccc915fe3254b9f8d6492931b8c1ec973a8e4f18a43938119129140be1cd92dc93875364a6b41c38166070a109c2130232270a3c8c791161140266b88b0d020a3282801caff071e2b827acd33303ce1afa0bec8ad02fa00bc7ac4fe7abaa48dc01783811da9260e55b898315793f5e0798eda8cc717cc3314edd81e63b721dac3b52f61198e3108663011a42ba7b8c6510c7e2c0a4e8cb050d2a2c323bbc5f113a21122331c6210cde198c05587769eb317c476a4ed39a16344431e8d049d873b4c208905b1d853cee79d8f591a953d96341930f22fa19d27acc38b071e349279dc38d071e344a799c5d52ad9190e32197729e1b132c34191ce9de33ccc27e8ade9dd318ec5844edb93265f6a3c8cc9d020a35b20bec3e30f2222b4059817c9dab19fca8386749da32dac65d8bc71a26350cc0f809302763bc2760cf3315d62c0c56f926715f93ae622794ae8c874c04321864f1b0d3ade99890dc9d03083c4ad4e35894a19f25ffcd711aae39545c64b699aa63274bbc8b8894371d145684a13816a265c1eb843693c329748aa8af715422b84ba98ab08eef17c485791e70d5d1126224930e87bf264c98a43dbae02471421743bb9a9248bc6b943b19a5e36246c793671aa50d461c88d52800301f4000426f8a6e0bc20bbd13106e100060008021067205dcad196cd113209bc38a828b0de6480c0cc83511df260542748fe70c4a5b221a8d447242d09be19c800104de0d9c01081770e2a0a2c44c96cd2b461bcc1a882f102da0ec4a9085e31cb24c521d8c1772b46008438a800105160d44ae982f086a30ce401095a30e2a0a2c44c86f3302a137490b896723ca18140d1426f804205dc38a828b2b4600041ae826f16d2485c9018199288d09be38a828b11325b34ad183390de63be498a9815004a0bc49a085e3218e1ddc2e08a1a82ef000419c86f307620eec75b92d9067200041dd86f30762469c760836702ee38d401094ff28f6485c77686e90dc61b9c1468fe706a2605c1f1826f28090eee19c83b10002008413e9169135238d42e091db07763c1c2ea83df0a8e0f6c4f043bb8b8238d43798eed2aa2175448043b180020ce4760924f27763b041d88199032e480c3798223046239ec89b8001004224f419c86f306ba470c2ea87b305521b521d8c33900020ec47408ec087630ec419c800105720a4437386e30dd23b04a9a93310042051413f8e352a96098c7f390870cf90ec69fd8ec1055a45a400080210672496c973827f1426098cac2893d29fe3bb436a856b1e062ffc1dd8eb907613b06000930512a93aee224809a917322e4757477785163bb21d8c37107621dda312c28b0de64c54c0a86249d734feca7f83e29d6b5574399952e9d330f74bd54e6d952606bc56741e583ca43f271ad25b2ad24ac2717cff120a63b624e3d845248d00061b280008ccf2bf41c78ade8b87179c3c843d1924a0eda0d6c5c1135100060a081ad00020084159892530760c3419c86f307a21754297c681226d0f462f286812c2623d48df890b24025ff2154c3712512094675d83d10826101c2068eb48183464471a9151258900060d682b3004224941db936f05520c4c18686f30002271c6868e990eee3aec2e785d50a5e44dc3428d0d076e5bcc9588eb929fe1ddc1ad85190bd6199c33186691fb60f8c2e18f3b0912051c73680c11eb238bc4378073018a5764842814f04a241c274cc6d52efa3a62000c1ad0566008449283b726de0d6c189830d06721bcc2ec91c31da2343476084d32562219c24f96f31c9a08b436a92c500013b4637983390cfe470a000d145211a44948b98ff100023d92767c5330bb53ae68258e4e9d5f17ac4554e999e1a4ca44378ced01ca2d5a730c52f0c6922ae42a88ab006127864568791064503be06280ef2a5918a67758ee91fad06b67dc81ac855738840e28e22835b05040d640c19cda3a647308ecf1d5e3b547278edb0182093431441ad8626271c686830d0042146419c86f3035a15ac1db82ab05763bbc37486e305221b541ad85cf256217640a28fe71cda5d348e2874b00063ae412389e1080a3a647308ecf1c9e3b6c060862980be4982155c021035a15ac1db8339215a) (ReplayFast.packedGroup 6 0x2f0468a81890ae22b542ae90ca876b1d0c0348221067200043a183b50ea32cfc63e8aa300b7016c2ae86c912b10ed62b890ad0e861bf411384d1070a1c441ec8949294a5d1c8ff43858dfa06fc140975106e62db42ae8a5e86e7177c1b98a7500b62f221b9c1af0bbe062404989eb20fe3c6c1e1806d267e10c2140c9590e3e46ac48a42278e8e1d0c99b90c90aba2c2a110c743192e525c5c08d4d0dfa5d54580871f10d605ae0728797102e055c48e81352a9635da038c0211f720ce400087470e861bccb4288d929ca01c46938b5f1a5a32d45e090a52e2224944268d2101be5cc2038c071108215b45f38b8b1616485c0c4809301425ac495890171e4501c61138d8a80d3539433086570cba3c3c82d8d8a8043008437482810dc60a3c148892f00d20e145bb816b0e8a0ce43798373044201c442182ff190e2cf45d38c712dbe31ea110c16b06e604543a28339291a0ed43a88221190e2cf45d38c712dbe2a82110c79116ea346c5e88aed177e062404980e51142206c40a884b0f721f2c300822103a20b32450c4fb228a1b3c47895f28f231bcc3c88815114229748708b5c8f231f2c16793730f225f0c4f048a1919a210e4f097c316111d465b58d13178e4534503818901261f348078ef30f6a429c93b8221200e073c71d43b59a962bfc6b28b7f20965cdc46643738e8a523439e8343232e2da46438c7118f65dd426b83911086148c2ef83c3193202be33f80ae82d731746648cbb197e2eac659818907220454558930f020a4cfc80841378b46166a038caff05fe3252037cd1301262f1a034c92f00420a44034811501422282034c92f171a34cc5f4809319aa008414083b51ae2355c26b8ca10e1228f45c68b0d20120bfc5ff80e5119a154440a881f0f9620843a887890f3e01a4168852706e604c40ab816b092e01bc0388136876b0ed40104d3f83763432497c021070a2ddc4978d41052204543a180011fea1bdc9a586571a7e3c1638f886b102e3c1269fc0a11a7d43263a38d5512b240a27fac74725663a26268944e925f24bc6a0c743284d24be14781bf06720a4408a8e8901be1bdc6a0874329ca24ba768c7431b0e525c7688c969d131bdc744874329ca4d2c38f886b108e205c48a8f0592b22d7c68e88cd15a93a568528bc09d131d0c6a68d871602359c5c0801f192d350637b8d8325164cdc3a19029269625625bbc021000226ee374828f2fb50eee2bf8ce522e50e1601086e705220a3c3068000804300841c289bb0032027c016802b1d2a032c00083391f72231c4508f0523a6350404f88a11e0a1bcc38b93150cfe13441dd483f82c620fa4ddc3850042006404f8e9501be032c000895505ee3ee44638b7723a626ea497c6f30e864d2c38f886b108e205c48a97c32f6924566a8892f1a990e16b428021870a3a5448a8e892c2e045407b80550042228419c8d411e0b1d146c48be50f220d440c49010940f2b8469e97d318f5008650380209d13245474a83852c2e037c08a80f7008e015400089552f960bdc5bb89bba1920f0c3a189ba9a8317ac88c9691232126ee37b934b1a7e350463989bb192d35066a086572852256468e4d41960235046b34d3f95c62db468a8d3f18fa35345e48093020a195c7824d41820a3a225bbc7430dee4d2c99b874720524acc4ddc65712b122865c68d3317d240244509304922b0e1474a8915028a53b419c800101e63b6c6a081b50169245674a811501e6585c1c2814d122a00045bb91d7261e1d147fa8edb0aee56ec268929b005e3aa4a4289ba9feb35f46c48b8917ca1e4409d81891fe94c3e62e8b491562332465f8bab196604140c4930581263bca90fc3430276487a8ebccd5171a360480488a102763fd25bbc385022a053448a8b771dab1a8488c95fd02ea47143194b77b08a1d0c3a38d8b16163ac46b78c9f031204147fa4915870a0004c008954914336340c48be88c435614191820f016600321d8c0af238a57f21c2ce950e2e0e141d8833912aa42b407b81bf008e60d2277d3470e3d0ec6079862128590e1674a961701be0534277800112aa045417b891501ee6124023805523ae0ec400084d1067242b438b86f30cfe0e141ddc3bb114124be8528bc8877719fc337953d0d850ec638b86f31b06255c2a586eb0bba0eec5bb83b08777360c37b871f125e21ac4238817077617ea48ace950e2e4a6c0008fd7005e15dc07986f312ae141445748a1a58a4322277c7170de6228400083a92e350e1637584ef122a0e1476a48a18d021794450483789d620da91ec915247922e634288b8a603223c4ce971aa5f31bcc93152e78d0e4ba2969c24b1cfa07147494445888a02d2962d5d5246e19e2933c28d066a4274198524787425862907d4ff2d4148266a586531aa508be027822e93d71c1c0d7864113d64292429c28910a547febf096a1057547be1908f2f23cf07cc8ecc43b01352efe5df8d3ca05f3e0c7e3902f2581465e6a58b7f192a359472a8afea323083c99790ac868309f4345833d03320d04bc68610a30b09f434592e9000144c60df8fdb2c513b068a089b29a93352464387051931352638387091ad524be29f87471d82348c6a48d7317b62df46638093125d0ed644783b52e3544ae0ca8a309e4f1a04bd24ef1a7f65ad2768c1af1e553ae694d95529a835a1407994af2c42))) (q (ReplayFast.packedGroup 6 0x237c5bb4b13ada241042284753a9ca1d4c1ddc6a12b01016e02d80010e8601947dc83bb25ea1d4e32b8b128777016c3798065295a019402d83bb230a568c366c7190e8e089ea5d822687771d0c7dc83bb00b6461403246cb9a9a5d543a9891c80b71d0c7dc8c490cae01945968c231f723124546805b18620dce37894ac80cb3ee403295a30d4e2db43a186cb06e651ac5a58bc116c221ac8148c53109e1f2414f82a70d9a037c38f89251a3a155c56a4c53944634b433f87131d120ec25a5cfb900ca568c5b687430d9616a41b9946b0d4e314c5b0886b0e8e34fc42787c925220a7c15386cd01be1c7c2a585170a22138c75483ab169628ec66997b7041a26225a5d5bb0b264df45a580e31e453aa649285529a7f16a43538a230c0217ec1c3838d0d92485c38f854b0a1e3f1c3708d3f1d523a566b78557161534fe6878d0b0cfe0ec2629d46b0d4e2c6cc228c53109e1f2415380e314e9314e511860117c60e347448bb886e70194ad18b6d0e861a9ca2f8b9d01420dcc7924be794461804696838f1d12338a48ac55d14e91b2e36586a7122a34545af8bbf0aba2b5248ac6a728d62f9c5fe87c5109624525fed761054d24564a98a27072224547448d3697cf2f2458d839101d24d4a365c6a718622e74611839112a6213440e8be707221b2c4ac4be78aba2a325bbcd4d16025d545bb4b6d9f7201943a186a7292e2f7cad18c49030e028479243b18de257f42d4896f015e0ec4ba4882a813b0d8c46c406580ca195c04e806502721c647dc85eb1a7e081c3a18b138cba362a103c5eb289e5a44263416b943e422a032c71900ca3ee43a1809d0e32081c19c800122d200845fe8eef2c2e05ac589818916da2b546398d150aba1bf478294ab044d2db6861839116da2ea60498f24962729d45d48bc117921574843416b992e35345808b81292e5d5437e871f10d6205c0b597a71acd081e3a18fb90e320c5407c820728be5d847c64a2787220e3467749e587b215c4b9549278722180204ecfb929de02721c2d46b2341027604e871900cb01947dc87430e320c54103945f217d0dce59680931845081e6248bdf16022e04a4b80e3030e3e34b0b8f1c80cb0ce400091690aee01947eb8021051e37ac4f28e4d040e50f43b29379016905e67e38ea8813b3ee4a7781790e8602748b4800106721c6401090ad1bd63bbc0df8373098a4a6c513874a86e706fcba88fb92eaa152c1c2855d16da34541b98c7c870b3ee4551838515a90eee3a38d8a84cb1c7c435884705023a546964179813a0ce400091690e863ee464d871f10d6211c48a88170e3200848568eef037e037c49381790ae23ae20bccf051acd02767dc83bb1f7253bc38c8fb902f20c548cb809d01f22c4c5f385710e2e099484190bf1f9e43c45d181af164d09962b8826503b12c4e38c83151f721d0cbaa975128be03e485a8a231f1a213c27a8b130f922db463e896918612f9e7dc80f90e320c5464d871f1f9621ac48c8b27148a211c8524a3d8ab24cda352cdd31bb607246d643bb8e8e3afc3a18be718a6362c6c8972723410996b1881bf0e5a48f204ec719062a3ee407c809d1b0628f204ec7191f720994beb87191f72099408b8f4d0b9e1c647dc82650e320c541dd84d10142326c04e871f10d6211c35280b303823b443a18f0512291a962d1859d135202d433f86a50d853d3638c83151f72028485e8f4d207249344d6459d8116023c2ce4265aa960c5443385a30b7a4d3c27291970ae246449bc85db0a8e02846c180b52372432413281c6a32f03e467f90bf1f9e419648c8189148905e68cb81791f72231caaa87191b060c5451ecfcf0e8e2ca20bccfb90e3205e418a83b7193628f404ec4d1027219fc04e94fd270d28f6beb91aa82f3465c7dc8179118e0edc1c38571237a1c646c18a3d26561c64832884f0e8e611482a87c9278a3afa8dec4e50b4616f42ed92b1237905e60bc9197867245a45fecfb90e3200841468eef309247fa0bcc67f1f72465c0bc83b709a215c45fe81391ce64e1a5fec3871f7228f43a18fb919361c6418a91ab076e0e1cba89065109e1f245fe946b275a1d446394bfd97fa2cb41b98c2282f305e40df4a3d8e86325c6bb8b811a9a28f462451ab9f72231caaa83870e3e21ac4238fcf1232419459351979f720edc8c8c4d10b4659ea8b9c4d10b4659e28a6c10f2d91451614992870659026605d80988aa745142ab8553158945169d18aee92231c542d189112e964b7a058c4fd01625b9c870ca8314a9412e4c4937d24ae412a30bc7150c2d432607c9549148a3f3a825d28505d52dde0738b76a02322ac01886e907ba1522803c4dd228e4ff4803500f924a55dc26e856b200f4f6ca8f80f49223168c48841b38366256a791ca8d2a222aca690c7190e8e415499b8b2916ed2ffe4b788dd26f92fb63a38ebe977f03a45bbc94125021c7a5b4c27d299227d43a54a3d89b2282a516c68f21a5282e074946d2b8d281eba187c493c30c045f6492f867624aa478c30106160c1c53b48d99ce61b0a257c7191416530a01ec44b213e169cb68927d095e00f2450c337040a50e2421d60f00a25bba3c8c71114590ed6225909f24fa128c31b40698e8657e42ae80688443495ca154071afb249c467740698e8e3552010c743284e00847dc80010e8601c40348221076a) (q (ReplayFast.packedGroup 6 0x6345304c7da7b657d20d3c089002e0234013808b2c0224240d38f891f024c1c18c835d1f1d316e66a874519a1095e47f825698630a5cab04c238af248d260ccf23201d2b8e5778ac516162b8c3288b0697db1b94374912697930e3c60c4b87908e512a242c82b1c2e1212513ca2728b91c762ef9456888b2d9428742eb8d12431c739820b088a19d215bc71d056e17d498b833905160bdc77685f5056e4c5cad18899034605ccae982f7251a0004b66828b0aee259c9ba82eb06ba07325b6c0b5099209fa5a5d3a90196548a59bc3c521892c46afe882b015d0ade15b82f725b2284215bcb1124062cdc588833d05ee4c94773828b0de617d4000928d16961c54bf194a9056d2d2e19e9325251a0004773805305161bcc2fa8b4b0e265f8cc0a8625275210cc0dc8996969717d459fc33d264a4a340008ee70d0a3be4c2488c71e66255a59bcb11067a0bdc597d32503223b9c0298edb00012cb63a2976096371d1459440dd89d20372588c2f725b23d322f6c4e700610ade38a833d05160adc0c88ee7309260542f6924b05e12926b1c867b0d560e0a4f0c34922b5274e920976b2dad268e67f81bb8bd606ea4bcd1b12b79251e8468674922b24547fc816320f124560ad815f207524163a88fb691232db46fc4841862a37a23a8c02f26051b360d0805a80d31d0ca1380688caf0cd43a84385a4063bb2140cfa729a108ce26786830d423f42113c4cf0b561a0c2258385090608cc46c40698cae01a40a0822680d30a04034822709df0cec8384281850201a2257c6910b5625e48f886dd0db20c0a140c2810e321d1c99b8d210aba59b21c2c8a70db239cc84f42819286089a034c28100d212bc11385ad0de21d0c341896f044e61143418b61031e0e143a3886b19a61c7ca63854b070e485cb0694dd24a2392a257c28120b90e160c78890850301a437882270b5a24049eb8011013b1a24267809c80d30a041c2984516c21d1c43594bb00d21c7a1c2d05d05030a043a1838516362f2448a8bbe870b089c45f84cf0b561a243a18b6110d60e1425786fd0e3e152c4d185da895f31f45df855d15450e165b0886b031e2cfc37e82830e3e4004bb28e89170d0a061c28333044e469c36c88bf099e16ac3a18f572a560a0462084af0a965e0c78285da895f30c438f886b102e5d849174385895e089c26785ab0e860a04bb084ef070a2f2463e8cbd1a8a2b8c9ac813b070e05540489474870b17d45a58bbf1e1e15747448b07070a2a8a277cf57151a30c4620855d09b213ba257c2270502089c26785ab00221a243a18b2d095e21ac36686fd0e3e152c2ed88d904f63d1c31b46cd965e2ccc5888b3714920a140c7855d128d12be3e08b61148a24b4588432988965b4448286e506510c0e809904113f10a0622582c0844f17d41134265a2d2081c00042278cae0a04113830b06022a4a113c2812052089c00092f50502089c3a18c730dfa000419c86f312023a242d4826515aa157468a42818cae1d0ca1382270002008414085a90aee5ee418181911cbe3b6a181c2810b52089c00080210aee5ee43a1874713ae5bcc747884117166114049830324ce3ac40a68f1886075c4496097cf05660c0a0bcc57702f10a061138281230a1b32140c6cd044e000426880210e8612bc37e81810cfe3a2414097510bbe288c4e988450fc206bc9e88eb892b30a348858b13005a051a257c4af17d91d46a9a967f051a5fea257cd41095d04464fb8111279512be11383390cfe237c3a18750844f12bc1139028895f00842578753a23257f435081a1279607fc71244af844e27842578227004206043a9828320021d0c69647538e8631ca257c2270e86308a113c22700421d4c0d042278e8612bc11345158a2a014c8fa80f4844f1d0c4ac8021044e0dcc0d04b77850a316a50fd2752b85089e01081810e32068450f822718fa0a0c8008d5110762dda4acc743004206841b9871920aa3d5c618895925ea305c2ac8c3090c309f4430508b872213ea843c0e30aae1becaa250398bd628fa7d3c1752c71278618389e09ef31a4cac04f4d860e599a010c02100b6568c98b4983afbe260a488c7a9115a2442791c5770b521c5490b9577228e0e6c07a802b004a032c8928b0f1e0b170405a4ed38ad645c2010c05b004243ea768c18f17510086010805b05ee0ceca6496f9057a23c275fc0170169008602d82f711e21c648b48deb0041195628893fd2bd6143a324c7191da6195432442ad855a06824f5c5df13d53ae632094509d5322fcbc94e1185f25fca69fc28b1c212ff63408bfc922f1a1c48b44498be21122444c4e1111132d687f923a98a70a5ca1b48c19f4e3b5a3bad09d02910ab61568774911b013444648b582be498234ec25b0d390b6e16d81168ca319440d843298652230445a4bfd81665d5a5f3c2951ef12f06bb08dc496db0fcc6f94b5f8e865d825a5c559177d019604981f31371016e7dc806500b61d4e3a18752943f4cdc113c29d0722180442787c917f9016e113806506e62d2c3a1805b143e40a45b68719031a531c1c89336943f016c3a1822700ca0dcc5a58b7716be32d468a818d2ade287c5f34b7796da063414294c72002289c1c88e891aa12db614e96e9197a06341c89352844f1d1c032886104fa597c1b98b4b0e32089a5a5c7431f720194342805b0676) (ReplayFast.packedGroup 6 0x15241c280dd09ce0ad40e682f72486534c1a684c706ba4c722f4c2f701ba073427383850d020b8e17182b5032a1bcca81924329a63c3c1a691a312b5152600080dc89cf568c06e438581ba0a2c17b913485c70cf40cc9324839b037419c828b05ee0e1417b903b01b904a62f4891113f5037606e812929220bdc96c931722b504a615b82f7025224f446480dd0d1e0734869819b07821bbc2f189e507ba56dc2738f5305c622e2273c2f7127a0adc46482e18d1e1bbc2ea91f082530adc17b84471192073438980dd0d1e178c3048edf21a6066c19d95150dde0dcc2bf80f91e6e3e54171812923860aa460c41cd81ba0bdc72f86ef0d1e07341e08b6d167e13042f380310c12139c1ba87151d6e47c417085490b8e151275bc33b06ce39248df85d511d1073606e8e5f0d1e0bdc1e092d92cbe2cfc5b68f3706e6584ca8a95270c0a480417b844719ca15fc75b81cc9e6f0cec732c6ef0b564c2a72fc2b720be23226a8c3ad073a06f44694c319cca2b4a60cd09f15850cae92b9521065527964f490588bcf1bbc37285e713c92d7e5af964496db0cec9219420967f066c7dc49df878200c40cd89de93cb1c544f4914d006106f608784c1161e06f22f4c68f0bd2064c30749118dca42844c948c9a85e2cfa266c5a712a1130638a8c30876734242a68d4e84f74bac37540dda62e037487f84c104f615c496683d925be0ecc26291552a090eceb7581b707b21bbca3b935d25c2234a13dc4c101ba43fc17b84cd04f6506c76b924900ae0ee42d592330d1a178c37783b30742189451f905906aa06dca7a44cd8dde2494abb84dd27b640e2260c0dd0e2643fc17b827b2836427476b8ecd1eda5494469427ba0be456a06ec27b01ba0bdc60c80f920be59146a890ff1e9a028426681e1060a4ecc61040dda0be0bdc6a8827b183243fcb2280dd099a03e405081e12ef60c140498c2081bb1a3406e83a71c9623243ed40dd8d1a1bbc2d5896f183203e438a89110292562c06e89df1e6e42f481a40dd852e037213dd0ff20be0bdc4f2915b0d0e03e4b2290ad1aa21bbc26084cd0142078472f827b06ba0d8c8928b6d2a06172c2ea8f0f1f7a273c7f393869f7b33947e94e5fa5ce33942bf807d02523ef408982191d9a3e62260c68701f259142d584cf098218dc672857f00fa20ac7f58fe11c660fe472f515ba15a1d1478251258d0e4f527a6c6ef1e99279687f85a913ca1bbc340958a93cb16a417b89e50752228c4fd93752dc52796377807d13ca1a0472449e585ee4cb475185e513ca3ee2885c3a913f543fe15b905f167d3d3634484cf0b563d327a5cf4b2baa0f941bf8598a1f760bc69750c9a59a4322266c4cd14e5432626593570d1a0e9c9f391cea18f1d1462444cd95a603e4b2280a12f3a2972260c6870dde133496683a7208e5a3451292b50dca1b7c95093e9098142f677282eca15b31541828b0ca13f0c1c53d495b8bca256a84ec7131dae506c76f80572b813c0e3898e389dcf48649174ec39d86464a732c305184135465cd830514e52cfe623830515fd2cbeb6594b50c1127960b695c892fb0a4c4be832c89072e042418c488c4b0e841d989e8890703a46a643b19412120a15bc3b10bea18940138017056e3544ad18e65034518963128b3f07620a2c17b8f031dce0cf4992819703223c2459789e4a11b0cf499281971dce0644784828b13cb60544f28000965f0cf45974f038c4a2cfc1d8828b0bea0bdc78183391dd93c0e1458f028c4b2cfc1d8828b0bea0bdcad1889900020ce4b66929b169606e40db95d31db6265cc24871324061894b50843287bf1bcc14586eb11320f7cb664b3f87620bdc8388b3ea0f355dc45750718e2a0a2cad180010672490c17882ed302a0d342d489af935e02d275bd53f1d6d412e02381c6967f0ec417b903b05ee0ec414583390bea0e167768385167d40eead1833924865b34a698001069a265c94d8ec18aee3b0274dc0f11d352d2e3898b4aa0074b64ae943b19aa20adc1d88fd1926e0c144594fb1a6da18027d3ce8916211af633f86bc9f1319046c94f81a426056278ccd4f01d22e12787c34917ff412c38992a68763354415b8f0f17fe0ec43208659189a3a2460a43b19e1e0bdc96c8bff0762354415b8b9b031217d40d08f1887633c3c1d88f578b521bc433f896e966f1a24bb743b18b521bc45ff8f0f0cfe24047998b370e2602741d84b37856e35445cd81890bea0bdc6268c19166e30ea799c67f0b521bc47ab4b378cfe068459b8e5e97ff3c3c6a882b717fe0c1432086591e662c12791c71322321174ad64bff9e1e0bdc96c8d511e1e0adc2fa82f703420c140c68f230cfe03e4b228db71f022ac44b7937d06922ffc2d18fbb003200b481c904a9f032b842fa93ab2e5e1f1c36785df103a13ec58290031e673a245614f238b521bc4787818d060a354415b867f1e4625bc06f89251e663d5e2688f4d9c922362799c2b71aa22bb42fa81a11cbe3ccc3898b109e6719fc5828b3782fa2cda791c5a90de229cc0c6867f12de2ac49d5972f0f8a177c4258b0512a61c4c74495fd015e0e1c90b882a9e3303e4b228f9c9e1f354482a82b71aa23c1418296109e0b31441828b089cbf305471ac3051585385e0c681891725354638793949a5b078498382191f6118e62f591b1016a38d431c4d158312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc4b2284b080b317ac3898989041a0a4cb2f937d0692417ca16814300b219ac22586711392165c85c8f5f0dd622640d080212c8a03e4258cdb7146e517c5da40598e264df40a18ca509ca4fcc14990911312083427588990b261b6c2f5942d18d2082cb2f83330bd603e439c930b0d0219940d080a12b2232ac02c807d132e12c2655d5bf076d329638982930bd6424437588758e5a46c443a4c698b464df4b2f872f0e660a4c84881471f76006401690392a161b7c63493fb24fa16ac2284c6986660d249be965f028e1cbc14990911f7600640169039131208341958bff061a3b34609d1d30e9527ce2f2830d2b4627fc4f94bb5ac0e2f725aad0a723c60d9a560c0291d3222aa184c0dd061238d24d0c00101ba515447bc2f9060a037454848a1875e584a181c5e52182081475d89e7060514a68ee8b550002304c82f8c69050614a456089a112d21efc3e5937311ed14a6687905f18d20d0c65583330a5216acad7452996aa22845da8d0f20be31a40008c13068632ac199833f0a52340466f809315820bec0718155277a5162450c8a11a1e417c634834319560cfc94c813516aa14a46808001182638443e3879d1582038c0a948a19a1e417c6348343040a32aa294c5291581210e34785e5040a5c6c4509269108514a62948001182514a629489a181ba0bec6344529934233ac294893d0cb65b4c82f8c6893435c74294c3110a5223de954865a81530a0c0d780a9278914a66348ac1020a14a46838d0f0e060004609828305ee23dc0d782d091ef2b04634800118261f343e0896916a914a6634800118260bdc3858529283e4aa432d8edf03562b0468787030506041416887cd1e923292294d2a9000214a4347924904db178c38593ef11ee02cc13683e1248914a60c0870b2436178c0008c1311f65d141c3805706ea14a475593ee8a53486c2a589a1122614a45608ceb206e039c82b8caa994b58246754c638f82205c7f04c0d83323ee232dc65b00023032110c33304412ec63238275035e544c9e24b51862a5b8232dcfd1176233e47e98fbd19e6061c32d8ca525221efc3e58ab91fce318a55cc3432161196e7e88bb1030e2d44a66865b19e21a1c7de86ef053a33cc199896f2d1e33dc82f8c632c6206bc55c88df0b562ec45a88cd90142024c0f097231e352ae60718ab89fa333e47e894cd0cb633c434394810bae4ce27f0c2a10da64f1a110c2930442451232dc18d1fa6196c6528fbd19e633d62ef9291131f1f1442586410bf5196e7e98cf91fa2063432d8cf50bea0a747de8cf3131e3e545d890a5109e1f24a248fe09f2b19fc199820504fa4aac120817305320c0a32dccf91f7a33cc7ca865b035e3f8682f8c629f7b33e47f086a11f793f9e3a1905f19ed3ef67de8cf9104a3f863a28cf4904b17acafe882b24611ede0c6940f0f6e1f0c41293f10da243527e9c0dd05f2318a755c8f701663aaa7e8c74319ed3ef6b478cf69f2b33dc35893289ee70fe44b64e938336064c0184e7d891a12f24b6c96d00e9389659e8ba7277e31c235fc6871c4a1afc33684a920d2003498e86870dde168c7244e258bca5a4471248979d26225c76281d11cf9225e0f488969d2744fc74981d721b13d4e586834315613d3600083149c2b1bac8f280d91c293ab689990f7039e3ab2787cbc3030e30a2763c05707523a3a75bc4d11d6e1bcc0b7867f12020cd4107933120d53ade3999387011a39ca71cce390e263b521dac5712aca10ca01ec5a70d0600f41da4bfd81362ff49974e9781d204ec9d5919d1e5d39ae41581e7296a11f272fc5772dad390e26597be9c7f19042ef861e9c770f6438897209c5f3374a45899e8367495c0d995c899bb122c22a886299af0fb4b8b48db8efa1fb4290849729f61f7211cc6f3047247fa125c8db0496335c0e292d30a3e38f266bce6b0a3e38ea125c24b03b6073c8244481824e12040908f6a91b7236c28f900b203238fa63ecaef0e8a2baa62fd03f22cd306668087451a092fb62e78145026d0dc612894b506e12db6a788b4d9ee6049c08e8e42969721bc50b8b4b023a049c71f81d11c792d2e8168e83167f074474b4a179c5e04740938e4e847705d4841823a877b00641de49fba202144a4f2c6e12c1125d64c9851291b74b4c855401f8e4e317c5a68cd719ba007c66c48cf835e04147b548c9ac0a0f9245ccc7d07c922a602e80631d391abe5628b07078a2bba2f4c4a30d5d15263708bec89cf57dcbbd4473a1ce125c87743858b4616620e6cb292ec21a5459340dd81ba073401282f7070a417c15b828b067211ccbf68ef888e703740e6838520be0adc000828b1ebe0ce400b91d3027202b40558029004a0bdc4ba8ec71df23c1c2bb9099142222ca1c2c1cd01ba00a4012801705ee0e14000833923a63be42bb85a90752236c4ab438581ba417c15bcfd106160c1c44541cd856e0374454905f0616285a06ec385039a037417b84730bc627fc9a14473870a073438a80dd2b46226400083d908e64be4ae988ce88e703741c281cd05165b3474d82f721190f7e44c81950bce27fa1c2c1cd01ba0bdc83841cd81ba5b3400095a3039a0a2c17b8b4b03720e14801917501690e160e682f701ba0a2cb668b4b036e1c4c1c2847307bd0e1615b8385061657ea1c2c2b705ee07344999796856b1bcca8141cd8bd2) (ReplayFast.packedGroup 6 0x1646668b8525221f1c3ce87c510960b8c6c285dd0bf617fc1c38b0500b2333409d80e302ae02444498d8285c72e1402c8ccd01ba28ac37785e505c6313435283b31ad653e41d0971b11fa06047498d79089204ec49c43a181ba28ac1c383af0742353c78c8eb324de35e21d9cb850fbe0e1c1d383af1a9e0eccb6e47df970a5c6c47e81811af24a4409d84db0f7e45bc90e877783e647642c542e38bca1a0c00096cd061a568c4ff968d05c51a9602c877717c22e1466680dd145631340c395110f7e1f4435287370fbe07cc92b916f255e04d409d8d7911fa112c7658625269a1b84276833f13351f7e06e8be1189a54443df921d030e17943418a2b013649a421d8d7902763a5c2c58d4f09aa136c3ef46a581ba01646668be1189a54443df921d030e1ddc2f2868314561a940f9809b24d210ec6bc813b1d2e162c6a784d509b616b43efc8eb224635ac7668fcc8d4b037402c8ccd030e1bbc8b7813b114e35e2337d6cd061a495ca69466d81c64e3415345c3970a00045f08b05028234ac2e18b050002364c22980930e8a363c3368d4f1d7a5b7c0728d6b119645cc26c8d788cdb28ac79945c38aee15c46a796df1ad516ee3a28d8e8b27363c154c7451b25094606e8a970002164a014c251000200a2128c5db0e6616ec3634177af5e4e741f5817700fa09420bbc3eb0552506c03e817728310aa601483eb2f5e4e7403d819d055109461f583b704a116ee01485db0e6e5ebc97a8365139e12b44d480251df245a215bc3eb000100a601486a50cde4e742ed85bb00424dbc15b85a32f5e170c33680f90fbd19b6254866d08a241a43a845c390c2176c39980290b760adc25688751dae170c30448758bb61ccc95a939d004222dc05a48618bb61ccc95a8029273a16ec0108719056e5ebcb0988b710c100a6352866f273a176c2dd802126de1ccc15b87190b465ebc7f780572eda0ee40148375256a1f7c430c6a3259e414a3efc1e11fd63fc47f484570d424e9a352c2b7273a16ec010807b2f5e1a9402b82a88d4b4e742dd82b7004201ec128466faf5e0adc30bc617163e262c6054617a1ea2d3c0718ab68b7716ec9ce8617138239ca30bc6a52f5e4e7415b866f0bea22c430b81812c8a1f7c430908b0d9e4db42ff486199da218442787c9054e0a9406e828318f52186b0586a11a9d1f7e40d881f10961f2499146a58cde0adc2ed85a32f5e4e7461f8c21185e305435284d92116206c42586a12c163132337c617056e176c2d197af273a19bc6238b2b187e30846178c1509b20e2c35289730fbe2e6a352d7af2c8919bebd7861703020adc2ed85a3273a19bcb22861703020adcbd7939d10c24e74bd782b710ea185c0c086a519c22d5c07c8309054e1f1c3ce815901221afc77546a5a73a5ebc2ed85a3056e21d4484861707161a9440f922f0ab62b4a484cd431a3e0e2c67d48758c2e0adc2ed85a32f5e21d46a18b7919f603a4352881f09fa156c57b4875af5e185c15b939d2c8a0604352881f2ab221865b58ced2cfa0a9c3e3879d02b201bc3efc19b00f60aa2352c1810f920a9c15280dd05065302337c8b116fe35d46a584d901d213ec40f87c9054e0a9406e82831929185e15b85db0b465ebc9ce8fb90b7622c430b8b7f1a4a311c6ba8d4b09b203a427d8973103e2f743cf923910c2332230bc5bb0c2e24dc7394617a73a5ebc15b8fb90b7622c41db97af01f259140c68f908b77176c39986c706ca47322cbc0e91f61092e1258e6e885f317c82142b78bb60adc217873325d2098c21c8ebf23a510be256842e856f560c2ed873325d24e7474f85970042098c4e7837510b602d44ec836525ea04e415b95491211165e2cb85bb00ae4a3421b8263095a02d497a8027033d16ee94684388b2f176c39992e88b270be417f8a808b1f1654ad844b98e8a2a22258d2a90afa433c26591408427084c69690fc889b006c98f42eb8d4e01a2110c0852219071635984b880b34df44c4820b20c226240e2867300b20d24ad5844d06ca2ffa0e2c3331312083414980592bfa0cacb2f81c504ae068433f937d0692417c18b80dd057e0bac36c86df0cde11a439c82f504424a1428c85812c42229c2c780f900b613acb228f8f1f3e3e6c4f887df0b750bae02c867f0cea01643518989041641849be425780b20714b2f950500b20a4c84885e505d61afa0e2c989041a0a4c848937d00025b3418688992cfe033451840599312083414990910666016419581c5061a27ccb3f41c5866631a47e082570d4e0ccc634965f01ba068402d81c51ba64c2a0e2c25701ba597c0d0805b066631a498582570d4e0ccc4c4820d05260164195820b2122597c6ed81c50d4a3bc46f3425780b2597c82f82570de61bbc6c181a109d6374a12bc33318d21ce41a48059066626241068293065612c42c982210dc24df41868c6904164244b2f905f0d021994335868304ae16642df80b484af06846c1876509d643347ce82570399164e1998989041a0a4c02c832b26fa0d2438a82f5250a0ccc4c4829318d22574334873889630d2419982930c2e278202cc0590bd61c4c149937d09623eec37544b189620a4c848887489630164634898904160a4c848965f26fa0d24199905f01ba19ac33891370e721bbc05a87651e8e06844bc805b096113ae5da9607031a2e6a258c6ef0342)) (q (ReplayFast.packedGroup 6 0xec4339063029e096495880251272006428c80bb0966439c031809521d2594c1f591cb22fd025692d8fa50076219c831814f2562030c016801900560d74871815d1b4e434412e8fa301290de61bc837a8d73049c73b467184c64b421bdcfa5127a2494b6696450d4e43c21bcc00b21ca015412c90f1027219c41bc837b2a3647ea338c05506ba0c6a2fbc8b712090f1e20890f084b343c400590e52d62539a0ecc0bb2d32025a005c00b07d6101403e8e7680173cac22d83870966002c0ec83c706ba09621e3c9391cee116c2fb8211078e1da440988628bef0d7487189391cee017422d80bb0102218c407880d0ffe17dc13f82470ed61e4c0b0815d21de5bdc80d90632b1a43a22fbc363127202ec04084b31bae26a42fb90f304b61dac3c9816102ba43bc80d90630b7e4a122fbca0d0d7217540144259a1c6022c046808f2d16418c868847f063225aa0ecc00b1cee3d5486b403f88b61d8c4008811100a566410a90f321a219c477090e880173cac8e980170032012402390931f4a43c42fb807d03b2116c01f89390016096487387e9084a0e6427a90ec84b3116c05d82588017116c01f83c306d6002c1ca86150fca28343f690ef2d7a148428c89738226406a49cc491091e43cc50690ee8fd7116c3f5420f827243c204ac081041e19c410890f3012a096c93c4909a1da242408f49178b9e43b2484c12710ce3e94149878091fb01e487648cb8a325af2453c5192b1d071624881c491275b0487448758d6643c2436c1271f49103620690f090c339dc87383ff21e11f7e20590f08e97104c87846a59392418a2ddd2ad042a19c486845938a5a406a263d7a1209d128e6e48738855f130c157445d81ba01a4a4143b384ea062417f81af20da42921d0c70b0e2215fa1a0cf9d1c6e07247d7431b93d221b2171d56f0f7e48743e88f2f23ce3eaa113d53f26ed05fe2c98a2b02fe089c66682e32902560425189f885c705fc2c9831b05c62d4218dc227199a0a340bf901302fe089c666800114560d2c1d08592855349943a5422782fe0cec113868f0552363c18d8c4d068254a218dc17f044e1a3c377833b063605fc113868f0dde0ecc73d8d4e87672e141718c9905f25d621d0c4c72901089e1138d7902fe36141718c99170a04ec1d08d4f09b2364c94787d510321d146c789431a56422c0728b0487430dcc0bf422782fe1a1419d82272c42353a113c227189a05fc342833b0569089e0bf8a2b0b26089c1718c991a5636142788289031a16ea18dd5031af10bee13a93c5030e281a0bfc17f05f63614a5b82e31932313414183a1199a117469585bb076635e4b88831a87672f845c2817f189a0b8c64c845d1a56024c1d08ccd02760eca22ec3a1199a05fc17d8d85296e0b8c64c8c4d05062e143ef8d7902761a9422e8b848fbf0e84666817f189a0b8c64c929f06351a969c682a4874305fc17d8d85296e0b8c64c8c4d06660e8469585ab2616068417c85c3862a37421d0c33302fe0bec6c294b705c6326462682830b761bc42d483a08b77114c6a78f191d7a0a949b687c70b1317fc224c81d2ffd0ece0aa8b0482b31e740ac42fb876635e4377817f189a2e141718c99160a038c17d84490b561a344b79567199911265c282e3193205fc6268b0501c60ecc6bc8be11a56024c0aa813b199a0ccc6c987451b1e1a1c46f80f9014207821d9c17f189a2e145f082e319320eccaa5929f026a34ac9ef8b0487671bbc2d1868112de33340bf8c4d05c6326418dcd6b160a2e1417d89690f7e1f2cb9f83431b2505fe37983390b8636141d98d79160a00040bf8d6b0b863614bfb8d4f09b22f845c283391cca34ac0498d9301ca0c6c09a81570f32206427d8745070e551c6c7431b800205fc6b585c31b0a5fdc6a78b8501ca2f8419c831b1cca34ac049828d0ae228ac7b383310892028472689d503c226641ea913a88930d2c2e089c4863700040bf8d6b0b863614bfb8d4f05c632646c983390de62e146668b0501ca0ecc18d8d7887671a04a81431b8276419c91c417f9b260ce400086f3170a0b8c64c85190e2e0ecc666828906862c1417f93730f9a1f4c40b928f0636233409a813b03e6353c6bc857709be58848179681288a0a3c8f2817e87670a341d9953512aa00041468d9306721bcc3a28d8f2f863adcbfd43b385c63264582810505ee14645c285930766353ca8780e5273623321d9c001122e170c6c243a19202164a171cb8505c634ac1d084490f8e1e741d993bf17c10e865c283a1189a11760718b0488930ecc5f08059199a0e84626828501ba4fc21d9c59300b233341d08c4d170a037458280e3252e1f1c3ce8153026a04ec6bc96fb1a9e3ce4aa58d6a8743364c2dd83a1061a000451596e1069a131c08843a1ab465b346c9830d0672000451587451b1e490c2e18d8520e24b9c1ae94d285c7050402c8ccd170a0ecc6bc813b189a0b8c6c280dd031a45bc0f983a087670ecc19d8a2b044e00f436c88a6876701646668c4d050a0b8c6c28b8501ba52dc94887bf0fa20e840f9845d22de0c6c09a813b067e35e42d3844b1d964d3437086e909da266a1d0c68300b2333406e83a11af25bd4b8a9269089604d43d786e70dbe19e493f833f2a020bd21d0c059199a037494887bf243a1a0c5c2813b24fe0e8433d843b0b121cf46c943a181ba) (q (ReplayFast.packedGroup 6 0xde04c841b2db614148dd95e70e22127c02a91ad09a63c1c10788c0806700dc795803306ea00fc8768005081e57943ae881302b6114c22b90e9011e12948e281c52d3a13142ddc87521e5131687886b721ae098c05a41c5891e124487790f30b7a46c41f4415b800a00fc876840f2bca1d7440980b7096e124424590f321d2023c2dd893921ad00de01f90ed000a5954875815b1cee02fc207827f10224a0c01b909325424eea0adc41f24e502661ba803f21da001406180cb019a406c831815b01323cac0e284c502121e14409827f097f01fc73b427facaa43acb7c803f21da02fc207896a838b107c878871b29cd0266065901b019a418c0ad808300be00941ba803f21da00146eb809907d6107c20d8e7721d602dcaf287550efa5e2c9c790ef0a3212ac0fd80b521e6091c98940998196406c066906302b6030c01f90ed000a131408487830eb649cc73b874b2bc900fe6eb827f12ca00fc04c90e500aa142c1ba96db10f655ac06785ab0d1a1214b4485e310a9026611a803f04fe4a6c73b8863091e122c877962f21d100fe04c929b1cee25947958033016e09fc00283eb0842107403a90eb21e243943ae92830c7a204c01f81c5097e435c87986b129bd02664b28f2b04fe4a6c73b800504221764875809907d61074956845b21c9026604c90e90bb243ac13f929b1cee20acb17833b0ad643bc07c848f10c6439402a887b03324c2204cc5d921d6084494d8e7712ca3cac01983c70131259611a96f90b56494413f84b312ca15dc2b5850b2e712596b7c85ab24a2259407c427fa53639dc873827f0bb243ac8bf848d017e218c872850b1316114c25b88051021262e43190e5017e001474f956b1e560ddcaf290e90eba115cb5f427fa1ce08d42bb80f930920fac94d8e77091a02fc43190e500aa43c44028811096e12f435b84530d621acc86b83bf21e6098c161827e90c7001431e95792596218a4bcd1b71ced25ae229846b11252426868918921ad24168758e77081e45fc29890ec91d346dc87548b78ba243ba45ad5e5016e47f23b5ce77000a1daa44dc4571e5521b63f6877d0792003c084480f8a321262405cdd9271d201673b800525061daeaf28f2b27761c6e95081c68d735dc4b5e463d88a6116cb7c8f2a8c674b1c87845b19a1a43c22b0d1d12035131628c851d07c212ac87743fb800a55e43ae88130eb6209c2b18cdd0a320fea24cc51f26ea406a23dd29b1ced111e223964915fd111e31e8ee887f720ac874437b939a1592129c3fd03f109361fd90f084930ff428f81f9a5ca579208fd7a315d900160fc8e7706f6047c87681271f4a032c002937500170004bae400583f239dc1bd811f21da049c7d2925b0196001487584c5049a002c045834f0289002e12990d703f239dc1bd811f000a43ac262824d13aa434412485d121de43b40938fa526ea146492d800b1e5602dc02e8dd720c6552c45a90e911364542126c00521d6174487784cb04a6435c0fc8e7706f6047c87681271f4a4dd428c925b0196002c79580b700ba438cb9494f511d209342234253800a43ac26584c513b20d7400290eb0ba243bc0fc8e7706f6047c87681271f4a4dd428c925b0196002c79580b700ba438cb9494f511d2094c223c909026e471483188b521d10dee00282358bb243aa0fcc00521d610b403e90ed000a43ac8db90e525363e9427a85d121de0fac21190f121ce146caca87f3104e1c6c2b0409581f203d4068850e8017001487592651cee1764876811f024e3e94b7c84cb01290016002800b24ca39da005c00b000a17542d590ed2df221b2005c00b21ce123400284b31bae0d8c73b917f017e08d492880a10fb63e94229801900a2046425b90e5203620441b581f8846b375c0028363046e47c411a8e9086c74bcc854927680170014932800a812b013400091fa8017001404a8fa52df249443488e77001612cc6eb836308da47c21b1d2510b625be204ace770016439420280bf0232049c80d90ed0a62044caeb802d20c643c404a93212baa48dc87790e921e6160c22a899f2916071204ace770232406c09390ed0a62045c00590e502260254002808907ae314c12cc9bd27750256aeb9063105647a487484ab21de160c717400b800a375c1ba800b1f4a0464093901b21da14c420e880b022e575c2a4882b1e2e43bc83185a121d2160c87886a708221c9467d400badf2494423c847a800b001480d825900164394795809521da047c08e8e771f4a49cc87883eb083e0d8c1bcc35d21c50d8e873851f027224e402f80bb010205841b190ef141a43cc30a96c30fe212621b1d0e7017602041b1961f21d2115cb2b4363a1e61854359869c812b375c00590e504b2001480d80791cee04647d2850b00aa0d8c2ea8e4901ee4c2430382312de5001612c809525de39dc1bd8005096645fc87393751f4a3cacaeb9063029e044c01289390076045c87886a706f243a433886150c66111c684437b87d60014873809526ea3e9479595d720c6053c12c8113004a24e401d811721e21a9c1bc90e90ce21854319872b02fd0de622b8e5d0c8e0762002c09526ea3e9479595d720c6053c08980c300164394002841d083e1ae487640058eda20ac877800521d1025600590e506f24ac492d80191f4a025429890ed024e0976b548e76812b3cac1bc925b1f4a) (ReplayFast.packedGroup 6 0x94e1f580330a6224148a3804b077108fe1f5882b0a321294231846b21d63cac05d848f046e406c03f8904846f02040198fa5000a03140b19085048e418207fce7703f60fac415851900663e9401a800520c603fc229846308d643ac4828f2b0176406c0a7880b012d03fe456882b0bd6471474580ff076e1ccc47a41fb87d620acb1790ed081e43ac8da85952a9504fe0198fa5029e031c3aa87570f161d840fd813e841f00cc7d29063029e39dc05b800521ca283c3bc815b21d507ee0198fa5029e057c0ae90ef21c6129c4ea89bd121107e61bb804b085221f20fac581236907160628521058e1f7205cc49d011e17648308247017205940b190e32036034c0a2834f256102e68768081093a023c01981c5016e02e473b90d71c2627644de90f321c61cfc2dc90e506ee46d423192c12b0a5e1a0e2c51b092e018c3b794650fe21604aca91b521c9047e0198fa5029e047c0adc5d921d9047e0198fa5018e125c002851b0f1a16048da90e52b2a50c48ef403980725aac01c837521d600cc7d280051cee00d405f811f07c21224878814d88225a6c07e411fa1d639dc05f80331f4a00d400283eb00ea43c43ae8139102603f42448491016a43cc13193ba81fb04e425e86b70d66435c11f90f2807f173c87740398072439487585cf21de123c01f8e7701a3109403e403f800a1014abc80bf01321d748748813011e575425e803f21e1032612f93ba813355e49658cdc807f1acc8d890f28073439487680331f4a13d4002889f21e2473457096130d7a51bc56d403788720fea019c03321ca026480d80cb006e43ac31e80391d4a39dc0ad80c88073485c9ba4037806e439c019803f1bae127c01c80d10b52485c28786e10dd2448405283eb0ed5034604c901b019600cc872803f21da3a9473b840901a100e601b90e7093e026480d80cb0066375c01c80fd07c247b490b85371d4a43c409c811e81fb00fc019803721ce0dfc3cd801d0132158201cc7570fce00dc873803321ca00fc1f584230996134473b96f921e2473401c8f2b01fa0da41be83d321d211648fc839481fb00dc87390f10272108c04c901b0196375c07e86e90dc6047e7db81c681fb00dc87390f10272026480d849f26ea4b3c92d853d069a0bb204cc03f21da001404c80cd20c603f494d811f21d61dac3aa877d2f1622da08fd29b1cee02640669063006e439c01990e5000a375c431957909221d54879877d03f614649c740fd8066439401f90ed080e43c204cc03321ca00fc876809907d610249398e76813300cc872803f1bae026487785d10b9643ac31e929b1cee056c4318f2b09224944b7c90f3240608dc4d29441088a223204cc09920c600fc87680050a3a5e2c3c2878310521d6c2b184f108f6034600295e5019343747954099806600fc3b287811f8e03e407b80531bd500de01990e5007e43b400283ef006e13c42d4850f01a2026480d851f2bd2208c3f6877d11b6563c9c790ef0d4a43a204cc0370b5200cc01f850f01a2485c0894037813200dc79592510192406c06592032881032604c803f21da00cc87283ef0786147c064865b09965132064c03f21da147c0808099006e3cac9288691078600cc87280051bae151c2de833b0eca470483186b921d500de04c803f21da00cc87283ef078600dc87584cb0192406c28f88d50cb5026601f90ed000a5be4795809921d203f480d8ea51cee047c12940fd813243a4b7c8f2b0066439401f90ed07de001428f81f908f50266b7c8f2b006e43ac1e180c9203602642e88472819300dc875803f21da00cc87283ef000a3a9473b95e50eaa1fb4aca88b6813300fc876803321ca0fbc002851f21b61fcc3c1882710724e3c2b39063004203344e4926d21de058c2db85812c26195c0a64037807e43b401990e507de123431e80bb10c612dc73b881110921fc4ac9901a806700fc876800500aa00ccbc6850d0b56168c795809921ce03f401b90e9236a1634bb690eb21de11cc87980bb0a361d948e89063122a406c84780c910da5aec4068699097903f604c90e7007e43b41fa83fd12f243aa04cc0330b56143439b873300aa0dd404c83bf2aaa5424878813901f900de23d849300665e34795803f21da0014af282530eba146c40990ef038a17248754033807e43b4002803321ce00dc87596551e5607d4874820f1cee203c129420f806e23a20fac03721d600cc873803f21da46dc73b83fd007e00dc87591b71cee0ddc231808f2caa3cac01990e700aa43b400295e50eaa1d6c3be882703ea13c41df8fb901fa032c066901b20c6147c9c740fd933a03f20fac03f21da0014af485632036047e28c9374806f00cc873803f21da00141fa803710224a0c08f90e903ea3cacaf2847a83eb11acb7c40378066439c01b9849007e43b41fa848d09664a6c73b80bf096e114c21b956a838b02fc13f889b096d047e01f90ed07ea1fc4407958e806f439c01f90ed07ea123401b8377111243a474f8f2b0176115c25b8811023e1fc44534037806e047e27890e7007e43b41fa848d000a126432d85630e560ea441190f10fda047c1e740378a0a13c4873803f21da0fd424680050a32158c41187fd0fda2044ac790e9227616f425395b103ea114c79580bb096d00ce02a825d013200fc01990eb2bce106c49e96db0a0a00dc26796230b61)))) (q (q (ReplayFast.packedGroup 6 0x3e946eb90eb000e053c83180d3203603b407790ef1e1a272a077c0bb091e147411b40ed86fa129441591ed01da2724bc2814681db22b4415808f0056006406c8eae807743b401990e7007643940fc90eb07ea03b201dd0e721da03bc07e901b07de00ec87840fda1da00cc7d2800523960064025811321ca45b4b4a40efa1ce43b40198fa5000a0fac07681f921ca43c427a803b20361744877851b2b2a1fbc3f99255104e05a42b290630d4e219a01dd0e706d600cc7d284f500c600ec0408005018a147c07e90ef023e27f41e680a70c2a54b4077874f134a1dfc3c2828721a21f9c4148167072e40042b2411f89ea5c1207ed59723d65652076d0e721da00cc7d290eb000e02ec0a7906301a603ae80d851f091a00cc7d280051bae03ac87785951e8e27242e58149048e00b400495b102c24c2c19290e281d7147c246816311b6071441187430acd034eac680d311ba176a01bce77016e0032007cdd708ca003c21190f11cee02f486b822f1cc5003e23291c5261a19fca81833b0141003687690e900663e9473b8035000a003c875840f091e01d4b4e87550fda03ac00690e509ea565401b90e681d743a425485ba801b43b400790eb1cee103c247800500663e9401a80750eba204c25b8453001a160473b90ed21d6103c0198fa5000a00d403a87550eba204c41a848f2d3a03ac873851b0e8a16d2075c0fd21e1003e87680331f4a39dc002800f0996118cb0690e50173102404bc4f5156d003e73b8033012e46d4960800f22ee4eec0e3841b045e439c79580b9023e418a04bd0ed00663e9401a800521ca557c20484f500ea1d543ad87ed104e56542b1856921ce14641be92a309a243c4b09865d2f99003e268867f225e0edc30281c6800f094c9dd825300663e9404b80c52036003c0ec80eb0422001c1f5917f120a0dd49fd83e0800f094c73b800f01da015c0198fa5012e031c831808b018a406c00380c321d602ec01d8005116a57942298457250643a41bb8a090b1e05bc87790d1091e19c41ae90f321c6059411040ed801e5ac40ec821701d739dc0198fa5012e031480d80c3000a21744828112812f00cc7d2803b000a43ac007813d21da025c0c282531cee57943ab925501d60a7407684f110ba084445a845303b2085c02b92ff0c0a097486b82152572434212ec6812ac5085e10880911d22500c10b4253ad62003a0c2c3f501fe439a04bc13d21da003c87580331f4a00ec00290e908ae061473b96af00663e9401d90eb21d2115c05d80970ed2204cb604185881e22d209ed0eb00663e9401d8005030a39dc09e90e908ae0f1c45a413d830a39dc00790eb017600cc7d2803b012200140fd825f21ce45fc7b988b510ba1d543ab845304221df43c5925501da13c42e790ef0fba406c08995d70056231c06b906302be04f409b831704a5061603c800fa1d600cc7d2803b000a43945078f151cee1d8c3f8877b001e0fb420090e721da0d3c13f80ed09e200e2007d0eb21ca3c543b1877b0fe200145078e7700663e9401d825d21da003c27884f304fe03ac0c290e7069e00e20c2cf150ec61fa43f8875f08b6020403182c706d65af488b83950e921c140c2863b050e26da13fc0331f4a0314063901b20c624c4aeb88cb21cd003e78a87630ef602ec01d87eb001e03b212ecf150ec61dec05d84f523be003c3f541d9a1d602ec0198fa50076001412e90ed03b2439420084f51e2a1fac3b1800f2da9076612e90ed0d6243ac0198fa5007609fc8748457091610340ec427f84fe0dd412e90ed0d6243ac0198fa50076001407f837f21de123c0ec969d08a639dc8e2804b083e21a21bfc27f01fe0dd41b496ab1ced0da604780331f4a00ec00295e5116a114c8e2858f0b0204fc831427f84ba00cc7d2803b21d6439c24690ed0d620014b4e96b11ced097635890eb00663e9401d825d04fe0d3c87382c700f24392163c48d058d0d3e05d80331f4a00ec00284250a5614c4877901b047e03143bf876124aa3c5404b80ed21ca114c278804b251109fe12e86b121d602ec0198fa5007609fc8738425105643a422b848b012e1da440984ba84ff1ac487580331f4a00ec246827f21ca0b1e22d83ed03b109fe03c825d8d6243ac05d80331f4a00ec0028e77141e439412e95e5116a1d7422b881321d207ec12f8e7d21cd097e20e882a84bb43ac1e38e76847f00cc7d280050a3214c4b34901a83f70ddc28c808f000a02040fd83eb083a10ac21390e71cee22a487590f1017e579424688050eaa20443f683c9079e003c30a823f0952406c29690ef04ba4b3a0fdc51900663e9400281fb01fe58bc29890ef2036058ca9687830eb6579403c8e7683f708d40fd84be84a75db431041fb8a320ddc87381fb017600140198fa5007601d43ae8813091a1d543f683c9001e08fc80d852d21de018c040808f04a612a405a825d9c1e091c3c990e284a7439c2468519000a00cc7d2803b017601d43aa87ed079e1854878423f800a248c3c1848d011e00cc7d2938f2ca21f7483190e321de3d1c2c789b104c2114c87992ed21ad07ee25990e707ea23f48bf40ff87d603fc0fd84be81ff0fac877823f00fe03fa11fc3eb06ee12948f688ad105600cc6eb823f238a5e7c2c085910bd6385412990eb22ee506c1e842538a3200cc7d280050966123c129883f2035) (q (ReplayFast.packedGroup 6 0xcc7d2803500ba001c8748087000a545c1ae90e304b61a7435884b527f6089410888651e55003601c8e7721e200ec875800d20365954795800f0826056a007c0331f4a031401c8e77000a57943aa877d0212058c45b400d806e46ecaf3849f21e204e41ba80391cee1db4006800f268a01040218e132775010e87190ef21e6501439f85e308d234440348d04808300dc24f90f1027200e412c403ba1e200cc7d280391cee00d401b800721d2001424580bf029900e601b96ab007643b401c90eb000e43a40198fa521ca010c1b6840108aa13d41c987e50fc65bda01dc0d1006d00e60768037806e43ac01c90e7000e43a46eb803b00823cac05d84572cb20fdc8784041a5e60d8c23c9602807700dc875800721d2439c2498e7722fe010201bc0370bb217442eb90ef0076001c87480331f4a001408b92b110ce451c3d480d520c644d42c190e08077176401b8dd7007600ccb6685d91eea175c7d2914716bd00e601c8519006e375c08b803b8a9200ea020c00721d200cc7d28005006a02fc04c807521ca1d7440984b708a600fe22b80d8807700cc79f90ed000e3e9400281172bae4df491a96cd20c623b4b2297f5299604ecbf240398a3200dc00390e900663e9400281132bae006406b80d50b9e418c89a90ef0b4217648e9858322fe2aec52a8577150500de873901b007200ec01b800721d2439c01f958f00821dfc3ff90950b020114877858320c60facb5b8146808b439c00390e9006e00fcac785d10b9e43ac1fa90ec8083001c87490e7203600dc01f958f07d60dbc249803b00663e940628063010e0014085938f2ca20afc83190e300f6424c020843f10021d340b38f2121a100fe00390e906de124c3f787ff087d00ee80d90e7000e43a40198fa5000a39dc01a803b10c200fcac7403ba036439c01cc52121de147c48b403780663e9480d80c5000e43a48738493000a114c01b90eb0076439422c8f2b25e6231401c88b6807f1fcc3fa87830eba028ca96403ba03600dc87590e700763cac2e890ef02c600fc73b807921da147c0198fa5000e43a4002952d0f0a1fd4126958e807f001c87480050bb20924876403b806e5954875403788a6001c874845708aa3cac74f90e4801f104c1ff90ed21ce003629895e6800f00342ec808f21d6001c87384a5016a001404790eb007600dc00390e7094a575401f901b001e439473b9579250602fc02e93bb127209844ec90e323aa434201fc11701924b3a003c005001e439401b8e772af21d7440987550fda4a0c05f805d0076001c795800d222e011480d81132bae0064831808300a2057c01f4051891a003c872808f0ede091c05a84a921e6088434c824f21a2335c86b845326690116006803b008a001400790e5006e39dcabc87550efa1f7401f404580663e9406180c512e500ee00790e5000a00ec3aa9579006e39da01dc519001e439400687ed0efa5af4873852b047e43ba01bc00724ca3caa003c00f21ca00340038519006e00ec873842d21d602ec22d96bd091a0fb48e4403b806e03440064037800e024400790e5001a001473b80b7006e14ac877823f0f061d6c31940379cee146400790e5001a00cc7d2800521ce23144b687550fda1df486d80a708e654b42c94007806600340078fa5006e418c0a78007085a083a01bc037001a575c80d85cf21de058c0198fa5018a017c040800f21ca001487580bb0076123c87384a5105641841f58425048e494c3b5403b87da123401cc7dd0a421e143fa90da801f00340198fa5000a003c79581fb04be439c01b90eb000e02ec0a7906300f239dc8bf896d0eaa575c80d88db007d00de2ec800c801f014423592f0801b003c01b8f2b001a011401d90ef21da00cc7d2800525e21194235960d21d6439420084f500ee158c28c803880ef00cc7d288230efa565c03b400f806e3cac0068045007643bc87680331f4a439c28d92f108a6119423590eb21ca5af4b2d9588801b00ec87780371e5643b421d8e77001a034c05e90eb21ae1194007822f21ce0ff428d80331f4a0014b2a802121ca13d41bd959480ef01dc80d403b81d600dc795803b08de11b46eb91f0807700cc7d280371e5603ac23590e508ca43ac229803b20c6031c3ed80331f4a43b427a804308020014022804f1cee424cabc87570fce49541cc818d1e2103ae01b8f2b014200cc7d280eb21ca010c01d9063018e020c01b8f2b21da001410880fd008a013c73b909300ba10247a3824703fe43440b381f70f5a4a0c3a6957900ea0dac875800f21cd03f601b80efa5e23caa075c03701b33a7c795403b806e3cac0478033007643bc2538595016a27240a4802b00320364a9a92f10fb6404c23781fd066e26c413088f3048100ee01b8f2b087600ec87580d30b5e4bcc23685da81a739dc05f800c807700dc795843b1bae119401d90ef25e6028473b800d017a435c342834680771654ac34037a1da023c0198fa5000a00ec73b80b701a6439c1fe95e5006e418c0a78779027e001c0fa90e4806f00ec21d803721de174421d803b006e43bc73b90ed01a6439c1fe80b721d6563407540d3887600ec01b90ef1e8e129c73b90ed011e0df406990630b2a051c0a4801904161fda069c37d016e00cc7d2814f0ef20da407f90e4807700ec06980ed884601f2069c03b2d56129404890ed0066) (ReplayFast.packedGroup 6 0x2bfc5708391014202a47ad82ad1e4902a60ea81eb1e364a3470640678672037417b8955226a275c946924f0152381c16280668193005417b92a90e565c74392870b04a200042298a8714fe29ec1e2838b0c9a02847ae94b51eb5031600a82f703020be40c480c50e4a1b7c9e48a852a762a22062c0bf002a0bdc54588b30002255457f86e7051e0a4430640bb817e005417c8b0d002a0bdc39580011519028e00a80a281335914b6c4015802a4aa404c80dd11e254e204cc015255200042b883390de6037417b830b05fe258c04c80bb12aa1ba4371828f129251147eb80d881770054000857101ba026419c82f7251a493c05480d1213102a606e925a81330ce406e82f705720af4148928d2562390200ac0dd05ee02a400a80bf018a0ce417f80992a6a0ae415e86e30dce4a34927863127764cc44b182630c71026605480bb017e037417f80c918f60264062833905ee5c3cc2480d301b24a3402993bb01ee21e41ae854b01ba3e8c62e85d50b9e48acb0a8c8e81b3412c98440d381ba0bdc5aa409981920bdc06e80c52fd2000405f80a901760bfcbba8c7b01ca026496c82c3006632543298ff12536426204cc0a9017602fc06e82ff190e032463d88cd103e1e7c07280c5194200040698ea90131034e06e8e248193031417b80dd2fd2000419c80150aee030c079929b0192188c69f8955249e03460ea81eb10ad032617b83390002030c2bb81230256393c09c8a1303aa3f5c0da8e3c818f15dcbfc80f31fae00bc0c897ee818b0bfc05f80a901ba54da00ac2ff0152037400a88f12a6d005617b83390002031406180150246031406380010aee02a417b929b0c46590c76040c78b5200042bb82f722d6546494d8622818b005408d80a900020bfc05d80dd017e05fc6438ca118f6233440d881f10961e7c06292f5013103165d390a51c4a432464a40bf81ba350200ac0dd1a8202a417f80dd0e2e0ce400082f72fd2229400a9775226202ec0bf8d49190e328463d84d701ca233440a88210a4e149405f85af0b66323c2d1961501ee014c8254015802a030e82688fe802b15dc0798fd7253600bc4ab97ef02e6005205fcf7f0c323daa05dc2ff01ba0c2c59e40a981ba0bdc395800105fe02a41828b1c81731d1464440a981ba0bdcb8e872b00020bfc05b8933015203e41828bf717e219341e280731fca232471b40b781ca038c5f740a9800203745f540a78e8a30e2051c0dd11e22a2c17c8aa081331d140194097905a1f548f740918bca5b440c9819b2d06113c018408b866607f41a5832e80ef1bc490b957709ba44a41cf9039201d01d60d7800480d7037403188f11515018e2d586890dda3924919405fac62426a028c8fb21a65d1402b9288808b23ec021c41d2e89010608280a8807f14d4a1a403b83122e5a01cca6d030e2a1201ac5ab0041003601c800d01ba001439196eb0d4e05fc30c888f006a3ee437781d71d3a00ec6a8961280771c540b8826f23c900e601c800d006a4eec44784c100763db41ae9728807700e400680352776223c01d801b005e0f0418d93fb04c24b3a01dc88f001a1304b758fb90076066c2f38f928077037400696eb111e3ee41ef8723033e014c90392151f9d00e6006803500d64eea006cfb9006a14641f5816d001a184c1ec9423057e0374454803901160234044808f02723d44753911f22b2454c83d80b70796124c3f987f10f06043481e82e522960574b5c40398dde00342f18fb902da508c01a94f911a652a2006cfb91fb64cec055816d1aa2492c9a0800d1d461822006cfb91fb6037499d80ab07be05b492b93410e46180c2f3804f00a6066c903803900761a9c0bf8647001a31445848be501ce07847d982151f6900ee06e8fcf110a291201cd5010d8100de51f8002806b4a347dc4033993a0bfc584400fab3a604a006c6471aa5001e7418b3f1db100160028453001e439401b800d083643ac003803f21d1001600280391cee00341f580331f4a00d401b800f21ca106c87580bf00ea1d7440980071125003e00683eb0072003c3ab876a801f00cc7d2800f21da13d401c8e77000e43a41b6800d006a0fac87881e321261f9c1c9845308b24dbc795400f801a00e473b8037000e43a40028421083a43ac04c90e4801b00e473b800d21ca1f7c01d90ef001e003487280391cee00dc0028041047e1e0c3ad957904690106007800d21ca00cc7d2800521da45b404b403b801e003487280391cee00dc0198fa5000a14ac29990ed0a2602e2007c03b21d6010400788b68083003487280390fbe39da007c0390ed6196c00390e9092a003c00690e506da00143aa87e3087a16cc562400f806e003c1f0801d001a439400390e908a61164077403b800e43a400690e5007239dc0028098801f003487280391cee00dc00390e9000a127c04c90ea801b00dc1ba800d0a320f8425590ef2bce43ac9f694b5007239dc00390e9000a375c00795d7022e152483185a10b0643c42088aba801f00dc25590ef00721464af390eb0912184c80d803b001e4eea01dc163007239dc05f90f300ba001c874808700663e9400290d1044209549418773256e545c41e87ff0d3e1a6c2d984b50881003e01b84ab21de406c0b180391cee02fc879805d000e43a4043800f25065b0c1bc400f806e12ac877901b02c600e473b80bf0c26))) (q (ReplayFast.packedGroup 6 0x4a61d48128844b0dcc25742218de239ea10bc02927c104f606a813c842b17bc910420f8d5656f20ffc711202107ee1f5914283f30cf4bfc41f7833a44aa0fac5eb0cc507ae145894882fb19fc0be41d987d6340a062c313018907562f186ef0d1e0f0408d879111560a4c560418585160bb4177816d030a567a0e9c9a31a190726136943f24921a3caae805083573d8c076806180c20374632800105f2303a030c1c917660004607806120be31949e281ab194e0ccc03086ed1832074c0e48bb30002303c3e391a719b61e7467389b516a5074e60c81ab1eae329a0e4c1ab194e000460c89951f2906ae0d58001181d06ae03081ab20be31920d5c29d183234141a181d30f7e4a440c081ab0f9a1f4c95781f3255607220d5c1d30f7e4a440c08d0506861c0c1428c19059a06ac0c38b691765074e68283430f96074c32d973f1579074e9548060839338645d941c78e8a14a20e2cfdb0f624aaa075c83b01d506d632c981083630fac32680732a2a3a120cdc39d11f502460488842830b0a3419a86f306560b94174947112f905dea1f89de82e309d40c3929d27e105a644c95a305160c34b6686f31d36264c0b6854882cf0e3432c818d26a238420b2c7cb1089057e33f86a12d262d9c360415b831a2e1a0a6c94b1c2105266d68dfb07e637d20a3d64500d22462058d17d0c41018eb3080b11ec2018c54540b1829229fc5468a7d01da2a140a38a8701622a040a68a7b25ea00e40d08a610142291c3208ba8829b442496b960a82932a340a68a7d02b6591c0a491b309a23b0494d97bc82bb1a84412414d8b5a1bc4445814c82b729ec546845301da16a454281471ec22a1c54586ff0bbe582c31f887f108a2a043f083c51846187c0d78a76829b027448041498e46591a0a3cf6115161c2c9cb905f037502c65428f6115161c8c53d960b109a207440488450fc21f2c31f86ff0bbe29fc1c886ed111624f42b982f7246a29dc55c81af14f2187c19997c31f2a291c0588a6107ea118209fc05900d102561d485a9114615dc0298094827b0b5c08a412d8c2e2c9c1e2963c8257185c4374123a6e6196a08fc0532bfd046ea98860a821b072c706410b9e4a3cc40e48e1c8213042492487a082131e848dd83810c1d03b6076923301da16ac89240ff8bae172c0bb86c281fb2b4caef8a5c81db03b434386c1111e39ca076c6bf01d903be09d82e281db1794343953f111e0c8c35180b481d754cc096404f809a013c77740d98dde4f4a007c00f0009034ea2f8bdf030e3122068c4eb1ba100e668a8038819327e4bc440bf89d642fa05dce730cf102a639886dd066101ae22585a7166e1a242d3833700d63c1cb63969f04fa02a411e81fd134a130c36140a981521a242d383370e723c1cb63969f00d602ec0fe822b055d02ee13e86dd066e5a7c344979b13624a4a054c06b066e1a242d3859508861ce419b86dd145e2754198406b8b4e1674194406781264c9c097403381ba0bdc00a80bf00662a84954872b239a5c74392870b15462a5c548854b152a1b8436f86f5153a0f140338523240a1d142d785b310362a7c54c87f910a201ac54d863f0bbe105c0e9861e80d7168c2cc8687220e23d2033c387071e0e2c54d9687152500ce05f801505ee00cc52e92a90e564734b8e87250e16297c5298a4d0a96294437086f514b20f14033806b14ae0e3c29185af0b66441c52a406b802a02fc0198a5d05ee1c9436f80672d0e0e1c054872b149a1c2c52c92a914a60f1437a971d14a247342a58a5f0e8a148c52d85b30582112c52a4067802a00cc17b80bf14ba1cac52687250e1629649548a53078a1bd436f86e12e3a29448e6854b14be293ca12838b10361d14291884b14b616bc2d9960b14aa019c52b4033802a0bdc01980bb25521cac8e6971d0e4a1c2c2a586e10dbe1bd40358ab5159e2b545648ac7019203441c390691435034600a8ab5078a2b1c3a2852315a216bc2d98687159623d41c240c9959a18fc0d8406b817616ac4a880bb05ee1c9436f91cd0a965c749548015019201ac14180d100c629c456f8aeb144206040c797e715f9034605d80c9002a01ac17b971d01f21c948e6854b0e161cac954981b01a21d1458340d1b03226841e28645050603a43288a211fca0604a5a87452c322c02035c015151a01ac25c40c981760bdc062c72b000102ee01980bf002a2b4c0a080a2806700cc06280bf002a0bdc96c8b090e8a02ea062c03305ee4b6401980a905ee1c9437a86e1239a152c385971d0e564aa400a8c7d0192174c2e680c515c62c02062c45303ce26841db84d3093a166406285b301a20f143a2866722f1034656e8afb07163dc48c340c9802a114c4d08c7d076e03240688b0315fa199c57a83c51ee2168c7a5917a81a3032456f8b030cce2c2c1e2963a8193114c25a981d2fbe3dc48c040c595ca2bcc56c8af50ca22bc2054c2f70e4a1b7c38591cd0e564aa400a83572c4a1a3c05d807b26722cbc2d185d30b8e268476182f929e500ce22980bf002a0bdc0198a7325521cac8e6971d0e4a1c2c53a8a6914ca152c53386e10dbe1bd45379425078a0e2c40d85230e8a212c2d785b314e2582c5358a6d00cf168c34388f50b3100ce04980bb0e8a031405d874508a602fc00a80dd05f2032454588b300660ce400080670dd20a3cbb480d32fb6) (q (ReplayFast.packedGroup 6 0x2ba45648ae700121904a648ed114d10ca67dc80ed063631f48e692351fb60c4c0a68cb501f20c6c1b2811704b74a345a542478c8e06bc88940b9829a02e4123921a8173473418d9235062602e48198115029a216417b8325065e0fac1b2928d065502e6192831b029a0fac8e6831305ee48d4194806d06960d3c1ab96d706ca289412d80b91ad2358459393070f6d0d5e07c804713a50d3e5f88c37172e514c61a434ba39a0c9419d869106ca0912194d2350636045c91a91cd05ee0c4c0a6831b064a0cbc37683290b5a0d1e1b0930a865f0facae587b1037e3f6c841822b11f2006c0158009022a474c79e825b979a096c5cb4325829a48d419783250f6206fc7ed908300364bc495e87da865f486c36f97a901424dbcb124325a39a4994189832510b240cc950936f239a0c6c91a8115029a0fac18982f7065728945a5800995d22b9c320800886530c6c8e68313246a03e413b8063152e294c5748ae715ae06bc0c680e91f0d09de1b28276864b473493298348013018c54b8ae915ce0024575431b8e460532185c18d030e2eea011c0230f6206fc11587ab2d450b8e43397410a8d09ae3d889ed04d65e22168c127205905364bb814c816f59dc05b8b3301ce2c72157cb8f17220d0c5ce425d8c5211fc736414da39a0c4c17b92350cb60abc0a68063152e1c1c0d7830b04ba0b4418d88c9296a0b8a18dd235239a053417b8a97055e1c1c1898063035e0c2c12e82d10cb60c6c03e82d285a30cfc54b87b113da2bbcbc482d08637473417b8313029a018c91a8a97061624b43e2884b055e1c1c0d7825d0cb619341c385fd15ce3c9c8e6807f246a2a5c32d831322220c6c71183fd1f510c6e19f93db00aa03d457780cd06863e8c12a430ba39a053452980df0626018c07497bd15ad0b461a18254829b196c157864d239a0c4c91a8073029a07bc0d7807d01be48d416681bf0056045450b42cd9d06047408b8e3c83df2fc40718b34829b01f415791cd062648d40a68bf1035e196c039835b03de388c71487b113da30f4bc48c0083df473432d8073246a0abc1898bf1035e0bdc37680f90b5207bc5cb907f186a03b461c82751e4e1a0498d8e7483df4734189837301f1053603e865b00e60abc8e6831305ee48d40a680f91c66156c63a8707035e0d6c12e8e230f6227b4a709789068632da0a6c65b00e60abc32691cd05ee48d40f782cd1742061c0a682a701da1f149e78c80859b16a4b7e41efa39a16a415782f706c25bf4141865b0c9a01cc0d791150b5207bc340923e855f196c8e6831305ee48d45748c8300e60abc2d482cd0cb64734189923519060b4417b8ae900e60abc45c8fdf239a0c4c57480730182015407a96fd1a3230dc5b99617179a3b340c380931c150b468e682f7062648d4641865b15d201cc15785ad11720b3406085ad062630dc5b98ae901c60bdc1c383af1ac219649ac895117990b3603f92730a2d0abe61b8ae916e625a43e3878701c6196c69c855b02650a8e0c6839105461f143e3884b0b1109fe09081271ed109de13f8e6e83df0634157414d830e0a9c3e287a503de07c40d78275190902e612d80b9190a05346b140b9846a02e212dcbcf17422f2c3238008820f4ffc0834009835e0a0c38385df031a4354422884f0f961f843d387c9059a0b4430e8e3f03da07bc9bf816104b61a5c13b811900110c163a896a112ad0bb6932928d04890ba6819970885cb4444813811d02423ebc94d8e8485c7079c0f24005835e0be400242d3a2061aec20483fd21f1070e1f283e7005e070a163c275025d0b161c8944321150b0e62787451895029e0538c3c8583039403142af830e2f2a156d5a318790aae2238b0315f6193c0bf428f85a60c52143c5a90b5647fa13fc023090209fc08e97c08047008c15581db039e3e1a13fc4811fed01d617f807484df06bc1284263820a3912130c05724c5089e2f2822712b50976141937a84b316a4be897c884ab096412e8aab15661d145578261155a09542be84d129221c8c10b948122822a3c0198a6300da514a12ac25d155609845568641013a00040318255031a2a9c5119811109e2aa43e4893d1c220c44547426184ba2aacc04948900c6095404e92a9031a2a9c32c98111551095612a8aab04bb03b455787451565095612a825995621d0c559425580c615e46118f43151e2ab4129c5df1c2206344c74251a262001207fc67f01fd093626c89b681ff027407f92a914d209345378f590c7e0f142fa829d031a0684862424d81fe00cc14e809d0e163d0cb04854b14ce3454522894e81ff1bb404e868b04fa3d142ea80fe82bb0634153862f08921f1a04ec8952cc62b0c376824d00c22b143a285290cfe0004031809d14ca0cec1b992fb2f863e5447b8ab70c2e260c55d926f15490276126800100c60184b318ac3031e4aa41288a91049a2b1400080630e8a14a433f96631586018444a815d157e094c46f85a90af2027432a84d51219094eb318ac3049a2b143a2852902ba2afc32d800100c60944548828300c22adc30b84d72f1d0946b31905f1585093607694ce83ab000451681d5039109264f28654845f411c946822e848f1b7cbd4423f8392507a11dc3df0bc627fa11bc6f309ba479476e41f98aee07e2048c88f0121032684880c8846b0be45d8422fa91212c2115cfdb0475) (ReplayFast.packedGroup 6 0x1d1451941cb870e021c0408085137228549c483af137d070e160815683830cd4ad18899061a26241a4866f0e2a06120dfc6a701ba1c7cbf886c91ca506960a99229241905aeb39814d8cfe2362055c0172ebd023e046808f015602b44f1412da57e0912086c7870261009601280f4808355dc0868297008203d4492410f8cee5d9c33d410d924a1c540208967021a1794342833b09ba1bc42fb824320f1043601292168083249426e951b0be217cc14588030d0a03c496e89f703e90096274810f052e00b400c802500561c5406e810d025a569c4a28041083e4aa40a680f90de20e94bfb850d2df240cc05a805b069a2c3c17a83612af65d8c48084eb1b064334865901713a10536ad186f305665b22096c571021b13a40168019004a5774b1f95db1dee1bc407885ad2072401a083c6ef0c4a181482c4103875a0e744f486ef07b2178c10a88aa81831ba414d404187aa569c2f68544807336fc39c40238e225cf200fc16d034900268e680090b520d8491f8681001216a4020827f239a0c4c12440098012146491a81171e86473418980f9008209fc004851905ee48d4011807d1056070ca5a83e503ce00749788039003e018c04e81e5035e59d412e401f81f2146400f80c1244e02da01cc0f9164e00e406081028047473418980f9008209fc00482f7246a008c5938039020601f40604103982233a4a338c66818301cc2aa8e3280732c9c031809d159e2a7456e8283071615349b44023808209fc0049235004612cc01c809d01820f143269413020606fc882403980124734020807d062603e428c923506ca00e47ed812c8073473418980f90082008c03e835b16da0d94083827f001248d413b817504d60704115821301660abc52284d312f603b401c40c1808201f4060809c820f473403e84b3062603e413f8009246a4dbcb2a92f1003606fc13b809d078a193416981af02072a4c20a8a948047473418980f9008209fc91a810324ca3a7c7ec861706ca0d849b780230141040e8e6831301f2010413f80090a3248d4081807f282606fc08383710139041e8e6807f06ca2d2a081d1cd062603e40208009246a041c081807d1fb209dc1ad836502ea09ac1158b6d042604341574103a39a0c4c07c8009246a01ec7ed8fd90206233c1b28c610aa208f2086cbaf28ce2e7a083c041013a01f47ec4103816e2c9c0d78105204a407c80e8ef50206408a020c0410bae486c36f80410e6648d48e6810d0b461cdc13f835b23a6041cb5889cf003a0f6c485410d821a0104a4480090a32473491a86ed0bae053416489ce829b60d48e6410da39a0c4c02085a901f21ccca44827f0012146491a8fdb06ca175c21c89cf060a1b1c437839d246e02dc59381cd048e2ca2085c10b021a382c0eb8f1a821b078c08640fb83965742020d1cd00820d8490d8681231d01068e68365246a002428c8117291209fc18982cd029a0b44020816b037e006ca4489572f7a0efa020d235239a0c4c00494890a32045c0a682cd0082018c17b806d2d624a34aaf89cf09a2174407d818d12322bf457d86471fe505ae91a91cd0012146408b8365029a0b3412597bd02d50b46017801d0ea206fc8e9824a829b473418983652912002428c92350dda0b240a6801d0ea2304a0a6d489001214640a642cda39a0d9491a948906264a6c226885920e901068e692350012146408b94890dda010416482cd029b053498883e8859b4734189801d0ea2474c13b42c9838202cc16f4041adfa01020b5d1cd00121464a44827f06264a3418240fb92f602dc5938919035e0cba020d1cd06ca48d40048519022e522413f831305ee02840d097bd059200e44bd8a45016e2c9c384804080732e8c0b58039020a03ec28d8f7685930684164897b016e2c9c48c8105035e0cbc093901485932e8c082906503c203ec7b7855104322e52117c22f00f909fe8e685ab0dda0d1a01cc18d135a00e45d18e551e1d04b644b886f169604b211ec09d0c2e40b471941ef82ea420c11e416b830e0634b898038829b12ac42d40fb83423df47cc8105174502e60b59448807717e4367908a80133d0c8e6831305ee48d418d83290076060442c8fdb2066045405c81ef035e00240318c3506b60d941978ffd1f7e40b2004c0b9246a473417b831306360ca401d818103de06bc9469033022a3f6c42c80fb00120b341b282d0801303ec8e68329062600ec0d08859064a0c6c0a683eb05ee48d4529800901d251f456b83ab13f503ee05c9235239a0bdc189831b065200ec0c081ef035e05341f5928d206604540d08fdb10b203ec7118fad1ed61f14090885115ce00247bc8eb883df2fc454b81ef27c6320205cc03b251a0c6c8e68313065200ec42c8ae9186e2dcc07192351fb60d94437403b80764a6c8e69235062600ec2268506807748d48e682f70626053418d832501720ca4195811706b60b241a58bf1183630d40d7864106ae0b9401d834f04fe046480a42e5a46a08ac1724357964207840498b9704563eba1a5d235239a0c4c18d832501720ca408b82f7029a0cac1ad82c906c20d941a58b711a2e038c0f080931796091439996fc86970634320834b166a06bc197827f21950d2e320818d01c63e72164cb73186e320c68c8d6101c606340f08f691f1e024c1648bcd04563e1a197c64120e50cae1f5806314a6))))) (q (q (q (ReplayFast.packedGroup 6 0x422a125c7d1243a04ec3bb8faa83df3f6c0f74249ae160e345e4424780d24a2a0dac18d0369090e0c382c6846b1d140ad422d8ab650ea115c0332941089661f8d5d1986350c10dcf390009084e2be8008836315e4004415b8362360400482031882081c64881b11b02056c67e85750af651a46af420783623604387815b272e33f2101c1b11b020c3c648820705fe2be20c8c191036e080c5b241b1836231043a382131afe35dc034830d2b46226410d92d917ad086e10894ff1d1e068c0b9867f0282043a0d8c15b19fa0c1c0d88bd716f6084c6bb8069031e1a9c3a38d7f04360a9c3e2884b14463a246bd421b81c62be20d8c1b10d4e08920d8c21b031a0c1c03481b110d62be4b76855d0aae35140208d5e83631f0494880591989056e116815b1b0219840d896ed10d61f041158d77056e31040c69291027e3312115c15b042636020d8c15b1b0203741808c9082b700cc0d88af900e60fac000905f18823244141815b0d0e1a3c6bf8bd70cbe05c20adc3eb000231040d8815b20be3244141800911f6434c1c381c90ade08ac6a241b19aee2be411683eb000200246208033031a52842bc8d4482b74b8c0d88d771af6417c64882b718820be40d7864d02b606343d141f1806607c20d8c0ed1afe06c482f8c9083632be46bd83eb03621a3c5eb8235000231020d8c1af057e5e940d8423d81ce318a116caf90abe15546c092a91abd08ae57c94e32875081e15f822b1b02602410381af1af508ae15f822580d2086e6bb821381da4bda103c3390626602412841f5af66073c0f4911083cb5c24159946081ab0b5c06a92b0839b59143538146838b08b4747416b81ba323c17c8c3e8223223c1d4811101e2442c2708501133a257a088c3a9022206540ce857712e9044639a8928813f03e41db88b11b85001658695e1013e018c0768aff000a133c08880a302d6016412a92910f8a212c3dc81a9290229ca0d4c67f214a05fc88c86a103e6086c361416b813e028c0888005099e16ac076867f1542250c18a81a11ba225bc7a9816b06aa42ca088c0ed15fe027c0c68062800b027c0768aff15a6044457b85a3035205fc33f80630146063407e884f0f924a4412a833300b225bc55083151ba2490c00241a981da19fc03191191d12028c04e818d071a1964a638255040a01644b781a10b8504460768aff013e018c2c0811101ba016412a818d25221f1442580fd1e0605fa088cb0d01da19fc04f806315421c0c141811102fe06a4268977f03870c5400241a995a62bfc04f809d0352135426c84db15c22bb42d4856b0ca904465508ad301da2bfc04f80631d12059c04e40fd8c824d9204fcb0d1166000404f817f0e8a081c584409f961a184c0e195a30e8a2c2404f94c904fa0714154409f82222bfc07e81c32b462a8458686410e8a2c2412a82890dfe0ce43798a73013e062457089b709b224042d18af68387044457f864103862b4c58688b30302288c426884f10121ef404f8ae107220734539874514ba2c2409784610cfe09cc25988d8839b044457f81c315a619040c08a23013e2b841c8884d103a177c58686ff000203f412a8745161250042688af727961364aac869310a6037cb668aa083872c340e195e083970ce4145830d0e2a400c8d741c386721bcc8d340fdabc626340888aff038629cc0c4809f15c22b4c1c895e3051a0cd4000804f01fa3bb41868aa11d1205fc13581af1e36483c79641c3a30a578a088c0ed2bc5027e58688b30e8a2c247998000809f013c04f409198422cac0498b9a810b0acc07c85a9089a014c497819e810702449ad4081839607340f281c30102020c04281f500d204fc06e8743130a45bc49d80012b46226418681112d99072e0f280810426072a10ec1bb140a3b52109c18101021d0cad181f5031a24ea0f2c0ed0399070e0e681e50102020c042821301ba1d0c49d80ed038606348b7813f1309084e07681cb010107d60e680ed038507360408743039907960408743127e07363a38a388387070c04041cb80d2070e3a18a1c8223020c04284d102960444747906e82871c640768fa0815308141818226810f20243ec4081810e00242be80010af2020c04080a912362274468905f02aa2532054c0090afa00042b9854b015222f4004854b0ae615f400080a9110600242a585730afa00040548143103e1f24a31905f1185050e00480e70ae64dc446b40a981521e643e18819028603a427c86d300660a820a1c063119a2482054c083010242040e140879482021c33f81cc810f02a44838087126a290419c8081010a44dc2d489db03ca1eec3a2821f146606240768a14810f239c054890701060204042829d043a021c199897f22be1f5c3ec87b9100e1e744dc9081142a276c0e598032e35021e05489070286239c041808701021ce4a8185a91402466c4ed414381020214379872d0de21cc4377893513b628540f287bb137102a64738081010a0cec1b9868513b607943ec81f512fe089410282132a061bcc0548daf126a050ca2080e91b75084e4df88e70106021c0408a011e5e20cc3cf9081126a256488785dd0bca060450a839108bd07d619d80830102021418b915f063e0c8449a833f05121bcc4b09503061a4c94b66814b06ce4a841118f0a83cb239c041808701021e7441890811e5e24d415a8a00839b) (q (ReplayFast.packedGroup 6 0x240548123172615cc2bc809d0cb6302c852884d103a233458f412380c202a400d8009006606ac70b80fd109e1f241539291013a039c09185ab2715048e091801a838f006c00481ab0dda16ac2b9857912de027432d8cef195e00cc79c40a9838e14a44d087450151071e13e801b067600240d586ed12e102a60008c17003600242a5833b099a58cc5ac815b19de03a49b5905f18d9023e04783370151027e00d80090ae615e404f865a835706ac33f8528835706ac019801b001215e4032801b00121d146368cef0ae60a0c32d93a1013906ae33f85290002527a0aaccef290e06aa091c5791945027e00d80090a96000460493631815019682f801b80ca4ca404f806100ca01a404f806500c2006c04e409f81da4772032cd11038e019402c80ed00c2000460a8c6b04a606ec0bf4065813e03b40918bb704fa000460a80dd0d1632b40328cfb134e0dcc67693eb24de22c426788d8824732b41088001182a268404f80ed00c2063c94887c510964294791817e813f03b436a4065853203b45ab812301ba027c5db8061031e055465692910f8a212c3dc81a9214a133c0bf8ce100ca44620aac0590247027c5db8061031e31ac36a806b19c2024c18493ad0f8a1efc3dc87cb270607cc002828302aa04d494c954b067e048a04fc09f0533000460a409f853a250c34580ed0b4647c4b7d964f013d09ee14c95f08437086c66440bf834202fa11ec45d0d9908ee03e8ea083eb2aac62c89691689072e9d6929118ad06fe0c48d8c837306bc5fd400783ea001a0c9c74301a5040e02c810303023ee2081c19302060374005886b0f824a4414e82a70e8e03b460141938256040c14e8fb903264274005886b0f82060406e82a725221d1c5a380e304a9064e08180dd001621ac3e085e31f72060444786ef0e26064c48893f70dd504ae081800b10d61f0406e812b1f72060415380df114504ae7dc810304ae0374005886b0f82060494897e501ba002c43587c103024a4440b829f04aa1b4c9e38181053a4a441538a4b1685040e04080db8002031e186800c810303b482e4071820623ea005c0710e8e1a9c06e874301b6020403887470e861c545088b0b0256002c19c95a311320a2c11d92f909ba3bb2005c7430e8e01c4585800b0aba031a005c0710e8e417435380dd0e862c2c04098450e3e06fc0dc928b1aaa5fdc7dc89251d9a002a095c071010261143a386a701ba1d0c186905d02561c7c0df81b9251635547dc89251d9a4782095c7470e3215742af8d5523ba5fdc89486cc818f3554056c9252aee009490b408180e21d1c3a18a3b015a01c43a386a701ba1d0c04080c701b752f474a871e818f1d1c353871901ba010458593370aba3482040c33b0d4e03743a1800105160c3406398151616497c0408d6e815b0cec038805902561d1c35380dd0e861c641ad8b8b161602046b78041266e1574915871f1a420b54193954a80e303743a180ad01b627dc020868b067601c4b70834d016a13242e093cb005212b42b885d5000247dc0059761007101c619d868b008203b406e830d1286016c174948109a201c48e185d91781036e07680ad0d4e1d0c06d856b0ae2000406981a101f25d847ce40db815a03b406e80db004219fc366833911be072a06dc8bf099e1a249ce81ad11b102b63a180ad01b60dcc9a540db815a0374353823d0e861c7c37d826701b630f2133c30d25b102b606e86a7047a03b43a180ad0e3e1bd437d8bd3037e0ab461e828b061a574cb799522837f063c0df40ada696154c79995bb015a3e0c2e2423d81da1d0c6b38081160108de4c68239295506e6073894082571d1c35380dd0e86261c66980ed0256301c18695a32d9a2264000828b200606e438f86f50df61be41788cc1199e032c723941683730a2c00096cd2b4603b44c3854b03721c540e585a9046d06e64c38cc10a9e3ccc65e412b8e861d1c66980ed1996036c0958cc10aae0952095c29d0e8e334c0dc80ed01ba04ac36641b9808232f42ae82548257152c754954e81b706340df40818df6155c38f407781021ad2009c081002500de0408770801b584c389872500ee00341d687130dde178c10a8fb90c0e56e4a7596cf073a003409c83ad13d21c4c37785e300ee08543538fb9251a3d7c30395b905c200da03bc7131f724a341ce800d02720eb44f48f5f02061a9c2f186ef083a1ca401b8ee5224d00de06b94eb1c820012006c00d1f7203742f19557251a3a9c0dc8215259a0fac37787130d02223cb0987670236066c5f3803711a63c0406b80db04f653ac228810f207a41ec13382b91f9e541495d81190422386c7a8400d801a01dc2f186ef0e2618ac340888f17ce449a03bc5e31f724b3438980dd1dfe220494680770256458420e961282571bbc2a584390d02223c19183ad17ce3c048e240778836584a00dc00100361d0c0c68c168037000406e8743182e006c6778071047a21ac0df401b8e8626ac0008c1700361a9c06e813f195e016c5ac908700ee196a00dc5f5000219fc00d88df29261d0c19d8bb880370a6c2fa800101f2006c154827d06764b6c00f807b02550aa62fa80010341006e33f85f500020684024801b01f24f7413e812a853717d40008752852f2494abb802484ff56a415d42779156178c0d1425d87220634128c03305461b4436985ff25ae) (ReplayFast.packedGroup 6 0x173c6ff4077912210241fe8dee80c3027403b806100a6005c267801b0dde1bc41db814901a100e60f48038813b1764029408989a2005a03bc01709a2014a030c053002e1b5c36d8077011236ac2a180608113014c00b86ed0de25c942a5807700a612cc00b86ef0dda1bc437982b10786108400d84cf076e05546d18da111620c54353800b0ff6106203bc053002e1bb437880771b565c9429880170dde1bc426884cf00360edc0448dac80ef00446cf80170e621bb4378872d0de6018428c84a11b32032ca20926d1b2e09146cd821903b2134400d40618dda1bc42688ce480bb37bc6f883f91b45014e00b80378022503200fcb0b01ce355200bc0170022007c6ea80371bcd007e00b801f03d2014a00fc0171b3a00dc6d6401780221bbc37680171b06495c6d68de70072004437787310e5a1bcc0b6812c802f027c04e8061002e1bbc379862b1b5a37f4701805d0066076c6f48dd32cba02f400f926b027237d46d98ded00ee373204fc061013e36b203bc45b02c201da04fc09d00c2005cb35801b086602f401c409d80c200446f34061802e004439786ef0e621cb4379809d1bc6027c0b680bd003e06846ef84871b620184120409f8022027404f8d9e817b015cb53409d83d2005c6d480110e5e1bbc398872d0de607746cd816d2d4e007c0d08057090e365c1208da300c305d422d86a702bd005e008801700c202746cf81dd1b35027603080170022027404fc1e31b9d02760f48060811b101c2058daa8097127c39787310e5a006c0a48e050096146402a84a10945018600b80111b5a379c01cc1db1ba5005e01c8016806f00440eb81d11b3d005e00b80370bb210d200bc017013a00dc37886f30842018407c8dc480c31bbc37686f10de6073200bc09d006e005c37786ed0de21bcc2a58435011a01840e68d98811b1bbc37886f305d2027c09381211b6a0d6c05e808d022d02f66e086ef0dda0f6429c8dc70e7a190a04fc6ef0dda1bc4155800507b20bac29f409d802e004439786ef0e621cb46d68de7013a128c7468052813b00dc04e84211bfe128428c8dad024e1bb4378809e813b00dc1f5801700221cbc398872d1b5a10d46f380bd094602746e680530273004437787310e5a1bcc0b682dd02ea04b612081a0817b1bc437980f8813b00446f380bd1bf60464a8b875511b61734700408d802236f416e81cf1b71018637786f10de60ba201bc01b011a006c00886ef0de6127c0308dad1bce0524068875107c60f8428c852b0a6238046e680370c56014e0e78dda806f058c0088de7017a017439786d90dae1cc43968e030c62093c24d8053006e128c3c181192a59018637786ed1a19012e37786f1083621ea01cc05700221bbc39886f10e5a1bcc0d0875110ee0efc23a812c802f05546d08de9002207a46ee401180c2005c00886ef0dda33fc3508d0c802f00e4008801b013a1bbc376804b19fe36b403f89f500f6472c6fa801d07ca37ec00b83ef085a37fa025c011013a1b6439693b9105619d201cc039013a012caf3813880970274008803910561cbc3968193009612120c9c0110dde1bc41db81388073004400d809d0dda1bc401c8dfb07fa422201cc6f10022006c04e86ed08260ffc01c4149882610246fa41398022006c04e86ed0de233942bf80d19be6102c6ff408d8292022604484771b4902261f883ff1b45012eb26847c807315fc6fc401780361cbc37786f10e5a37f46d683ed1bea0edc1de8f1300960ec2008c03906ca005c0468027011239fc39886dd2146004406e81391bd1014e02996a6813f270c3a3800480730d9401c86ed0de6028c6f486a7013d00e637686ef0de603442758279016a09f437680050de6028c04e872f0dde1b6436b86dd0e621bc4396836506ba37a46c18a2924120f5c073863500720d149ba82ef2d65034637680050de6028c39786ef0e621bc439680d104fa0d946f48dd114524824819819281a31bb437980a306ca03420d5c6ed0de6028c6e98dd10d4e0c520afc6ef0dda4a9204ec15506ca027439786ef0e621bb4378872d0de637a435380d104fa28a4904800501ce03e401c40d18dde1bb437981a101a102760af809d04f2351c704409f8e5e1bbc39886ed0de21cb437980f9013d027604e86ef0dda1bcc6868840832749b4073803882bf027437786ed0de606840af84eb0b85057e3778246813b1bb437983150dde1bcc13e81a10dda0272030c06102ab1bb437980a2828f13ac6db409f828e00e204ecdd100cb064c275406186ca37a200dc0010036002404e803300ca01842bc8617252e1f1c40e81550ae6196c14287bf0f96027c82f801b0ae6196c04e857918c22334598409f8e020d0c9164061803600240d586ed00c217544b74061803600242bc8617013a00cc2b9865b00ca027c6548b411946233440f82cb035606040c690d300c1055604f8d0b02aa06ac00d815f21a64aa40e4415f80361c2c032815518da0a0c030803300365824677809d01ce0a8c0e38ce282ab027c0aa8d0b1266006a0aac3110035019660b8065013e304400d874502be14a2091c0e7272102a60e490d2813f006c82f801b001215cc32d809d0af2000404f80ed0a521d142fa8154813f000403085df0152190404f801b001201842b98579013a196c00d80fd04a6213440e913d20be3182054c0610036))) (q (ReplayFast.packedGroup 6 0x175401493ca81cf03a488e40b18d2216ac0b5408d801604e200fc57d003615e42a5803302ba02c404680ed1616007c14d408d8a9615f400d815d0af202c42b980e7011a06d457740e7806615f400d854b160201cc07395b28163006c058838b1a6203b4693415d8afa006c2b9815d0716347456a946720be31ca0aec0330afa006c2b985790a960aa456a8aef0cbe602c357976102ba3ffc5808181030e28b453a42a98066039c2be801b0a960a6e03995b28533063c15342799fb210c400d401180223982130c01104c109de008827684a7004498c424f80223d12123c01120710916008882e83ff00440ff4241802222ba11ac0112f8508b6008950284570044985422580223aba10ec01128e50866008885484130044931420780221cea101c011231507d6008962a83bb004484b40a5802202920edc011234d0766008890083ab00449d241d18022566a0e7c0112a9907360089432838f00444ae41ab80224f920c9c01127b10616008931a82d700448f84167802225ba001c0110005058e0088f8482c300448e1415f80221ce20adc0110dd5056600888ee809b1a0c72f85ad1c8601342bb812513a5032610580c882ab0a2c44c95a3061a4bf49d441499876038c5ba4147831a3c3a096c01106e61374931411f80221c5465c86ea80f701ec7534077827200040358077023e004438c806b01fe04e40a385a90002055403b868112de2ff40ac85e5111e24940a4809f09be4ae4ac2812d1c2a46c438b409f8d02179404f41598d02179408d4155a7b63ad20a4d07d24f605bc0874147914201aa09ccfb900d504de38c8a3d1a4103fe076806a8197169c01d40b1944e006a035c01b000201a4065942f00d656843a18c971602353414195c501ce08b46b3936b071600ec94f8d2680d701a400d806b0abe57ea035c069000203fc3a1806b25161a2411e406b802201a464b86fd160216a40358001285e032c4b78ccb25162e040719545043a1922035c00100d250bc065971100d602c443587c126aa037c03480cb00d65c44058886b0f8207d409b8b3906862e040718b00826f5c4403580b110d601a40658137026a04b2058c0690036601437b8001285e02c438f41378f821f4c94a81f4825b137c2d285110b9e04da035c4df0b4a000407f806b0042287c28a406b80d201ac94540ff80220cec065806900360dcc41785ab006a06043a18c971702353469382fd0ab259c2065c00100d24e12058c6610035005e34084c7002d027e08780b104124cba04ec387071a05e400d4089861a07041a487130309018625a801a80a70e3c00d403b8076014c030403ba0be00ea030c08906e60044044949501da35d40308c3f0076037404e8cc316f20cec00280e3050a350c15191a71a3d027601d82070076018461f8b79291e4df409a80dd01da35d4002818d0cd9022601d8059046a35f4661808901da35d2044c08902fe2f540308c3f007603740c78cf4811308d46be803b00b23c8a01dc235007501de34782208077022403b803b1afa01a46b9403b80ee0274044809f00a635d40448b791a8603a46478283019600ec5ea818f054a165c3e2838f0722212c00d8d1f144628140bf403b81122de40748c8f00c205acae387c50f8e212c40e803b1286347a065c0cb01a3196400d40cb80222de46a180e900c24bd45ea818f054a1f143e3884b103a02f468f868927f216ac0b5857112de089205ec3912e5a422a04fc05300ee02740448c8f1aea027c6ba80111c221efc3e8827d0d160cec2d493e502b6330cb0d81f324664dda04fc089191e280c0308bd5031e05ac9d687c510961ee404f8f330035027e0c781671a3e133c0d440778112014c03b409d80c202240298c3e81130184004854b0426006c2bc857301122c8c5f98063184e30cc54188cd020a00ccc074089846a00242b985790426006c2a5808918fe2dbc69a8d5b050600cc076970d071e3562044c2350012084c2a58089013a295454c8af5050603b45108af1031e03fa04ec089046a0024109801b0a96519c64680ed191602360c6822a811300242bc82130036152c0308b6318ee2b645418033020a25a43e3878730190186062805316f201846ba8001011209cc0468bd504ea35f404e8a251a3d02766be84d1000a280c04e86410d8a528c0bf409d812602746a1839101ca254c0ac884c813b35f45018f32811b014c1019185291d0226029800101124bd4a4782028113014c5bc80611aea00041018bd50e8a35f40c48a0302823ccc7448d1f1a8605fc04983910e3901de0768d7c80c3014c10180ed018a523a02ec5e52d19010e347800911f6010c0ea40538e86056a025d6370bd657ba01cc011066a03b4a819266806f0444000401782ea58da008c017251a004401c86ed0de21bccb224011802e4a6c39680110e6200dc12280390dde1bb437981468073005c9468743002e004437787310e5a1bcc17680d3035500de9328017802e0044a068089006e00e400d805307fa1024207801700ba133c6fb40378072006c0298017006e104c02540538072152c00d80531b4602346d6405380a6005c37786f12d2d00e601c809d1b5500e600886ef0de2027c030809d1bca37cc1ba93c300710186029801b081601842e68dfe80bb006c37786f1076e01dc03085cd00b9027e04f809d1bf1027e00d806107fe) (q (ReplayFast.packedGroup 6 0xce40038001028245a401080492de653fc03d867f03b2134411a8eb7050e058437286df039e0ed433f97030175012601094ff00021b9c03d8eb702c10046747820b0cd601244cb8726800f00d400380111fea01aa041c5ab02cd004e2f58280802300441458007013e08f404f80110516001c342808322321a84afe80e10026008204fc007006a00441498295251608cc88c86a12a7a5ab2009c75104465c043614011800e01ec0088013000e3a24000823c8023004474480828023083c0088713014a004c041871300b202ba041c00700f700d494540138162004c0088007006a027c29f4013802601ec00380351c724a2a009c5eb0e26020c04f80128107056c82096d101060e0a04fc6850bd61c4c0ad942d1492027c46f4013802217ac389815b09aa002c435874300250386116809f84520082041c3372da208140ea4013800e00d440b87c10c2600cc50c8d4d1a4e332c6b38c4909f213dc142818b0df60384948838910be060c2f0801280f717ac389815b09da3f540c8807b106d00460088083067617ac38991a902b5020e00885eb1cb21d0c3418007024a002c43587c1006600d40698c4909060a9a008c5eb038e0734389815b00221a145898a49000e00d40109331251657f48c1838280f7065c0104011806a001c0088ff50001004611e80078bd6223c340800702061c4c038801100f639648ab815a80f7001c08182951f7204ac2f580eb0d02223c0388083033e27a41ee82930dd2060400d800b10d61f04aee86a7006624bc0ce807300f6047c16b85c703fd020e00d86a7006655dc09b40118256001c08185ab2bba1c4c340888f0bd63ee4b09811b287e05dc0838625048e54140db82150022118c7674007800e006c3308077025603ac0198136800f020c09085eb0d02066c96690d3002e0cec0b5822d021e088c2ea928d000d020e2f580eb02561a0486992cd2afa066c47d812101061c64766809f2f220c540b7841d13222fb20b7c03322c23f2c32e8b2881071a0408d888f13ce020c95c810f0b46059a090c6812afa005c30980350e8e1d0c090412b80024b3434085eb033604ac08788fb181a3ee404f820b111e01a489b91d30baa284a095c681067208b2075c681111e17aca0d9119023605bc07592b900025da40958264837b508c0b696ea833b00cc12a929100c5058e0158019005a06f209cc00100d204e209fc0ed308904e634683a70fb6392a07fd7190075017602e80fe825709dc0954069833a3ee201ac03501ba01a202dc163048d00d602d83730069016e034813f001621ac42386a70272016c49381810041016e02d8139205104fe69b805b8272016c005886b0f8206040f282110e8604fca7b421184ce00d20f2c181006a099c01a81390d4e002c435957107221f04423813f0776288c6589291183d06d611d801a834b587401d4089ab4622640444139816200d63a18069001621ac3e080dd0bea00d409f8bad0272034c9488b9c827304e401a867f00d2002c43588470d4e17d4ad18899030240143508a2317c500d609c80690bea00d40b9d5a3113253fc0d18e8f02d305cc0b0c3390cfe050411a810e806b01a435380dd001621ac5b081390f6a211c2fa81a101a61b3401a8a230c02133c627838728ea504488c4139827261120abc5990075052e186833913663be209cc0690d4e0374005886b16c2205c42385f50e321d0c3a38fa11476568cb668899030253fc06f90a51b2205041238d3102d202f46aa4133ab460c3414595d32de61e3a096c5711e7504860908de11b16416c6c3412181da36446aa96eb2fa903a61c5801a808f04840238cc91b1a2dfc0968d4b01d204cc01d813b09b200cc073873d233104ce5bf812d1a96011c6648121053a04cc6b2954b014604d4b324133806604840968d4b008e086a096d797026600ecb7d812d17b904ce090829d0146011c6648b7f000a038c94b87c70f3a1efc90e8d8d027644743a0873d241a3592096c2112f2e048414e80a3008e33245bf800501c64a5c3e3879d0f8a1ee45da81a1025a34940508093025e3c740ab821f04e60c644708353046904b60028121053a013400d813300e601f4710412182c204e401d8c47006600040238cc91b1a00145bf813b0ae2048464a870306860a2418e87d50fb21f3c3ce8ab9059e1d040bf81011a960f642a385af2ea5048619c871505165b3418695a31132052c83b928d1cae04b409098151ff1058609c8c47008e33246b2982d02c23254b668b7f01be00ec09d81a482c3011c66482891b1a0d0c09c982d1aca00ec99e8b7e8273311c19c8d8d045a1d1433f8d8882170afc019826f02fd011e09c8005008e311c5bf80e317ba0cccb258d8903b634940498059192a3e044b4404782725e5c4c68b7f2f2e2f7419a80051a4a013c049804703c203942338d4a808f2f745bf8d250126013c0b092672f2e0a3419a829b30923bb40f282ab008e06d408595fd24ad06d693382a903690aae19a828d1dda0794027926710f23d9c16c91d302150aa6228867306b256aa14dd797066a119a0dac7751ecd05866c697950b46057619981d88267311c00280a3009a006c06f927300e613bc5da81a1054e39a43e383150f0e057401d8e5b1aca1554099415d80b216045bf8cc9029604ec7284139866e36343a28d89035600a634585cb02c2) (ReplayFast.packedGroup 6 0x516c0e881450c6e5ab496a8e90836b00040618b2c82db00040618b5f00121754bb0824f163505161af923281c724641db90c300a60924119822901c62d6a054c0010d1e02a2061c1b101be249400281b501865e642bb88ff09c6044cb588e40818706c400280c3036a005410a816d01da011c000814500ca068404e90b500fe01cc73441b5836a030a0b6c1b10186085407680df124a16a40268689099e18dc415816d0186133c34485a9030b076c0c295ce82db0004051821500fa01940d090b71cd20b0485d4145a762038c09b40c3828a06c406f892500025b3419c97990aee228c08b80c3000a5ac4c1d816d2362360c12b416d86ca0d841ad85a901be0514000983b2f320eac1cd857711fe3b6c0fc89ef0dca05b47638271132e02d4a5c867c828b06c40db8145000906d61b08466828b1d1404680e300e90466023818d04220192012d71d000a00cc08c91b71d4e17648b082bf024e454c2e88fcf2bce476c0008024823300cc8ae807d1d4e0a8c160916122a615aca5a81190b9a60f40da411980f23a9c08c825f22a61764160915c8233458c8ac85d5028a5c7427f850b000a055c7e78583023241ecaeb903c828b15fc1d0872480ab1274bdd401d850e032c7b282930056051200cc01d0032569402a9300839f4ec40768047013a073a163c04700ba01940d4401b87e6006a160c3f900350afe1fe801a856f101400d42b587fe006a039c07300350ac6326801a855f100c00d42ad87e2006a155c40b00350aa62ad801a8547103c00d429b878a006a14ac65f003500ee2cd803a8527167c01d4287889600ea140c44f007509f62df803a84ef16f401d426f8b4a00ea134c5a30075099e272803a8297052c0004043a0be010a047c681011d099601982a284b300cc19740c185260302012c05500490256088809484af037c50b42558aee0962123c033157107b601981ec81130ccc0444017802e3c9a11ec49f05e505c601981708477191c1d94235aa3a2ff2119c5f5130501c6347807126c1084610a905483f74ec4108892c810b001400a804d00360ebc34686111d9202140fd422d8176047c1a1809e84530e3400d41d79c42075c7c341cba76208440e54223a6da55642ff881f0da24e02110d0a502fd086e077808d04ba02ea10ac68b067627dc13e94812b0248cc9bb84c904d202d2085c33b234902ce0a1961b0165001e003810a808f001c0234149800e05220dcc007037106fe00381be817f001c05f4091800e02420d4c007035108460038c30841f001c89c4005800e0012105c0071e090266003809882ff001c0bf4205800e43ea037c00700dd07fe0038f88834f001c0d341f7800e316a0f2c007293507560038dca839f001cb2041cd800e0d420e3c0071161070e0039008836f001c7bd41b3800e24da0cfc00713b906760038a348337001c5214197800e34f20c5c0071ad9060e0038c8682ef001c65f416f800e30ea0b0c0071a25050e0038c70827f001c68d4139800e34ba09bc00716b904ae0038b888253001c58c4125800e3012090c00717f5047e0038c7a8237001c5e3410f800e2f92083c00717d1040e0038d9481df001c69940eb800e3352070c0071ae103260038ca08177001c6ab40b3800e32ca057c007175502960038cd0813f001c65d4097800e2602046c00718a902060038ba680f7001c64e4077800e2d2203ac007171901ae0038bd080bb001c5cd4049800e2dd201ec007167900d60038b6a8053001cbbb402189be00ea005c5ab0455001e003803d0052017401a803300ea00840c0807b00d601dc005886b0f824a449618035006601d4010818100f601ac03b800b10d61f0402482a701c60672035c07b003619840148049006601aa03dc02901da00a44478035007a1a1400380330e3204a404787470e864cdc6698b8b067608b4077803a80eb00a479b803c80d703b409b4029807a0cec03d802903b100d60248035270a0124040405d8d0a03b4047403d806a012402e803d270901760248747028600f6024803d034201740358187009200cc01a871901f224641538f8d0f920c54438800a80d7017401e8007006600d45ec8b151786192c5df855d14d9017601e805d006a484202ec0490e8e00f40d08021009a0174046886b0f8200d401981872a220a9c9eb8b4501c62aaa02ec1a1011a21ac3e0806b006600d45ed80592a22331a01ec747009204fc0c3805d01da3ee401e8075012a01da03ac033001621ac3e0929129d100f60768fb900ba04fc0c38747009200ccb9180750f921f0c438800b16ee00f43a189d717163554b378d30807b17943a380070e3200f401d8743266e334c758809680eb4a4460182a680bb012412b807500ba1afca824075800e095c793874700921c643a18c9f03863642024c09f000e012403a86810bca30340a08021032a223c4ff81b300b20c34b668e81069a534a04fc07b00eb19fc03a833d005244da016c02d03ee53fa03ac67f02820084024800101da53fc19c82351d6e043c37286df11320822024c743009101a605980c8809301247dc819500d23034447800101da04e476d94c50092303447280071e4e3ee438c87472052611499b932b17162c2c04980e500ea0acc0f04049800e326c01a80490d0a0cf43a18b8129ca00d45808033045a0884365803a807319fc75b80388093)))) (q (q (ReplayFast.packedGroup 6 0x9eca1181f5047204b200cc0bf066a012c06784e7001e0004008803d1cca15c4055804f03c20254340801907aa17040178f092275033e05f80ed007a0cd414680251dda3934af696f32e9d02fe012805d27263f8c199905501da00440ed803d2762073caac881b10961ee4403846109660b1a01bc05920b606ea012c913004a011c0a980d101ea00dc19d914f019d00de07a8913004a00dc05f40f582a60002067c02502a63b4a012c92502a60004489803709ba485cabb80f51e9a033c06c817f0562009202ac05504f1054e0a980371eae057a0b5c1b31e65057eb398f3282a7244cbfb800f124a15b401b84dd1c7502b601982a6808357b419840378082485c01b829680831c5402084dd015a054c07982092b4505660df810682a71c5402084dd051600042b697c504c209fa09ac285053e45bc3e2813502761ee4010826f043e0a4c04982870271054601081930e2617ac137868111d6080c140941480630054002402f805600bc2f9803080973a1c0d9400382ea1c442f5804b0cf61ab435590df000500c6018820d215e19ec25497ba829f492492340cda3e60334af6414bae46052a04ac00f1f72003c3408057012a0e9c92c8e4a812b003c2f2868124fa015c472809502be16a413497bb00ae003c47280113092052e09381e0812b0ce404a80b5824e0262047c26902d5015e00783c11e6e1a3c19d8fb92aea023c11393311f720664b098373002203e4b58886e801f003c0588d8302fe011c0088057053a0634019815280af003c0a09054801f08140078373008e360c007805700db09a40ac405782fe177c0089051266d003e023817f00ae003c0c4810f0d2a041a02bc03302a2360c023817f00da02d402b817f000a08ec4e340b58bbe043c03d8887214901b6ad18133061a5bcc1a691650bd20b9c0a5400f82fe360c0238a23109e1ef43d388450f9600cc0a8833900221a4c0b6819d0206003c0a7807b0c36001c123825903da0294036827304d621bc159909a801f568c09988992ba60c340d18e8f069a003c2f9867d094a02d20b6c695020e03bc13a812f825e01d20a8c011008e05fc2ef8d8300ca00cc0a8902b02a7177c4818150817f00cc18a80be82a3043c0718fa0829f043c4f5807a829b45a40d6814c823b001400a89c709ce004401088ff009a442c92880ab008e047477d818905663bca094d05506861d1414489c704164f143df87cb26e60012093c0ab09cd00f602c8127000a00540088129062a053c0d080651f1a496c8068005007a03e4082804904ee476a0a7c12702a104a60938001025213442734129829e04a20a8c0ed09cd04a60008129022709a4089414f851a45a4000826902ce3b8c034814e8253049c002803d009200d4082801500224dc42a8939a824f09a419981d902ce1a0402381270312271a093c01100b209a4199822b03b2059c340811d051a01a48b48127065a1ecc09a81750cd619943348129029f09f405a4129808e09a400881570dc2054c318879902fe360c9da4127802201641348333045607640b38681023a0a34034916906b60a34000826902ce0ccc77680b5132e09f4771411d800a005418a81a100ca3e34b0b80ab1e39019e08e93b100ba3e8413a8066823b0a9c3e380ab02a1044e13b94a681cb4cdc3e3881d1239038e0c78e530531035e09580a5233e062a057c129015e467c03540d58f965f4c061c745031502ae4e380930409025e15480e909f901de04b80ab034d015e3a280c8807f014c7d840399f9e00e47e194b51f8a0ad403f8e2680730abc1568fc903ce3f12008c0c301c6084c01c8b5f0022175419c81d9266d0046071821301862d7c19c800501be004401f835b057a4a34720403f8022038c10980c301be2d7cb66833925620a441ad82b8802300440718213018600e406f8b5f2d9a047c19c8005007e0d9403b8057045a039406a92b10eb20aec06b939902fe3f6c0d78ead024e39e2072d55116da4a3415d405781be030c071821300722d7c01f83652d9a015c002407781be030c071821300722d7c01f836500225b3408f80bb000a065c08b810500ee08b4777977d04b501de822842f16da16cc21182690bb500feb66811f0672001401982b9000e54d415e829103d608b4946811322925b9481840118b9600e406180e304262d7c06f819f002200fc4d893b7266d00feb66925d06b254d2008c01101c6084c0618b5f01be5b3400285cf007e015e7778f672efa4a344338b4a807f038c10980c316be0ce42e7836701be5b340028039006a08b401f8b6d24ca4a3415d88bb1e82047477e814f1ff500fe0718213018600e406f8b5f2d9a17442e78339022e035401f87590a7214ec15d933704f203b497a82608023038c10980c316be44dc01c80df2d9a047c19c80050066004411685cf06ca0ae400382bd22921b8c37381eb251a081c5a6401181c6084c0618b5f01be5b340028039033e3bbc7b387b3254208c443381410022058201cc0e30426030c5af81b501c6084c06f96cd067200140728075007a04a4381803900ee0a243a2812b01da011c0c48e8903b205fcbc0824d04d100e606f8eef01c606d401c80e3042605b2008c681038a015c00841b581c6084c10a816d800a039427340e38002030c5af800900fa17542ec816d036a2ca4076891920ca068406880e30d12) (q (ReplayFast.packedGroup 6 0x1c108800100061ac40088057058a1d1401b403580061d1401a8019017603bc00382112c4e011c000801100ea00dc845881f0f3e443c34280eb2472023a01bc4d909ae0694070403580061ac402b402d8e8a000a00cc00702820842003c00700061d1435881f70666006400580ee803300c400186b10032271c27380110047061c96482428033000c3a28011053a1ac402b80b104364cdc02380330d1e01b2003c285053a000c358800516be005499b82a10e8a4e843e3819b01c22074003810700ae02c4102821b012e01c40234007853a2d7c002801500061ac414282a10f8a1ee43a2933727420384273824301de00dc039829502e1000e001800701da008c10a8065005a00d40508099041e0064048403589a21a2401a402d8006008c1d1802c806b16ac0c2402d800603b400382150342019400881c7076e03e47c84023800e000c10a8023034203b400140238066001c00180ed00220464b8f401981da011c0198011054e1f1442580fd02fe3a24068803e800f00640018215000e00042b884d101da0ce47768291051605349589550800f000c00c83390002001c0018019004603b4023800109a2004410a802d0102060c0c4800526e2206c42587b9035100b6001821501da05ca011c00101da08540cf8023023e568cb668899005a3a3c0b4922480470ce400080079d12001a00cc0010006085417b830d000a008c05d811b023e03b40088047031200640cb8105006a027c316898d009e083c0f0935f1de500d607680472fa61f347448847044100660768047023e085408d80bb006a006404f817f214a059412340238006008c0008e89007501069cd9370807703b40238011000a0c3410a817f007602040c1891f214900ee10a8339000a00ec0bf80ed008e0044020806b214a213440e808b001655641c8813e80830044002833901161544773920a807703b4023817f0bbe03840ff855126c6076c0774023842a0004186857109a2053410b40198ae2134407694ab1d52008cbc386a88007000c00c81411f424cdc09580310d1a020c0528f3700224a5c3df806f0316010426c824a806f132cbac81128033000c0a08fa10b56004499b8047003204ac01b80a503ba043c00280a3138600f40728298806f062c7d0820b00dd00660a08fa1266e16ac01b80a5050a003c023812b0032069413b80b100a600ec0f2854b2e65006609593370b5600dc05281411f42136409d80190146040c39e80e6803304ac7d0801104164662009c4712b45000e99b80110026000c04d818a8007000c02d80b5006a029400c817f021e004409c8103017e01ec12387cd0f2e04ac48780bc802700640bf800300b602d408188150f96004c01a80a5048e01ec05fd6cd061a22640b180f68027207c3cf88151042487400c800300b602d4019829d020604e40c589c3000a02f40099349241610ec03d85e50d0223944a3830d024e3d3a05ec2690a5d0066001805b016a00cc0008103017e205400c87cb034a062c002803d014a5f4c05e40bfa66e000405f85e30022067427d84f9070e507c4e189ff0379006602d800100064cdc05f80b5053a04e40818815103e4874410879f0026161421d8fb9003208d40c589c300b20014905807a816b589c02b405b8006004499b8fa100b6015c347820b00db023c26c90d311f606041c3887280b7028405a400380224cdc09c8047039a000c02d8fa103ca094202dc003001e011c008810302724cdc0008339017e00cc84588150f96016c0d2818b000a00f405297d300f604cc16d815480b7011c001810f0312073409c93370022003c00080bf2116206c42585ff0d92207c3cf881510420a7408180130032062c00289c32416149403d810102a900660878011006a0294487812a8027043c00885b3031604ac00c890f0149000e00781390022011c99b825d1f420004081812b017e422c40a921d00da03040c583d90e220674342805b0026000c35686ab0c4d03062d993490b0e10ec2f5813b2da2029205fc4d709b206940c5405b9132016a05ec0c700f5016e145805b0322089204dd3710009022e13481d88077099c01d81570f5e1502020c5e5050e03fc04d8f65128e05ec020406f850a01ba044c073000901be9d0800480d3085402b404b84d20cdc122404184ce036201bc035035624bc0078711006e3a1c000857107b20224171808b135d00de01a892f002202c40d5833b004a03e401b8e67131207f44d783b7038e34347ee4037806a24bc051802501f206ac0078711002202c419d8315006e15c41ec80c105c6022c85189ae806f0edc0e38fc2806b010401a8689010500d602080ed008e016400c829d004a004401e8035028605840fd84d90f7e4ebc01b817e806b00440768047004a00d412e811a806b00440238025031e00d4141811f0722088a01ac047031e0044012804b054a00d40378f8080970e44152936d0f8e207405e4041804a010499b803d09b20ccc02c807b0032002c102828302564cdc0ea829d0416282c1328387008e5c6c472814a8083016400c833300221d1408380330d621d1406484e7125a1f143dc86b10016090c102402f866a0a340204019817e0064017800101da1c4419a828d004a08da017c019017e00041ec803d0022139c146821d0e220cd4025802500d2002c2f58059009e02ac10c81e12bda) (ReplayFast.packedGroup 6 0x324a001c001042600040098003000a001c031801101f2005c188801500fe0edc90080ed022a01cc71b8e1f052a30e40828bf8802b001400380f90022018c039801500fa38aa00ac001000a018c0398009002e0c44390800701f2000c008807d1c6e0ab41578e2d1c6208f4129813d047e005200bc005000e03e40088063006601cc03e8e26802b004c0018005000e03440398c1d186a30a45fa80e904c5004e00082130026000c00280152446005c00c8c44802f005c00080050039006600080150026000c00280b100320076346905f21a6053c1364019800a431a00bc00120be02a200ac0010026000c0028007002a30946148c2b0d1a0a6c00885ab045e018c07c8e6b00e638b200ac013000600140038017002216ac07c8014802f001400180a70066018c03982c30002000c00385ab0022001407c806300260a6c00b88cd164a08bc3468e6b1c59005e00080110012152c9cf401580c603b43448c35188601f47358073053638b2009c001002e00543448003000a001c07c80330022133c2d5807d03b605144998fc91cd6004a00bc213000100560008213000a018c06880070b56001400a801700a6527200bc0010b56004400280072dfa527400080090a96001427e87451036517ca4c40158002000c0038011000a30e4616805326e2206c42596fd12a62e62009ce2705823f12007c341001b03ec0eb400b852a034459480ed1231001e0d88000800b03140004003a552000600185a9001600040b386850079000600285eb001e0034001800b00420044000802500260374389815b1f4e043c0ce8fa1014a054400e80a10256061c0d0800700ce04d478e8319051e3c7a009c001001a002c0088005002603b474491192bfa01940e981f308760a1c00a80ad03960234092805d02424e4c0e7961b010e4e2200ac0ed008e000c3e287bf10961f44300809d016603ba009c00f0002003400180250206062c052812900f5003e00086b120aa00142f5800d0006002c0108011003a00cc35889c709ce008c102400b80060dcc009800b020e16cc4e3800100ba000c0088025001e00cc057400f9eae000a005c0030b52002c0ae800b000203b400984db0022001400180251d1257f4588806508761c4c00780ad0f7e48749a4858b00ea04ec075400f89b602340929393024216cc90f400b802a0814005805901ba004c26d8011002e061c27381f7054e46643e285b30f4a003c081400b8062002c00bc00120a9002e00b8003002600440128187015a1f143d2800f020616cc06b83330015003e0c38003009a09d414a800e802f005400093b1026e04e40a180ab05f50056000905509ce024c00881871f0202b2009c003004a004c0358015000600942d4801702ba05da00bc003004a00040b780ed008e063c00893ab0f8e1e7491c8048802b000c01280288027000c01280e1042a030a003c10f0272024c095400580d2001c0768004800f00140018025281200147dc817f05620004001802524920f94009829b02de001c0c5401380223f9493980891d89001e0018025000249241f2800502fe0ac400380110302004c0bf8003004a041c03595b50d2a0a6c03091952fba4632009c03304ea0a9c3e287a5001f02240f84007810a000a002c00f008e05fc3208033000a0004001810b00ca05fc02385df0bf6213c3e4800702d60044056400782fe011c2ef80650bf6213c3e481a10cfe05fc00180251eb2017c86281b905364eb40c140058002000c08581a100ca05fc02385df004a037402c800719fe05f48628005053605bc035814901c5001e001810b00b2000400880771e650006001802500020ce40268111000e568cb66889901e2003400994ff03463a3c0138015251a00940ec867f03be09bc2868509258a015200ac003000204440128007001a004c007400d86e6000a003c00700d200040018025000e1c5c00681110672005c130850303b2003a006c01506720aec0018025000e1c5c00680f3002a229400b85050481005e0038003000204440bc800e802b00040018007114a26ea006c0030002001c452802b04a9001e006800700060004008804d000a0dcc74484e7002e005400180250e8a271c10281f700f6243c06a8794802f000c0008373000a3a240038025022e1d1408e818b020a01ea006c00300023a1c12a802b001a00f4106802e801b000c7438255051a00340fc40078006009408b81c306e6001a006c201019a012a003c00300ea000402680ef0022001400a81110142041c0ac809303c23bcc1598efa8007000c00c8007000200b408380bb04ea00cc00686470ca605fc02392cd01de004400280db006a03840e193710aa2206c40f87b90f1204c40f1812e801b00b405d8005002e03842a8800d038600cc0088040802f003401b802d000e000c358800f028203bc064817f035e006408382750002005c472809500ea4fec7944037800e006401680bb002200340008035006e011c0ac82c5028203ba006c007061a568c000801900061ac401d93fb007e00340ca81c1238e54f4ac2403f8032000c358803b27f6001cb6680df2b46060401680bb0002011c0a08095006e0b14077403b800e0c340168033000600640838275225900d60de8fb8800f001c81580028033006401680ba8033000c00c86b1040a000c0038211006a066402386530302))) (q (ReplayFast.packedGroup 4 0x23ec0844011800200140038017002a002c0768b29001a03e418892a900fa009471b924903920ab41f28e2c801b0e1c00580ed002e000c0038181030e58645e280e91779002e00b8003001a002c0c6801f030e03a45ed801d0615002e000800d000a068400380f90012004400582af055638842168f96802300140d0800701f200447ce400d8002001400a81a1000e03e4188800905ee000c011802700f240840068f9d016e246405c8a44801b00040128015000a001c07c8311001600340f491e31f15009e002800701f23e4400590c2804b001400380f91c42002c73840238002005418882f7000600242a580051746007cbe389ac8043004400480152552005c18882f70006152c0038adf18f234ec039892d020a04343e3401d8746005200bc01d000e6064000821300220014003807d01f2005a00fc003000a001c0a3401d8002002400180050e8a0044109801f0162008406981a1052a0072010c001001200143a28003003e02c401082130022001c07c822f002d0086008874514ea000400a874500120bdc001854b030e0a9c3e3881d09f2135c9548aee803b001400380f91f39006600080150622001c0288001002a0c440228008802f0a540398e36802b0004109800112660004392870d000a001c008803301f200e2009cc6f04ba) (q (ReplayFast.packedGroup 3 0xc440098002803702c4005400d8002005c00a80090622000c2a58a5b167600345be818d00a6048a006c001002e005452d807311c600140038b2900160cec07c80090e42000c347892b2a2a38dc1588b830032010c0658f35168d002e0008017002a0c4400180090a96002c076800d0022006c58b8b3b030e048c52d401b8002005c00a831105ee000c004854b2e1a5c1c1418187174900460108000801b000400b8005001603b4003801516520c4400482f70006152c00682a70f8e1e1c0088adf18f201cc0988105255234ea008c387000a001c00b800b01da2ca407c80e9002201cc15b801b05562b447f28fed0d1a) (ReplayFast.packedGroup 2 0x82130016000c10a80108007002c10a800b00263cdc000801500260024005868f2a2a00340028007002e2ca419d80f906220bdc001854b003207bc00781812e0e03a46378d290562446a009c001001a005c00a82f7000600242a5801b00260a0cb8680e900a6348a009c001000a001c00b80151652)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38359 : (runProg 6 (evenMask 217) (s38359,get4 s38359 0) p38359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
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
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38359 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7183,(R u1 Z5 1)⟩,⟨Z1054,Z4643,Z1054,Z1054⟩,⟨Z1829,Z5331,Z1829,Z1829⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6702 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3974 u76 76) u78 78),Z7367,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z4790 u76 76),Z1235,Z1235⟩,⟨Z1973,Z5475,Z1973,Z1973⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6813,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z493,Z4235,Z7613,Z493⟩,⟨(R u20 Z1403 20),(R (R Z4893 u76 76) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2166,Z5695,Z2166,Z2166⟩,⟨(R u57 Z3030 57),Z6911,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z864,Z4416,(R Z7810 u116 116),Z864⟩,⟨(R u65 Z1701 65),(R (R Z5046 u78 78) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2295,(R Z5837 u127 127),Z2295,Z2295⟩,⟨Z3425,Z7054,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,Z7221,(R u65 Z26 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4698,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1849,Z5371,Z1849,Z1849⟩,⟨Z2651,Z6734,Z2651,Z2651⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4014 u76 76),Z7506,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4811 u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2012 71),(R Z5508 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2852 117),Z6843,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z555,Z4279,Z7654,Z555⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4943 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2207,(R Z5731 u127 127),Z2207,Z2207⟩,⟨Z3107,Z6953,Z3107,Z3107⟩⟩,⟨⟨(R Z912 u84 84),Z4504,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1744,Z5213,Z1744,Z1744⟩,⟨(R Z2347 u125 125),Z5990,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z7095,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7259,(R u1 Z43 1)⟩,⟨Z1126,(R Z4731 u127 127),Z1126,Z1126⟩,⟨(R Z1895 u53 53),(R Z5396 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u20 Z2670 20),Z6754,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4062 u78 78),Z7533,(R u7 Z344 7)⟩,⟨Z1346,(R Z4846 u76 76),Z1346,Z1346⟩,⟨Z2057,(R Z5558 u127 127),Z2057,Z2057⟩,⟨(R (R Z2926 u116 116) u128 128),Z6865,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4316,(R Z7721 u116 116),Z625⟩,⟨Z1564,(R Z4967 u78 78),Z1564,Z1564⟩,⟨Z2237,Z5765,Z2237,Z2237⟩,⟨(R Z3237 u61 61),Z6983,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z968 u84 84),Z4548,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1764,(R Z5267 u127 127),Z1764,Z1764⟩,⟨(R u112 Z2432 112),Z6134,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,Z7128,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,Z7320,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4768 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5444,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u20 Z2686 20),(R Z6777 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z450,(R Z4104 u78 78),Z7587,Z450⟩,⟨Z1379,(R Z4866 u76 76),Z1379,Z1379⟩,⟨(R u121 Z2117 121),Z5661,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4363,(R Z7764 u116 116),(R u7 Z722 7)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5012 u78 78),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R Z2263 u48 48),Z5802,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3373,Z7026,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z985 20),(R Z4588 u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1813,Z5305,Z1813,Z1813⟩,⟨(R Z2530 u53 53),Z6506,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3613,Z7154,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,Z7203,(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1833,Z5352,Z1833,Z1833⟩,⟨(R Z2607 u116 116),Z6715,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3986 u76 76),(R Z7386 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z4796 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,(R Z5480 u127 127),Z1977,Z1977⟩,⟨(R u126 Z2812 126),Z6820,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z515,Z4248,Z7619,Z515⟩,⟨Z1410,(R Z4901 u76 76),Z1410,Z1410⟩,⟨Z2175,Z5700,Z2175,Z2175⟩,⟨(R u57 Z3034 57),Z6919,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u20 Z877 20),Z4472,Z7823,(R u20 Z877 20)⟩,⟨Z1717,(R Z5054 u78 78),Z1717,Z1717⟩,⟨(R (R Z2319 u46 46) u61 61),Z5860,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3439,Z7083,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,Z7227,(R u65 Z30 65)⟩,⟨Z1107,Z4703,Z1107,Z1107⟩,⟨Z1857,Z5376,Z1857,Z1857⟩,⟨Z2657,Z6739,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),(R Z4028 u76 76),Z7513,(R u7 Z317 7)⟩,⟨Z1316,(R Z4817 u76 76),Z1316,Z1316⟩,⟨(R u71 Z2019 71),Z5527,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,Z6849,Z2858,Z2858⟩⟩,⟨⟨Z562,Z4294,Z7691,Z562⟩,⟨Z1487,(R Z4949 u78 78),Z1487,Z1487⟩,⟨Z2217,Z5744,Z2217,Z2217⟩,⟨(R Z3121 u116 116),Z6960,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z916 u84 84),(R Z4510 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1752,(R Z5221 u127 127),Z1752,Z1752⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6010,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3517,Z7100,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,Z7267,(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R (R Z4736 u76 76) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),(R Z5407 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2674,Z6758,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z398 1),(R Z4074 u78 78),(R Z7559 u116 116),(R u1 Z398 1)⟩,⟨Z1358,(R Z4850 u76 76),Z1358,Z1358⟩,⟨(R u112 Z2064 112),Z5575,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2939 57),Z6869,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4328,Z7737,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1580 96),(R Z4977 u78 78),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2241,Z5776,Z2241,Z2241⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z973 20),Z4558,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1787,(R Z5276 u127 127),Z1787,Z1787⟩,⟨(R u112 Z2482 112),(R Z6162 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3570,Z7132,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7328,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z4775 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1956,Z5451,Z1956,Z1956⟩,⟨(R u117 Z2752 117),Z6796,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z459,(R Z4116 u78 78),Z7591,Z459⟩,⟨Z1387,(R Z4871 u76 76),Z1387,Z1387⟩,⟨(R u121 Z2125 121),Z5667,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4376,Z7779,(R u1 Z823 1)⟩,⟨Z1659,(R Z5018 u78 78),Z1659,Z1659⟩,⟨(R Z2268 u48 48),Z5808,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3380,Z7039,Z3380,Z3380⟩⟩,⟨⟨(R u20 Z989 20),Z4602,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1817,(R Z5312 u127 127),Z1817,Z1817⟩,⟨(R u121 Z2542 121),(R Z6562 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7159,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7207,(R u1 Z17 1)⟩,⟨Z1076,Z4684,Z1076,Z1076⟩,⟨Z1837,Z5358,Z1837,Z1837⟩,⟨(R Z2612 u116 116),Z6720,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z247,(R Z3996 u76 76),Z7490,Z247⟩,⟨(R u121 Z1271 121),(R Z4801 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),(R Z5487 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),Z6829,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4256,(R Z7628 u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 Z1427 96),(R Z4922 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2185,(R Z5707 u127 127),Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z6923,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z895,Z4482,(R Z7828 u116 116),Z895⟩,⟨Z1729,Z5194,Z1729,Z1729⟩,⟨Z2330,(R Z5867 u127 127),Z2330,Z2330⟩,⟨Z3447,Z7087,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7248,(R u65 Z34 65)⟩,⟨Z1115,Z4722,Z1115,Z1115⟩,⟨Z1866,(R Z5381 u127 127),Z1866,Z1866⟩,⟨(R Z2661 u116 116),Z6743,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4042 u76 76),(R Z7520 u116 116),(R u71 Z329 71)⟩,⟨Z1326,(R Z4824 u76 76),Z1326,Z1326⟩,⟨Z2024,Z5537,Z2024,Z2024⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨Z570,Z4303,Z7699,Z570⟩,⟨(R Z1498 u125 125),(R Z4954 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2224,(R Z5751 u127 127),Z2224,Z2224⟩,⟨(R u126 Z3206 126),(R Z6969 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z943,Z4524,Z943,Z943⟩,⟨Z1756,Z5249,Z1756,Z1756⟩,⟨Z2412,Z6058,Z2412,Z2412⟩,⟨Z3524,Z7107,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R Z7285 u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z4741 u76 76) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1919,Z5415,Z1919,Z1919⟩,⟨Z2678,Z6765,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z422 65),(R Z4083 u78 78),Z7568,(R u65 Z422 65)⟩,⟨Z1365,(R Z4856 u76 76),Z1365,Z1365⟩,⟨(R u112 Z2073 112),Z5584,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2946 57),Z6874,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4334,Z7750,(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z4993 u78 78),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2246,(R Z5782 u127 127),Z2246,Z2246⟩,⟨Z3327,(R Z6999 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z977 20),Z4570,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6362,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3589,Z7139,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3864,(R Z7341 u116 116),(R u20 Z158 20)⟩,⟨Z1177,(R Z4781 u76 76),Z1177,Z1177⟩,⟨Z1961,Z5462,Z1961,Z1961⟩,⟨(R u117 Z2761 117),(R Z6804 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z476,Z4194,(R Z7595 u116 116),Z476⟩,⟨Z1391,(R Z4877 u76 76),Z1391,Z1391⟩,⟨Z2136,Z5674,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6901,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4386,Z7791,(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),(R Z5023 u78 78),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u112 Z2273 112),(R Z5816 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3386,Z7043,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z996 20),Z4616,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,Z5318,Z1821,Z1821⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6610,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,(R Z7168 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7216,(R u65 Z21 65)⟩,⟨Z1088,(R Z4689 u127 127),Z1088,Z1088⟩,⟨Z1843,Z5363,Z1843,Z1843⟩,⟨Z2623,Z6725,Z2623,Z2623⟩⟩,⟨⟨Z270,(R Z4008 u76 76),Z7497,Z270⟩,⟨(R u121 Z1279 121),(R Z4805 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1996 7),Z5501,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2832,(R Z6837 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z548,Z4274,Z7639,Z548⟩,⟨Z1461,(R Z4935 u78 78),Z1461,Z1461⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨Z3071,(R Z6930 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z908,Z4495,(R Z7846 u116 116),Z908⟩,⟨Z1738,Z5205,Z1738,Z1738⟩,⟨(R Z2342 u125 125),Z5958,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,Z7091,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,Z7253,(R u1 Z39 1)⟩,⟨Z1121,(R Z4727 u127 127),Z1121,Z1121⟩,⟨(R Z1870 u116 116),Z5387,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2665,Z6748,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4056 u78 78),Z7525,(R u7 Z337 7)⟩,⟨Z1337,(R Z4840 u76 76),Z1337,Z1337⟩,⟨Z2053,Z5548,Z2053,Z2053⟩,⟨Z2908,Z6860,Z2908,Z2908⟩⟩,⟨⟨Z605,(R Z4310 u127 127),(R Z7710 u116 116),Z605⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z4960 u78 78),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2233,Z5756,Z2233,Z2233⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6974,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z961,Z4543,Z961,Z961⟩,⟨Z1760,(R Z5257 u127 127),Z1760,Z1760⟩,⟨(R Z2426 u48 48),Z6118,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3531,Z7121,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z7310,Z87⟩,⟨(R u7 Z1148 7),(R (R Z4746 u76 76) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨(R u20 Z2682 20),Z6770,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4088 u78 78),Z7581,(R u65 Z430 65)⟩,⟨Z1372,(R Z4860 u76 76),Z1372,Z1372⟩,⟨(R u57 Z2089 57),Z5654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),(R Z6879 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4350,(R Z7757 u116 116),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1637 96),(R (R Z5001 u78 78) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2256,Z5790,Z2256,Z2256⟩,⟨Z3353,Z7011,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z981 20),Z4582,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1799,Z5298,Z1799,Z1799⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6426,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3595,Z7147,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3880,Z7359,(R (R Z189 u72 72) u76 76)⟩,⟨(R u96 Z1210 96),(R Z4785 u76 76),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1968,Z5470,Z1968,Z1968⟩,⟨(R (R u117 Z2769 117) u125 125),Z6809,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4216,Z7605,(R (R Z489 u76 76) u78 78)⟩,⟨(R u20 Z1396 20),(R (R Z4882 u76 76) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5679 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6906,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z853 65),Z4411,Z7800,(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5034 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2280 112),Z5830,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3413,Z7047,Z3413,Z3413⟩⟩,⟨⟨(R Z1047 u53 53),Z4631,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1825,Z5324,Z1825,Z1825⟩,⟨(R (R Z2581 u54 54) u58 58),Z6638,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3656,Z7178,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,Z7185,(R u1 Z6 1)⟩,⟨(R u117 Z1056 117),Z4644,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1830,Z5337,Z1830,Z1830⟩,⟨Z2593,(R Z6710 u116 116),Z2593,Z2593⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3975 u76 76) u78 78),Z7380,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z4791 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1974,Z5476,Z1974,Z1974⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6814,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z500,Z4243,Z7614,Z500⟩,⟨Z1404,(R Z4895 u76 76),Z1404,Z1404⟩,⟨Z2167,Z5696,Z2167,Z2167⟩,⟨(R u57 Z3031 57),Z6912,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u20 Z866 20),(R Z4418 u127 127),Z7812,(R u20 Z866 20)⟩,⟨(R u65 Z1703 65),(R Z5048 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,Z7222,(R u65 Z27 65)⟩,⟨Z1103,Z4699,Z1103,Z1103⟩,⟨Z1851,(R Z5372 u127 127),Z1851,Z1851⟩,⟨Z2652,Z6735,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),(R Z4016 u76 76),Z7508,(R u7 Z304 7)⟩,⟨(R Z1312 u58 58),(R (R Z4812 u76 76) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u71 Z2013 71),Z5522,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2854 117),Z6844,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z556,Z4280,(R Z7676 u116 116),Z556⟩,⟨Z1475,(R Z4944 u78 78),Z1475,Z1475⟩,⟨Z2210,Z5740,Z2210,Z2210⟩,⟨(R (R Z3118 u116 116) u128 128),Z6955,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z913 u84 84),Z4506,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1746,Z5216,Z1746,Z1746⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5998,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3509,Z7096,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7261,(R u1 Z44 1)⟩,⟨Z1127,(R Z4732 u127 127),Z1127,Z1127⟩,⟨Z1899,Z5403,Z1899,Z1899⟩,⟨Z2671,Z6755,Z2671,Z2671⟩⟩,⟨⟨Z387,(R Z4063 u78 78),(R Z7544 u116 116),Z387⟩,⟨Z1347,(R Z4847 u76 76),Z1347,Z1347⟩,⟨Z2059,Z5564,Z2059,Z2059⟩,⟨(R Z2928 u128 128),Z6866,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z644,Z4322,(R Z7725 u116 116),Z644⟩,⟨Z1566,(R Z4969 u78 78),Z1566,Z1566⟩,⟨Z2238,Z5766,Z2238,Z2238⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6986,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z969,(R Z4552 u127 127),Z969,Z969⟩,⟨Z1765,Z5271,Z1765,Z1765⟩,⟨Z2438,Z6138,Z2438,Z2438⟩,⟨Z3566,Z7129,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7322,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4770 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1951,Z5445,Z1951,Z1951⟩,⟨(R u117 Z2746 117),Z6793,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z452,(R Z4112 u78 78),Z7588,Z452⟩,⟨Z1381,(R (R Z4867 u76 76) u127 127),Z1381,Z1381⟩,⟨(R u121 Z2119 121),(R Z5662 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4364,(R Z7766 u116 116),(R u7 Z723 7)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5013 u78 78),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2264 u48 48),Z5804,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3375,(R Z7029 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z986 20),Z4590,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1814,(R Z5306 u127 127),Z1814,Z1814⟩,⟨(R u121 Z2535 121),Z6514,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7155,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,Z7204,(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),Z4675,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1834,Z5353,Z1834,Z1834⟩,⟨(R Z2608 u116 116),Z6717,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3988 u76 76),Z7392,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1265 121),(R Z4797 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),Z5482,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),Z6822,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z517,(R Z4251 u127 127),Z7620,Z517⟩,⟨(R u20 Z1414 20),(R (R Z4902 u76 76) u127 127),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2177,(R Z5701 u127 127),Z2177,Z2177⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u20 Z878 20),Z4474,Z7824,(R u20 Z878 20)⟩,⟨Z1723,(R (R Z5055 u78 78) u127 127),Z1723,Z1723⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5861 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z7084,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7242,(R u65 Z31 65)⟩,⟨Z1108,Z4704,Z1108,Z1108⟩,⟨Z1859,Z5377,Z1859,Z1859⟩,⟨Z2658,Z6740,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),(R Z4030 u76 76),Z7515,(R u71 Z325 71)⟩,⟨Z1317,(R Z4820 u76 76),Z1317,Z1317⟩,⟨(R u71 Z2021 71),Z5529,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2863 117),Z6850,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z566,Z4295,Z7693,Z566⟩,⟨(R Z1495 u125 125),(R Z4950 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2220,Z5745,Z2220,Z2220⟩,⟨(R (R Z3123 u116 116) u128 128),Z6961,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z917,(R Z4512 u127 127),Z917,Z917⟩,⟨Z1753,Z5233,Z1753,Z1753⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6014,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R Z7270 u116 116),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R (R Z4737 u76 76) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),Z5409,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u20 Z2675 20),Z6759,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4076 u78 78),(R Z7562 u116 116),(R u65 Z415 65)⟩,⟨Z1361,(R Z4851 u76 76),Z1361,Z1361⟩,⟨(R u112 Z2067 112),(R Z5576 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2940 57),Z6870,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4330,(R Z7739 u116 116),(R Z650 u78 78)⟩,⟨(R u96 Z1581 96),(R (R Z4978 u78 78) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨Z3319,Z6995,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z974 20),Z4560,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1788,Z5279,Z1788,Z1788⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6166,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3572,Z7133,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7329,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4776 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,Z5452,Z1957,Z1957⟩,⟨(R u117 Z2755 117),Z6799,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z461,(R (R Z4118 u78 78) u127 127),Z7592,Z461⟩,⟨Z1388,(R Z4873 u76 76),Z1388,Z1388⟩,⟨(R u121 Z2126 121),Z5669,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6895,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z827 1),Z4380,Z7782,(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R Z5019 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2269 112),Z5809,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z990 20),Z4603,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1818,Z5315,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3641,Z7163,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7209,(R u1 Z18 1)⟩,⟨Z1077,Z4686,Z1077,Z1077⟩,⟨Z1838,Z5360,Z1838,Z1838⟩,⟨Z2613,Z6722,Z2613,Z2613⟩⟩,⟨⟨Z267,(R Z4002 u76 76),Z7491,Z267⟩,⟨(R u121 Z1274 121),(R Z4802 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),Z5496,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6832,Z2825,Z2825⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4260,(R Z7632 u116 116),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 Z1433 96),(R Z4927 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2186,Z5715,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z6924,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z897,Z4490,(R Z7830 u116 116),Z897⟩,⟨Z1734,Z5196,Z1734,Z1734⟩,⟨Z2334,(R Z5868 u127 127),Z2334,Z2334⟩,⟨Z3449,Z7088,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7249,(R u1 Z36 1)⟩,⟨Z1116,Z4723,Z1116,Z1116⟩,⟨(R Z1867 u116 116),Z5382,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2662 u116 116),Z6744,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4044 u76 76),Z7522,(R u71 Z332 71)⟩,⟨Z1328,(R (R Z4825 u76 76) u127 127),Z1328,Z1328⟩,⟨Z2030,Z5540,Z2030,Z2030⟩,⟨Z2884,Z6857,Z2884,Z2884⟩⟩,⟨⟨(R Z572 u16 16),Z4304,Z7701,(R Z572 u16 16)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z4956 u78 78),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2226,(R Z5752 u127 127),Z2226,Z2226⟩,⟨(R u126 Z3207 126),Z6971,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z954,Z4531,Z954,Z954⟩,⟨Z1757,Z5252,Z1757,Z1757⟩,⟨Z2413,(R Z6094 u116 116),Z2413,Z2413⟩,⟨Z3527,Z7108,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R Z7288 u116 116),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R Z4742 u76 76) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,(R Z5416 u127 127),Z1924,Z1924⟩,⟨(R u20 Z2679 20),Z6766,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4084 u78 78),Z7569,(R u65 Z424 65)⟩,⟨Z1368,(R Z4857 u76 76),Z1368,Z1368⟩,⟨(R Z2079 u72 72),(R Z5585 u127 127),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z2947 57),Z6875,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4336,(R Z7752 u116 116),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1633 96),(R Z4996 u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2250,Z5786,Z2250,Z2250⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z978 20),Z4571,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1794,(R Z5284 u127 127),Z1794,Z1794⟩,⟨(R u112 Z2491 112),(R Z6394 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3591,Z7141,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3866,Z7347,(R u20 Z161 20)⟩,⟨Z1182,(R Z4782 u76 76),Z1182,Z1182⟩,⟨Z1962,(R Z5463 u127 127),Z1962,Z1962⟩,⟨(R u117 Z2764 117),Z6806,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z486,Z4196,Z7596,Z486⟩,⟨Z1392,(R Z4878 u76 76),Z1392,Z1392⟩,⟨Z2145,Z5675,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6903,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4388,(R Z7792 u116 116),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),(R Z5024 u78 78),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u112 Z2274 112),Z5825,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3388,Z7044,Z3388,Z3388⟩⟩,⟨⟨Z1023,(R Z4618 u127 127),Z1023,Z1023⟩,⟨Z1822,Z5319,Z1822,Z1822⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6614,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,(R Z7170 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7217,(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4690 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1845,Z5364,Z1845,Z1845⟩,⟨Z2632,Z6726,Z2632,Z2632⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4010 u76 76),(R Z7499 u116 116),(R (R Z294 u72 72) u78 78)⟩,⟨(R u121 Z1280 121),(R Z4807 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1997 7),(R Z5502 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u53 53),Z6840,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z549,Z4275,(R Z7641 u116 116),Z549⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4936 u78 78) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2194,Z5723,Z2194,Z2194⟩,⟨(R u64 Z3088 64),Z6946,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z909,Z4496,(R Z7849 u116 116),Z909⟩,⟨Z1740,Z5206,Z1740,Z1740⟩,⟨(R Z2344 u125 125),Z5974,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3455,Z7092,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,Z7254,(R u1 Z40 1)⟩,⟨Z1123,(R Z4728 u127 127),Z1123,Z1123⟩,⟨Z1871,Z5388,Z1871,Z1871⟩,⟨Z2667,Z6750,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z338 7),(R Z4058 u78 78),Z7526,(R u7 Z338 7)⟩,⟨Z1339,(R Z4841 u76 76),Z1339,Z1339⟩,⟨(R Z2054 u48 48),Z5549,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2914,(R Z6861 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z609,(R Z4311 u127 127),Z7712,Z609⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z4963 u78 78),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2234,Z5758,Z2234,Z2234⟩,⟨(R u64 Z3220 64),Z6976,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z964 u84 84),Z4544,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1761,Z5262,Z1761,Z1761⟩,⟨Z2427,Z6122,Z2427,Z2427⟩,⟨Z3533,Z7122,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7311,Z88⟩,⟨(R u7 Z1149 7),(R (R Z4748 u76 76) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,Z5428,Z1937,Z1937⟩,⟨Z2683,Z6772,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z431 65),(R Z4100 u78 78),Z7582,(R u65 Z431 65)⟩,⟨Z1373,(R Z4862 u76 76),Z1373,Z1373⟩,⟨(R u57 Z2095 57),Z5657,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z6881 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4358,Z7759,(R u7 Z716 7)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5002 u78 78),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2257,Z5793,Z2257,Z2257⟩,⟨Z3355,(R Z7014 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u20 Z982 20),Z4583,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1802,Z5300,Z1802,Z1802⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6442 u116 116),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3608,Z7148,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3881,(R Z7360 u116 116),(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 Z1217 96),(R Z4787 u76 76),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1969,Z5471,Z1969,Z1969⟩,⟨(R (R u117 Z2770 117) u125 125),Z6810,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z490 u76 76),Z4220,Z7607,(R Z490 u76 76)⟩,⟨Z1397,(R Z4889 u76 76),Z1397,Z1397⟩,⟨(R (R Z2161 u46 46) u58 58),Z5685,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6907,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4412,(R Z7801 u116 116),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R (R Z5035 u78 78) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2282,(R Z5831 u127 127),Z2282,Z2282⟩,⟨Z3415,Z7048,Z3415,Z3415⟩⟩,⟨⟨(R Z1049 u53 53),Z4639,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1826,Z5325,Z1826,Z1826⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6646 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3658,Z7179,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R Z7186 u116 116),(R u1 Z7 1)⟩,⟨(R u117 Z1058 117),(R Z4646 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1831,Z5338,Z1831,Z1831⟩,⟨Z2596,Z6713,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3976 u76 76) u78 78),Z7383,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z4793 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1975,Z5478,Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6816 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z503,Z4246,(R Z7616 u116 116),Z503⟩,⟨(R u20 Z1408 20),(R Z4896 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2171,(R Z5697 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z6915 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z873,(R Z4419 u127 127),(R Z7813 u116 116),Z873⟩,⟨(R u65 Z1704 65),(R Z5049 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5855,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z7062,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,Z7223,(R u65 Z28 65)⟩,⟨Z1105,Z4700,Z1105,Z1105⟩,⟨Z1853,Z5373,Z1853,Z1853⟩,⟨Z2655,Z6737,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R Z4020 u76 76),(R Z7510 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4814 u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z5523,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2855 117),Z6845,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z560,Z4284,(R Z7683 u116 116),Z560⟩,⟨Z1476,(R Z4946 u78 78),Z1476,Z1476⟩,⟨Z2212,Z5741,Z2212,Z2212⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6957 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z914 u84 84),Z4507,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1749,Z5219,Z1749,Z1749⟩,⟨(R u126 Z2380 126),Z6002,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,Z7097,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z7262,(R u65 Z62 65)⟩,⟨Z1128,(R (R Z4734 u76 76) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1900 117),Z5405,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2672,Z6756,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),(R Z4064 u78 78),(R Z7550 u116 116),(R u1 Z389 1)⟩,⟨Z1349,(R (R Z4848 u76 76) u127 127),Z1349,Z1349⟩,⟨(R u112 Z2061 112),(R Z5565 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6867 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4324,(R Z7728 u116 116),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1574 u32 32),(R Z4973 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2239,(R Z5767 u127 127),Z2239,Z2239⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6987,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u20 Z971 20),Z4554,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1773,Z5274,Z1773,Z1773⟩,⟨(R (R Z2453 u79 79) u127 127),Z6154,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3568,Z7130,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,Z7325,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4772 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1954,Z5448,Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z6794,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z453,(R Z4114 u78 78),Z7589,Z453⟩,⟨Z1384,(R Z4868 u76 76),Z1384,Z1384⟩,⟨(R u121 Z2121 121),Z5663,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4366 u127 127),(R Z7768 u116 116),(R u7 Z725 7)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5015 u78 78),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2266,Z5805,Z2266,Z2266⟩,⟨Z3376,(R Z7032 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u20 Z987 20),Z4592,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1815,Z5310,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6518,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3632,(R Z7156 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7205,(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),Z4682,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1835,Z5354,Z1835,Z1835⟩,⟨(R Z2610 u116 116),Z6718,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3990 u76 76),(R Z7393 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1268 121),(R (R Z4798 u76 76) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z5485,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z6823,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,(R Z4252 u127 127),(R Z7621 u116 116),Z519⟩,⟨(R u96 Z1421 96),(R (R Z4903 u76 76) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2180,Z5705,Z2180,Z2180⟩,⟨(R u121 Z3047 121),Z6921,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u20 Z879 20),Z4478,(R Z7825 u116 116),(R u20 Z879 20)⟩,⟨Z1724,(R (R Z5056 u78 78) u127 127),Z1724,Z1724⟩,⟨Z2323,(R Z5862 u127 127),Z2323,Z2323⟩,⟨Z3443,Z7085,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7244,(R u65 Z32 65)⟩,⟨Z1109,(R Z4706 u127 127),Z1109,Z1109⟩,⟨Z1862,Z5379,Z1862,Z1862⟩,⟨Z2659,Z6741,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),(R Z4031 u76 76),Z7516,(R u71 Z326 71)⟩,⟨Z1322,(R Z4821 u76 76),Z1322,Z1322⟩,⟨(R u71 Z2022 71),Z5530,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2864 117),Z6852,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z567 u16 16),Z4296,(R Z7695 u116 116),(R Z567 u16 16)⟩,⟨(R Z1496 u125 125),(R (R Z4951 u78 78) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2222,(R Z5746 u127 127),Z2222,Z2222⟩,⟨(R u126 Z3204 126),Z6963,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u20 Z922 20),Z4518,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1754,(R Z5234 u127 127),Z1754,Z1754⟩,⟨(R u126 Z2391 126),(R Z6022 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7103,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7274,(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R Z4739 u76 76) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1911 117),Z5410,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u20 Z2676 20),Z6760,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4080 u78 78),(R Z7566 u116 116),(R u65 Z418 65)⟩,⟨Z1363,(R Z4853 u76 76),Z1363,Z1363⟩,⟨Z2068,Z5579,Z2068,Z2068⟩,⟨(R u57 Z2941 57),Z6871,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4331,(R Z7746 u116 116),(R Z651 u79 79)⟩,⟨(R u96 Z1584 96),(R Z4991 u78 78),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2244,(R Z5778 u127 127),Z2244,Z2244⟩,⟨Z3321,Z6997,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z975 20),Z4566,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨(R u112 Z2485 112),(R Z6226 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3574,Z7134,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7332,Z141⟩,⟨(R u71 Z1174 71),(R Z4778 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1959,(R Z5453 u127 127),Z1959,Z1959⟩,⟨(R u117 Z2757 117),Z6800,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z462,(R (R Z4120 u78 78) u127 127),Z7593,Z462⟩,⟨Z1389,(R Z4874 u76 76),Z1389,Z1389⟩,⟨(R u121 Z2128 121),Z5670,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6896,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4382,Z7783,(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R Z5020 u78 78) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2270,Z5814,Z2270,Z2270⟩,⟨Z3384,Z7041,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z992 20),Z4610,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1819,Z5316,Z1819,Z1819⟩,⟨(R u121 Z2547 121),(R Z6594 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7165 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7211,(R u65 Z19 65)⟩,⟨Z1079,Z4687,Z1079,Z1079⟩,⟨Z1839,Z5361,Z1839,Z1839⟩,⟨Z2619,Z6723,Z2619,Z2619⟩⟩,⟨⟨Z268,(R Z4004 u76 76),Z7494,Z268⟩,⟨(R u121 Z1276 121),(R Z4803 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1992 7),Z5497,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6833,Z2830,Z2830⟩⟩,⟨⟨(R Z543 u76 76),Z4266,Z7634,(R Z543 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4931 u78 78),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2187,(R Z5716 u127 127),Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z6926,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z899,Z4492,(R Z7832 u116 116),Z899⟩,⟨Z1735,Z5198,Z1735,Z1735⟩,⟨Z2336,(R Z5872 u127 127),Z2336,Z2336⟩,⟨Z3451,Z7089,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,Z7251,(R u1 Z37 1)⟩,⟨Z1118,Z4724,Z1118,Z1118⟩,⟨(R Z1868 u116 116),Z5384,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2663 u116 116),Z6745,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4046 u76 76) u127 127),Z7523,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1331,(R Z4838 u76 76),Z1331,Z1331⟩,⟨Z2042,(R Z5541 u127 127),Z2042,Z2042⟩,⟨Z2888,Z6858,Z2888,Z2888⟩⟩,⟨⟨Z599,Z4307,Z7705,Z599⟩,⟨(R u126 Z1533 126),(R Z4957 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2228,Z5753,Z2228,Z2228⟩,⟨(R u126 Z3208 126),Z6972,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z956,Z4532,Z956,Z956⟩,⟨Z1758,Z5255,Z1758,Z1758⟩,⟨(R Z2422 u48 48),Z6102,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3528,Z7118,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7308,(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R (R Z4743 u76 76) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,(R Z5417 u127 127),Z1925,Z1925⟩,⟨Z2680,Z6767,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z427 65),(R Z4086 u78 78),Z7572,(R u65 Z427 65)⟩,⟨Z1369,(R (R Z4858 u76 76) u127 127),Z1369,Z1369⟩,⟨Z2083,(R Z5586 u127 127),Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6876 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4340,Z7753,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1634 96),(R Z4999 u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2251,(R Z5787 u127 127),Z2251,Z2251⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z979 20),Z4578,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1796,Z5290,Z1796,Z1796⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6406,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3593,Z7145,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3868,Z7356,Z163⟩,⟨(R u20 Z1195 20),(R (R Z4783 u76 76) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1963,Z5464,Z1963,Z1963⟩,⟨(R (R u117 Z2766 117) u125 125),Z6807,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4200,Z7599,(R (R Z487 u76 76) u78 78)⟩,⟨Z1393,(R Z4880 u76 76),Z1393,Z1393⟩,⟨Z2151,Z5677,Z2151,Z2151⟩,⟨Z3018,Z6904,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z849 65),Z4392,Z7798,(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5027 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2276,Z5826,Z2276,Z2276⟩,⟨Z3390,Z7045,Z3390,Z3390⟩⟩,⟨⟨Z1044,(R Z4620 u127 127),Z1044,Z1044⟩,⟨Z1823,Z5321,Z1823,Z1823⟩,⟨Z2560,(R Z6622 u116 116),Z2560,Z2560⟩,⟨Z3651,Z7174,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7219,(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4691 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1846,Z5367,Z1846,Z1846⟩,⟨Z2635,(R Z6729 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4011 u76 76),Z7501,(R (R Z295 u72 72) u78 78)⟩,⟨Z1288,(R Z4808 u76 76),Z1288,Z1288⟩,⟨(R u71 Z2007 71),Z5506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z6841,Z2850,Z2850⟩⟩,⟨⟨Z550,Z4276,Z7646,Z550⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4937 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2196,(R Z5724 u127 127),Z2196,Z2196⟩,⟨(R u64 Z3090 64),Z6949,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z910,Z4502,Z910,Z910⟩,⟨Z1741,(R Z5207 u127 127),Z1741,Z1741⟩,⟨(R Z2345 u125 125),Z5978,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,(R Z7093 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7255 u116 116),(R u1 Z41 1)⟩,⟨Z1124,(R Z4729 u127 127),Z1124,Z1124⟩,⟨Z1893,(R Z5389 u127 127),Z1893,Z1893⟩,⟨Z2668,Z6751,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),(R Z4059 u78 78),Z7527,(R u7 Z340 7)⟩,⟨Z1340,(R Z4843 u76 76),Z1340,Z1340⟩,⟨(R Z2055 u48 48),(R Z5550 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2920,Z6863,Z2920,Z2920⟩⟩,⟨⟨Z620,(R Z4312 u127 127),Z7714,Z620⟩,⟨(R u126 Z1544 126),(R Z4964 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2235,Z5759,Z2235,Z2235⟩,⟨(R u64 Z3221 64),Z6978,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z966 u84 84),Z4546,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1762,Z5265,Z1762,Z1762⟩,⟨(R u112 Z2428 112),Z6126,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3534,Z7124,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7314,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4749 u76 76) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5429,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u20 Z2684 20),Z6773,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z436,(R Z4102 u78 78),Z7584,Z436⟩,⟨Z1375,(R Z4863 u76 76),Z1375,Z1375⟩,⟨(R u121 Z2112 121),Z5658,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),(R Z6883 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4360,(R Z7761 u116 116),(R u7 Z719 7)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5010 u78 78),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2258,Z5794,Z2258,Z2258⟩,⟨Z3359,(R Z7020 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z983 20),Z4584,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1805,Z5301,Z1805,Z1805⟩,⟨Z2507,Z6494,Z2507,Z2507⟩,⟨Z3610,(R Z7150 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3915,Z7364,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1223 96),(R Z4788 u76 76),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1971,(R Z5472 u127 127),Z1971,Z1971⟩,⟨(R (R u117 Z2771 117) u125 125),Z6811,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),Z4224,Z7608,(R Z491 u78 78)⟩,⟨Z1398,(R Z4891 u76 76),Z1398,Z1398⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5686 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6908,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z856 65),Z4414,Z7808,(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5044 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2285 112),Z5835,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3422,Z7049,Z3422,Z3422⟩⟩,⟨⟨Z1051,Z4640,Z1051,Z1051⟩,⟨Z1827,(R Z5326 u127 127),Z1827,Z1827⟩,⟨(R Z2584 u58 58),(R Z6682 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3661,Z7180,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,Z7202,(R u1 Z9 1)⟩,⟨Z1060,(R Z4648 u127 127),Z1060,Z1060⟩,⟨Z1832,(R Z5339 u127 127),Z1832,Z1832⟩,⟨Z2605,Z6714,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3984 u76 76),Z7384,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),(R Z4794 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1976,Z5479,Z1976,Z1976⟩,⟨(R u126 Z2809 126),Z6818,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z514,Z4247,Z7618,Z514⟩,⟨(R u20 Z1409 20),(R (R Z4897 u76 76) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2173,Z5699,Z2173,Z2173⟩,⟨(R u57 Z3033 57),Z6918,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u20 Z875 20),(R Z4420 u127 127),(R Z7815 u116 116),(R u20 Z875 20)⟩,⟨Z1712,(R (R Z5050 u78 78) u127 127),Z1712,Z1712⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5856 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,Z7082,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7225 u116 116),(R u65 Z29 65)⟩,⟨Z1106,Z4702,Z1106,Z1106⟩,⟨Z1855,Z5374,Z1855,Z1855⟩,⟨Z2656,Z6738,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),(R Z4026 u76 76),Z7512,(R u7 Z315 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4816 u76 76),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z5526,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,(R Z6846 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z561,Z4292,Z7690,Z561⟩,⟨Z1485,(R Z4947 u78 78),Z1485,Z1485⟩,⟨Z2213,(R Z5742 u127 127),Z2213,Z2213⟩,⟨(R Z3120 u128 128),Z6959,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z915,Z4508,Z915,Z915⟩,⟨Z1750,Z5220,Z1750,Z1750⟩,⟨(R u126 Z2382 126),Z6006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,Z7098,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7266,(R u65 Z63 65)⟩,⟨Z1129,(R (R Z4735 u76 76) u78 78),Z1129,Z1129⟩,⟨Z1902,Z5406,Z1902,Z1902⟩,⟨(R u20 Z2673 20),Z6757,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4068 u78 78),Z7556,(R u1 Z392 1)⟩,⟨Z1355,(R Z4849 u76 76),Z1355,Z1355⟩,⟨Z2062,Z5574,Z2062,Z2062⟩,⟨(R (R Z2930 u116 116) u128 128),Z6868,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4326,Z7735,(R (R Z647 u78 78) u79 79)⟩,⟨Z1579,(R Z4976 u78 78),Z1579,Z1579⟩,⟨Z2240,Z5774,Z2240,Z2240⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6988,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u20 Z972 20),Z4556,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1777,Z5275,Z1777,Z1777⟩,⟨(R u112 Z2481 112),Z6158,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3569,Z7131,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7326,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4774 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1955,Z5449,Z1955,Z1955⟩,⟨(R u117 Z2751 117),Z6795,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z456,(R Z4115 u78 78),Z7590,Z456⟩,⟨Z1386,(R Z4870 u76 76),Z1386,Z1386⟩,⟨(R u121 Z2123 121),Z5666,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6891,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4368 u127 127),Z7778,(R u1 Z817 1)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5016 u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2267 u48 48),(R Z5806 u127 127),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3378,Z7037,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z988 20),Z4598,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1816,(R Z5311 u127 127),Z1816,Z1816⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7158,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7206,(R u1 Z16 1)⟩,⟨Z1070,Z4683,Z1070,Z1070⟩,⟨Z1836,Z5357,Z1836,Z1836⟩,⟨Z2611,Z6719,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3992 u76 76),Z7489,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),(R Z4799 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),Z5486,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),(R Z6827 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z535,Z4254,Z7623,Z535⟩,⟨Z1424,(R Z4921 u78 78),Z1424,Z1424⟩,⟨Z2183,(R Z5706 u127 127),Z2183,Z2183⟩,⟨(R u121 Z3048 121),Z6922,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z882,Z4480,Z7827,Z882⟩,⟨Z1726,Z5193,Z1726,Z1726⟩,⟨Z2325,Z5866,Z2325,Z2325⟩,⟨Z3446,Z7086,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R Z7246 u116 116),(R u65 Z33 65)⟩,⟨Z1114,(R Z4707 u127 127),Z1114,Z1114⟩,⟨(R Z1865 u116 116),Z5380,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2660 u116 116),Z6742,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4038 u76 76),Z7518,(R u71 Z328 71)⟩,⟨Z1325,(R Z4823 u76 76),Z1325,Z1325⟩,⟨(R u71 Z2023 71),(R Z5531 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2876 u127 127),(R Z6854 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z569 u16 16),Z4302,Z7698,(R Z569 u16 16)⟩,⟨(R Z1497 u125 125),(R Z4952 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨(R u126 Z3205 126),Z6965,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u20 Z926 20),Z4520,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1755,Z5248,Z1755,Z1755⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨Z3522,(R Z7105 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z7278,(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z4740 u76 76) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1914 117),(R Z5411 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,(R Z6762 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z421 65),(R Z4082 u78 78),Z7567,(R u65 Z421 65)⟩,⟨Z1364,(R Z4854 u76 76),Z1364,Z1364⟩,⟨(R u112 Z2070 112),(R Z5580 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2945 57),(R Z6872 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,Z4332,Z7749,Z657⟩,⟨Z1590,(R Z4992 u78 78),Z1590,Z1590⟩,⟨Z2245,Z5781,Z2245,Z2245⟩,⟨Z3323,Z6998,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z976 20),Z4568,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1790,Z5282,Z1790,Z1790⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6358,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3575,(R Z7135 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3863,Z7333,(R u20 Z155 20)⟩,⟨(R u71 Z1175 71),(R Z4779 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1960,Z5461,Z1960,Z1960⟩,⟨(R u117 Z2758 117),Z6802,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z464,Z4192,Z7594,Z464⟩,⟨Z1390,(R (R Z4875 u76 76) u127 127),Z1390,Z1390⟩,⟨Z2131,(R Z5671 u127 127),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4384,(R Z7785 u116 116),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5021 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2271,(R Z5815 u127 127),Z2271,Z2271⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z994 20),Z4614,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1820,Z5317,Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7167,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7213 u116 116),(R u65 Z20 65)⟩,⟨Z1082,Z4688,Z1082,Z1082⟩,⟨Z1842,(R Z5362 u127 127),Z1842,Z1842⟩,⟨Z2620,Z6724,Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4006 u76 76),Z7495,Z269⟩,⟨(R u121 Z1277 121),(R Z4804 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1995 7),(R Z5498 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2831,Z6835,Z2831,Z2831⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4268,Z7637,(R (R Z544 u76 76) u79 79)⟩,⟨Z1447,(R Z4934 u78 78),Z1447,Z1447⟩,⟨Z2188,Z5719,Z2188,Z2188⟩,⟨(R Z3069 u127 127),Z6929,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z907,Z4494,(R Z7844 u116 116),Z907⟩,⟨Z1736,Z5199,Z1736,Z1736⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨Z3452,Z7090,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,Z7252,(R u1 Z38 1)⟩,⟨Z1119,(R Z4726 u127 127),Z1119,Z1119⟩,⟨(R Z1869 u116 116),Z5385,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2664 u116 116),(R Z6746 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4048 u76 76) u127 127),Z7524,(R u7 Z335 7)⟩,⟨Z1336,(R Z4839 u76 76),Z1336,Z1336⟩,⟨(R Z2052 u48 48),Z5542,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2897,Z6859,Z2897,Z2897⟩⟩,⟨⟨Z602,Z4308,Z7708,Z602⟩,⟨(R u126 Z1535 126),(R Z4958 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2230,Z5755,Z2230,Z2230⟩,⟨(R u126 Z3209 126),Z6973,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z958,Z4535,Z958,Z958⟩,⟨Z1759,Z5256,Z1759,Z1759⟩,⟨(R Z2423 u48 48),Z6114,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3530,Z7119,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7309,(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R Z4745 u76 76) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z5420,Z1928,Z1928⟩,⟨(R u20 Z2681 20),Z6769,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4087 u78 78),Z7578,(R u65 Z428 65)⟩,⟨Z1370,(R Z4859 u76 76),Z1370,Z1370⟩,⟨(R u57 Z2086 57),Z5653,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),Z6878,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4348,Z7754,(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5000 u78 78),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2252,(R Z5788 u127 127),Z2252,Z2252⟩,⟨Z3352,Z7005,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z980 20),Z4579,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1797,(R Z5291 u127 127),Z1797,Z1797⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6410,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3594,Z7146,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3875,Z7358,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1201 20),(R Z4784 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1965,Z5465,Z1965,Z1965⟩,⟨(R (R u117 Z2767 117) u125 125),Z6808,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4211,Z7601,(R (R Z488 u76 76) u78 78)⟩,⟨Z1394,(R Z4881 u76 76),Z1394,Z1394⟩,⟨(R (R Z2157 u46 46) u58 58),Z5678,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6905,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4403,Z7799,(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5033 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2279 112),(R Z5827 u127 127),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,Z7046,Z3412,Z3412⟩⟩,⟨⟨(R Z1046 u53 53),Z4628,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1824,Z5322,Z1824,Z1824⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3653,Z7175,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,Z7220,(R u65 Z25 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4692 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1848,Z5368,Z1848,Z1848⟩,⟨Z2637,Z6731,Z2637,Z2637⟩⟩,⟨⟨(R Z296 u72 72),(R Z4012 u76 76),Z7503,(R Z296 u72 72)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4810 u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2010 71),(R Z5507 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u53 53),Z6842,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z554,Z4278,(R Z7650 u116 116),Z554⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4940 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2198,Z5730,Z2198,Z2198⟩,⟨(R Z3095 u58 58),Z6950,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z911 u84 84),Z4503,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1743,Z5210,Z1743,Z1743⟩,⟨(R Z2346 u125 125),Z5986,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3458,Z7094,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7258,(R u1 Z42 1)⟩,⟨Z1125,(R Z4730 u127 127),Z1125,Z1125⟩,⟨(R Z1894 u53 53),Z5395,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2669,Z6753,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),(R Z4060 u78 78),(R Z7529 u116 116),(R u7 Z341 7)⟩,⟨Z1341,(R Z4844 u76 76),Z1341,Z1341⟩,⟨(R Z2056 u48 48),Z5557,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6864,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z621,Z4314,(R Z7716 u116 116),Z621⟩,⟨Z1553,(R (R Z4965 u78 78) u127 127),Z1553,Z1553⟩,⟨Z2236,(R Z5760 u127 127),Z2236,Z2236⟩,⟨Z3231,(R Z6980 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z967 u84 84),Z4547,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1763,Z5266,Z1763,Z1763⟩,⟨(R u112 Z2429 112),Z6130,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3563,(R Z7126 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7318 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4750 u76 76) u78 78) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5443,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u20 Z2685 20),Z6775,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z440,(R Z4103 u78 78),(R Z7586 u116 116),Z440⟩,⟨Z1376,(R Z4865 u76 76),Z1376,Z1376⟩,⟨(R u121 Z2115 121),Z5660,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4362,Z7763,(R u7 Z720 7)⟩,⟨(R u96 Z1643 96),(R (R Z5011 u78 78) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2262,(R Z5795 u127 127),Z2262,Z2262⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z984 20),(R Z4586 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1808,(R Z5302 u127 127),Z1808,Z1808⟩,⟨(R u57 Z2509 57),Z6502,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7153,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3939,Z7366,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4789 u76 76),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z1972,Z5473,Z1972,Z1972⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6812,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4232,Z7612,(R (R Z492 u76 76) u78 78)⟩,⟨(R u20 Z1402 20),(R Z4892 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2164,Z5693,Z2164,Z2164⟩,⟨(R u57 Z3029 57),Z6909,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z859,Z4415,Z7809,Z859⟩,⟨(R u65 Z1700 65),(R Z5045 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2292 u76 76),(R Z5836 u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3424,(R Z7051 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u117 Z1053 117),Z4642,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1828,Z5330,Z1828,Z1828⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6694 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z7182,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38359 ok38359)
