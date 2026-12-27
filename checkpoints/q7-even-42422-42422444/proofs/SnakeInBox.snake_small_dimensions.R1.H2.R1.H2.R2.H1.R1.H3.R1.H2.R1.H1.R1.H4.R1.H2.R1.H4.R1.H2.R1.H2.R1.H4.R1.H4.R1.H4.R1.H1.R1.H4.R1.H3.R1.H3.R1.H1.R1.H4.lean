import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s28166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265105201110486532124) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 963880279876485192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 1103496268921569316) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 7305658332095684329492) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 9150638997438796218412) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 1053958869493825620) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 1130517868430622782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884494345342271550) (lf 8781478926086960513050) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888187405) (lf 8264979114614571089974) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 1117018060370149476) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714698912) (lf 7674539163777948139528) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 8191246172719034187814) (lf 3309873) (lf 3309873))) (node (node (lf 1324114369164140578) (lf 954865384040333370) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1468229559387742274) (lf 1103486372243030036) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 62129454243941) (lf 6051198665889813790732) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506533) (lf 8560289160376162697290) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630585349) (lf 1035913683719208988) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 9150620998433449492552) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827025) (lf 1130514568285077542) (lf 1827025) (lf 1827025)) (node (lf 2056371) (lf 7674728321559367811092) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 8633913994989921583156) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 1026938370301657174) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 1130534361642156102) (lf 1843401) (lf 1843401)) (node (lf 3293443) (lf 7305739403486046912544) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615890572) (lf 7822320307239519846454) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421857) (lf 1103469878763061256) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442819) (lf 7674584199774221926408) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 8560289142783976652842) (lf 3473723) (lf 3473723))) (node (node (lf 11879620745) (lf 8634112156672061128762) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 1130507970141470742) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 7010456379322219577356) (lf 15638257865) (lf 15638257865)) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 9150404810258172526636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 8486511192379956658252) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756680) (lf 1103496269324222506) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8523800631) (lf 6789149499130388987926) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659209) (lf 9150503893848021368884) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 1008926171754922074) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 6051162634893771505672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 8560199065293870940192) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 8486511180285328752694) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1130517864806744072) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 7231952413996934955016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244363) (lf 8781532985775163473976) (lf 3244363) (lf 3244363))) (node (node (lf 7181017131) (lf 963875880890449984) (lf 7181017131) (lf 7181017131)) (node (lf 15638077641) (lf 1130507970409906202) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234498218) (lf 6789149493632830849036) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3416479))) (node (node (node (lf 94568470126724) (lf 8265123224305089069100) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424645268) (lf 8412724220483030745172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8043744303020015894674) (lf 1130525564072607792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1121531563521933496) (lf 8560181045397803286550) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738707987) (lf 9150593965840568942644) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559227) (lf 1035951068054077536) (lf 12953559227) (lf 12953559227)) (node (lf 1576312652513886294) (lf 8191020976244990836744) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3277089) (lf 6789167522324991524902) (lf 3277089) (lf 3277089))) (node (node (lf 12148056227) (lf 1116992771199991862) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 1103478675124649996) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 7674737322161552801800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 7674737355146901635140) (lf 3359063) (lf 3359063))) (node (node (lf 1351106279510458404) (lf 105561572900928) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772377291) (lf 1130514567882424352) (lf 15772377291) (lf 15772377291)) (node (lf 69826438324327) (lf 6789077440436839301140) (lf 69826438324327) (lf 69826438324327)) (lf 837755300114546716)))) (node (node (node (node (lf 1161964990027153412) (lf 9150548916650155622428) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 401447) (lf 8486511190180933402696) (lf 401447) (lf 401447)) (node (lf 121510062301325) (lf 1103512761596231716) (lf 121510062301325) (lf 121510062301325)) (node (lf 1666396739890462770) (lf 7674611227969055965204) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 1116987274044571692) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8265123247394833252438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 1130534361105285182) (lf 16577650887) (lf 16577650887)) (node (lf 1040449) (lf 8781541976481743814682) (lf 1040449) (lf 1040449))) (node (node (lf 103914386186389) (lf 837769594705231926) (lf 103914386186389) (lf 103914386186389)) (node (lf 105565935583414) (lf 1117019159479058534) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181492323) (lf 6125039683181291503624) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 8560226090190170095654) (lf 3506485) (lf 3506485))) (node (node (lf 126456052375714) (lf 963872582355566650) (lf 126456052375714) (lf 126456052375714)) (node (lf 127008023044291) (lf 1103496267847827476) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 6789068428839538032652) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457383) (lf 8781695136252470034526) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 9150638988642703196188) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1053952272424058952) (lf 1466419) (lf 1466419)) (node (lf 1958091) (lf 1103509463195516966) (lf 1958091) (lf 1958091)) (node (lf 9224480056518695862450) (lf 8560181044298291658772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 7896071253637961613364) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 9150621006130030886998) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1130534361910591562) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8781478929385495396384) (lf 3178761) (lf 3178761))) (node (node (lf 158336117375009) (lf 9150503894947532996662) (lf 158336117375009) (lf 158336117375009)) (node (lf 106115557105825) (lf 1103475376321282056) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139264581) (lf 7231871349203642138632) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195205) (lf 8781478938181588418608) (lf 3195205) (lf 3195205))) (node (node (lf 12416589961) (lf 9150639005135377612858) (lf 12416589961) (lf 12416589961)) (node (lf 12101532526851584983048) (lf 1103496267982045206) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16712016073) (lf 6789122472035066576908) (lf 16712016073) (lf 16712016073)) (lf 3424627))) (node (node (node (lf 145140366778372) (lf 9150422824656682041388) (lf 145140366778372) (lf 145140366778372)) (node (lf 1482805) (lf 8486529206778466173004) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1103512761998884906) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130791) (lf 8560036930209727168534) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237129) (lf 8043744285419708792884) (lf 1237129) (lf 1237129)) (node (lf 1414164371814629402) (lf 1053962167089184858) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 7453115184498247565320) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 8781695102167609573408) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 8486529194683838267446) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1103512759717183496) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616163) (lf 8191183105831576469512) (lf 61029942616163) (lf 61029942616163)) (node (lf 3457357) (lf 8560181064089500958776) (lf 3457357) (lf 3457357))) (node (node (lf 129205167022243) (lf 9150593972437638709312) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 1130517866014703642) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 7305739392490930634764) (lf 15906726117) (lf 15906726117)) (lf 7822194192156302082076))) (node (node (node (lf 918828892453707908) (lf 1008900882047959084) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638441930775) (lf 9150593983432754987092) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531270608053633044) (lf 1130507972423172152) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 6789122479731647971354) (lf 2056429) (lf 2056429))) (node (node (lf 102814874558611) (lf 1026919678603984948) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559221) (lf 1117015860944175200) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 6124994647185017716744) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 7305739406784581795878) (lf 3309861) (lf 3309861))) (node (node (lf 12148121765) (lf 8633941019886220738618) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 1130507969470382092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 8191291225207982391364) (lf 3440987) (lf 3440987))) (node (node (lf 97318390292621) (lf 8486421118188385828936) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1130534359092019232) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 8559964871516177481748) (lf 16040943847) (lf 16040943847)) (lf 7822320292945868685340)))) (node (node (node (node (lf 1335443) (lf 1008892085954936860) (lf 1335443) (lf 1335443)) (node (lf 516139) (lf 1008916276150272072) (lf 516139) (lf 516139)) (node (lf 8707854109071898132676) (lf 1130500274633703462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 7674674278363839266836) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 7896026217641687826484) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953558581) (lf 9150566962934502342742) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761493) (lf 1103509465208782916) (lf 1761493) (lf 1761493)) (node (lf 925793) (lf 7231871362397781671968) (lf 925793) (lf 925793))) (node (node (lf 121506840682637) (lf 7896071254737473241142) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819316918) (lf 128651317084266) (lf 12819316918) (lf 12819316918)) (node (lf 106993846205060452603936802) (lf 7453205256490795139080) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178809) (lf 6789194546121779052586) (lf 3178809) (lf 3178809))) (node (node (lf 15637733541) (lf 981886981804605498) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453701) (lf 1130488178931875862) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 7453151215494289850380) (lf 66527500738633) (lf 66527500738633)) (lf 3342697))) (node (node (node (lf 11074084997) (lf 1116978477951549468) (lf 11074084997) (lf 11074084997)) (node (lf 3959873587) (lf 8486457149184428113996) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1130500274902138922) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 8560289130689348747284) (lf 2007221) (lf 2007221))) (node (node (lf 1252047979033059346) (lf 864790092018352180) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953526453) (lf 1053959969005453398) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 1130534362313244752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7453367399271520305184) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454621) (lf 954863184077553718) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305052832) (lf 1130504670667014152) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134550210374361710628) (lf 8191102041038283653128) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227975) (lf 8191210153817619808312) (lf 3227975) (lf 3227975))) (node (node (lf 828759099600830600) (lf 1116994970625966138) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512069) (lf 1130534358420930582) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 7453205258689818394636) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 1155085) (lf 864785694911365164) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869908) (lf 112158642667596) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107619411) (lf 1130507971886301232) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 8560117995003019984918) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319061) (lf 9150548929844295155764) (lf 1319061) (lf 1319061)) (node (lf 103916399583387) (lf 119855224062042) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 8781280757807751200776) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 6789167521225479897124) (lf 3162395) (lf 3162395))) (node (node (lf 8338730055520019054755) (lf 1026920779055136822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1130488178260787212) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 8191210127429340741640) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260753) (lf 8560199078488010473528) (lf 3260753) (lf 3260753))) (node (node (lf 1053944578930204834) (lf 9150611986836148224064) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1486246157188948034) (lf 1103472079396962336) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 15906676909) (lf 8560117989505461846028) (lf 15906676909) (lf 15906676909)) (lf 774704906270769180))) (node (node (node (lf 1812127763) (lf 8634103141776224976940) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 9150611997831264501844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1103496270263746616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8781370839695903424538) (lf 2007261) (lf 2007261))) (node (node (lf 119857237680274) (lf 1035926877858742324) (lf 119857237680274) (lf 119857237680274)) (node (lf 12685058205) (lf 1035953266137808996) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 8191029983444245594120) (lf 6510338129) (lf 6510338129)) (node (lf 3260711) (lf 8560118003799113007142) (lf 3260711) (lf 3260711))) (node (node (lf 15369412773) (lf 8265060181606887161914) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 1103509461450686476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 8191291192222633558024) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 8560199086184591867974) (lf 3277151) (lf 3277151))) (node (node (lf 130303739125901) (lf 8265096218100487585864) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104516) (lf 1130496975964553252) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913457) (lf 7231817312605183361044) (lf 62129856913457) (lf 62129856913457)) (lf 900805695837372444)))) (node (node (node (node (lf 1089541) (lf 1026906484464451612) (lf 1089541) (lf 1089541)) (node (lf 909375) (lf 9150611991234194735176) (lf 909375) (lf 909375)) (node (lf 8707854107422429315212) (lf 1130507971215212582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7305766418486741418004) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 819754095744565300) (lf 12147925139) (lf 12147925139)) (node (lf 1405158271937331252) (lf 8634085150467459645526) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101239497) (lf 1130517868967493702) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 8560036935707285307424) (lf 3187075) (lf 3187075))) (node (node (lf 8117288054694580748428) (lf 864791191529979958) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356162593) (lf 1103463281693196296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603)) (node (lf 3309881) (lf 8781478934883053535274) (lf 3309881) (lf 3309881))) (node (node (lf 12416508041) (lf 1008908578629353530) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1130496975025029142) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044872) (lf 8781316788803793485836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 8264961094718503436332) (lf 13221601413) (lf 13221601413)) (node (lf 12148170915) (lf 9150548943038434689100) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192777) (lf 1103489672254357546) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 7305631311597431685142) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 8412616116499787612212) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 8412724223781565628506) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 5460866824533992112136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7674737335355692335136) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 9150548930943806783542) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 7453250292487068925960) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408201) (lf 7453367412465659838520) (lf 3408201) (lf 3408201))) (node (node (lf 1044936280432230536) (lf 9150503900445091135552) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027399365) (lf 1130496975293464602) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962027) (lf 6789140486433576091660) (lf 131407411962027) (lf 131407411962027)) (lf 3473785))) (node (node (node (lf 1207006484530044932) (lf 9150539918246993887276) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 99517816152213) (lf 9150548947436481200212) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 1103492971191943216) (lf 14698602707) (lf 14698602707)) (node (lf 8121032761) (lf 7305793441184017317910) (lf 8121032761) (lf 8121032761))) (node (node (lf 1515681) (lf 981883683269722164) (lf 1515681) (lf 1515681)) (node (lf 9224227824150620029098) (lf 1026943867859796064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 6789068426640514777096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 7674728330355460833316) (lf 3326235) (lf 3326235))) (node (node (lf 55528894341157) (lf 1035927978309894198) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 1103473177566429196) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 8191237149027105013768) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424597) (lf 8781587028970692018232) (lf 3424597) (lf 3424597))) (node (node (lf 26941055131661) (lf 1053947873438023744) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 1130507970812559392) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 7674737324360576057356) (lf 62129856929895) (lf 62129856929895)) (lf 7896026204447548293148))) (node (node (node (lf 10134659219) (lf 1035922479812231212) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 9150621005030519259220) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1130534360702631992) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 7231952423892539605018) (lf 1810621) (lf 1810621))) (node (node (lf 1286173) (lf 1053941277307781172) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 9150639028225121796196) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321425) (lf 6789095448238279049224) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436549) (lf 8265096210403906191418) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 1130494775867523092) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 8781695088973470040072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375461) (lf 8560289158177139441734) (lf 3375461) (lf 3375461))) (node (node (lf 130304007577741) (lf 8043744296414825070664) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1103486373316771876) (lf 121510062301387) (lf 121510062301387)) (node (lf 7583965233) (lf 7010483405318030360596) (lf 7583965233) (lf 7583965233)) (lf 7896161312436369653788))))) (node (node (node (node (node (lf 548869) (lf 8412679153700431380508) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 8265123239698251857992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 1103503965503078436) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 7674593213570546450452) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1053936879261270060) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1117009263874408532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 1130525565012131902) (lf 14430134471) (lf 14430134471)) (node (lf 1040505) (lf 7674728324857902694426) (lf 1040505) (lf 1040505))) (node (node (lf 88521223397525) (lf 8633913996089433210934) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705591) (lf 1053968764158951526) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 8191047997842755108872) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8560181054193896308774) (lf 3375413) (lf 3375413))) (node (node (lf 12282290339) (lf 8043744288718243676218) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 1130507970007253012) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 8781695125257353756746) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 9150620974244193681436) (lf 1409392645) (lf 1409392645)) (node (lf 1369155863667154988) (lf 1035937873914544200) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1958097) (lf 1103496269055787046) (lf 1958097) (lf 1958097)) (node (lf 1859795) (lf 8560172037099036901396) (lf 1859795) (lf 1859795))) (node (node (lf 12147925125) (lf 837768494254080052) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 9150611998930776129622) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040033) (lf 1103496271471706186) (lf 2040033) (lf 2040033)) (node (lf 3318163) (lf 7453313356075991760928) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 8265042165009354391606) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 1103472077786349576) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 8560027915313891016712) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 7305739412282139934768) (lf 3506491) (lf 3506491))) (node (node (lf 15637815461) (lf 1035930176393625658) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874249) (lf 1103490770423824406) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 7231817308207136849932) (lf 136904835899593) (lf 136904835899593)) (lf 3482023))) (node (node (node (lf 1122313) (lf 819749698637578284) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 1008918474234003532) (lf 12550824099) (lf 12550824099)) (node (lf 15101206733) (lf 1130517867088445482) (lf 15101206733) (lf 15101206733)) (node (lf 7986798679) (lf 7231871356900223533078) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237141) (lf 954862084565925940) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 8634112174264247173210) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 6124949611188743929864) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 8781559994178788212768) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 1008906379606097974) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1130525561388253192) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7305739390291907379208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293515) (lf 7453376419664914595896) (lf 3293515) (lf 3293515))) (node (node (lf 58827831877675) (lf 9150548936441364922432) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 1103490770692259866) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 6789167508031340363788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103))) (node (node (node (lf 112160656171140) (lf 9150566939844758159404) (lf 112160656171140) (lf 112160656171140)) (node (lf 1499191) (lf 8486511196778003169364) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1103509463866605616) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 8560226081394077073430) (lf 2056427) (lf 2056427))) (node (node (lf 1270046982634954770) (lf 1008905281033994292) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12685107381) (lf 1053965465624068192) (lf 12685107381) (lf 12685107381)) (node (lf 1576329145255452762) (lf 8559955857719852957704) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3293473) (lf 6789194543922755797030) (lf 3293473) (lf 3293473))) (node (node (lf 15369281699) (lf 100064014762038) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 1130500272888872972) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 8191246156226359771144) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 8560181070686570725444) (lf 3490135) (lf 3490135))) (node (node (lf 1351106279510458380) (lf 1116998269160849472) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314768067) (lf 1103496268653133856) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 7231799298206673846292) (lf 7449960551) (lf 7449960551)) (lf 8265006121918684200988)))) (node (node (node (node (lf 1204357) (lf 8486484144393913319452) (lf 1204357) (lf 1204357)) (node (lf 516145) (lf 8634085142770878251080) (lf 516145) (lf 516145)) (node (lf 130306155323533) (lf 1130534359360454692) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 6789194534027151147028) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 7379517383576880857140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8486484176279750525014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 1103490773510832196) (lf 14430036119) (lf 14430036119)) (node (lf 991345) (lf 8560226083593100328986) (lf 991345) (lf 991345))) (node (node (lf 121506572230805) (lf 7379562420672666271798) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565935583414) (lf 126452293828710) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913024067) (lf 6789122469836043321352) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 8781587019075087368230) (lf 3522869) (lf 3522869))) (node (node (lf 11879637157) (lf 9150548933142830039098) (lf 11879637157) (lf 11879637157)) (node (lf 15503909063) (lf 1103509461987557396) (lf 15503909063) (lf 15503909063)) (node (lf 66527500755017) (lf 7010429357724455305228) (lf 66527500755017) (lf 66527500755017)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 1053928083168247836) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 1117002666804641864) (lf 3691421747) (lf 3691421747)) (node (lf 1827015) (lf 1103512761730449446) (lf 1827015) (lf 1827015)) (node (lf 2040053) (lf 8781541973183208931348) (lf 2040053) (lf 2040053))) (node (node (lf 47832446984211) (lf 8265006135112823734324) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515703) (lf 1035945570495938646) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 1130525566220091472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7305766425083811184672) (lf 3211529) (lf 3211529))) (node (node (lf 1297089473536073756) (lf 918834387998048310) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 106115288670369) (lf 1130496974085505032) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 7305658325498614562824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 7305766433879904206896) (lf 3227973) (lf 3227973))) (node (node (lf 15637881009) (lf 1053944575842664506) (lf 15637881009) (lf 15637881009)) (node (lf 12101532530700077023240) (lf 1130517865746268182) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117020816129425608) (lf 7010483400919983849484) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473779))) (node (node (node (lf 17717329929) (lf 8633941012189639344172) (lf 17717329929) (lf 17717329929)) (node (lf 31339638579237) (lf 9150611993433217990732) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1130534359763107882) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7231952421693516349462) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515671) (lf 8265105214304626065460) (lf 1515671) (lf 1515671)) (node (lf 1414164371814563866) (lf 9150639022727563657306) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 6789149506826970382372) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 8634103147273783115830) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1130534357481406472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273482311) (lf 8560117987306438590472) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178833) (lf 8781541992974418231352) (lf 3178833) (lf 3178833))) (node (node (lf 102266125508770) (lf 1008911878103760960) (lf 102266125508770) (lf 102266125508770)) (node (lf 1486237360156401730) (lf 1130525562596212762) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 15906726093) (lf 7453313345080875483148) (lf 15906726093) (lf 15906726093)) (lf 7895981168451274506268))) (node (node (node (lf 1204243) (lf 9150593961442522431532) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1008922873220038740) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922681532436) (lf 1103489673193881656) (lf 186922681532436) (lf 186922681532436)) (node (lf 2056413) (lf 7010483408616565243930) (lf 2056413) (lf 2056413))) (node (node (lf 120407060603027) (lf 9150611980239078457396) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 123153758945376) (lf 12953559213) (lf 12953559213)) (node (lf 14967070935) (lf 7231799291609604079624) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 7453313359374526644262) (lf 3162407) (lf 3162407))) (node (node (lf 11611185285) (lf 864793390553235514) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 1103489670241091596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 8191264170624869285896) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 8560226106682844512324) (lf 3473755) (lf 3473755))) (node (node (lf 103915460059301) (lf 918844282663174216) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1103473179177041956) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040935654) (lf 6125012668180596998164) (lf 16040935654) (lf 16040935654)) (lf 8486403079600620503068)))) (node (node (node (node (lf 1597587) (lf 9150593952646429409308) (lf 1597587) (lf 1597587)) (node (lf 909355) (lf 8486529204579442917448) (lf 909355) (lf 909355)) (node (lf 8117504253868195217548) (lf 1103483074916057126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 8191183112428646236180) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931262867980292) (lf 8264961099116549947444) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 981902374967394390) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843415) (lf 1103512763743715396) (lf 1843415) (lf 1843415)) (node (lf 925761) (lf 7305658338692754096160) (lf 925761) (lf 925761))) (node (node (lf 103914386137229) (lf 8265006136212335362102) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 1117021358905032810) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7674566185375712411656) (lf 15504023779) (lf 15504023779)) (node (lf 3211577) (lf 7305739408983605051434) (lf 3211577) (lf 3211577))) (node (node (lf 12416589991) (lf 8412724206189379584058) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 1103472078725873686) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 7674512144379207122956) (lf 66528037642313) (lf 66528037642313)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 8412526040109193527340) (lf 13221568645) (lf 13221568645)) (node (lf 3691405347) (lf 954875278705459276) (lf 3691405347) (lf 3691405347)) (node (lf 53331750395977) (lf 1103483075184492586) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 8781650059574266019860) (lf 2023543) (lf 2023543))) (node (node (lf 152837888065559) (lf 9150449850652492824628) (lf 152837888065559) (lf 152837888065559)) (node (lf 12953526453) (lf 1117010363386036310) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350171) (lf 1103509466953613406) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 9150539923744552026166) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 1103486371437723656) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603336999258325028) (lf 8560036922513145774088) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 8560145035292481929272) (lf 3260743) (lf 3260743))) (node (node (lf 1044936280432230564) (lf 900825486107148352) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595147973) (lf 1130491477735243802) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630363545429098570) (lf 7674566187574735667212) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 42334217805837) (lf 9150485875051465343020) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 1117004866230616140) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 1103489672657010736) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 8781478923887937257494) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220745) (lf 963869284760207412) (lf 1220745) (lf 1220745)) (node (lf 105015911276715) (lf 1117012562812010586) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 6789194542823244169252) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 8634112154473037873206) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1103469879031496716) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 7305793433487435923464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 8781560007372927746104) (lf 3342673) (lf 3342673))) (node (node (lf 128655344099490) (lf 8634112159970596012096) (lf 128655344099490) (lf 128655344099490)) (node (lf 13758980291) (lf 1103473178908606496) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 8781478918390379118604) (lf 15906480301) (lf 15906480301)) (lf 8486313007608072929308))) (node (node (node (lf 3422740499) (lf 1026915280557473836) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 1026937271729553492) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 6789149501329412243482) (lf 2007229) (lf 2007229))) (node (node (lf 119859250954395) (lf 9150620987438333214772) (lf 119859250954395) (lf 119859250954395)) (node (lf 12684992669) (lf 9150621013826612281444) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 8559964864919107715080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 8781478932684030279718) (lf 3309863) (lf 3309863))) (node (node (lf 15369281669) (lf 8486421110491804434490) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 1130534357749841932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394310) (lf 8560226073697495678984) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163))) (node (node (lf 97318390243469) (lf 954873079682203720) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495237412451287052) (lf 1103478676735262756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 7305604288900155785236) (lf 62129856716849) (lf 62129856716849)) (lf 8486421093999130017820)))) (node (node (node (node (lf 872488965) (lf 9150611967044938924060) (lf 872488965) (lf 872488965)) (node (lf 11142328850567661961254) (lf 1026930674659786824) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8707854109071898083468) (lf 1103489671985922086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 8191210134026410508308) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 9150404814656219037748) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405189058732695606) (lf 1008923971792142422) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1843413) (lf 1130525565549002822) (lf 1843413) (lf 1843413)) (node (lf 3195139) (lf 7674611234566125731872) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939732) (lf 9150449851752004452406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953509409) (lf 1130484879457419272) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772475619) (lf 6789140484234552836104) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 8781505956480817807402) (lf 3359035) (lf 3359035))) (node (node (lf 15637880999) (lf 9150593969139103825978) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 1103478675795738646) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 8559964867118130970636) (lf 136904835916005) (lf 136904835916005)) (lf 3162479))) (node (node (node (lf 11074183301) (lf 8412535047308448284716) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 963882478899740748) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060552) (lf 1103490771766001706) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8121147447) (lf 7674566193072293806102) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 8486403092794760036404) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 8486511200076538052698) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 5534653800828964536328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 8560181050895361425440) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 963870384271835190) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1103492968507588616) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 7674611221371986198536) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 7674728341350577111096) (lf 3457353) (lf 3457353))) (node (node (lf 1044936280432214152) (lf 954868681635692608) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 1103478676064174106) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411765419) (lf 7231862344203410636812) (lf 131407411765419) (lf 131407411765419)) (lf 3539321))) (node (node (node (lf 112710479093893) (lf 8412679162496524402732) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 963886876946251860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130514568956166192) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484920) (lf 7674728322658879438870) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 828750302433935496) (lf 8486511179185817124916) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 1026943868799320160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 7010429355525432049672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 7674737337554715590692) (lf 3178785) (lf 3178785))) (node (node (lf 10773132750418740527108) (lf 1053942375879884854) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 1130494775330652172) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 8560172030501967134728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 8560289150480558047288) (lf 3473749) (lf 3473749))) (node (node (lf 24741897609229) (lf 9150639008433912496192) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 1103489671583268896) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574827) (lf 8560181039900245147660) (lf 69826572574827) (lf 69826572574827)) (lf 819740901605031964))) (node (node (node (lf 10403094675) (lf 9150620983040286703660) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1035944470984310868) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1103489673596534846) (lf 65426780905495) (lf 65426780905495)) (node (lf 1126034063100707004) (lf 7305739400187512029210) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 18143888236565) (lf 1116991671688364084) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 1053967665586847844) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 7231817306008113594376) (lf 15101321377) (lf 15101321377)) (node (lf 3408175) (lf 7674728331454972461094) (lf 3408175) (lf 3408175))) (node (node (lf 8412526040113556504708) (lf 8634031091878768312378) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468220762355195970) (lf 1130496974890811412) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9076870068535266164902) (lf 5534689831825006821388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391845) (lf 8781650087062056714310) (lf 3391845) (lf 3391845))) (node (node (lf 103915460010125) (lf 8265105225299742343240) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1130507971080994852) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488242360368) (lf 7231844334202947633172) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 8486457122796149047324))))) (node (node (node (node (node (lf 286739) (lf 8634040082585348653084) (lf 286739) (lf 286739)) (node (lf 8707709976289488437388) (lf 981894678385999944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1103509463061299236) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 7010528441314304147476) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1116987273641852972) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 116556689178708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 1103509464806129726) (lf 16577716439) (lf 16577716439)) (node (lf 1040497) (lf 8560172040397571784730) (lf 1040497) (lf 1040497))) (node (node (lf 88521223397517) (lf 837769593765707830) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341883) (lf 9150639029324633423974) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 8559982879317617229832) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8560199068592405823526) (lf 3391797) (lf 3391797))) (node (node (lf 15503515811) (lf 8265105217603160948794) (lf 15503515811) (lf 15503515811)) (node (lf 15503794375) (lf 1103489670777962516) (lf 15503794375) (lf 15503794375)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 8560289163674697580624) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 1035913684658733084) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 1053952271484534856) (lf 12953460909) (lf 12953460909)) (node (lf 1663175) (lf 1130517866820010022) (lf 1663175) (lf 1663175)) (node (lf 1859763) (lf 7453376399873705295892) (lf 1859763) (lf 1859763))) (node (node (lf 14295670933) (lf 7527136372163099492404) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 1026938371241181270) (lf 12953526455) (lf 12953526455)) (node (lf 2040009) (lf 1130525565817438282) (lf 2040009) (lf 2040009)) (node (lf 3482023) (lf 7674674284960909033504) (lf 3482023) (lf 3482023))) (node (node (lf 158333969637404) (lf 9150485880549023481910) (lf 158333969637404) (lf 158333969637404)) (node (lf 106115691389089) (lf 1103473177297993736) (lf 106115691389089) (lf 106115691389089)) (node (lf 8634112179769926238370) (lf 8781388844198808289288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 7453313364872084783152) (lf 3350935) (lf 3350935))) (node (node (lf 15637880997) (lf 1035930177333149754) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077023300) (lf 1130512368188047382) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016101) (lf 7305604284502109274124) (lf 16712016101) (lf 16712016101)) (lf 3359091))) (node (node (node (lf 17716813828) (lf 8633913990591875072044) (lf 17716813828) (lf 17716813828)) (node (lf 12550824083) (lf 9150593979034708475980) (lf 12550824083) (lf 12550824083)) (node (lf 15101206729) (lf 1130525563669954602) (lf 15101206729) (lf 15101206729)) (node (lf 7986798647) (lf 7674593214670058078230) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764233) (lf 9150539922645040398388) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 1035947768579670106) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 6789032397843495747592) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 8560226086891635212320) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 9150593966940080570422) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1103509461182251016) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 7453313342881852227592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342667) (lf 7674737348549831868472) (lf 3342667) (lf 3342667))) (node (node (lf 7181131819) (lf 8634085138372831739968) (lf 7181131819) (lf 7181131819)) (node (lf 1663051) (lf 1130512368456482842) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 6789194529629104635916) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3383707))) (node (node (node (lf 112161729912964) (lf 8412724198492798189612) (lf 112161729912964) (lf 112161729912964)) (node (lf 31339772796967) (lf 8634085149367948017748) (lf 31339772796967) (lf 31339772796967)) (node (lf 186922681647172) (lf 1103512762401538096) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056411) (lf 8781587010278994346006) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574820999186) (lf 8486529193584326639668) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12685107373) (lf 9150639026026098540640) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195735) (lf 8781316786604770230280) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 7010591501604692099110) (lf 3326241) (lf 3326241))) (node (node (lf 125905692565667) (lf 1116992771602710582) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 1103483073171226636) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288199) (lf 8560181037701221892104) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 7674755369545411149892) (lf 3359067) (lf 3359067))) (node (node (lf 1351106279510409228) (lf 7822338331533634011208) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053962173263995074) (lf 1130525562998865952) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523735147) (lf 7305586274501646270484) (lf 8523735147) (lf 8523735147)) (lf 864776897878818844)))) (node (node (node (node (lf 1335429) (lf 8412724189696705167388) (lf 1335429) (lf 1335429)) (node (lf 909361) (lf 1008916275210747976) (lf 909361) (lf 909361)) (node (lf 121509793800333) (lf 1130496976098770982) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 7231952420594004721684) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 7527091336166825705524) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8634058128869695373398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1103492972534120516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991329) (lf 7674584212968361459744) (lf 991329) (lf 991329))) (node (node (lf 103914386186381) (lf 7527136373262611120182) (lf 103914386186381) (lf 103914386186381)) (node (lf 12886466746) (lf 1117019159881777254) (lf 12886466746) (lf 12886466746)) (node (lf 6913024035) (lf 7231844327605877866504) (lf 6913024035) (lf 6913024035)) (node (lf 3359031) (lf 8560289140584953397286) (lf 3359031) (lf 3359031))) (node (node (lf 12416508069) (lf 963872583295090746) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 1130531059751780372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642341) (lf 7231790286609372577804) (lf 66528037642341) (lf 66528037642341)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 1116978477548830748) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 109959619412040) (lf 3959857203) (lf 3959857203)) (node (lf 1958087) (lf 1130534359494672422) (lf 1958087) (lf 1958087)) (node (lf 2007269) (lf 8560226080294565445652) (lf 2007269) (lf 2007269))) (node (node (lf 152835740327954) (lf 8486367063997741006900) (lf 152835740327954) (lf 152835740327954)) (node (lf 16711622839) (lf 1053959968065929302) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 1103509466014089296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 8560145022098342395936) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 7896161326730020814902) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305118384) (lf 1103478674856214536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603338648727339076) (lf 7453232278088559411208) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 7305766438277950718008) (lf 3162439) (lf 3162439))) (node (node (lf 15637815433) (lf 1116994970223247418) (lf 15637815433) (lf 15637815433)) (node (lf 12101532530700077006856) (lf 1130525562327777302) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1925227) (lf 7231844329804901122060) (lf 1925227) (lf 1925227)) (lf 3506547))) (node (node (node (lf 1122437) (lf 864785693971841068) (lf 1122437) (lf 1122437)) (node (lf 31339638464533) (lf 9150639015030982262860) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1103483075587145776) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7674674279463350894614) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747849) (lf 8412679166894570913844) (lf 10805747849) (lf 10805747849)) (node (lf 1414162721943142426) (lf 1053962168028708954) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 8190984947447971807240) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 7305658340891777351716) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 1026920778115612726) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (node (lf 57731273482279) (lf 8781478916191355863048) (lf 57731273482279) (lf 57731273482279)) (node (lf 3211601) (lf 7674755362948341383224) (lf 3211601) (lf 3211601))) (node (node (lf 128654404575394) (lf 8634103152771341254720) (lf 128654404575394) (lf 128654404575394)) (node (lf 1486246156249423938) (lf 1130531060154433562) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 15906726061) (lf 7674674273965792755724) (lf 15906726061) (lf 15906726061)) (lf 8486276978811053899804))) (node (node (node (lf 1543675923) (lf 1008900882987483180) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8486529211176512684116) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 1103490772705525816) (lf 14295916741) (lf 14295916741)) (node (lf 2056381) (lf 7231844337501482516506) (lf 2056381) (lf 2056381))) (node (node (lf 120409073885339) (lf 1026919679543509044) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 1117015861346893920) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373654) (lf 7305586267904576503816) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211559) (lf 7674674288259443916838) (lf 3211559) (lf 3211559))) (node (node (lf 15369347237) (lf 864793391492759610) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 1103490769752735756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 8560199052099731406856) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 8560289157077627813956) (lf 3490139) (lf 3490139))) (node (node (lf 95119232770189) (lf 9150503904843137646664) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1130494776941264932) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 6789095454835348815892) (lf 7584211049) (lf 7584211049)) (lf 900805694897848348)))) (node (node (node (node (lf 1597603) (lf 1008892086894460956) (lf 1597603) (lf 1597603)) (node (lf 516135) (lf 8634103157169387765832) (lf 516135) (lf 516135)) (node (lf 8707800064226900869260) (lf 1130504672680280102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 8560117993903508357140) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046450943836164) (lf 8486322028001467220020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 8412724221582542372950) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761481) (lf 1130514570432561222) (lf 1761481) (lf 1761481)) (node (lf 794689) (lf 7453232291282698944544) (lf 794689) (lf 794689))) (node (node (lf 121506572181645) (lf 8486367065097252634678) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356228145) (lf 136347898544240) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772459235) (lf 8560009900915381501960) (lf 15772459235) (lf 15772459235)) (node (lf 3227961) (lf 8191183124523274141738) (lf 3227961) (lf 3227961))) (node (node (lf 11879637129) (lf 8486511182484352008250) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 1103473178237517846) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 8191020978444014092300) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 810742498443296812) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 9150539935839179931724) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1130504672948715562) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 8781695095570539806740) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047979033059346) (lf 864790092957876276) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 136902151184565) (lf 117656200806486) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733373595) (lf 1130534363252768862) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 8560172043696106668064) (lf 3178765) (lf 3178765))) (node (node (lf 123158188531868) (lf 8265105215404137693238) (lf 123158188531868) (lf 123158188531868)) (node (lf 869298094524989600) (lf 1130507969201946632) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603338648727093284) (lf 8781397851398063046664) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293511) (lf 8781505964177399201848) (lf 3293511) (lf 3293511))) (node (node (lf 1044931881714614408) (lf 9150485886046581620800) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027399367) (lf 1130493676758532122) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545429098538) (lf 8560009903114404757516) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))) (node (node (node (lf 1206988891270258692) (lf 8265060173910305767468) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1387139475112755220) (lf 8265105231896812109908) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 1117028512710705334) (lf 8191210135125922136086) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1515669) (lf 8265123228703135580212) (lf 1515669) (lf 1515669)) (node (lf 105015911276699) (lf 8486529217773582450784) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265136760400524181660) (lf 5682263782215928414216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 7674674287159932289060) (lf 3244315) (lf 3244315))) (node (node (lf 29140078338083) (lf 1035927977370370102) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 1103472078054785036) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 7453367386077380771848) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 8191291218610912624696) (lf 3375445) (lf 3375445))) (node (node (lf 1417261) (lf 1035933474928508992) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 1130494776672829472) (lf 14698520779) (lf 14698520779)) (node (lf 1067481769849749676) (lf 7674728317161321299980) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 810733702350274588))) (node (node (node (lf 5570224147) (lf 9150611975841031946284) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 8634112170965712289876) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470535) (lf 1103509464403476536) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 7305658335394219212826) (lf 1941725) (lf 1941725))) (node (node (lf 981886983818403986) (lf 1053941276368257076) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7084401006900703232156) (lf 1035953267077333092) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338081) (lf 8781325793804024987656) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 8191210143922015158310) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 8633995063081749282874) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1130488178797658132) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 8781587002582412951560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577765) (lf 9150539933640156676168) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495239061920055308) (lf 1130500274499485732) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584161873) (lf 6125039689778361270292) (lf 7584161873) (lf 7584161873)) (lf 9150503880653881835548)))) (node (node (node (node (lf 1409359877) (lf 1026906485403975708) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 8634112164368642523208) (lf 1450033) (lf 1450033)) (node (lf 1712331) (lf 1103490771497566246) (lf 1712331) (lf 1712331)) (node (lf 2056419) (lf 8560145015501272629268) (lf 2056419) (lf 2056419))) (node (node (lf 10537312389) (lf 819754096684089396) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695604) (lf 9150593984532266614870) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1745097) (lf 1103509465343000646) (lf 1745097) (lf 1745097)) (node (lf 3227907) (lf 7305703374689027883040) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 864791192469504054) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421881) (lf 1103464381204840456) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 7231862342004387381256) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 8560172049193664806954) (lf 3391803) (lf 3391803))) (node (node (lf 15637733513) (lf 1008908579568877626) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874309) (lf 1130500273559961622) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 6125012663782550487052) (lf 15638257893) (lf 15638257893)) (lf 3244399))) (node (node (node (lf 13221666949) (lf 8633895976193365557292) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 8265123241897275113548) (lf 12550856883) (lf 12550856883)) (node (lf 1513271052884082760) (lf 1130512369530224682) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8523800679) (lf 8781370837496880168982) (lf 8523800679) (lf 8523800679))) (node (node (lf 117659959222418) (lf 9150485879449511854132) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581241) (lf 8634085152666482901082) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029609626) (lf 5682227753418909384712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 8781541979780278698016) (lf 3326221) (lf 3326221))) (node (node (lf 6644080675) (lf 8634058111277509328950) (lf 6644080675) (lf 6644080675)) (node (lf 5033746499) (lf 1130514566271811592) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 8560054936911655288840) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162443) (lf 8191237175415384080440) (lf 3162443) (lf 3162443))) (node (node (lf 1400875) (lf 9150539929242110165056) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1130500273828397082) (lf 15638012101) (lf 15638012101)) (node (lf 129207851638955) (lf 7305649320498383061004) (lf 129207851638955) (lf 129207851638955)) (lf 3187075))) (node (node (node (lf 112711552835717) (lf 963864885774172204) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 981901274516242516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (node (lf 16712130793) (lf 8781532967083465801750) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 8634085131775761973300) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8634112177562782056544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 7305577260705321746440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 8560181053094384680996) (lf 3211553) (lf 3211553))) (node (node (lf 10773348923200854310916) (lf 9150639002936354357302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 1103475376589717516) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 8781532959386884407304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 8781650079365475319864) (lf 3490133) (lf 3490133))) (node (node (lf 26941055082509) (lf 1053947874377547840) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 1103490771094913056) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574823) (lf 8560226075896518934540) (lf 69826572574823) (lf 69826572574823)) (lf 9150404801462079504412))) (node (node (node (lf 12013707411) (lf 1035922480751755308) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 1053958868554301524) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672326) (lf 1130512370872401982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523604031) (lf 7674674281662374150170) (lf 8523604031) (lf 8523604031))) (node (node (lf 18143888236557) (lf 98964503134260) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 1117018059967430756) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 7305604282303086018568) (lf 15101305041) (lf 15101305041)) (node (lf 3506479) (lf 7453376409769309945894) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 954865383100809274) (lf 1368103) (lf 1368103)) (node (lf 1468229558448218178) (lf 1103478675661520916) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 8781695123058330501190) (lf 3424613) (lf 3424613))) (node (node (lf 130303739076749) (lf 963880278936961096) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1103489671851704356) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 7305631310497920057364) (lf 974947) (lf 974947)) (lf 954848890426392604))))) (node (node (node (node (node (lf 548883) (lf 963856089681149980) (lf 548883) (lf 548883)) (node (lf 401451) (lf 8412724213885960978504) (lf 401451) (lf 401451)) (node (lf 114912724033677) (lf 1130531060825522212) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 7305676346494193844244) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 94566456623148) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1117009264277127252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038103) (lf 1130531062570352702) (lf 14967038103) (lf 14967038103)) (node (lf 1040481) (lf 8560181047596826542106) (lf 1040481) (lf 1040481))) (node (node (lf 86322065875085) (lf 9150422830154240180278) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 1053968765098475622) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 8781343808202534502408) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 8781559997477323096102) (lf 3473717) (lf 3473717))) (node (node (lf 15503646887) (lf 8634040099078023069754) (lf 15503646887) (lf 15503646887)) (node (lf 15503777987) (lf 1103490770289606676) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 6493920523659648335884) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 8781695128555888640080) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630618117) (lf 1053928082228723740) (lf 4630618117) (lf 4630618117)) (node (lf 12886352044) (lf 9150639012831959007304) (lf 12886352044) (lf 12886352044)) (node (lf 1827019) (lf 1130525563401519142) (lf 1827019) (lf 1827019)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 7822284277342989189172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 1035945569556414550) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867253227720) (lf 1103509465611436106) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3514795) (lf 8560118000500578123808) (lf 3514795) (lf 3514795))) (node (node (lf 158336117121052) (lf 918834387058524214) (lf 158336117121052) (lf 158336117121052)) (node (lf 106115691323553) (lf 1130494775062216712) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7674674293757002055728) (lf 3547567) (lf 3547567))) (node (node (lf 15637717129) (lf 1053944574903140410) (lf 15637717129) (lf 15637717129)) (node (lf 12101424440460528091144) (lf 1130514567211335702) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241481) (lf 6125039685380314759180) (lf 15638241481) (lf 15638241481)) (lf 3391859))) (node (node (node (lf 145140366778372) (lf 837764096207568940) (lf 145140366778372) (lf 145140366778372)) (node (lf 6863008549520194945170) (lf 1008918475173527628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 1103509463463952426) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 8191102048734865047574) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319063) (lf 954862085505450036) (lf 1319063) (lf 1319063)) (node (lf 1414164371814629418) (lf 1035947769519194202) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 8781587015776552484896) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 1008906380545622070) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1130531058946473992) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 8191246182614638837816) (lf 3375437) (lf 3375437))) (node (node (lf 129205167038635) (lf 1008911877164236864) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 1130514567479771162) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 7231952416195958210572) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441023))) (node (node (node (lf 112161730035853) (lf 8486511174787770613804) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638441930791) (lf 1008922872280514644) (lf 34638441930791) (lf 34638441930791)) (node (lf 186922681647124) (lf 1130534360165761072) (lf 186922681647124) (lf 186922681647124)) (node (lf 2056379) (lf 6125039693076896153626) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834265106) (lf 8634103146174271488052) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12685107357) (lf 1053965466563592288) (lf 12685107357) (lf 12685107357)) (node (lf 15101321435) (lf 5903633718300100444168) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 7231952430489609371686) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 8265006138411358617658) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1103486371706159116) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 8781541966586139164680) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 8560199085085080240196) (lf 3391835) (lf 3391835))) (node (node (lf 97318390292645) (lf 8412634141893413404744) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1103509462792863776) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573222) (lf 7674521155976508391444) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597573) (lf 8486511165991677591580) (lf 1597573) (lf 1597573)) (node (lf 352295) (lf 9150593976835685220424) (lf 352295) (lf 352295)) (node (lf 130305886822541) (lf 1103478676869480486) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 7305739396888977145876) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 7822239241346715402292) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 981902374027870294) (lf 1515577) (lf 1515577)) (node (lf 15101255893) (lf 1103496271069052996) (lf 15101255893) (lf 15101255893)) (node (lf 991297) (lf 6789149504627947126816) (lf 991297) (lf 991297))) (node (node (lf 88521223348365) (lf 7822284278442500816950) (lf 88521223348365) (lf 88521223348365)) (node (lf 12886466742) (lf 1117021358502314090) (lf 12886466742) (lf 12886466742)) (node (lf 7181459491) (lf 7305631303900850290696) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 8781650069469870669862) (lf 3408183) (lf 3408183))) (node (node (lf 11208532105) (lf 8265123232001670463546) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7305577262904345001996) (lf 62129454227529) (lf 62129454227529)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 85770363600924) (lf 9463472261) (lf 9463472261)) (node (lf 3557187619) (lf 1117002667207360584) (lf 3557187619) (lf 3557187619)) (node (lf 1958111) (lf 1103478677137915946) (lf 1958111) (lf 1958111)) (node (lf 2007253) (lf 8781587009179482718228) (lf 2007253) (lf 2007253))) (node (node (lf 152837887811602) (lf 8633941016587685855284) (lf 152837887811602) (lf 152837887811602)) (node (lf 16711622839) (lf 9150639020528540401750) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 1103512764549021776) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 7305793446681575456800) (lf 3260681) (lf 3260681))) (node (node (lf 15100813469) (lf 8634031089679745056822) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305118368) (lf 1103483072902791176) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1603338648727339044) (lf 7674593206973476683784) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 7453340390867895566392) (lf 3211591) (lf 3211591))) (node (node (lf 15637880969) (lf 102263038017594) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 1103509462121775126) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076801099) (lf 7305631306099873546252) (lf 61030076801099) (lf 61030076801099)) (lf 3539315))) (node (node (node (lf 1646729) (lf 9150449846254446313516) (lf 1646729) (lf 1646729)) (node (lf 1387139475112869924) (lf 1117004865827897420) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107603027) (lf 1103486374122078256) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 8191183113528157863958) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458901) (lf 963869283820683316) (lf 12416458901) (lf 12416458901)) (node (lf 105016045559979) (lf 1117012562409291866) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 8559919828922833928200) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7674593222366639472676) (lf 3326231) (lf 3326231))) (node (node (lf 15235113123) (lf 9150611981338590085174) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 1130484879725854732) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 7305766411889671651336) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 8191264197013148352568) (lf 3244369) (lf 3244369))) (node (node (lf 128655344107691) (lf 1026926275673751616) (lf 128655344107691) (lf 128655344107691)) (node (lf 1486246157188956235) (lf 1130534358689366042) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15906676941) (lf 8191183108030599725068) (lf 15906676941) (lf 15906676941)) (lf 774704905331245084))) (node (node (node (lf 1812111379) (lf 8486529189186280128556) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1026937270790029396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295802005) (lf 1130514569493037112) (lf 14295802005) (lf 14295802005)) (node (lf 2007277) (lf 7305631313796454940698) (lf 2007277) (lf 2007277))) (node (node (lf 102265051635858) (lf 8634112153373526245428) (lf 102265051635858) (lf 102265051635858)) (node (lf 12685058221) (lf 8634112179761805312100) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191183122324250886182) (lf 3227943) (lf 3227943))) (node (node (lf 12148056197) (lf 8265042167208377647162) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 1103496267310956556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 8781559980984648679432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 8781695121958818873412) (lf 3162463) (lf 3162463))) (node (node (lf 103915460059277) (lf 918844283602698312) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1103475378200330276) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 7010456383720266088468) (lf 62129856913489) (lf 62129856913489)) (lf 9150485866255372320796)))) (node (node (node (node (lf 106663500726404) (lf 8486529180390187106332) (lf 106663500726404) (lf 106663500726404)) (node (lf 909351) (lf 1026930673720262728) (lf 909351) (lf 909351)) (node (lf 8707854109071898132620) (lf 1103486373450989606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 8781478922788425629716) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 8633895980591412068404) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023605) (lf 8486511197877514797142) (lf 66524816023605) (lf 66524816023605)) (node (lf 2040023) (lf 1103496271203270726) (lf 2040023) (lf 2040023)) (node (lf 3162371) (lf 7674593220167616217120) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 8633941017687197483062) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356228129) (lf 1103458883646619656) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369789635) (lf 8781370829800298774536) (lf 15369789635) (lf 15369789635)) (node (lf 3277113) (lf 8560118005998136262698) (lf 3277113) (lf 3277113))) (node (node (lf 15637815463) (lf 8634085135074296856634) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874311) (lf 1130494776001740822) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 8559955859918876213260) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 9150395803058917769260) (lf 11074117765) (lf 11074117765)) (node (lf 12550840499) (lf 963882477960216652) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 1130507971483648042) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 7231844335302459260950) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 8265042163909842763828) (lf 12282159251) (lf 12282159251)) (node (lf 1515701) (lf 1117010363788755030) (lf 1515701) (lf 1515701)) (node (lf 122610245066907) (lf 1103512766159634536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7453376406470775062560) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 963870383332311094) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 7305676339897124077576) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 7305793459875714990136) (lf 3342663) (lf 3342663))) (node (node (lf 1044936279761125512) (lf 918839884616663104) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512009) (lf 1130494776270176282) (lf 13490512009) (lf 13490512009)) (node (lf 1630361895557480490) (lf 8781370831999322030092) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251))) (node (node (node (lf 1207006483456303108) (lf 8265096202707324796972) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 103915996995733) (lf 963886876006727764) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 8560145016600784257046) (lf 2039929) (lf 2039929))) (node (node (lf 1319049) (lf 9150566944242804670516) (lf 1319049) (lf 1319049)) (node (lf 105015911211163) (lf 8634103170363527299168) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 29140078338053) (lf 9150620988537844842550) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 1130493675819008012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 7674728314962298044424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8560226100085774745656) (lf 3391829) (lf 3391829))) (node (node (lf 26941055131685) (lf 9150620994035402981440) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 1130496975696117792) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8560172032700990390284) (lf 1957999) (lf 1957999)) (lf 7379517370382741323804))) (node (node (node (lf 82814444134824463330082835) (lf 8634112148975479734316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642841255) (lf 1035944470044786772) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 1103512762938409016) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941693) (lf 8560036932408750424090) (lf 1941693) (lf 1941693))) (node (node (lf 119859250946194) (lf 9150639001836842729524) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564735) (lf 1053967664647323748) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 5903651732698609958920) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 8560145025396877279270) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565637) (lf 918836587021303866) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 1103473178103300116) (lf 47833655337027) (lf 47833655337027)) (node (lf 8781695141208057757862) (lf 8560289124092278980616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309923) (lf 8781587036667273412678) (lf 3309923) (lf 3309923))) (node (node (lf 103915728511117) (lf 954873080621727816) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1103483074781839396) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 6789122476433113088020) (lf 62129454063665) (lf 62129454063665)) (lf 918820094346887196)))) (node (node (node (node (lf 2483101701) (lf 8634112140179386712092) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 1035937872975020104) (lf 7583834161) (lf 7583834161)) (node (lf 1712327) (lf 1130512369261789222) (lf 1712327) (lf 1712327)) (node (lf 2056403) (lf 8781505944386189901844) (lf 2056403) (lf 2056403))) (node (node (lf 12147990677) (lf 8264979113515059462196) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719541) (lf 1008923972731666518) (lf 106115288719541) (lf 106115288719541)) (node (lf 2040021) (lf 1103512763877933126) (lf 2040021) (lf 2040021)) (node (lf 3260675) (lf 7231952427191074488352) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 7527172402059630149686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 1130488177992351752) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 7305649318299359805448) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 8560181056392919564330) (lf 3440955) (lf 3440955))) (node (node (lf 12416589989) (lf 8634103149472806371386) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 1103486372377247766) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 6789095450437302304780) (lf 16712016103) (lf 16712016103)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 819749697698054188) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 9150566957436944203852) (lf 12282388643) (lf 12282388643)) (node (lf 1513271053890756684) (lf 1130514568553513002) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 8523800663) (lf 7305649325995941199894) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805764245) (lf 918833287546896436) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 1008926170815397978) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 5903588682303826657288) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522835) (lf 7674755349754201849888) (lf 3522835) (lf 3522835))) (node (node (lf 11208532131) (lf 8412724203990356328502) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1103496267042521096) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 8781415865796572561416) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 8560172056890246201400) (lf 3195211) (lf 3195211))) (node (node (lf 3959791659) (lf 8265105220901695832128) (lf 3959791659) (lf 3959791659)) (node (lf 13490495625) (lf 1130504671874973722) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498250) (lf 7674584201973245181964) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 9150548925446248644652) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 9150566961834990714964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 1130517867491098672) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 7674737329858134196246) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738724379) (lf 1008905280094470196) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 1035951067114553440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 7674512142180183867400) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 8560226089090658467876) (lf 3244321) (lf 3244321))) (node (node (lf 11611185315) (lf 1053942376819408950) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 1130496974353940492) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643271) (lf 7453376393276635529224) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 8781695115361749106744) (lf 3539285) (lf 3539285))) (node (node (lf 11068262641749675245580) (lf 1116998268758130752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15772246211) (lf 1130512368859136032) (lf 15772246211) (lf 15772246211)) (node (lf 7584211047) (lf 6124994653782087483412) (lf 7584211047) (lf 7584211047)) (lf 819740902544556060))) (node (node (node (lf 14161191059) (lf 1053936878321745964) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 9150639019429028773972) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672278) (lf 1130514569895690302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826438225983) (lf 8560117997202043240474) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 1116991672091082804) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 125352782200932) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101206689) (lf 7453178234893030866952) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337))) (node (node (lf 6912663591) (lf 9150539925943575281722) (lf 6912663591) (lf 6912663591)) (node (lf 1468229559387750471) (lf 1130500273425743892) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1908841) (lf 5903624713299868942348) (lf 1908841) (lf 1908841)) (node (lf 3457381) (lf 8560226109981379395658) (lf 3457381) (lf 3457381))) (node (node (lf 8707709976289488486564) (lf 9150548940839411433544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1103490771363348516) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 6789149498030877360148) (lf 974931) (lf 974931)) (lf 954848891365916700))))))
set_option maxRecDepth 524288 in
private def p28166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bec0ac81e4a0af1a2c58850558c1a1874334815303ae14fc0cb8bbca0a717ac80a504d861622ba825c22d049d22be45781d51fce06fc61b50498cc223da823d00916d12fc60ea8fe7037e2ee2457c1d50cc6199c0df88af06060be44ee8bf120a540a615e832c97e3198c17b81d50c42199c7f4904d1f5a23e40e7860d0c3a19a43318b9917e209b41348159181a30d457d819b0a7d22be0df82f70cda199431086150cc6199c81482fb115e41547f48287209e245a814c1bf05ee41247f49054915f198c45782a5055a40a2457c6632096257a165c6210c2a198c16582f7037e0b34118822d20aa3fa482482fb115e415c0c69047051a245a82bcfe90cda183433286210c2a198c3338287112e097403d80f6915f188430a8663115e411c7d68287112d22be336860d0c42198c45789170542096a82ac1d50cc6199c829c1cf177141461d0900d80420122477c58313b5239e0ea866d0c1a188430e86150cd2198c5da81d703b62ef45a8905104b6414c1428187032e19845e6853f16ea239c477858311ed2dd65df81d50cda198c0ac824d139a2dd4806832ea0a72efc3368663122e225c197824d201a2dd2828c60d0c3a19a433181ab0a7e414448b894b02b2411a828c2a5054222bc0ac89cca04f0bdc336832d177e062c1338bb6980f05642c68c06865706f41959009204e2d8c0ed8bf4a09f0cbc09680f2a09b198c336860d0c2a413419681a3162219843458b12a09b19b433286630cce067c15f8331162603cc098868d15cd412e48b82bf0d062572824c6210c2a198c4af8287054a0ab44ee868f16250b2e0df82ca97071994333801b003a2da45c1807b020e03d2823c2a50562225a7f1c66d1fc60cd2821c66d0cd61994333903101e640d4186904300a204b409050439fd240c4336860d0c421854331866720860c8c188825d0512061c47a85eb11de41162ee8b4aa08719b45b1900906160cd281acfe90c4218543318667043a40541858311206a0a22820c23106060b2281fcbb90b622f1a7d0cfa1163d40f6103903b8412303281cc5470bd540de10e90150cc6199c1889035830e17aa807cc45187a403c05a503180f63f6a813d031204e2d7a819cc3f084a30f2377c7b10ddd40c60ee81d917e140be36f902d8f621ab2815c7c50e3540a64ed868313b91c0633189d30e0217744ee430b8cce0af4185502783ae2d5a185c2ab06150c9633386210c2a0c941448310a04b30842ab8c94a0471efc35b46998d321aa402550218d0626a27f6c6091fda1de280fc03700c140565a5820d2029030606087d2a03b04c419a47d3805e01823e6c7cd0fa6056440b49a58bb62092062c6670cc626942ed89a0818319b433580c50181406e3d88730a0330cf423c8380a02f00440e950159696302c809c2171821404600d80448d931b24056500f80d601c47ed8bb898df16c463749d58f621b22380c66313c227642f089d48d471a8c380500d821e1e827f7c24d053202b43888fdf8f7a1b1205ac47901691b5e3cf86d698172dcc5a58213041a30c25b9c6670cc62ec25a5c66d0cd2199c3318b731fde3ffc5a581ff1763051c0e94b4b96e6199c8068fff1fde302c131827b17623f7c05686c50d321aa40ca8b4b2007007c0224fff985a400c5b98fff18ce07a41078c4aa01b0894185500b8cce3ff6112830c9fdf400c5b981ed03e63ff462546eb9fde1baa804c1051ff1401e00e8044a00b1efc36950038cce0c345b982250cda19a4333866304020814800c14103a53ffe1048c2c96e73f9c6258b731fd63ff61038c669ff71ef43964feb8cce2fa6193830c96e73f9c6258fe11fd62dca060c0c102352dce7f0826317d2199c5d8830d06263f7c05686c50d321b6c09280f91ff22dcc5e74ff98cce199407943258cce0c941864ff7824e039426c80ae9feb02b47f9c0451fe31b147f7c7bd0d511b0636e87bf0d813fb63e287a49fd709ec1078c2c9fbf01ac0388fde80530934014815a8de71a8c37947958f821e527f4c6670cca3f927f3c6670cc6073a7f2c08101ed3f8e09680609fc3199c1884b8f83460cd25b9c0f901f603f45c78b730f4300d403046a58d4a1e827eecfdd1fb31a0c7ec4fdf9fb62f3a7eec8890d0a22127edc6670cca03da7ecc68b110d3f5e333830c9f933f2438d4fd58292052c3144fd381720a22382c7c10e093f3e3188fce9fa3190c1bc847c9f9f08d412e4fcd85ce027c7e5470d8f8a1c327e5c62b046e0aec12e4fc98f8a1c0a7e3c44f08cd1ea63d486088eb31edc3ac4fc58eda1dd43914fc38eaa1d963e287649f8311f43aa87618f8a1d8216ec66705b60b7412181cc9f7f0944353c7090d4e1d742334fbd8c8e11fa7ddc451095d3e6e30e860f1f353ee6176867a9f6f11342324fb58016004c1b54fb38286050416f4fb185be3ebe0a081cc9f5b18c415882e904b50b7e33382de9f570bac33d4fa98e6615963cf86ca8abf157c2b286289f4f0b8c11b825a828b050c0a286289f4b132c20b476f8f7a1dba4b6c6671361214642882e512d93e8e331866713553e8659e84ab168505e60bc8167002d3e7e26982f30cf53e7630f86111f370bb47ccc4d30cf53e5e0a381ca8ef71f043bd4f95899619ea7c9c3c709613e462b78f8c8f871f143e14f8f88aa115c00b4f8d828e06227c5c4510959291621a84391489) (q (ReplayFast.packedGroup 6 0x13b24e6c0d502352686108820718a1267e2798479130925a61088c4492bb1cb43de86a90089252e10c8c4a927b13cc220492f81f2049a48bc071058a09b4071884b13aa1b52481c6630cce2fd48008c3091cf0504473472b8f621caa47cc7250e6d23be331866703d2073a3f8c6830fe1239e331866703ce0742450d02f024921fe43f86e0912f1a0c57f48838c3a185437a487f808e1e7c357487780aa011c438d02d0d71212e03880ac908b114426c84ae907b3fa481880da8e3b1f0438e4767824a02b43abc9d50dbd1af639286bc8e0307cc80f460d818e1232195c7c10ecd0bfe5e08fe917410b2e3e08756859308b4128428d845a0b220dfc1bf06560b2c17f828d05f331441038c3716e6082460c428d9fd219b433286690cc6199c17c828d107a211419880f7201200440e98200851b19b431086150cd20a341438b73031a0a940ff860c85f319b431086150cd20c4c30682f9051a0a1c5b9870085f30c4c331866705f223e47d148458cc6199c438460d8cc6199c422888305f6212a17fc2cb065606fc30682ff176d18365e0866d0cc6199c5b98877030e1834422888305f6212c152832c8c1b2ef45e0866d0c1a1854334866303fe06340c8816d177e0cb43308bcd062a273447789d290ef2ef45e0866d0cd2198c333883d03fe06345df832d062a21c617c8968907b198c33388e710890bfe19582cb0cda05f4814832b177a0b2c5e086630cce20f47d1896905fe0c5448182ab177d20f61658bc10c42185417c871b85560a12165c32b05962ef481b8209176d1c060c681fe865706fc31086150cc6199c19587010e363fa47f0830b061a0a24112818710fe17ac82288768e3706fc1958667062206fc195860d0c2a198c38d822506463f9c43f8bb916ea065c0c38661179a21dc2c388808e3706fc7eb832a8e030cac33186671ffa220a195c32b0c1a188430e86150cd2198c38d8bc1107a089417c870105f62c4443882850316065c0c38bcd0a7e2c1c2c08afa90e3183430e86690cc6067c0d582ad179a14fc589858d15f51c06195871b178220f411282f90c4218543808187050a06ac44b8bcc8e03198c2f58701179d20f638d8bc106561834310861d0c2a19a4331888305f60c0c425883d054a21fc142818b032e061c5e6853f10ee1604438471b8656188430a86631fd21c6c0c9828d11420be411288e791060c0c41e42f98cc6239c17c830313b9239e331895f05f6245a450c71b0356321c44b86630d121a4c58848978cc61874306819f0cd206ac29f8897032618544e689d90b021bd44e94897844a0afc43f88710b1a220238dcfe90cda1994333904f0c421854143832b0c1a187433486630e36245c4ec89dd06062e84634826b1832062c0cb86610a7e321c4ed858d13991c6e3108615050e0cac331871b05f60be44af471b8c421854143832b0c1a198c5d088a1107a1c6c0d1816d0cc2321c4a5895d0b1a256a38dc6650cc624f4634866d0c1a188412d8bfb112e093412582970592257438d849f0f8a24bc457c7551f8d2286634866d0c1a188430a866304d60a4414a8c190316065c12d9048865719b430686210c2a198c3338fa3108a08944d389691fae0cac7f488af050e240c17f8ba118d209ac1488c191142062c12d48af8cce198c4d38fa30c1a188430e86150cd2064c0cf81ab051a14fc481899f05fe321c2c089a10deb15d4216857886573e8c306861d0cd2198c3338bc105fe240c195819f03560ab45e6853f135216344cf432b978222bc5df41bf8c4218543318667037e3e8c37a832b1fd23f841858289030e269c4d085eb20890cae37a81d51fce0cac0df8bb90616239c5bac20f176d239e336860d0c42187433486630cce062c0cb8bb504b614fc5f888a08deb0cac0df8fa30c1a188430e86690cc6199c37a8bc111ce067c0d58bb50a7e267c0ac88a11f5a0a844b488f985fe240a473cbc10cc6199c0ea866d0c1a18845df88af12d2073c5dc88e7204e099c5da825b176e076c82a88a116ea2d42473c66303aa199c5e08bbf115e073c5dc86210c2a240c473818b050922be7d1866d0c1a188430a86630cce0bfc48182850316065c12d866111420a5c4d446f59f4619b430686210c2a198c3338fe90dea0a1c48188af12d20bfc5d08c6905220a5413588a11352306412d81910cc122be33386650cda413a37acfa30c1a187433486630cce067c0d5853f133e1a244b482bf056226a44508c07134d0cae0df8fa30c1a188430e86150cd2198c33386f5115e3fa447c8bd918a20cac4b482ff12060a34150818d033622845fa853f17e305644cf432b83aa3f9c6188fe9173a314447c866d0cc6199c152833112060cac136818d18212f6647c86630cce3e8c5ec8969057e40825ecc6630cce08844d348f983aa3f9c7f48fa30cda188430a86630cce0cb4143896912060bfc6288c3718d20c6c0ec904717b122be5de86f504162f0237ac1d51fce0b2c5dc8bbd03ae07645da8b51006e0c2c3338fe306190b2e333866d0cca03cc185830d03bf04b419a41bf8cda183431086150cc60b2c38d87c50dea22bc8268bf11fd23f84818828904ba061c82986650cce03cc7f08187206a40c4336866b0c1a187433486631fd6062c0cb81210a7e17ac0288b4b11f2410c0df815915de177457b41bf837e077a47cc66311f2) (ReplayFast.packedGroup 6 0x19f45b986670da63fac18683110626098c13d8699130e2d2c36482130db51b2610989a317321b2436f4987885e10b464d8ba517be13cc3abc84b0d8b1d5c09446998da60e643628b4b042619f4333831104f6098c5b9869917311cfe5f08c448d8b0e64369867d0cce0c4413d8263085e1cfc5d6869990961a64362473f8c3e1b4c33e8667062209ec30a8375085e12342188feb0cd614045b980e10cca198c39f8861038a2b3455e84dd1519218633286671322263c26e89828f8301c4603473f8c3e18541ba848d086219ac280866517ae2e64279847915111b6e622842b18791b4e33e8b73129619f45b980e10cca199c217842d0da631f461e82c519351b4e21486630db6084463f85eb067a0e640708547160e1cb439787bd0f7e1aa4369873f00920f4400081c501cd1b6e33e8b730852198c61b8fa30bd60e642a38b070d5b1a64396467d8cfa1ab45a58667061a198c3e082130db630323e0c6ad0cfa085c5a546ad8cfa199c186866308461ab4612820f18861b6e11281ce8d5b19f47f5842f084619ac280842d0cce0c3407086650cc61ab464d8bdf09e6263c55e8225039e21840e18c3c8d5b0e6433e8feb085e18543108667061a0c8c188828906261b6c6138bd509e604a436f87b10d5a011c061801d16f11b6e217867d208a19f421482f7041e261c800833d160e199c18683131fd60384396872f0f7a1efc35486db0e7e0f2c1f589a311ce23bc3e049a397ae1af627981288cfb1af433e8c8118320384332861d0c2a198c20f842318fa15f4644855715862b1c2ed8ac48cfb268c4ee42c5858a19f44c849a38d7a108c10a8c24930f198c81c47378f7e1cfa35ec6bd085e277235ec6bd0e6e31f421689dc8e6f1af44ee842d042a307a35ec6bd183227740708663085231fc19e873712ef40e458347378e5e1efc39f83cb07d6083c5b488ef186d1af64ee89770d7a08546138479018e2e5a35ec4290732198c3338211042a3e8c606833d11de073c1bd8b5b03aa1cdc1f586bd17c925de214843101c219ac33286690a02084410a8fa3184e30345ea88ef09e6105c5ad83eb147925ce5fd837a8d6f09ec18840e19896038421586b7085e32244b98b73042630f24b9c0e108561adc625842f1912085c60f46b79896038421086b7085e32244b98b7312eb084c62149738d6e03842108c4b085e322410b8c248d6f312c070842f1912084c35b40c5818a261c4d546b781c210bc62586b712e62dcc6058c3692e7038421786b718961cc464440c58cce0312398c20d20251ade07084271896199c35b8b73187e30dc19e8311061a3fac131827b06262f5c5cc80710ece02b407c80fd17e21b143658b5f006a1ef43cf80630e961ccc1f389d28d6f312c070842f1912109c21584210c3a18542be86b712e62e9c335866900a20fac20b873092e7199c81280c5818a268a398c6630cce25d44bb85e112e51ade62580e1085e322406f87310d6e2e9e5d388ef19512e9e62580e1085e322410b8b5a8e63312c070842f1912109c5d346b780360cf41f580570d721adc3d887bf0e621d344e94ca5873e10ea625c2111895274e332839906f6274c21d4c9590e20162625c21901c210bc6258b73192931a6105821518212f861098cb4930f17744d340e181c2261c65a8be1042631125f0cb73042e309a4c6c3130249261e4c380e1131a084c644498d8422261e3318be1084a038430a86670c3e32946448fe316e631a461b8311061a302c131827b06263fac5cc848d17ae01c423c876701be261c2f2898c9fc73f8c0708ca51912198c33381cf13ba083410b830d044a30427fec6630bb6177406280df103d32265a58c889fc703846258ca9842e3032652c0e117ea038464ac2f713b92f9600d805897c312ac0708ca917c2084c61f4be196e62e9e10b8c2081c310a421180e0960f0cf44b4c39906f903860708cab085a326c4b48c8317c23114333831107320384652833d0cc62c1c13187330f3e1b2c1078c2704f6212c5d34be18cce0c345b98bcda07e309a4b4c0e1206625a2583d03906f9038621180e1160e2f84255866b0c2a199c30f842d0852325463f9027091a2e9c5e6847909b6261410385011fd6316a5f0c4ab20412c1e1088fe281c3037c070902917c22eb4333903719060c44186826306261d9c5f28b071fd62dcc630820718892f862148ffd095640a407080df0cce2e9c63f8311061a098c189876717c20c947f58b7318b6081c61f50298cce40a481b8c83062209ec61390458cce0c3481fd03f2087083c622503f8cc6199c0e78209044a318281bc2c5188a40ce5b98215184d40a62558ffd204212ac21490278cce31fc188827b041e3082810c4292003198c3338c3f18fe2dcc0e7830d184208241128c5a9ffb0b147f1c4ab08523e8e61f8b73042a30825fdc003008d2e9e5d684ab174d252e4a58bfa990f084c5a54c69a06612ac6224c2d88f22a342f28a92980f11e40574bfb986e084c6444bf596e6252a5f8cbd701f62dea5ecc3e708752f3630f84d70c2a0dd424686650cce26444c684ab08f22e9a5dfc1bf207e2f3a4a5c21112952e86816874e96eb2dcc5ba46c980e21ec43644b7593422d5e1058c3693bb2d5c10b89dc96af30b410a8c888f83400c5ab47a78f821e9c3044b0799060c945f249dd843230624e9c47309de))) (q (q (ReplayFast.packedGroup 6 0x18c47d348ef80922d0a473c049168122860248b3c91070124598487780922c6a430c049163d21560248b4683f707ec33d483d91420112405c521002d1fce2e5867a8df31c1c1e4c7a30df104662e7867a822f046433c8116864b0bbc182c5d303fd07062e98410818b1a4409440c1858a188430a80c11fd20c92060c2c50cce0c441628667061a21dc41e82c50c2a0c147f5866d0cd61874060811d079206fc0e0842b085e15f45a586650cc6202c062866301be20ac7fe8826818b198c33380c4838306fc332861d0c2a198c0d681c10aea2d2c3f984ab10172b3443085dd15851fce8218c268183185431082890182402c16243c9858a18547f5866d0cd6199430e8669023a0f24215842f0afa2d2c5df85b1181a2f5c5af8c3d01fa155c4058421078e105c3f943c98cd60b147f58667061a19a41e48bb317962ee45df8b510846105c5e4850109e60fac4b881c3044a21523a2c7250e890f26162883d0c2a199430e8883035a07042ba8b4b10c2176c1e448838cce0c342558bcc907b199c162830d107a21de1128fe68da31ef4368483d80922c9c1078b2a860b0b14333832306190be62118416858b0b1417c82c5060a0b14634473f83ba009402a46cb80da02b2162c049058a065459a82c516e61b2a162c049058a2cd40d681c113b91cc6220872d8d2604a2162c2c513b91b6e0368fee858b0b140d681c18cc60702369c01506e1022e05b808a8d9701241088b2a8c3f10ac2be43c98bb22b1a17fc68b15a10b160248215164d070644185ea80930b140e082ff009210a46054049858a070417f8667062209ec131830d06262dcc3328feb00923fe407b80f900d610a464383c88093070416282ff083a3fac333831104f62dcc02481bf1772084c0e2861f179d0bfe0e082ff08521cc217fc2c50092188430a8667061a0c4419182891fd22edc10b8429179d070616282ff0cce0c4413d8273061a2dcc33686cb1ff240c407c86d318160cd48048423206a01240df8b7f18622d8c4818c5f003a07041cc88768da71b2c16280431fd620f2365c2c5009206fc3658bb9040e07145de8feb0846187e5e48bb3172219ac30a86670c3e10bc2168bcb091a14044cf8bc4864b3f5c7f0832305110bfe16286650c4218543318667061a0c44189826305fe3fa47fc80f7064a0a2407c801100d60c8c0e9872d07910bfe0248bc7176e08241078217177a2ee45e788e711de3f9c2118bb516a207545e4801f20060fac64a42c585fe0b14369830518311b4e16282ff0e7d0c165b983048cfb11e449d42ff858a1994331866705fe03dc00881d3060b268433e42ff8092082c5de42c585fe0c146448213060a0b12365c049177d0f265cc876717ad0c1617f8bf513ba0bfe21183051902012417f8bc1170610a4217842d18fe320c63e833d13210c161e484230092199430a86670c3e10bc21686db0d962f243698fe91756123423c8a93060a260a36dc42d042225d2365c4290d96084436d46cb92962dcc21786650cce268c7f480f7002201ac4d58547160e1ccc108879f188a2e643658c069357188430a818903260a1a4d1c94b16e601241088bb8929719943318667129603dc00881d304220854606494b809208545db43c98846252c640804905fe2f045c181bf085210bc2168c7f19060f2463e494b8422108c4a58b73188601245dc8fe91732199433380f700f62dec00e81bf085210bc21686db188a25d41e4c3c913230e6423c8987808e0dec4bbcffb0d510b1602486650cc6199c5e082c5186d252e10a894a92eb012433286630cce2f141628c3c9297012433286630cce2edc1628c0c8db7012433286630cce2f1c61f82c5a02e03da070d0050e5d012616286db202a038410380e10092108c6218b730412309236dc0e1058a2dd436d40e1858a252c070901492970b14628894b01c30b14024842318bd01261628049202a0124070804913b9252e10c8c6680930124162890312962dcc21682071879252e1628903085a082460f4903885a315a3c3c55b0d331e9c3c340e196e6252a024c2c500922dcc0708c0b12950386214842f00922dcc1cc8375058a038433286150cc6199c30f86990622098c13d848d1206081c4ba8a8d038a260a4bacc6108f22e72481c375188a30fc5cc833d201e11e436788f906f51a6616289a100922dcc34c48618cca198c5688ac90bc22b12024c2c500921cc64ee87311ffd012621782c50092309c1048c6080930b1402481bd0e5b40f41078c108093199c2148399058a198c43081d3026e0504481820918422fb400f80490d521ef4396897692070b1462d8903067a007c02486a90f7a1cb434b837b001211e40378b9d01862dfa430d03b18611b6e16286db18321cfe1048c508db70b1463444f189e2110234cc2c50cfb2d5c61842c58d3219f45b982c50e7e084c36d8cb1083e328239fcc43083e30f236dc423085a3262162c2c50cfa199c188827b1fd61a645b980e10db62d2c4c388610e7e10844ba486186ea185430f84d7091a21824c3c2c50cfa199c188827b16e6084c5cc48618cca198c61646db86ea19ac33286150cc6187c21784230da614042468c431756218423c81c515190b1634c867d16e60b144a586d3885e108c65542c58d3219f45b980e1058a252a364c69115a10b163328667084632041628c428d33) (ReplayFast.packedGroup 6 0x36966d28e6f01fe36ba6d2c10101f6369282cc3db0b7d335e19e83ca99ab416466b8cb901fa335282cd059197e03fc67b5059820203ec65e505582b214d24c8c05713220252821d0531a850ab61569042a07f0b9c81f505387320e7c79b504f898e2f32826c43b0d2210f2824c64d05521982823c399072e35da822c5d10cf52dee19c8b7a9ef72fb460c4f0f8e520d5a780cf7b1e1a3c042a78f0e9ef741147bc85511ef541162a985571f11410e3268660983f0bcc60f503f899203b408d503d9b560b2281dcda105912f862e8817517c2096a81cc5130af11d8e32187631fa125ce3578733073225ca81bc6230c4e054281ac1d3039a08f417282da8f6f1edc3a744b7896e03da7ccc2e71f3140ce25580e6a05f0414030502983d2409e0a381cca04b042460550218f1e1daa610c2e1184114a6381870b0d7e1eec294865aa02f199c170867aa0270d4c807c5070a59402e2ff86011f7d40262668500a0030d442c8852c9fff19dc33a8bf5823a046c01a806486c714fc29e803f17e90d6e1ad8363002d3ff601c80689fdf349c77383951dd13fae7708eeb0b623bca5f6cbed0f053fa6174825a9e6302342334ef58c92198272acf311caa09ac77a4fe782660cd27f1c6fd1f971d742324fa78eba1bf26fbc4d3082d37b66fb8ded01fa36227d1c77f0e0d3e8611582509cd7087417b83309bf3141c2974def878e12b26d5c7090eba30426d0c70b0ebd32d626b84ae8e43070c16685b50f1e1c82658c77f0a59326e3c785b49933326c64c8df901fe36aa64dcc9b1cd52f363188bcc8f271e4c36f487190e22f92655c2ed195304b41974ca18cf20cd264dcdef0202368264cc0fb01fa362a64ac03900c9321e0a6814f0c511a5e09c869682b704e40ad4c8383d20192640c1e718ff05040e54c698d0631a263ec5910b1a287a634c68b1615285e2c3858b0b06285a633c68b0d0628b2630cc5f18c21a1434489de98c32c5434989e298bf1a2c341868f13c1316e283853298af0fac1f48d8c98a30e645ba837e9897006c622c3eb00ad310e25583ca987f15bc0c440e380e2038a61ec5cb0b8130de04380f6986300fc00b4c2d8a9e0df2613c0810179309616b81ca83f307e40324c21860e08f416c4c1f89a6017c09042bb8576097260cc5050a5d304622684668ee71dcc3bc4c0d813e0972605c07b01dd0dce302853286d30da4007837297f700e41ff8bf586820daa5f8c6170a7d2fb6385824e97c318942a14bdf85961dec296860308c92f5e159826097ab02e45e7c65309192f36174867a97970d942a14bc99f920b225e3c5150b7d2f16098832e9783131c1ed84b8977f146400b4bbd8ed21d642334bb98a32145c00b4bb785ca19ea5dac3c90e412ece28a853e975b08b41664bab844a0cb25d3c5070b6d2e9615f8660973b113c25849dd85ae0c4234cc4c7097d157634c855c80ab04944ee8054973300e40314b79867a0e6c5bc4b9788f240647d480b09723008c5c886cb1fbe1ad25c8c10100a92e0e28d85be96ff13340904b7b80420e545bcc37d16eb25dc0234b73805e018a275c4eb08b212e25b4c08101dd2d8e2e9841896bf021c11b80ee96b70c6441e4b57890e02f24cfc5c9133d2d4607780f3011212e25a5c6a9008d2d1e00f80469687006c07e80569683148c4054b3d8cf607e41134b3589a219ea598c11b09a601921a4c349068e18a2595c4ff08912c9e3cf836a86530ca433d4b1f8ed212b258dc3c903c12b3632c829a959308d412d4ac780360e7c1f7804710e2015a562c5cb0b892b0e28a853c957b07cc1134a9386720dea546c079017928f6093805713bb408c36e49d38f3e0dba4d5c01b01fa20f24d1c26b1095268613f82790c51267e28a85c493231b0c35c4983a05e049a4bac22d058d1f161f780568d3f02bc2b2869e8f7f0cfc1b547bd8c5619ea0a2c14502f51ede816804687670cfc1d9836e8ec71d8c37e47b180aa1ebe3c986b88f5b40b402547ab81f6007441e47a9880e01923d2c33f06dd1e8e2e682008f3f0d141a1862883fb00dc0fe840f00c907ee0fe81fa8f3701147f8884a8f33103c33d4793a05a0112145c01b10790a0e141861b05151e460248fa08f1b1edc3d4477d8f6e1df234ec7b10d391dd63d8878c8e2b1ec438a46c38f621b0a34bc7bd0d2d1cf63de879a8e4f1ef439e40778e4e01da385c7270e151db63ba876c8ec71dd43b1475d8eea1d723c7c7a30f311e263d187888e931e8c3a4473b8f461cea3bfc7a30efd1afe3e286be8f0b1f143c947738f8a1e12392c7250f211d4e39287528a231dcc28847778ee61e3a38cc7730e311ba63b986e88ee31e7c3b847178f3e1c5a370c79f0dc11a6e3df869a8e531efc39446e78f7e1b9a304c7af0c111bf63d686088df71eac30446bf8f4a1822288c7770a21086e37e821a8d431bec10d40778d7e01da004c6a100111a7e34f80088d3b1a74004469b8d36002234bc6970011252e1718fca8a7f18b429f425f8c62097a2e0c6630b810b6e33382da8977199425d45c58cc6171225ec665097912fe33284be8973199425c453d8c5a14f22a2c62d0a89150631685408a8718b42a144718c5e11c22e1c6630b85171e33185c68b7f198c2df425d8c620972130c63104c1096e318825a8cc318ac33042d98cce0b62260c665098103061e280c09207)) (q (ReplayFast.packedGroup 6 0x541b58540a2c3186c33050e1861e0b6a2d1c2e701da2bb488085a3047a438429c8fff01a245824e6c0d91399432655f8a4315be0f1c86451258bb22b82122c5cf05ce44941b38244a2db291c8ae8ac0a1c3438416f516b869e3eda0a6c0ed0992053425e51698a2615028b0c2e722c132ae15e8caaa2cf1ed432d5165889e0d3c21983c708ca0fc48b1c7490eb545864538fb12292150c006867522bf019408f515d889e3e4a870d0e1039a456e006801506d544fe1e3913ea2b3229c7d8853e9f67291c1a78a10848b0b9c45385cf0a7a14fc1af8fb30489454e1af8542921f0a5c48748ab91560a5444948a78c4a14648a4488f918a229c14a888ea29f453c8a951578c6a18ec31b895891b314242ec85b49193232446c84d911a5232626e84db1191067e197819f066145561739149023e0034032424585ce090c00b80e92291090e1218245002d443e8878418a2a7251414889c88d830254360812695db454c24f8aeca2a71a143438683093e2ba26e7cf4f1e7a0fb46e751518ca2061c289859d0ae942ce18382a72165449629e91250a89453e14982971225453631685cf1f31276e2cf8ef4829b13244ed83d502992fb61a083e4942b2fb42c6859314292fb657b8591144918063008bec9f473e8c60c514b820e11c28a4c1cd05bd451e1488840a1c343840e65145889a404e1a990131f973f2c3c051438cf2133407882dea2831134548513f869e2e72870c51921c144f6227835308c93e663338f98a17742ec889513b807e0dba89cc35517bd44de305860f0ae544d60de8ba68fc7128c3f151338eee1cd2898c2091b0544be047911518b544b611e8c21060e19341549027050944ae32682a9050944a611586450d7d278628485e113c12efe2a2853f06ce2efa893c22b049d44963128fb0a2471944144512182a614fa88fc62b202d42de1158293049d276e26482e7216d094612889db0e11432628485e10b6542fe02983f2a1771a3486442dd8d0623b20a6d11b217642fc81382e701da04741ee80170976047c16e814d0c3202fc067812d05120c3a865c68d21954476170823d060e0b6a88dc011039944563c087830e161d7488a8252a2331074280511782da07fa88ac60708d1276e3ae846a938b276c34689c4a22723fc34388e0976f199c5db51118c9215f2887c41d0835289e2c6858f144d4436149894ca2170bac3de477d8f2e1df48074fc59f8a0b32884c0df1759441e88286850d062a0a882ca850d162a1a881d1030d0a1a1c5335103950a1a445355101a1fa43fe57686850d062ba2576d0fd15d61a2c57650fd8d0e1a443468b1495cf2b9c87dc6870d222c4287bd0f721f3237c34288e2a1ef1a1c34888fc95cb1a5457446898d12272e346868f0d06272a344cae50d121a545764ae593c61a1c4e449db93b61a5457250c38d1e430a87ad0f50d1a1a3c45550f591c21a5445950f38d1e27627e4cfc912e943c63ae8780a1df144c2ce8572a1db020407850eb8f6a1c1416582510c0e119a53aca7d0bba29d2874c5db0bc2287a873c5db0bc22b7a872c5db0bc229da22dc45b0c512e762278b9d1f8611925e7c4df152d02ee22d80bb179d438e305867aa1a7176453d49e186f2156a4e3c9c70d261a5486949c793c21a1c34289c693c3278434889caa1c305042a150df811e304286ec3531f6d287650e8a2482ef0d9c0bb8542a1b720b40478a82a0af415c3428683161d415e82b8b12a1b31a0c34588fca1af4344342868b11fd435656d868515b1271634789c4a1a72bac34489c695cf2b9c3428ae2a0d741ac23550d191fa1a0c47d50cf80f6029a866cbe7196613cc65650cb8d062052864c68311c5431e34390c58d2220ba861c68311693dee2c08f7aa14310c4850506d804a41b282ec39b20b9056e00f815a98fb160c63e50b9899242e2606c2f1181941ee011907aa183160460c4bc78b922f1a85fd0bb00c942f601b817aa17700340e644f589ea049a85cc0ed097942de07684bb0c4e0b7a85ac131201142ce11e8284a16318942bc50af8a2a172429f4ff384d601b4056801d1fe542b63578044a157189c14450a98076029a853cf511ebe16c478b50a586aa316a851c6430c7218fc5864af38b1e16242c98af2a1430e648414a23943a288c2ec8a28943b17742ed8a1ca13f0b7c0f38fb0944316042c7858d1441284e50c8a1714251ec600d87b0896f022425b445388a612ea84ec51f002d426e19d83e907954266188830f05c20b7a5f0c2ef17c1425e2e5852107b216fa84ac13f0311424e01c8060a123134c090508f899e11c2846c6110c161232082c10500c5422e2278464a0f3008c83c5089891a129a843c4fd0cf5421625483ca9ebb11843144f159eba3d3c2d88f14a107420c1cf83a11ee9420e7b083a31ec542061d08c8aa0ff118c1b5507d898e105a3b1c44d0ec541ee0808056a0f3040451e49918046264283bc62308e141d66868d130722343a839d0731aa635841ce8d64a0e741746ad83911ae541c61c88ceea0bb0e5c82e506f93060112836c1dd00b141ae3af870b04a92f961f38be4a0d3325c1cf8c8aa0cf056412a90659f4614d2060c0c11141418e6b483ed1995418675283991d41417e75783991d6541761c98d568af7144c29f45778af6185c2bb505b872a3cea789cf1303b23c8a4c8c1011321) (ReplayFast.packedGroup 6 0xb1a3e2c0270f8945f611b825c981b08dc6065177823a40c409051418682005a896c06d015d1236216848c90db428c43647638a121d8a86ad12d111141868308d0a94bf43548a08a5ea2df00740235155867e3cd25abcb5701b5452614480850c5144b658981c3136143f67bc90471f0943ee1cb83a31a8543ce1168fe29e6b08e411d80168f5300e43d44e5388b23f2a48bce811e323bcc79a89171ca52a262268a88a1e3114426f8fd08ca7194c7e94df780be37da864c09f04c12f565ea84a6a0cb01f403f8628a0031734331867a8c8318d43204b6389a62d8a7e5c4c909710bee82582fb1f913e4e116822b12013cc622f84ba8c6f18dc5554e598d0626ba675c4cd0cf5243e48786570526223a65ac3fb0cf53086327857493fb27f43428a00973b41941274b1f9cb633ac1cc8e589637141c8004acb8c6a18e455a4aaf8c6a18ec4b14aa9984e046a548c5830b1a23c2526c68b21e528fe34588f48b6f06f42db486d8c7a2aa22dbc3c50b6d1e3619f838c85bf0b7c24d80ce8a53161458442df8a520b7c32b90568a530b7c3458683147e14a443689628a530b7c32b91070d161a0c0678a3f026213341738667149a189c30982370cf623f42ea85290f1a113c5684a4d85be195c883868b0d0628fc5578a9111fa29345684aaf981a28fa547c44f089a2a3a436c0cf02620b9c4364a9181da44b48a44a4d889e14a62838528947f317c16f4a39963e096a426c68f0d16213246bc68b14f91bf61aa90fc85bf0b7c8b78613019e1334173866722ee033c249823d0c2608a431380cf099a0b9c3338c61026219ec883878d20ae033c09884cd05ce141c8be864122fe435435f86fd0eaa1db4233808d2122046c20580dd196a42d23c6c2e701da432425f42df8f1a0b7a431c88502b223ea3c6c493019d1dae517868514551196878908a85bf2c6c87d8c610ed60b7c3c68aaf149a2c4c565844d06aa137c23287550eca12bc06e91488f1b033c09884cd05ce141c3c68c0d14722e741aa886315223f2c46b4a3985ce28fc51c88c121aa137c31f8f31125221b618382a7065d1e364368ad285bf033c58d90fb18c204c417384cd01da0b7a3b5cb1b21f6318452c8a7f146a141c8a480dd01da297c86a83c71f261da43b5878f174e06f461089330f1a30344625149819e04c426682e705bf452416f9155023a003464180d506693f2e22681591f952c6e8b7905718c245f48c090d51636460e3428ab29637141c0678131099a0b9c31f84df220e1a144428c0d21ae056479889611842447418381bd01ba0cc4257821d16361daa798c78d04561da437e84af0eba03747985181a25a45fe3428acea2fb033c55b8a87162a11348b884a1145d190631f8641127145d615a832ea2df128c067513583461982896c0cf07aa139c85c50c19fda430287fc12f201143f61a989eca1f7033c17384cd0cce17543de50f981aa0cba86ac44f08a22962810d0211f251806300852ea13b147484e45298c7614a2852c51f030a15e27e6c35d08e13ec63a986e4963f05840b78016870719440c3851d070615e24a3c4f71801033e06790ff019e43f2436cb9d14a51f1e39386b48efb1df42da452984560a4c35f8fe30a521ecc127852b0cb51bde3e390d4819f1bdc06790d50dee033c3e3c6870d222bfa37bc49f092e1bda3cbcda108d11bde87d89c7225a1bdc3cb917521f22b9c881915f0a0e113c3e3868514862a6c4a183c7163d1f1e2838a9f10da251c523864702b208ac7f690a48f2f3ec437bd0fb138e44b417384d315ce440c283879722be113c7e690f7058204b4197833505ee087489a868510d22a6c4a181590c8e137c3c686f70ed21f1c0f084ad0b621a0289aca9f10da251c8b7864702b208ac37b860903ca1c2c0288253011a04823cbc2e709a6440c57390fb138e03b489a844b0c32188c31382df037a409c1ea90b9085610bc2be90e70b6a1e5c3ac812d1e633cc408d50fb893e125c87d517b86aa0d4c4f550fb938e44b47e686910d0e43dc87d8ab5150a258c11585070c8e11347f18353094a28b28bcc34f1f6e458c1fa4b1f89be2c7a878d0f118b53f2e7e590a4a2ef175433d4fb1819e3ec28bac62b019e13242ea9016a2e73e9c23451718b1e404a58fc78d163d45be4a38a9f22de238a02dc05b212144961a98fe2a1cf439c8928aeaa2df11443c6c22b0c8e1e328b6c0dd0235276e15f89daa2cb136c26e8a8e8b6b141c2da513581da0f5434c50c9880204727d9c46921e2403a1f8c3c707e12e761e3835521162e743ad80dd0f1e44d416f4fb1846e18ac17386670572096c12e85d51f62042c33d4aed86aa422c453d0f10a69033e8808aed2206229c07680dd094a271c067914d05822b9c8b287690ed61d643c785a522be1984324908b21923eca453c4a5138e453457682e70b4a229c30d8ba4a2cb457c8b6915d0d0a290a864c6852191457e5608685157d3efe115844f1f7d438621a83f0819f2bb4881914d019e440425286910d0e294456890fb22ca28b27ffc643029b11347f140cf85ce03b4264814d1ffe033c87086270b47109c25f40cf8b46033a7ffd1010992199c17387bd01da04b47ff4c0d856630328acc1710a81091621b843313e5033e07682e722021324122823d0c9a45248ac800d1ffe457c0678660914f229c8a48fb1001a)))) (q (q (q (ReplayFast.packedGroup 6 0x22ec12686db018e098c90d888b03162e4c1348bf88db71f5c36d88bb049a0a3c3058613018e035c490894f03160a244924973885e15ca4a7cb231726401c0368ff101612496316862b124a253c2c78960924332b46028baf168a01b405885650d5e25cc806890ba4063272472c39919391f5e36d88cd11760934149829711ca06840ca87d71809239645d82930db623945a290070d523f7c90a80c7175d239645d82970526233412687d703162c8c80386a91fbe48540638b928faf0a3c309862f0c6223943298921121604b43eb48e58c5a182c30985910b263f4c4a648cf952223942c388e8917743d432c88ce917318b431892171172160c45d52178c5a18c42c8858b11c9233e36d80c701ae233a87ac6db119a18ac31888fb21ea32b424a88bd241f10e424988e0a1eb18ac316863111d6163c24a88bc925b124c87a48cd925a1b6c06380d7119a233e5d78b45003a01143548fdf22592336318862b11a218b4466858d119d24b6315892d173f243c5cf812f241d24b614b828f0c5e24b490b8327243b1a2c4e052178c16184c0638286973f04b448746db8db62e7c19380c7242e0934147860b0c2618ac31781a3032e2e4c1448beb125a09ac49c5217851e182c309862b0c6223444548295032e0a244484b9f8db6031c147860b0c2618c41439217173e224290bc613051e182c143862b0c5e24b449c8b9f832e222a496c293052e24b4488808f025a1f625cac57d0b551b6e0cb8613051e194c0d181ad018e486c445921d06262e7c10a8beb0db62e525cfcc17173e3fcc599488ba42e305c1358b9e8faf222c04787d6a43b124c8f7521b864e0c3a90cc1ad1645485e13482671729483e9078a9ca42b01b4058521382720602908c68b100d483e34a89c2a41b1814127520b8d0a299a904c97723653fb67f6852ca40f1a14543481190222052902c62b2201480e6489201807e47a28ffc9bd0d1626ea8fec217041231928fdc3ff06e147e62038b98a3ef141489451f5811e23028f9d02300ad206e316862b0c6223ac047881aa3df18ac34449d78c5618c44eb490f8c5618c48f7488f921e223c4998291137947c6315862f0c6227d445e808f0fdd47be468862b0c5e29648f6c08f101147ae409808f14d147a6316862f0f49479e3428b00a3cb18b4315862f14e22a0c2c789f4a3c71a4c4e851e18c5a18bc8f085870b1a29b28f0c62d0c5e29bc2c18a7694ab1a5454e48018c5e18c440088cb011e2952166c22d03860b32799cef11ca209b47994bab857e2eaa59ac62f05e62cd28efc5a1036d47760b685d10a7d476e1b8849906d9476633a86770239203e4128687101d1b0603686c09f83130c26680f09e0f00bc0324e699f6e11347e042c7860608c41634def88a237ba6cfcf071b3e03fc73451d78d2a11027c1c5cf0a890a861508ac8888f111c3444f738ce619c408d4f078202367a6cec10101f6367277ec5bb039939b60c381b29beb37d47828f710aae3e0a6facdf51dfa153c7834df58aa615447b94da39b4603fc07d8dac9b47368c0808e6c9bd737ac6c74da99b52360a6f9cdf101fa37ea6f5cdfd01fa37ca6d4cdeb01fa37d26cfcda901f6367a8eac68323a71a2c41751d180e202ba8e7c2ed023947363c9812a9c6338c423c8e28a39714ec5f851c9867a0df213ac27b04ea0cca8dec2071b09458600a8013048e1e7a362c6c50159239e34288308f3300e43d4806100ca239c17687988fd71fac2c78820898b1724262490d8a2646f2452c2bd111b0bac5d5469987b61a62300c601121a0a5c4464601852a0a4c45240a5814a09822fec5fd0c011b4e01f86d302f52fc601f817a85730ae40b8916104b619dc5f851c79e6a005c04c825ca38b0b8c12f51c382e2144c8e0c25b0cee14fa2d1c6230b4612ea8dfc6630b961ef25f8cbf10cc146de17491b6a37b167429f51bb85d205c48db43e387c612e2408c685102146e64ed82bf0b4a41247c681b2853f0a7c7e751b7853e2b22827c665209d46d601f914093af258414888fa92af255c4eb829111e546ce19e837a80df01bc072414f839e072c0a785be86430c8433d4bb38b92169c5d944c58a2a1702229c4c508a546c61658738a35f16a415649cd8b4215da173c4c901da0b9c4e6484581be21128d6c44d08f921fe43f81249ed70e547b551ab89a23ee2723c26904ce391a8d4cee908f23bba8bec6250c2e0a225a5c22d0d7d1a5e00f86971695432623c8986a06b321c81a4b6380be2d8a178c2f121910e0e2d0838282ef174c0bb4bcb8b9e2f2a798c4c91e6105962e88164882b0b8c8be4413882a19d4209500d873e40324c3c9730732159405780070002261a8d3c77b0a694696177816904b5468e04782c8a34300f41b5519f83a6080a48ec5c11f2e15f245ac4ab19ad227644e891d052622d28cec0b70511466e0c7828893c725944f1829111fd466606b81209157453c45544eb899213aa8cbc5450a7e145c1b5489d852a0a5c44e490f921e223a8cac117184e036a8c9d0050d554646097811701b6124c613486d8c6a21b22b6c56d0c51463e176813116fd46362738500a31719442bc41658a32059429f4637a14618da0f0c1c303c14626284822d0299461e33382e719d546161bc8ab6a3031c2c3dd865a88b7193c22d4ed19e223b440ee8dc29e6303ac798517f8386) (ReplayFast.packedGroup 6 0x361a5e8c5ef083e364a5e4cbc905192efe0f987a8977b018420d4bb59b3e37b25cfc489090618a24dec9bd0fce023c45947b78f6e2a425c9c33918592c86338862b0c5e18442808bd4963332dc64e855718512af601f8370953b00e4316862f15392a8e01e80a6953b0d048fd4a9187d210f236bc5650dae1b847fb4a6994d215442a98c9e94d330ac2a78c1c94ab029c58c4a17807247a249fc8b9072e0e8c59c4007800e0dea449c28f1c8e395241cc8931072056449f44ad889e2ef42564087810e03ba141c2af050527fe69e8f8d1a65275e00f879a93930e641c88d5a9317128c24b84ec931306244a4c00d128f00541b747218a12037c3904945889e1a9e3538252925b0d34306492582660cba490c5d31f3d0fd602983f4922715fc1cd90828df31be40f0490f8aa6359a485c0ff1b4d23967898dc891a736946f548cd8c3642c242ec3931a51208e07e812681c3406407090329027173c5df47d78c2e186c8e04653884a107c20b460d8b9e14f21b2c4cf06ca41dc5e5438b87aa139c25c4091812204ae315862f220d024609587d701220a5c149838b0ca648741c587d701220a4c09586530c1a1a2c49b460d82560e2c3eb80910526023c3299211051e19cc1c5832f060e04ac11282f70fae093404882930ca60874046867102423dcc02880dd0d16217430689888ca70a3c046849311ca1236346868b128504ae1c58673051e0cd43eb8091052e0a4c126808d243a19cc14783350c5a184c24984950256194c4698925030e30145f98c010bee31f44e7412b8d1a244a048c7d7049a0e2c147808d0ce218b4339862b0c5e19bc318848d01220cd44e189d1137a124c04789c90fce048424a89b506a604ac01b8813191e2fec1b78015217a37dc1b448138ce618ac19a89b50872277a095c94717a102463eb824d0c5618bc0488a590c5e18ac2498a69092a27d454191e5087232b40d18c008123087424687d7049a0e2c147808d0ce2182c339862b011e02440c581a101b604ac48789c302423dcc197822500a2037461382f710be42cc4c5860d83ca2ed4146412b851e02340d080db0346062c338862d0c1e182c339862b0c5e18c424984950916121c2bc812b024207cc01b90bd002a0dbc30690cd1172283a306c62d0c56183450c8af315f918363158a2114560d4c306905d1aa504ae315881b10261fbc4118585219902463eb824d011e0244246838b051e023433886730256046c48788cd121504ae5e8828f0c56248413188e505361c5436f8ab70d0e04aa490c62b121624e46138920921730045e8849312162484064883d1645248614780db172606541358bea921718ac27b8944891b0e2c046828f0fae242c2468921119a24b41268bd1062e2fe460083130c5623944a484a1009e2a7406d84f304f6300c5f5842f042e30224a4c62b0c5a2a8c338860f0c5e19bc4ff84a706a614045fe842f084e0c341b485bf1bee0b7a496c48d0ce60e2c0468671051e242c466812106262af2490c28f0c5618bc4728a58919b0234472890e891b242c3eb824d071618ac4668921091a12542508a54891b0a3c04686710c5a19cc315862f124a2964551890f13fe04841a98037125a12341d18399101e252418d8bdb07662f724a4c62d0c5e314c1d98c54925b182c30980c92335249630586131fa602e40c780da92432fcc18d8bd092171f5c148862b1272124c34a89448faf18ac31887d711a2124c318862b2225239630586131fa602e40ca80da91a7182c3098fd30172067406d48cd97c60c6c62e48bd8c5a183c305862b0b56065c2be48b9968a239465647d78fae124c315863121751f5e31887d68c1b0e3c45e448d96420c6c596438b917212341c5862b0c5e23344698a83011e20b409689df13ae125430648d38716123445c88cd049a125406b80c70926234c485812d23dd242e315862f23e210e48f548d3967e30045d481911fe6308a466c6310c5623ec466869311652336315863111f604cc34888e091730e2c3158b9e891b0e2c315848d173d1b6e0978688891b125436d838b0c56123412688b9195a301406b80c7168a2484407829123e204b44da48b9891a035c12688b9119a0e8c45e8c00919b0a3c316862b145628648f88a21025a06e40c389b50522249245ec3a107460e6c6479201192d22e68f2862d0c562cfc5968b230bee28ac57e8353072e2cdc9008b38901f0e641cf890a891b18b4315863111d622f447d858f241e32b21c5c48d0c620e2c34788a90c6218ac496460d851e031c306448d87160a5c345848d092a2702246c68b052e0e2c316848d139e16444d9448d8d160a5c1c5880f091a2702407c29705262462400c39917fd18363058613129e0a221c5c8cd100218b4099812d0c1a12342bf8a17071622e48f0808f101d12363058613051e3f4c36d848d129e2522306c0d70db62004466860d11a618b431589490b56031c2a3820d18ba2cb45cd801d1fe63144607856718a925261068c628c1b18b42bf838b11720a4c4a4438b8c1e182c1c589730c19252650b8c7d1291253e316862b030e16aa306c60b0c221832469c8cd10021236316862b018e035c2468b49196e32bc00e85ab0a8e0e2c6288c9e891b182c308842f0919233640088bb8c5618bc445c133094d2006099812d092a1a3440047d78d06234a36dc8cd092a)) (q (ReplayFast.packedGroup 6 0x85435e81991b15120e2da84ab07a11106216901882bb04e400f804702ba1ba435842d3884636642ab841f1b1d090e85880b5828e32e405a854705a6360c0c58d810882363c2a78d990846090a220c147090632e2169cff1016909de909801f0dd502d62708d99016a085c6c140b58ad613846cc80b51b1e15b422040b5810a10ac2128387070a36546c880b5003242cc00b40b5828e32e420f8d93074617bc5a78b4d008e1edc35886b31b1a1ddc3a98595127a10f42938d7f07ce0da423680b50432084c6c58d85064e09dc16983088ad7051c65c856b1b06062c6c0856d1b1e120e20f84831b2515b60a38cb9003e2de46c8841d048515ae80c84e1828e32e42118d93074610b42148d8f04fb364458388f90d66051c5f54199864e35fa0a3c1471b0e06846c081951b0604e46e48d9701ae35fc042873d042e08541078d931b32362c6c2842d085210bc7f88d8f1b2236541cb833d09e60df439987350ee21bcc0c082631bd61384255827c828f051c6c981990e7a360a0ccc423174e36620a3c0d71afe08246c181991b120c6c0a3856b1b1d051e6e48d970bee035c6bf856d02521b7c37189d50d46081c1058223041a36146c581d51b32051c7c88c251e2635f22b6c0d71afe13cc2158d948ad708246c1819901ae35fc6c4831b1b92365c1068d990ad613cc2178d948ad70e5c0948fb11b49122e2458d868ad3051c8de448b885a367a241cb4f169a062c6c0801f085a10946cc8d91032e365c1d185ef008e1edc3548d8d1fbe0cfc1d8838d08e6122c24184891af63f540c48263016513c628a854287e71a2c14d42cf873630b2140c319025109f64ee8d7c83cf0b0c81940b58ad615c43144085810a079c6cc8011059e02d42f48188816b090413181e71b3202d46c780850b5a0b3c0358013001600445a78b4d0502361c103820b1b0a362c2dc85bb04f609f413986291b2235ec6c48f8f01120cf46be83f3197206740c78d81215e3c4c363804f0e6e1b341b783cd18ae364a1f9c0ad0f36159400f86af1b02012c0c88f728503062c0ca81971b0232e46cb84f10e8e364a0f3c0b51b1e0b3c1068d8703ce364419e8195032e32e46cb854f0d59079e1068d870bae02d46c782cf0022079c0c4818b2106065c6c08cb91b2e1d1c121c3f31b25079e04282131b0a16f41068d870432362c1678b4f169a098c120827b04fa18a46bd80891afa062c0ca8d8113ae32e205ac0b5084a364205ac2cf00d602d413182431b1609ec0f38d7b085a3664109820d1b0a361c6408d81032a32e400f8ff4848708647e941e7858602d413182cf00d609ec6bd80ad0d8e4014216842b1b32365410990331b0a0b5c6be40b5878a02141678013001600445a78b4d031230fc28d8b830ace15c46cc8bc70b8e172c2e68d97041a072c6c3824317a2107c0c581950c52364c6c08cb91f1e0e8c00f87b706e23632042c2cf00d602146cc8219042608346c58d851b0e2ec481382d70586079c6be8d81032e06546cb8cb90e8e007c6c983a307e6011c6c786a9085610943688d9520663642058c28101610216167806b0022108c216842f0852364c6c78d951b2215a40c482630ada02146bd8479016a0a067d491b2810b0044167856903122d3c5a68081010a0a0413d8d8b206a41da2b6c3991c8e32e22b4c42d1b1e10a46c8833d085e36542118d93059e01ac009800b169e2d342a385631b2e0e5c1be872f200a15b41618243206615a40448d7c8adb151c2148d91085e36542168d8f059e01ac00881d31b0a08446c583110d6e098c5cb8d7a8ad315a42b642cf9b061cf46c9820f1b0a08246c382151b16085c6cc806b00222d3c5a6842f1b2a0b3c1888be9061a074c13182411afe0c4c19185b909e6452413f86c51af50b3e10b8d99085236442168d8f067a10bc6ca873d1b26083c6c282091b0e08546c5806b0026002c161824305ae0b3c6be84ab20661b5436c901b0e8a0f442d6909f1b0204e434e801f197206b47238df68e7b085c39e50b3842e06146c144f1832e13c46cb50b1832e365a841c1ad032a15da7cfcf9f032e360a7cfc5571f3d41de1088d84a033085c6cc4ff78ea610ea7f9c3911525321e64381d29bdb15bc6cfc20d1b312e9e0ca8bd4959b082c6c547858d66012a3a3c41f084610746c78d991b22153c0ca8cb9031637b46c0473d88463662220c18b1b010fce00f83a3008e1acc3a986b10eee1aa439e8ffb09e236642f7854f185a110421e859518a22c1c19c8d9107e6109c3a38d950f0a13742f38213174d13c600f83a3008e1acc3a9842f1b2a17d427846f1833a066c0cb8191197236246c38d81003e10b46c78399008e1abc3708d9f085e35fc6ca831b0d791b363668d83159a1bc42b280b308f210846ca4acd8272060410485531b0e06b46cb46cd81ae35fc0ca819d1b0e365c18d84211b2a11e405986cd0e322b327f8c5530aa2363c7e9c42d1b311bae37580469f3f10bc6cc4deb88e611e46f54f738736365a789c26304f6212c6bd46ad87361ab41be4c318f3e30c2723c3971b2e37260d68d87041237226fbc37d0aa6365a6cfcd9f003e011c3548ffb17aa366421784291b2a36448d98479018e35ea6f6c01f16f137ae05e8d7a9b9306746c14c0398060df26d2c5f70881367e1cc80d71971300e899859497d7012c65c4bd5841a) (ReplayFast.packedGroup 6 0x28621f1c45f07c6005a6cbc0e91b2d3fd616b80f2915722ac6634efb872a3bea7f8c01f10793f5619c83569fa70acc17489249f9f173c7d84fcd8b963ec62658bcc9f4b0bb480e4f9f9a1635242798d469f33113423f4f91872a3ae23bec1c30ef93e3e1a98505172d0536282814c83cb014c0f24ef78ba22cd2658c75b0b0214146584de19bc2383c23c8e129c9309a41338e489b33366477b452d8a0a16042964f838af206627b9c68d14193dae5078687145d3d6e4e48d731ed63dd24e4d0a1139235924cdc99b0d162662728c6170a81289e7ad8f491eae39448648d4a942b43fc25348d596e61f4c26581c09197285457c8a27161d232646488cb11a92f562df8bd49e5319cc19a4f1d80a601da78cc117019e03da6dcc1d71b713c4e1b7836b1953173c2bd49b5969a023c65449b39e2626cc34589b49e271a3c3498a2a9caf27443498afc88e33e3c2384e4796021a1457e468989421a226fbc6830d16294222fc45f08ba005a6f6c6750a0137ae17583348fcf42a455185428fc71f9434586910fc61f9a6e4c5a5055936962068b9895432b6455084dd15fd36861bc88d280df01bc8c99006949313e422447a38cfe2ad2172c2e5038e1e8a31bc6370a0128c616a8086924727a451883531491238e491894106f224d2465c8e309be232a500c4db09b228026cfcf6f1e3a16c47b34d9984d6395a6cbc097022d1f7e3ef86850fb5365641886851059364e5598d918d0a2ada6c7cb0d162a1604580487590f622142c088749b1b130c27384bc9b17045c09084c901ed2dd61ca8b749b130bbc0b4826096632da473e49e393c62cc25baca9300422dd26c3c417212610426c2c05f1b07174c88745b388a2037c2d94d819f6e46c41d2408b8482022a6bfc2eb092e124c3444d7d8d2626626bdc013001e029a1d9c03f0a760eca0b5c15f02d6005a65ccfb5154526e62c7882c925340ec7e348c181ba4102300c601118226e41488928995336841294c878c36184c3108627190d020e04180bc98fb03bc25f4c578cea16fa628c49f187f126c8804bfb8c82191c4b248f5957623d2143c241050d27261cb89c897570bac5d54beb8b3a470a16fc52705bd23de1d18b468c9f183c47b43898c9e0e225f4c4cf1f990e2e261838a97af006c023406f81f601ba31ac6570c692b0e2e48ac28573169415c4bd585d6467a501c66d22ed18de26191428c6b18d431b49f993f2281426e8a0297a310b42df4bcb89222fea1b6c03906820ffc1b640b180f6042c058431f863e19ea5c9c39317252f1630c90aa976f410c7a248f78c2e189430e86e2821b043483e48f5819e174c7cc48dd91ee237434888f48e8f0bb43a349738a2625ca5cbcb9721b92e9e046916c973b10940e045a78a262f2a1b0c5a706c128fe2e98bb691ef28fc25188f68d2f058c34b4b9799621d6a5a7c5d105d6089488b4b4d811e11aa4a3c94702f52c161b4836f00723e9248ccad101be20ba458cf191ba607647944899923222c447d8295113124665828919052e2582582c2910526277a4f1c9e31612178458749e38bb61774582489d913a278a598cb0d162a1764589451f8a36147c0e94af3845a094a566c5a520912b060c481b08b670f1c81085b29577172c7cc44f18b9213c2554c2310f4d2a2e22c8bc0948f05643bd8705144348342974a138b1e163451749d7a2f627cc1a88a32939b195c88048e1845a2e7246cc2e922e90d861b08f829157355c1f58d548f6f01440ec8ed0804f006c01280271a391e6e008801522b6204c1b74771807a274a3a3c2a719511d1608e803502351cf65ba91b28de7070c46c46f180f603c2375cebf07da36ca374c03500c51b263648ac085470a8c7e746e386920e3236cd0c510291b5645586d48a531a14523419983322bcc29485910b162bc2294caf30a522bf236ad14f11c11b362e590588a53149c57985288d7b00540e542f1856e0bc234bcbb90a8118262e681c705ca080a143c307223a020415282868b7b0bbc79a825e8b730ba45eb45b5830e27321c4c51d071215ca2b8c4d9156915b654584dd157515ae55f916515a115a6170832e8ab3023c25644e18c5a4112245c2ed1789120e824912b032e0cb223ac1c3058d110606e8bac85a72cc408b429f9552036a142c5cd038e171213ec6250c2e0a1213bc5d102da2432121c2e9053d06665098c7d144228aa0aec0392281056e2f581478852171205ac3d70b962e0a042c237238901de03b8085226102c625980f0810b02146c980770846367a042c077043a051c65c80851b2e0e8c05a848b1b1e08346cc8569085e10a40c48d951b22098c0588d7b04f62b32058c479016246cc00088f90d66056a05acd9700ee02d46f68d8e816b151c0a38cb9074601dc1068d99085209f2042c077043a2f543788d9880ef361c1698d8f00ee02d46cb81a3032e36046c180852031056e1cc8046810b051c65c801f010a108c2178d931b2a31441cc8deb04c609da03bc0b51b2e051c65c82431b0606ac0d18d891b02007c1698d8f0aae15642aa81991b32108c1138d9303aa0e647cf815d008e365435486ab1ff61c9c373815b049610a46c8833d23661a5c23a84790df618243c78077041e120a169c2430882360a0ccc0b50486360c1698d930626051c65c8d970346360400f83991f3e011c6ca86af0dc2))) (q (q (ReplayFast.packedGroup 6 0x240c4ecc0d1171d1df63428a10896b0acc174877d0cce252c11b89030132034406980c321f20cd484f89dd01e2068c34881f585d2215c15c83350bd6287425a8425084e1ef40fa85d507f6276250ed0a7143a3c545508585144b1a1c5854a1d885610840e8497d862243e24bcd0530722350242bc687145921163438afe8efb0acc174831121f20cb412e82610c3644d23b1c7db0fda201c41087e10ffa08c43b1472184ba098431382290c4a054c260834b069a1df4232872113251196809846515111df642b8a610efa25e23bcd00f0ef21d944228a8f2025211652b897d108a2972505c819100e45143fe4415882a09844518701176927660e88a2692b727642c7858915dd191e15989db094615fc24b82e901a20cd40d18fe9159208a44ec895b155a2c0c57b8a7d0c8e14141a9844d1fd927663488a9914ca2b747c78ad6914f0d4c45390dc9223282c3488a24909b2b8c3438b108ff73d5c6a383a11e7516f650e8a2885df162421a834f1b0105de177817702ea2f8412d80a313b1097e14b891082ef05d42e9825f02ee18948a9417782ea097c2de862502ed1fe65af884c856f0adc0b889028fd31fe43fd83790fd128e62508c6694071ac4351822293b30d7c79a49b789a640ea409c63917f5203e1c7880e8a2f145c40949b38cc63f324abc66b1405145e28b9166810709e4041445588aa2fa2241c2a909051b5e03886d68f6f08743db479b801a1e6a407c3a3101d225644a89568b6f080c2db8b6292d73cfc7a483911ead248e2ce91688faf173c29f4325856e46948218169044a321c19242a198be22b44e6423b9eda3de41ca8d76814b195c491859d0a2605c48ac857b0cee173c15082b7014a240c3eb82610476468419f896b06223f4c880496b8b3a43bc4e5842301a225ca11dc2b717d6167411d492398a21a2c4e6849302fa195c250868318ce415c8838ab5228a2bfa3b8d037002d021611b863113a61dc40b7808486b70adc79a835a923304b46cb4915826213348c7807b239d244e14f84d312250a7e17682bd025a0a7a489c12d00ca46521add1c7002228e211dc625047208ec1ad9158921707cc032490582de028c2dc417d82fa2732466cfb7100d160e860858315fd22b61758225215521962ed8af4901b08ac482406f895601ba070c07101c11c86406886515ae2ae43908ad48adb36a46ce890b1ccd136e2b684db179d05f6250817c912b225414982951159225648a82971129228e518884d9816097241acc95024114ce30185328fcb08ac149808f04a1164e1a7892282fb319c2c5859302fa4302386c68312c5196648c89ae82fb273424d817c8ae7237441a88a308ea23f2178c91320ba354c1ce8d6083a343ec6a3839b1e8905f68bb8277229205f432b89b30d1646748bb817102fa4674859868d0ae628320bed19d22ee05c40be857f22ee46742c991690af6173c8ad868f0cb2213417889b713b23ff43f28053056e240c0e8896b0386370a0bed19d22ee05c48bb919d0d1a05f48598573856215ca0bec5932166250c0b882b102f915ce481827186223f4a0bec57f22d20d3431d82e90a26195c12d82610fae189c114808d007a11ac8aa87550ae62334386817d21f20bdc2178271015242228cecc5f18ce46740a991770a2642cc32b857f0b26435c34191010cb2258c89387090eba46ac7db91bb89262ad28d5c34d069e1834528519d98ce45dc2bf91690af6173c2c9919d0afe15ec2e79169069a42cc32b90d70d06440432c8963045609440468c95231d46762c98cb91ffa195c86b8683110e29444178053011e01da8cdc22b0d4d464e11686a6a2f7130c63e4daba346023c6d551778d0645dc50d859315fd45de2c685911459443688688e8a1f3034487c517585e613828b6c657094d459e1af860c84e7144c37a41b5837609cc0da514f81ba0b32859c68b2165452632b91069f7313347dc50b3a16627343418b0b0b161284516514388be12e2859d0b30afe194481cc18722a210b481c42a182e20a8289cd0d723763182899c2251f4944c62e88faa92e715ec33a8501085625ca895c4d915c1445e261867aa227002c032510b8e8a01948e750f5829e170a25fcc7d00f612fa866c0d9018e0a22864c42b0aed431602681b6a1831a0c58550b3939a284e44b85910cae12845094569860e15a2120c241233942c6345868f139d225e345889693cb139c25c841d21691a9e226808f0d4d091612289e4a1570af47f34797889e1e5c16449fb93f2136c26f89faa1430bcc02f84d3023941f63438a0c94271a0c509503598ce1daa509ca1b142628b25c1d03517053f1611681c31f8941de31791aa9f8b0f1c22880df1f8a12c2831cb410b8d332683b8cc907d60fa46e34cc99e720fbc6e548ab9156418c1f483ef199141de6e68f4d07da3cea82cc2071dc1411607b91ce91c30564470420385e6080a7b9c44d1c613dae7b98f6aa08708dc15b91a4a07728fc55d82dea06b10942be4e318a0a190c8604de99c6237a2819cb510979408621190b49ee71a2c7b9501da272459a80cc5d322153e9e2848fa6923b146c48e4f7b85da134c8df4d8985620ba411281691b1127c609985008407174c02f8202848b09144f84d899b1206ec066c0cd06693d9e7b68f6709563a12034c0691ffa00dc2784a1982b23dea37ec9f50dfa) (ReplayFast.packedGroup 6 0x96418980a3026613bc124829d0e2a1b7c47780850a3a06644f185eb02523b2228ec2e90626028c14781331fa60a8c04c88ef002e14741c385772316108c188842f0c6d2786217850093b3031480881291b6925f604284a691df0c4c05188ef010a0ba41478ac912f3240c48bc271094d23be04281a305d242ac253486b910a1a4443543498692005a0b3d1b50682059c1b748e79a3e34841c88d1c8ae315c469748a393f627e45008a10914327dc50d89ef15da2812430c6850d2228422b8cd29072234aa151c25d0106036a12dc25b073e0e6477c425b9df63bfa11ac01d003601da066c2350c9a4332042c31301460a3c17482a30cc2186c12d825d010a068406640ff944603fa1eec18903710216174831301460a3c1518d890cc2186c12d816f04ba01840b086170c32412415c808513b6128c068835b018643e40c48faf07ba107c22483d321320d2c3788405209d0f76189824901460a7438b86af00960c4c12480a3053a1c4c39b82e9051e096c7d7833504ba17ac2b8909f0de212a41ee80c510c21e3420988ab13d627a42c089e690c30cdc1a5836907ce0f2c696820f1a7115c61898249053a1c5436f87111fbe17ac14782e9114607d4390824310ae049451180fd1a0d0a8e18980a3051e1e4c042831301460a8c1898249053a1c5c357804a8547276c042831301460a3c1748249053a1c5436f82a31fd22b24130823901a2030c87c8189146215c2151c2e9051e068c15145718ae2090a042c4a301090bc61788f5a8ff309ac68444d5873e0e5472f4325853a1c5c8564243853a1c447ef81290e41021604282b913b60c4c051828f05d20924482829d0e261c5c39b86af064a19846c485eb0c32185430d861700c20d6c7d6825d01a63ebc121841f083a0d2a121c815048610948394243866e104c3fc87bd09aa12a41214815a02220541cf83a31bad20566ee83a11ba9090e06288ab04860f2c1ce8d548f270ba40d3846581a60982192c28f05d20c940d18ac9120625f4130432585d20a8e19a832d01a2252c151831083eb32ec66189a3197902164ed878d05720da418980a3051e09244828325053a01841b787130e221c5438b8015066e0d0439b8fdf0dbe1abc04281f4848735d46b485b11a7507d619282e90572276c15686610bd6185430d825d01a606240e681f507ce090c80884650ef30e8c1cd8dd888cb1e241cc8ddc8487031412184a9079635bc10b8d2c848713b423282431ac6411c6b844658b12163c56a868715e903166b68d3d0b6235e2042c28f05d202140d680d70669021615c836908ca19ac26384030afe0ae4482836f002a0da419282e900c2276c3c6828f0c6219743cf8085046a021c0624465857224141b78341066e0ba41b483e708ca101421087bd11de3fe44308c431141119615c890506de0d041748369064a018420b86690afe0d0c009801513b61e3414786310cba1e7c0428235010e31f4062c46504c203440618189018a40448018dbf073236f2062c3130e420314505824309da340c07e8ccc8e43339c68489a319ed119615c890506de0da4043857f06820c9417489db0f1a0d34147815304b213b42328a0b0f261de4422446588ca1764348872088cb1a44531846515a91fee808900700ed1fe62ea806108251fb67c48f210b623e023c4cf7d1ee216c478f456b8d0a294a270c7fb09c20e8c1ce8d4089c3352c1cf8f3e87932acc56784df162907460e883c8896b2edc4bc905b1a8d10563488a9e8793352c7ab83991e910ade2ed85d91555090e25a856a846f2a6c0f2c6871569078e3488a9682ef1a144b241758d0a2a9207fd0e91459028e07f84a3206a03fc0bb84a3046e239c2518fd305d20acc7f3821d0266105404680a301a6220c7e7920702ea078c6c8417580c60acc1748be10ba205d48ad8903233d078e22684670eb60f240f1890302a61a1452981e51111078e233875b07921a14529888921aa014c0f14237a20e08dc8b891e6846f11346c841e1838621620bbc4a31fa60bdc17482b31fce04cc515882d15662a0c20a844d011a026405180d308ce220c3ad87550efe0f243c487c320562c5431f823704862bf40bb85d7084610bc340850109be130c5674177a13a0ba41598fe7162a08740998177110a0adc8db856902a607844d642b7910a258423a82b7135905de15982e917c217440ba817709c20dac1a08da522b6240c5ea424386a6090c62d822902a63eb211bcab3162a18fc51589e30bd62c246a689e106f20e8411b40ff81fe129a3b1c433149d090e2839124846f3d043c68f4a83eb101420187bc81ff0acc17480ff236e090c4ec82ac81ff0acc07f81f51dea166c2bf87630d2208da3b1ca0b0fd907d607f81f5102108de342881483eb17ac07f82b305d207d487c88d9065a252c13080c71902062c3fc8763134a245a0fac5eb01fe0acc17483110cce252c11b89030132034406980c3066a427c38089dd01e2068c0fa89a51d5235341458dd2934b17644d24763900e1d8c50ec4dd105d03fe4ed80fe8f272834533846515b115ae54d8aeb09be15aa2b8c69110ad12d68b285710ad503fe15982e90bd612d48738793143a43e4196894b04c2385c38087f91ba603fc740479385660ba4330861b1f5a097406880d3066a3aa46a687011ba604a400d8792943b0acc17483111296)) (q (ReplayFast.packedGroup 6 0x18b43318fb918bd224e568908b15090b9e0678131099a0bb407691d90e8a07e41738fa4911745745d38fc68c3b04c43168fb90c3a150c64a895690e3023c80590eb0cb51f964e684a110ca0e1c3458683150a2944417896311fa28b41a787e490cb195c61f485d89ae3f42246c68d0d16123414988de850b0f6c36684c7050a10bc819485590e24042426c3db0d9a20562118d8690170ef425347f394ee295c1bc89f28f2715fc857817c8f1328d402988588cab1f4c32a47798a362e0a3b9c03712151d0e34589a68e43138479f43c5878a267a38cc69312351c462698d848ab7190c2ad46fda30a28ba1b3c3670a8512fe25f8427181612ea2adc3790ab5138627086fc856b0ad452747019b4637cc03b464f8f3e3d722dcd07520be0e7c7c84593884a2f420b4c64f02d10b8e318866705c6421a2c5c4e10b72162c2c9431b9d563cac18d8f2c88cb119429a46558cf219dc8874419883a10622adc5050ab61dcc29741e194fe07844bf45bd8b7a439453a464788460f0a31bcf07233116f654290d3150116e62c5859114d903fe25a80ff04b516a625189c68b072a0c2ed8a8682e305c40dd44e189c2160c538446598b6232a1c3c38708ca161e2518c608b070d3c1a98a4a89c30d441a98a3483eb29140fa43d987b2363a159c2b314f5135633187f2895b199488b4465870e271a209ca67095a2afa1c3c08509420e1a1ecc5830b0e163457a4387810a1294880435b839615c21a5c6630bd640540d181a110a90ba688085a920910aee1ec8ac48573176443242b586aa2a0a159c68714c50ac621385c684e30e447b7408584e2124c04242a38b62374a14cc1bb0ace06c2138d101092e0212130c3951db509762558d6c84873b141cc8eba82ef234c66a83951b4601dc0bb80fd1be108ee212842d178d05de6fd83951bf9027e009836e810b027c1588177010a0ba413081a103bd027e04f808482ef05dc04241f5945627b421b8a0e82ef04b404f82a2810b314404241718ac606c20b4c42502d1059e0bb896082c318dc69340ff84d62c7c26a907119d9028e07f85bc810b0ba4158808501461192062c2250669028e04281a105620ba405180c481c303842a885531e950386774854f1de5033615c8d2b0a9e34d2042c0850562240c06691b7122d033604285b901a20ac448191b706222362042c16105620ba406680851fce129c82489db07b90266211841d20c502160b88167031603340b08905010a0ba4253888b13660a8c1b4809901860d6c81a8b41062607d40cc80e105e21094215842d18ae1402070cb410e02107c52484fd08460f7c11d83e30de2171c1598c810586090c14c8d6519e635b46bc8d050aae0382121c3951d763a1c4d58dda83eb07d41c382f083eb107c211857682d310b42e3416783161c04066816902c205c448282b1010a16b417483130492195c82484a30cc2186430d861706b6097419b90f9018619540b383df03ea0da41f385cb212e413c21788a3056a012c32341f5866e16b4209834b085610b42df85c70cea309425d88a303ea012c4558d4919e209c469841f58d5e0ad438b829d1b9d059e04284a305d22414066835b0caa0ac4330861b04ba030c87c80d1066e004c30b89db0cae062c380816902c205c42d68313049207d41b481670f1a0f9c2e59097209e2b140e8842f1fea0aec14e87130e221c5439b8fdf0dbe0f3439082431ad613cc6b441f58b5a0bc42708425085a0a742e387130e221c5438b8c250e6e3f7c36f86af102a1c8445581f5079a049407e8cfe8cab11242119096819b0ac417481a31fce033425346479ad635241e6829d0e321d0a15ac6a90d5e1c9c38b83cd053a3d3a066c2e903460ad40c880cd05620cb4068894b062118de77483991dd915c60ad85c08a3b0f4c405815a87a72d042e042b585d20ad419a4325807a0dba159ceb51d0a375c4d58d5a85470acc17482a3065d0aee192829d0002006c3888fdf0ef243f46cd8c071bb50ae62a8890e853334cc42e8d2a84e309ac48f426d91263954727826d1ddd09661078217042a3c6a051c2b305d21e4c33080d30c360aea042c08509460962042c4a704e20ac40428ef50572028a12dc25b0ae109c604282710946415a138c2e904e20ac41308085094e0ae4323891084e3021417481a305623f9c5734259810a415a051c91112b62132042c08501460acc17484650566195c17481a1018905be0c481b6818b3f9c25340a3810a0acc17480a312062b24138916c814705c405140a582662732051c0850cae222c0b4816102de0214052817d014621540a982b30cae0ba418986310492129c2778fe71fa61c041518faf04b20264062836913a6059c7d884cb080a14042178655214e098c14c87150e2e1b7c35789d8818b0ba41598657094e3f4c1518099014a05f4051863107a603146334349a10e110c2ea40c590aa19542f5834905e2421c2ea83fb018a367c1ca878887a70ba41598657094e05f405188550626092413185eb0c6e0f4c2ea8bcd0986147427082f10532109438b80c50d5e205231bc41d0c6e0a6485343d388260f4c8e346378e2e1abc38a86df09de10744ec451d82fa1a0c45040a38cae02942d5408585d20c4c051828f0a3a2b2404289788a3b05c418980a3051e0ba40b7816102d225f47f38fd3026606840c582a31f5e) (ReplayFast.packedGroup 6 0x236c3be86910ba2215e3428ae08efb236c4e3877d121e44045d58307070e215c56f8a9b11be28344cc8505089a190c1a990f290af236c4e3890f220241242bf88571449236e628910290cf1a1c542477d938e31441c3890f2206129c824857f11b623c443385d18efa17443428a9e91e321a454d88df1216283246dc69111e2215e42b835311b523c643c8aa7143e242c478455b82b2156a487c9c713b6440246dc6910d0e14145168b971569219e50488db152e219c485c159114d2176226885c8ec73b5c76c839911cd07d60fa8ae90ec628aa37ec6fd161924162e58bc107b617f2481c18722450d261c3834891fb1a2c454d107105e2ad48c989ae8c470f5c87a4349854242cc43289cd0942124c341865721ae3f6432b81590d16441c81a88a71569072e17684cd0cca279427386110c32188c85a90211152110c20e83490a32171c7cb81cb02822e540db451f8a3e2ec48c548ef86ea12021c1c651030e09041c1816b0d2d2366019836e91a7009451e48c3891a317a31dc4a10b2117f621785be8b23272c246c38705610f8e2648f3107c50ac6158859114722732158c58d0bfa0a3c158913309190ac62c6848d099a0bb431d85fd051e1464249848b025a0a7c13e8097013a277445f82df01322d0485a842f056118ee246858d0262134c176805b11a60b7c4618b410c7610bc81048d3891a17f4147858d0262232e17688be918703a404b811a891b12342fe48bf86220cba454c41f085642d2450c4d3081e452a448c0211079210e30a90e28c77425c61e81c9002d016e04e805a8bfb195c88088ad21b217f43da8a471fb117f6341865b0c7617f4421488b844a077e17682bd03bd20361648ba7051909d613e827501ed1f9632b8387113916361c38573101a1f942c686830d1a2baa409c159233520363f2859114711f961c386572202126c0bb45fd82b217f23edc22d10191c368c0912685eb35fc17a429586aa11a212fc2950526097a14ac8a9052a224216ecc5f05ba273234bc1870e190b7613c84a1112e126c16e87db115a1a5a3edc8ad00cd1a5e13c83690d061a2c6fb8fd9105e275c34b470d809e477a35bcd7b07191a5e0ac80531b750b7616e91b721b10b7613c8a1309360e1c16e82790d2e0b742a28293115a1a2c49889270fb620fc1aa808f02b2445482a46978d1644322a2c38721b10b7613c82dd0a8a1a2c34b454584f20b74456868b0d062a14528882f110e0d542a242dd870e0b743458aaf1186407445f469794de21c440c4659870e05da31bc00d0d2d148623988128577148415d461d857a244a0a2c387028917462c78f8e8b6713344f245a3854e15a22aac2a7026615a22a2c08f20cd15061aa8534897f45048a142e788a22d2a13cc27918bd0a2625089cc84f309e44e642878bba20aa13cc4a10083195c880849b008109d68898286808309d411282e7008202ee328859d2071010632b80410e1a0b9c88082a5026215a413e827909d242d420e841f09d602ec07b4279854a04c42b4827884fb04c426682ed221509e631a86570d061a2c89c9057220e40d46fb8b0b156a26bc1a79188814b41943f340418cae4404052804082ef1a0c32b8554814b0b9c32881330b3a454421189728083219413a8225139a0b9c13a85b3051204cc13e870d014a05dc2618041032a065c2a085d11816168a020c70d014a05dc26182750b660a2417382790082030c5e284be84f306b4064917d0a8105de32b868b0d06415c88390351bee2b4432c913e808309d405285b305120b9c099827d0926019c316865701b601045b480b704f209fc2a286690dc61a2c341903502ee20ba2a2cbb90a8509f619786770a8615140cb827c8b672734099838709263ed4052806701de16ca2e8c1b70d6e036a2d9c78d19721a0c3458b0b156a474c6d08a2c8aab1a2c86b910710e220ba052c2e7054a02942b4427585ce09d4144859d1cd909d643282748a33034c31b44ad860e074a13ac27513990a2615282e684eb0b9c2aa8274850f04c42668915208909d617385b3095a1c34173862d0a86185c28c828704ea0bac0e981fe84eb18b4173870d095a150c30b828704ea124c32b868b0d0644e482b8fd91bee20bc4d78ad11f8a2ad213ac2e7054a12b42a2862d0a86189430b82870c46130c2d184bf16d20a240ce8274850f0a1c30e44ad85ce12b42aac2ed0aa912b625685d10fc912b617384ad0b6719dc2aac2a71fcd12b632b838705ce1c3424984ad0c5a3ed430e868301ea1e347fe8cb9026609d4019919723a61a2c0ce856d11a6415c6fb8ab5161626bc56885570aaa16ca256c38719720b9c31684ad05c2222c0198275826609d2445cfb522b60dac8a0834322f509d615281b104ea036a386c9cd09361724331862d1f7213c438682250fcb0bac5cc82048e1b1724316851509e20b9c5d9890d1f6a18741add15b06b5187680b8fc122390b9e1c382e70ae715cc14990d885cf0b9c2b9c68b0e190b9e32b91010fca133431682e70ba2317c7d5901706220b12195c22520290b9e24d87e51142317c09887930c76196c3da832b05961334173868b18be0bb432b91490d06415c6fb888b15a10b9e3c983870c76196c45087e518be0bb4098861d05ce13343da868b0e3a15cc38e87051f42023408d80dd1cb241045d68b110386221a450c5c90fca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312c02b8eb90dd6218419e8eb3059e0ef4762411d9b5e0cf410b82cf1b4e065c6da404980920bb4096811d09921334430849509d901261a48cab00961acc3a9812d057a010c06d809d084e0894032842f07ce10ac024904d1d7d012611282bd008604b406d809d00ca0f9c08a82f700961acc3a986a90e4e1b447ef8ffb01f208741a58049067a47248d9835b079a11ec23b8ea91ce2142442589a301c6071455486a0809301240218bdd1cde3a8418f89a310c2103c749819707850d6e1f3833d23920f342d685d90b6223a421e8e9b094221ea1a5ce3b1c7238f421e833d239217641e6434980961abc37082ef81f2263213fcec31b6e006c6228ec684eb17bc21e41cb92c20ac44a640e58dba401436f89d500e24744072847302ef12a427640b7826622b415288f3016e05dc1c18ca121ea278421190f482ef02dc25182a5070e23cc02d849b04ea108c20f8443088a2f1c0e581770ca2146c1a5417786d206642d581770e4109d6152849b016e04cc45684a3070e23cc02d827521ea17a421788fd2042128426584c300ce03cc13f81990dda16ac4878e7f01fa374213fc85306b509d6152890b093602dc09988ad094613bc1c388f30626016c33a85c90b9614041a484a1085609d41b4806701e6332413f80c9018612d45da87f113d902de09980b70cea0bba05bc0b702660a9465082ee816f04cc45684a3121613bc152838711e60c4c20e849b07c2109421383d707be10a485a80f3092612840338b21016e09fc28a915106c6068c1ad427f80b60da413f84e10eaf42cc0bb427f80b6098c73c8e9f0eae392a05bc05b0cc609fc05b80c3123a11845da89a10a2a243e0cc81771b29242e15288f3111a249409986770cf223f487a82ef883a0bba47ec42313c123ce1708307054a249411e910082832b0c0a04861a06a23a4251886091e3070c476cfc9059123a681a88df945a128c83e48c58b4a2e92454c22b1369229e289859d0fae09e244ac399046b08d4023487b819e073a436cd4510b335242558cf8909b016c44a476b8ed60e4c1d08d0e828305041c3817a850b131c2e582851099214e63f899e903b109420f878d082120560ac88148e2718b43894815870e226a2cbc39b0b2d1fbe1f48ca485ab0b5461b478f885a085c75440079fbe3fec23c8007180d1e1e24a8c268ef30fe465a476b9d5e0e6c686409f8016027a389c5cf1f291bb62d581991d4d191e90991f30dd90d861b082788c6b17243b5457d883e15f22c3d1d51b2915a6008800b02f5016e1c3805a82330bdc16240c18c5a046202dc05b0946030422fc8ad18c1016e8808dc90182016c2c384a3115a0a5e14b90b123c50d2e0c3857c852f0a5c57e42ef884e1402060c0c118be0bba060c64709261c4c323828f026615a417790b3017618d47d2848b018209e413a817302c6117c2d940c185da18b42e7811908863e6c1a590b50a7e109c0cb81ad018118d632382ef051e1c4c31a827902a604cc2b4849b0cae44e434188fc8c6b191c389828f01760ba4177849b026615a431a865722721a0c34591071152415c4178b0b156a113486f824b1f4d1c4e02d889705dd00de030800b006e145a1adc51506b613c2177c2ef0e263724630471380b60bbc72b84a30c8d0bbe323849305dd15ae2b58a4e85df0bbc250864685df191c1898263094604cc14d85a30e261cdc3bc862d0176126c17787870a17198c2e48fb885df128c24d80bb0266168c3c782ef1456221455988fb105a2c545848a4f150626b431f8379069e45ac1168e691ffe1d6c26f85090a161d241e890be85df1a145178ab7161a2a1c52986fd05dd1e3e25181330b460ba43c3c9e30f1e278c58a8a2f11fe2adc5868a8713622c4c37e90a30b12113411685090f0d1e3e4368685110a2acc47d8b09161e2a0c4d68509038611341168c9b0df50ba626582e88ef3191c251805b1c8d0a5e4748297139d1dae28a85708de71e3c37946478c8e440208cc4d302310a0e141832e8d2f2b6421a8a068b6b20742da88ec8507031c141464780b6372437b45d18bba2bea2dac08f14e5161e02d86f68ab7450420b441988321122256c9b10d0a26b2062c2eb0189120e1eb881521e908f611e830705c2120a100c201040a050425643838cee0cd21a4c32723190ba62e583d70886361a077c3530a59016e1748493051e0d2462882e90b0e016c45684a309420d241c380ef0a4e066486b90350ba2056446f88a7230503be2938199150e29e454189f50bba156a02dc4930ca2061c1208527070604cc2d184a3220e016c2bf80ef0886132c280842f219103be2bf8133115a0e1c293836909c2072c07785b500ce1c0485490c5014d016e2518527030e0e0c32881330ef2016c52f86970ed6187e809905680b704cc2d181870ca2090402d80ef0c8d016e09982ed00b6427422190b5085e187a3bcc651030e09042938383094604cc2d1838709c2072c077864714be1a5c86b903520ae45148f68fb28d2f146c2f4857d0ef210ac20f8dec8c8f130c27391191b19072e45681cb04e9156e53c88c510b2156c52c45d190a6217c7c7887a8b6b26e43f7458191f6160447945878b0e0ba64e382e90ba10e0e02783870ca20e0c34b85a1070a42942da8bf10c8d237e5178ab7161a161445345d18ba2125c880477d85da04b402d45d1921e) (ReplayFast.packedGroup 6 0x19a431441c58bd606067c68570823b14ec1b440eb80b6223a074c7dd011e24ca072c05b04be234449c82911385013e00d804e81130cec1f6804f98861f1c02b40498b0223aa020c46d06dd001602d910d15f9000609682bd009210840008041032e06b400290610f1e3a3a002c12d085e10ac02081970002001475e82171d25001615e8041035a04b4112805b04fe036c0508049071e1084215842f117a00042dc8427032e068c07c804f073238ec7638e8d1d2e09ac002801f0aae0f9c26986470f3236ca027c041035a04b42178001032e092c68b404180820af4096804908420004215842f05da013c044839b072e344a044ceb90746343a020c12d00921084000842b085e090c68a819500823a6410a8eac800310bc15e812d00020bb4027c32f0083012415e812d071e108402681ad08560684112842721060654020804f0112145c7ed82ed01a6424426980e5207e0b5c4c5819901d219ec614820f188d03a61c781990cde103c2e589b701d2225c4f140e99efa09c47c340e59fb603dc25b85b309d60c4415684a7114241da044c2ed01a604b411282bd084e01241c7804d035a0684215908308420104027909101d203ac044840f0b9e0cbc188898b00b606644b5408985da089415e842700920e3c02681ad034210ac841812d032a010402780e901120cba05acf331c923662044c4d305da210c1208310809f034c09682ed0a323c1c33a866b0ce2134426684b3232e0cbc16a804f0022004c074808921ea1494314848509d9013e6c58f1905ae170a020c12d05da034c1694001885e10ac0008049057a10840e8819702c2085c027400586d2169429c890d00822f1c4f14001844a016c13f842f057a04b4024842101f2089418980db038a001441e8001003e006c010876704d602d408e83a3030203940c58f028303068c0cb8ecc823b376464b8f61022a1e6205ac399073602d40c581a31e1102d61cc811d032e3b3a002c12d00920af41c784211956016c21780db0142027404b8fe1044a00146ba8b3f016a085c697819705e21e6c0b7801713b60e2425384cd1f720c443cc91d905ae084c69d40b59aea062c10b8d2e800b0c4c0248421085e071407c81250dbe275437780b504b60e5c002829d0316065c691400584d602cc0568379000a060214ecd19034634ca12dcd671a3e085c0c58d2a816b04b402482bd071e108402d842f01b60284112815304b6359c10b82131a5634dc0cb8f8d204e0bc485780b506d1096e18980f9025a109c02482bd071e1084655805b085e036c0e281250dba408c36f89d5014202740468fe1044a0e5c12d82cf053a0bba167c001004a02b4667826b059d096e1c7839706920e441128065022a0c7c20789c91aba065c10b825a869322f45a242ef8092135c09680f9239e133426482ef00ae10d421983eb08250bbe65e8ccf13460b3e0cb8cc2853b03e4083829d199e33440cb821719850a7609286dd2046015c02a83e707d622ac0ed915b184a34e20e2c1c519ea33bc676839719e6065c1a441c581f20a747f881c4853b399472f839b1cc6065c10b8e44838b0e641d18e3f0346398208ec83d0736007c76f40e5824a1b7c81683a320063b72027cf591a9a0e647a540498842109c096804901ca047402d8861009e10ac6898d111a1e0cf42178d17038a34540cb824b842e34220e2c5ef185a153c6018735091a1ddc2cc411d81ca012409682bd1a163a9402781ad11d23a9c2f7842f1d51039602482bd01ca04740e2842b1a85071608e80e5009e23a421781ad057a10ac7a28f490bde3d2a08ec0e5038a012415e80f9062610bc08e814b86ea052c0d6819503c3038477882171ebd052e6a6854f0aae352c0cb8d26823b472439986e102490396217805b10c2013c07281c505de1b7c80d91b308e612848e482cf067a10ac24e84a500920894189811d06960f0c1a6805b10c212842a387152036013c24e84a50296085c616821313fd052e112805b08e604743218547084e0c4c6bc8cf5019a152c23b818b1f1a06246928d3f0296171c067817d03c20a741258fe286971b7c80d91b308e61b943a98715032e202c1a5835b1aba34d4548826b07e50d6e36f901b23921b943a982170bbe2a44694434b99ea0d2610b8ce8859f0714072833d10c2013c024842f1aea0b3c36f82ee859f406c10b8c2d1a5e065c6b940e590c2012407c822506260494027805b01ca09fe243811c81cb10ac2178d6701f233b4250849501ca13b467e80ed04320c446a741c58092109c0e28861009e10ac6af41c58092109c15e81c51a8a3d3402781ad11d23d442f7842f1ea50716024842701f20c4c02d8861009e35a409286df038a10bc6b741c58eea0e1c10b8d2d032e07146b6404981f20c4c02586af0dc2049415e812d084e0124021822504fe0d24751427f80961aa47fd8049008609fc217812d057a0894754805b023a10ac23991b31d7909fe15e812d0092010c112827f059e0d2602d8861092a0472167c42b1d4109fe02586a91ff6010c09682bd044a0cf410b91b3059e11cc08e805b1d1e065c753411d817a2a34005861c809304b415e804301b6109c07c838700961aa435586b11ff6408c3bb83490092041c217827f085604747518ebf1b623adc02d8861158e3ac41de8ec1038b153c2f785990562165208ec11d0036)) (q (ReplayFast.packedGroup 6 0x208c36f86dd205a27548118bd700ae0e3c1f380e3009e11bc27c91a11dde030c19f8e410f823ba2071d0090856058205fc0d301f2013c08181311ce6038c05f8e4081c713fc0598eed1a4e1ad43548c4b17ae3bac212816081673f7c368884b01c60c0413182c306123b92038c04f01a60d3407c84ef1a4e2b1c77684ff1d1e049c36f902d06522f5a027c0c31c8202cc7738071009e034c1da8d271dd22dd4038804f076a3ba423c8eef084201c2059c0710772013a03fc7ad0e9d01c6776804f071e03440698e8f1a4e01c477483b100fe3b9a058c0a31dc501fe774900d0d661d4c35786e10e6213cc08a4071818639040698d271dda013c4c384791dde01c401e83bd00fd028e106832a81431eb4693407f9de2349c027838f084e3bac3d6807d8e9e10bc7798275042608341f383eb1dc23b8c6418dc080e3030c7208eed01a6349c4c384791dde0dd4027838f1dce0f0c010900d06722dec2bf86a90d561acc7ef8753069237040388e73020e02c421387a103821ba2038c98708ee11ec038884b0d3608cc28687a70aba1c3c10c826e80eb0f9c1f786e91b81013e03a80d30146013c03e807e809f013c77383e70dd237041f780a11dd901fe0618e4100fe125c4fe804f1dce02cc19c83e0816711cc0698d27009e3b9c01080470d521c9c0598ee9084a3bac09e9085114504f6774811588563bba059c0d31a4e013c7738021008e1aa4393807f000e3bbc4c584a919ae04f2057c4211ddd028e0698d27009e3b9c07c80a31dda02bc5638dc0815f0f7c07c8113022a23a40698c13182a349c010887f0626087c59e8ee28147028c73980af0d521c9c2108449083a3bbc20f8eeb1dd20f9c45a40af809e3b9c0698d27004201f402340a3809e3b9c0698d27004203e40838dc10142015c35c902d00fa2f5a050c3ed083a3baa03fc0d31ed601f60278ee707be3fbc20f8eec809f028c21080af009e0d7c051840508060fdc20380a100fe030c72080d31a4e129c03e81431dd200f41a6808d18263054777847913fa0e6c778853b0b36197429b867b084609fc00b8ef30b7a02cc3278151097a0b4481240b38c4e08a411c84b904a22322027c1431dd202bc05183f71dd60cf42038dc1080a100c1f380a100fe030c72080d31a4e129c03e803d1826305419280b31dde11e44fe839b1de2197433d879f04ae029c07c8109009e39ca059c421014702bc1f380a100fe030c72080d31a4e129c0a18ee91dda05844c384791dde028c1928343068a0d044c58eeb0952241466b87270e9610bc21e8ef32222288a051cee91dda129c46f80a30a76166c7658b470d523fec39380b3027b109c77540b3867a47241e685df0b5a074a057c0d31a4e028403f80c31c82129c0a18ee9007a0d340468c13182a468419b83411dd611247768161130e11e423d84771dde237c122846b0eaa1d94051811d0cba3b2c593801f168e08a435486ab1fc63fec393813d12d21a6c2848071095e0f42051cef10bde0caa03fc1431dd211cc0698d2700fe030c720898708923bb203fc47302863ba4693807f1dda030c0398e4080eb034474740739a4e101c6e083f71dd60d2c1cd833d07ce028c1c090110d523f7c39380af01660f3403980750c8a14242f1855c8147349c00d895c80ff11cc0a18ee9130e0b5a03ec0791c8201ec739807d08e64744363902301423ed41f381431dd203440698e8f1a4e261c77684071686370203ec0a1013e01f47da80791c8201ec03f81431dd2304c60a84a701a6349c05190650a6e1982051c65d1de20e6c4fe84791dde13b434c80a303a717ac779407d80fa02846098c1503a5050e01e80a1182630543d2833f06d60f9c1908e7302860ecc008806b00fa01e472080e703a7144c22d90650c92129a073c33f084a0e34215842d04763bac2398eef23a212ac36390050e6e039c1e782c303a63faa139c07f00fa0cfc6098c150a6e157c139906487670e1c5514143812e050a139c4890719050e050803d0f4a0cfc00b8bb9014200f43d280f9064239cc6098c150856034c06180d11dde349c7208e8f0dae104c1d98143173e1e34253864904e5104e35783f3a0063b2a190c0a1007a1e9403d8bb9067e0dac2e7832109a6041c3294321807a1e9419f836b0b9e0e1c3f340a186420f9c050432186423bb42378ee707be118c0698d270042403435587291faa0d5c1f0cee90676109477543df873e0f5e0698d26878b13dc09340a188de3b9c1908eed08c6028477480d3084a349c775839f004240341f4833b078902862378ee706423bb423183910672028406986e91a4e3704010900d07de0f1678786aa86430c8424e8448869748245eb432187ce11bc77380d31a4e118c1908329883e3fba190c021008e1aac3948fd503f3107c77441f1982630540f8832106520d2c77241f18072103c64a81f903e20e2682c8ee286ff3ba48d9837f1dd610a4070435b818e39021a5c20b1dc50d261f7904c865710bc77942f981fa39ca178c0c91c810bbe00382d78186390216ac2d71dc10b4e1068ee2859f2e345c5867a821b0f6c2e586cd120a17f430884bd0846043426a429d8df2412a08fc11f037a110213fc3d705f22f1a13bd0db11f509c634989bc84bf198c13b85eb058a0cac7eb425b8c5a142a125c1bd078a12c2121cb0d0d0a2c220e8c62d0a86) (ReplayFast.packedGroup 6 0x13bc058838f01c637042038448817f11e40fc406f819201bc73980bf09523f942118ef30432084c16a8ee4817f107c77480b10192349c01e8dff071e028c0038eeb200e1aa435787270dc2335c05f83e7089101be693803d1bfe001c775806f00f902c605180b101ce032469340e7800e3bac03e803d1bfe007402386a90d5e3fec39386e1024e108c20f8ef31dd20cf48d991c909b2178c1e840b18772039c6e0840701fa27f42498448814700f46ff80f9020247e46e0407f81f22f645cc407d9dde10ac774807d015e3bb40b083971de206b4058407d9dde1084777807f0126370401c8eed08563ba401e8dff00fa349c00e80470d521acc3a980071dd60cf47fd837d01463b8c2178ef30426177c7708143087901f62108eed00fe00cc02180071dd610ac774842f1de6083477181ad02963bc48e4901b00f9024e01e8dff0202024a03fc421000e3bac2158ee9067a03c4773810f00fe1d34081837d1dda2a442ef832a821f3b9c0038eeb007a37fc27784f91dda0fa4038843b1a4e1d343a890230dc241ec6e0892f11a9040e07880071dd61cbc80d874f00fe13bc27c8eed07d210ea03fc0071dd601fc2108eec80ff1cdc03f40f188563ba40038eeb007a37fc239848723660594720407f82ee426a003c10f1d1e001c6e0803d1bfe040408a4007822601fc1fe8eed02063b9c1c8810f1d1e0f9c01e8dff084e0f54777815d09e6049c21d80f901f61d2c739800721da390203fc10f1d1e040c773803d1bfe10747768425084e10a47748eef02ba3bcc1c884f3024e03e407d8b7300c639cc693800b201a2dec03f80f10d5224f4254876f0bba138a0b2cfa92259057608981031dce1b7c816900d1a4e406c77780751fe5050e1f38c82827b00f46ff806d06b5045620e8092821f10740638e41084e3bbc01e8dff00da040c7738eed021e044e2128ee8821f0e44084cc0708f21b3c47c8a92820700f46ff81031b821094774841d0126040474780d71a4e058411a86a9018e390400381c082070d041ff80390212040c24e8370820704241de83ff192a05940ae811302120ef41c783b91dda040c087842501421e74778803907fe018c21384291dde3cc477980e10aee2fb42f784db0b5a179a089c03907fe018c64a8341182a13348ba91da821300e41ff8063192a0d0460a836b1dee0db2081c03907fe32541a083bf06d60db424d849f02da107413c81f51dd9024e081803d1bfe045404941039a4e00f46ff809300da39047768023008a1aac8118c4b1dd6044c2138eef0212031c74740939dda00f46ff80230126349c0818eeb0f5e312a081c0931a4e3bb401e8051084a3ba40b088950d523f7c0818e8f084e3bbc603835a82073bb427b8102812704f41a68eed007a37fc01983bf01ae3a3c0648e4102863ba40498eeb0682074c01190790d820f9c83f41d39dda13cc0e0c4271ddd05e6219843711d1024e01183eb067a015c4c886b90d6a1b0c4ea869d0e4e024c896822f079a11dc23d850f1fc5050e06b8e8f1dda00f46ff842b1dde10942798eeb07d641e209eceed1dce2b1c3e28d270d761b8406b83c51d1d045603682f08227109420e8160821f10945e58473007a37fc1c783bf077a349c778801d008e1aa47fd837e821300f46ff810109e6040a073ce4101ce038a07ece4101cf107c21091a881c700f46ff8101225a275436f842109ea3bba05fc4ef024d022601e90071bfd01ee720806d180d01d623c82f080e710b47794071a01a2e843f7404f82f2029a01ec04f00e601ec05f80711dce00f4237833f0f4a468426585cf0ca501c602780d31a4e01ec6e0801b00ea3bb427f84f91d1e3bbc0718eeb06760fb40448e7300e2039c3a040719dd601c41e584a90de1039e8169010811303f4044407581a601d469340e3884a01ca03dc04f00e2304c60a87a10dd2174c03d8eed210e07dc0f7838880f7013c03886e909961e84039843100f611bc5ce407b81a6349c03d80751dcd01ee07180710dd20f9c01a8073067e0ec41d9836f002201ac03c807b1c8239cc07382731e25038e02780710dd2132c3d08c13182a07ea039c04f01a6349c27780bf00e63bb40b080751dce11bc07183e7087602843a740e380ea3b9c038804f09de2e648d08dc106822f5c77586b307d63fda039c0bf1dd2013c03880d31a4e13fc27e84f91d1e3bbc0718ee7007a47e42378dc10186124c2518e4108f227f4039839b06d23ed465c915b1de214e425f811d05c60b7407a82f91011038e02784f91dde034c6938ee9072a008402382ef0d5102fe250804e80eb01c402784ef00ea40345d08ca480e3013c27780f900e237040878e8f017e3b9c0718eed024e1b7c816900d07ad038e05f8ee700e237040878e8f009e03e427780d31a4e008409386df205a0ca402340bf80e237040878e8f01f2013c05f83d709de049c36f902d07e61ea45df81ed071102fe1eb80711b82043c747804f09de03e409386df205a044c6098c15017e2d1c76581fd19d502fe02180711b82043c071804e80e3013c07c84ef01a6349c05f8e8f00e2038c081c98317ad01c60818e73021202fc74780d31a4e01c4773804f01f213bc6098c1508de0ee48438405083e0da40938ee90a4e14e42e486df1de205f43ba842301c2165a081c0bf1d1e034c693801b00e23b9c02780f909de))) (q (q (ReplayFast.packedGroup 6 0x10c42059179149d026e54190b5043e122c1478235135a026c164892912c21c0c567902b0452230458a42359506087c2498ab3216a08bc5678fc70eb208d43b48961223a0f2406e8fba846b122c1478fbe845f03b4114421f89262acc22690b5045e26b42218445149e23a48b587550ebe1d94385821f051e44cc20e827d21720374119cacf079212ba10fc307043d08be11790d109420212117c22f09362a0a117c09b04920bdc1178acf1f8e24a43aa875f051e40ac385897515e644cc431888515fa070c12d8b0e845f0b0c17b90b502620bb411480dd17920a3c45f4229899a107425e421f9f42258204dd0b500b6026c2478a8312522b3c20e8e528137016c16487090eba1c0c8158765043e08a40988ab3216a0bb426682f7051a25d422180dd037a293c08d874508a6026c04c8acf079237bc5874229854a122a10fcab318222a0a101c82d1052176c41841fd80be463a0fdc08d00f507e60be865a83ef3cbc75183191e4907d61fe806481d3195c1c3868d01d107ce3b188e7073e09820f8c5cd0cc62cd20f7c24f21ed079e7918f2d06323a820e9c6410a422ada0e0c85f091a216a0bdce911b4e0fb474a406380c2018c6bf830482ef1a4456d416d9f46094a0b2c405089105861c68015031105763438825011e29ea0a5c6871535050e112886e827b00fc0a2413b85962f7c7db8802826f090c02d848d109904a641d848d1081049e46e817d1bf1047e02d82a911050456348806e822708ac50c40af8ed602ba020c3430081044602d8600821f016c44e410d80b61f92084c0110c6d0416293846482070e3c2c540fd85ca068c30440f190e201ba077c225169e05b48dc40e980b6123436a40e78d22038e4cd80e31afa259a071c497130a129424f80e712de01bc32e859f01c626543ad877f0b4a264c077899881cf261424f806f094a021444f896f0582412477a86611202265430c861701ce1d5486e916b1f6e264c496897081cf26744c2806f089a25bc3b0912921e21414284898f1326265c48291dd215e17241b1885281c712944b7806f21ba23144c940e181c21fac40b40e18b0a162440c40bf878216aa059cb45016332741ca8c90815f3aec75a83951a2902b6086828481471e2402991f4814303a444d40938c7e11348b94089870e435a040c62d226101fe32b805b0562226203ec05b113101ee26982f300be047c1014075802a003c0bd4049919e0122039c96312b217644af406fa41629aa01ec4f3235900ae7848f870aae3dd200ecf0b0aa63dda003c01d085a00ac747813d018e3bcc01e800705a500f677982131dc1001e00e842b1dde3904779802b1d1e001c775803d1bfe01bc3548fdf0da208643658ee504c60c9c4ee830903ce39ca037c0750112349a00ec02b1d1e031c03a8ee9000e3bac01e8dff1a4e0074039873d00e600f46ff806f1c8201b40038eeb1dd20cf40b084231de610847778c070d8e1b3c39b88f9079a178c1c040739a4e01bc7208ee908f23bbc039842102c101ce01e8dff003a001c7758ee9067a108477680470d521acc7fd87270ea647241e6843d0bb20caa037c03d1bfe39040368ee900de3bb40398ee700ea3fbc08480ae80eb00ac06b8e8e80e739040378eed07ce00ac74783b9165501be1f380071dd600ac74783eb07d2370477380391732041407c81111ce610c401e8dff00563a3c06b8d2702c2007402381f101661aa2015c03d1bfe01f40378eed012613cc6e0802b1dce01cc1f38b9901f2049c36f89d501023ba403a807a80e701cc720807f00ea02062168ef3041a028c771407580de3ba403a80c902c101d60038eeb067a40b480d803d1bfe0dec03a916f1a4d01fe03780931b8200ac773803900fa3bb427984d7000e00f46ff86df0e9e049c094843f01f203ec10f80611b4a39cc77181e903e6020487684bf206e12e2039c06f00fa3bb427980731dc602840518ef300fe275436f872c80ff00f46ff806d00fe01f2051c06f012637040158ee70072304c60a821904263b947708c8303d2103c206831f044d028601e8dff00da01bc03e8eed09e610fc3a7875113aa1b84056812904c60c4c17e830f1dc901ce01e8dff00da01f40378eed09e608347798073087e1d3c4ea807f980e10b47744073807a37fc036807d00de3bb4279821f025210b436f8ee913aa301a015c07f00de024c6e0807d1dda13cc0038eeb007a37fc19d83e900e2349c015839d07223bc477481ad1dc60834039402b870e00ac1a6843b0e9e1d4439586e106ae049c04780f911aa22da03fc07d00de3bb427980071dd60284774807f1dce01c41db8d2681430e3c050807f1dcd02860038eeb067a01f40378eed09e60fa4038843b1a4e1d3c03a901b06f501fe1c7806f0126370403e8eed09e60efc05086df0e9e01fc093406f80de349c05181f900eb01d403e406f80de3b9c05883b51dd22dec1e08ef108460382058c04300de0ca40378ee703f22dec2118ef30bbe23a2051c03d1bfe01bc773802b000e3bac0518d27083e3ba47f7873c81470bc40038eeb00de3b9c19d803d1bfe00ac036912d0d3e1b1c39b80a31a4e038c6e080bf01623b8a05fc02f026e001c77581a11d9604ec77081e9190607341f385ad079902c610684231de5028e2b286af011101be0378e41007a37fc03e80bf225a275436f80a3024e) (ReplayFast.packedGroup 6 0xbe416986710ce618ac317866f180a2dc46148c9d194e1ea409c833d192200b41a240ff804a075417c86710cde014409580ff035a065478382a9195a07ce17c862d0c1e182c3158f8281ff04ac012805103aa0be443082b1167e325c1cd8cad0356065c07f8c708257009402881d505f2218409582b1127e0754012805102560be4430862d0c5606ac0cb80ff05ca16aa07fc62f05a60be431584a703aa009402882b110c219c4316863100b6089c3d080612126002c0f982d713e2140414b80c70b1a03fc40a42d789f62d5a113c1d521fe08a411342b185f219c43378425142e1044033842b05f20b4c315862f142904ae17c86710cde1f4c783812b0553109450b8410825706540d682f90c5a183c305862b0af204ac0cc8c9c825706a40d682f910c20b4c33886730c5618bc3378631072e31d425380d321fe0b3c114809101470de4426405185f22184338862d0c5e19bc5b7805116d60da4329841716da0d041cc836f00662c5a028c2f910c20e741cf8b71035a2c5a012c12b00a2075417c88610ce218b4317866f004a0b5c15882e90ca60da4051810305522cda081c3a1073a2cfa051c62d0c5e0be4338866f00a20754095802505ae0ac4174865306d210942bf88610c1e182c315819501461bd408140a383aa19c4339862b0c5e18c46478c8d07d6146406982dd0fea028c5c242e98afe2184338862d0c5e19bc64b839d0746322c18a8b38856315fc17c88610c5a183c305862b083e0ac464583a106522ce216bc02505d2107c64e82f90c5a18ac0cb82d70b550ba6012805105f22184338862d0ce618ac317866f05d232b464e865306d232441cf84e1168a146416e42e9804a014417c82d30ce218b4315862f0cde18c40d581ad05d2106c1848b3f165e2cdc1f784e102220b7418dc4a7045243fa184c2f910c20b4c338862b0c5e41a42158227060f27c425342e980a20be416986710c5a18ac317866f06d2194c20b8c6d0682016c192836f001a129c0e6919105d1009602882f910c219c4316862f0cde0dd4012804307360e541cc83091172323c0cb8369082e0d041b7800d1dfa0c1a184c2f906760ac4648402586ea014417c82d30ce219cc315862f0cde0c24190831b004a0d0c5a282b1032a3244614833902720d1625380d309f203241678cb3175e01b423c869e86870be419dc42311790c861ba82f910c219c4316862f0cde0c840d68b3f07222cdc1b4841706820dbc00681cd0b7622f2190c8610ce218b4317866f195a2d141c8831519210c2602882f910c219c4316862f0cde15fc1c983970612323c59f831586d2027c3cd80330ab50c2617c8861072615fc1ba805105a619c4316860f0c1619cc315862f0c620ac459b8bfd032a129c06984ff0af2306c5c2812117b6154c08087cc85630be4317879b05620732095c05105f22184338862d0c1e182c315862f0cde0c241b48653062a04ac2bf839b06420ca60ca8f8286432ca40ed8b2282570c2419483170c5618b4318812b16021a14002412b862e0c8417c82d30c5a18bc1b4862b0c2204ac1c584a6825718ac31782d314be0be4430862b0c3e04aa190c66f0c1e051c2e0431780b618b4195430980a20be443086710cde0c2418b8653062a0e4c190431785f218b4307862b0c5e19bc2708317062a10942e2817d0652016c195c8c3112d0ca619481db188e06ac6194329980a06ac5fb432186120be443083950636076c62381ad16510c6e90c8c04862f0be4430839503aa19c431686730c5618bc27082dd062e076c28c8b22862f19c4339851916510c565ff81db18750c265fe81db18710c1e6118217195d0c06315868885ff26c44d685db13510ac6307866f08460ac217ec2691f790be6250920485e30fdc1b442ef8c5618c441b9147109d0b965978007073231b42b082e3842e31da16bc60f0c16108c2be42d58c5617ac4f18cb685a718ac168c4932201043e315863100b601fc24685dd021d0b0616085e10bb22bfa15ccaef05722bc2143c287104d0b062e88af6856310742df42a98746323a142cb251672155c5a4425f82e6097a13fcafd105a218c353422f99623eda015ced1045e36e46e2401d803a00aa13ac1af035a0cca114c00103bd0336066822883cf0c6c0f38315062e3a7200ec01d0aa2153c77f427399ca336c33f8ce083c7078c139824283c7128c0f18aa684e71a2c553426f855e090208ad1ff022a26ea12fc36704f1046638284d30e3a0bb4389813102322032040c4cb04be0202130c6831301095e32b910109261a2c859805b1596196a073c257108e128c073425790921a2c42340a58c5a0292125d02b0eca037c1258bac829306247c681492131093e0478944848b02f406d423b8d0e08ca11cc685046508d61c384a321ed08ce17f8ad309461b220ecc1d903b6077461741d997de07645f9422f9da21edc0ed8ed2828305047d742299a6635942ab8d78822b128c08a421f852e0d4c075409b845226b485a813105da133424d8c0d0926128454190d1045e2acc474809b159e297c0468b7f0236087c06e90170c5a0f2457e84af1f864372114c49b094208a404290d0845342d409882ed099a2a0c04d808d16fe046c06e849309422acc474841d089a087c114828d0e3e1c8c3ac876d22d6293c7ce8fcb046508a617b874712c20c0c58a421f80a2)) (q (ReplayFast.packedGroup 6 0xce41c78cb306fa0dec23c8baf0846151c30980e504f61e1c7c690988197083461540bf841a32da051c02f014600a401281b5129e0aac0d840a3817e028c15e830e81470094794830e805f00bc5a283c1014602fe06380fe81470094339833100a100be0178547017e028c1c783b507720f0464e8c9106722d1c3548ffb06f9028e05180bf005200940dd80d9004a318c642801f0ce219cc315862f0cde18c41988be70632035441e8115059e03e404790c31379028e05f802f0052032c05180ff01d613bc06d819b0222400c35786e104122f4c1408c16822300946278215181d03ae315862f094e108407540ff8c5618bc21084ff094e03ae20f908c81470344046802501d6159c051829881d70094339833110c218b4315862f0c6203540b880eb072a087c63640eb804a03ac627821918c903ae075820b18f503ae316862f0c620da404f8407154603e480186ab2046007c39f8b6716b62d4a065c0cb0ce600941968050817f00a40128bf304162fe2059c58314fd00be012802f18c6082c64240b182b222ca017c62b0c5a02fa016c2a9166e00b459140298c1e182c3158029005e00fc05881a5031a15e40598243084603965348b18816700a4017818d0c160694307803f016215e405980e502fa17ac64e8c29196e155c63440e58c1e19bc21185be805f00bc014862b057a1a22051c0d516ee08545c0402f805200bc0d2802518c606341048c28805f00bc01488610742063459282ab057a08541878b32805f00a40c6802501d6314a014c02901ca2cdc051841f10c20094629802f032203ae1048c1a8147028c1da80eb0782016c01281b9027e0f72075c5a101fd039607280eb007e009459680b101fe0644083c209164903fe211913681d718b431583b90b5606645a240e58c5a18bc07283b906d10396316863101ca01d40ea803f016200941f3840706b221544308b61025606441048b5881cb00fc316862f07720dba059c62d0c5e0d041fb8370814700a45978c6b007e028c0c88c75016231b41cd83b910c102c6316862f075e1e92051c02918d62cbc012862d0c5e18c40dc83bb023a44ec1f380b300ea075442a40298c5a18ac317863101620394051802881cb108c5978c7701ca31d482883a10d5221847fd8b93076a31b2072c42303220b8c00340b1804a19cc7f3920481470a5c0758353088e2182038cc4d040e30ca014c62d0c5618bc318829701d60d54088402580e210b401480250afe07ca014c02500e200a417c8861085a065459c839708462cfa012c025032e00940148195168900960388029004a0be443082d30c5a18ac31880b1085a03fc5a28c9d035231d402d80a3044a07041bc813710dd028e17c886105a618ac31880a301c903fe17c862d0c5616aa058c07100520be416986710c5618bc05881ab035a2cbc59280ff084610bc18340ff80b600a417c88610c5a18ac317863100fa0a5c0758353166e027c345871900b600a4169826b017a2c72058c60f0c161bd2038c0ff00520be4430862f0162065c0c58195032601c45a28b2f044e016c3cd816e816303fc17c862d0c1e18ac33780b1035a06a408384250b7e066416a831718e9041e07f82f90c5a18ac0cc80b1035206b407f80250c5a18ac3188c9d196e30a463a8557109a04dc0a140b181fe00a417c862d0c1e18ac33780b1020e16fc09c85ab168904e601482f9084a2ce4430862d0c5e0e5c0fa82f1167d041e014831702fa2cbc0d58b44816303fc01482f905a619c4315866f048602c440e828481ff00a407f8197035a0ac2081c293106503fe307860b0aea01c489b40b180520be4316862b0c5e02c2038c66f0c1e0be421285bf005219c4316862b0c5e06540c58b49168a2c8c0be80710ca602c61b484e1166d01c60be802905f2109459d862d0c56285c8148b37165214ac2d88af880a318ac630402980520be433784250ce201443298a17083e1042028c2f9005218b4317836900a2065c21680710c5a18bc17c802900a2107c16981a30c56138416e831b18bd01c660d821719250146316862f05f20da41698029084a010c430862b094e13bc20f80510746040c6474051994e32b40388c9080530be4058833b0162068c0288bff032e307409c8631035631b402d801f004a0be443082d30c5a18ac317866f20d20da404f804507ce129c35486ab10aa3f7c3738b6d00522a745c38b05017a35ec0838ba313462f0a028c0b1032e06ac0d1802505f22184169862d0c5618bc337863107320e5407f8c01191e31c4611801f06d2027c02d84a707ce21542778051153a2c1405e8ba904d60b5c45d80d1025e0a5c5c4858d01410b5e021862f0c622f8c06d906f01f235ea07fc2f9067602c2059cc6b080e2d92058c043004a0be4430862d0c5e00bc1b483e7016222e4203885516e102c6316862f05f20da41f3802510c20e8c1cd8c97080e21545b6402f8086089c058402585f22184169862d0c1e182c317863103aa009403a81a12276068c0c586f5071a02ca012c1d5004a00bc07f42b1964a085c5a4402f883e00ba154c021003e2ff2017c02f05f2218419d812b0f5202ce059822783ea420459c41f587260e6c59b412b96e22db41cd8b16805f0be4316860f0c1618ac0d68195083e15e4095802f03322dc2017c02f03e904ae305860f0af20be4316862b0332) (ReplayFast.packedGroup 6 0x8ac86d816c807300b40018106805f00b40018107005a000c014802f0412308a017c02d00060e640178c1d085a032a017c209005b000c014802518ba2cb4607802d0732315421691fc805b011c0178029004a31745968003181e00b43548fdf0c5e18c401c828f036200ec85490cf00f22eec4d18b9a8073009406a8c4c805f00945be862b0c5e18c40178039008e028402c8049189a0af44de869510c218bc250806e80b30164317802f0c6218ac0508277005200940018c0f10c201c4147809104ca06c40dc844d02a61684718824280e318bc318862b004a313415e827080b318b4315862f103629c2024c02510c2000c607862b051e06e42d0817f0485011e012804710c100e601288610072011e25081df23dd00e6317802f0c5a18c4341858d0b6900be012805b05563132016c04b004a4034629862d0c5e0e3c1cc8c55067e285c19287fa8007000c01480250c5a18ac318802f18ba00e46568049005a011c147811d00b205640eb8afd188208847c682a513a101660128029000600bc01c8cad008e0634339866f00e201fc0ff40478052000c0178039004a06ec638805b008d00e60128c5d033631c402d8f8d040e3102017c00300b200bc01c807f03360094316862b017e066401680b117e617dc15e89df09422b92058c02d0c5618b4318804902b22bf415e8693016102fe0128c63180a075c6234039805e000c01c807f85563e3201cc02f0336009400186730cde01640ff803900e318b4315802d10e900e6012860f0cde318c106815b196d00be02c80250072000c0dd807f1f1a00bc03880250ce619bc0ff862d0c5606ec2d580bf1fce21ac315862d025218c42468102817f18b43158631052e0bbc051c4a101d100be0128059000600e40dd807f1f1a028c05f8f8d004a183c315866f038a170401740bf804a19cc33780031f1a07fc62f8ac1065a3ca4006902f029101fe316862b0b560e3c012805b189a2fdc03f80bf03aa075c6198f9711e6318205fcb470d621a8c0128c4d017e1a3c111407f8c5a18ac03f85aa816318b43158631016101fe02d8bf7004a31341c780e500fd02c605889d081cb016c05fc0250bf2313203fcb470d661d4c35886a30c5a18ac31890d115fa05648eb822280b300e40018029004a0634023805b189a06340c8805b18ea00b4407813f0bee01fc0ea86310c5a18ac02481530c1e19bc1ec80590ae2071c0de81ed135a2d9417d8a0317ad01fe315862d15fa19c4317866f0c622fc485e8c6b08360ad202cc62b0bd6278c63b4047831a04fc0c88003004a0f7201cc003004a00e4023813f031a2cbc02d83dc808f000c01c8b45005a18ac3168025165a00a459f85f715fa18c4339866f1646218c0ff8f8d036a082c599403980522cfc0128b2d0006183c339866f033606445978b2300b63e3459481ff03ae00e40ad8b48807318b431585f3110a21cc0878878800700a4012862d0ce618ac317866f0c620394088804700062d1459f85670ac616840cd819116722d244308b2f040a2c8c1c885f3166e434403e809f007209340ef8a548007044401480030ace158c2d0886101fe0e641068c9e800700940148047022203942a386730cde32b41068cb70ade327445c81430006063409c40038a8e012c35486ab1ff6408c8e48969194e0cdc0018a9d00b22dc2023c11101ca011c2b3856f017d011e0148171030a044407285470c5a18c403f8c9d226e22e40a18bf1180a007c02386a91ff64724653812b040e311a03fc5630b42066c0c88861030201fc64f8399195d06064008c0080ff2184316860f0c5e19bc03f8c97072a323c80183690d521aac1f38727204641b45b78a9d0b7e328c813833d079a16c4620407f8c5a18ac31883990be601fc636417182220394014862d0c5618c45a28b3f0ac6066c0c88b49165e2c8c2f9807f800a01fc431414391720f0c4304139840a301454e801f008e329c4bb8b0682230394014802518c63174596856718aa0e642d0886081cb04e401280e5165a00a462e83a310c206341c281108273050c01280e5165a00a462e83a310c2151c5f988f70d62061c3bb81388287009407280290bea3172095c5bb204d0446014857f004a03945968c5d074621841e18c550a8e1ab4025833700060cf43558c5920462a745b08059804a18b43178631030a06ec5f88abd03aa0f9c02c40e58afe151c01480250c5a18bc31880e5022217c42fb8caf0ade325c1cd88610786061409581bb17e2075402586a90d563fec81191c919460d0454e8abd17ca2dba095c28f0052325c08e801f16f210a465141118a8e03940148111030e0e3c09581398b3218ec2ca412b8e4a1e1208ecc01031a31c2088c86107360e8c64b856f01ff083465740e580522cfc0728861072e2ce42b7820d169103960c385470c5a039431d889681cb0e3c0148b3f0bee009431686730c5619bc318859915fa25843c587751ff61bfc07f8b2f031a2c8c07288630762081459c8a9d23922cea07fc62b0c624344115862f15060094316807d052212540ef82231566075413f402d8c1e19bc859818102f900a6016857f005200940dd80eb857a0142072cb230a562cda051c02503b22d845aa81d716b900be4f18c651812075c624402d81460e3c1e08b4500520ee401680470d523fec0178421076a0f0464e83b91922)))) (q (q (q (ReplayFast.packedGroup 6 0x7e400989af229215140148c5f04b620bc6d591ba80bf452400985450052095c3da87b30e0a0b2c3b0868b135e08b48d1904b105e054c1b088a705562184585807b09e20d342498893156a217402f407b910e1c7432b8b1122fe0bdc2458c6080c7132c08c40138026225a02fc4cd0b92145412f83e302c602b413c405d89960362024c8cd0ff900c654580048053016c03f40138026016c4614013802605c402e82dd0062222c014403180fa00c2014c0310026017416e84d102e20bcc12b87b50ef604a40148031149a273458d804880bb054c02e8171006207c40a980290062163485982570f6a1dec29a835110c212642c690b304ae1ed43bd852f0c0a1c141c381ee80bb0e1c0be88c304ae1ed43bd8705024d00c6461914904ae1ed43bd90b3002605c462f80290a82054c44582dc805337dc009c65718c2004c33381848027004c263866502e2174c09f8031005206343458aac806300a400984c70cca151412488c304ae1ed43ca877b216605c42e98507201e37e41a681530b6e1a3c06a82eb05ea04da014c683002605c401484c70cca174c0ea868f0d1a038c06a80e510a100a646182570f6a0b2c144886121ba18e400984c70cca1514382877b0f6642cc0b885d3045a0b2404680290a0e403c34786bf069a112c84780d505d60452014c8c304ae1ed414488610596437400984c7031a05c42e986650cae1a3c06a82eb022a126c4e24013831a151446182570f6a1c7438287b302e200140148139002605b428386831056037c5d682110519004e2a288c304ae1ed438280290e3a05c409c80050026124434588071186151412b87b50e3a037c14682f702e21244452868f026d004e46182570f6a1c142a280290592023400982cb05122184002913d0a4e1a0c52d82ab0172052406d402980521a3424d80e28027034c00940299186095c3da82cb05122184002913d04c1004e01888c305121514014801302e2149c005836f0e2209243ab4031918600a40b8845701ae307c079808a8053010c002828910c2230c12b87b90e761ed43bd90b30a4e00c41a68033201e469c02e801506de12441d48545031a0a2443088c302e21d0c0c1823f02a6095c3da871d0f6601ec02f81510a06185c0b6880501be00a4146405f83060dd40de8bad12ea037c4028379103e085428f81af000d017646190b304ae1ed43bd900f05960a244308005227a063446b8455002d00c646182570f6a0b2c1448861000a44f40c685450e0a1dec859817100ba054c018815f1bf2412c0c9897a80bb05c404c805f01ea05c446190b304ae1ed42a2828910c2063402f82ab033201741658005227a195c0318bb10366028c11f82ab0a4e032448185aa814706f4002824904ae1ed438e81930145018e4618289055605c402f805d04ae1ed41658861227a42cc2e9830500c619e407d819d000e083c1048f1081f70aac70a8e7f0366061c0c180d7103a064c7538f4901f61fa20ccc1e9032a06b4003820f1e2d02662a28249118642cc0cc84d30996133c04c41999b0605c20c9c4cf08e1028e34180a2831b195c6308663030b05c407289cc83030bb4269811882e305c47ec417f897200120b8cc5f091a42cc02d82570f6a291c2a2416d8c720b9a093ca21024d0526249832b2166016c0a48491070e02620a4c657025a1b6a0a2c34f10c1012e147804b22663182025c04b05da3182025c14500b6391c630804b00f10516147805b18c204be09788be8287198c02d81cf186903962e984cb01c904fe6bf80d4821f3cf479c84ab1cf10106020810e827b33ec2558d5481c30384430411390061f6408987ca826f270409e84a3026d04f634889be8273412c164815303f504de4e0868b1385000e001813c8257000c3bc41298006400208ec0030dc5046600184d48223000c7dc410f80060512086c0031575041e0018a3e8207000c18f40ff800630c2078c00322c103ae00189d281d3000c8c340e580063eaa06cc003202d0356001867a8197000c31440bf800623d2058c34f21c1028662f832b014201fc1c382790f26195c341868b21ae44048a68aaf135e196c08c87b48147231c3ff91091301028619582790f2601fc1c3865701420d942d3808d22ae196c3da87050d061a2c86b8fa112c50286195879300fe196204cc6570d1a42ec07890ca8123131c002407f870e15ca03ec49b0b2101e600182ed057a122c24984cd045214644f8827d053e3f844ee809d012e3ee404c85d480e3000c09881fd124240c485040598bb62372028c58910c1012e00189b680931264430403986a6163c470402f886a2182016c35310c100a617b871a800b08e4002402586aa14cc14a4005804a00145674025894608ec8af40058d0608ca001c0eb0006035c0284003805e000c15e8048800700140128029007200bc430802d000606c40dc857f0b4221840258059004a19cc855920480b31abc38b81530c5a18ac318869300b20a5c4268c190f061c2c03880a3053608ac129822b0c6218ac31682970c5e04547b9809080e318c431588b30d0a043202cc5f918e10016002805900a30094794805080b30af4017804986022182002c0d90c5618c4012802f10c200b400181b10372054c2bf85a1000a01f40234005800a011e1048006800b18ac31890d1004a18b4317805b000a072c24681df026e) (ReplayFast.packedGroup 6 0x31848808019220e03ec0b8812701fa0e1c8688137004a44541b940fd98c222b488040f58a8613c4281851320ae1bec3798150806314540d885fd006103ae7db91b101a901ee086807a81ab071c02881fe809f022c08781ed10d901060aa80e8807f3d1c73d84ab1e85000e156853b000600fc1c385d3093e251a001c2ad0a7600fc02d82af11061934001862501d5000e157805b055a14ec0c88007009e0f9c441864d000601040ea815f01fa035407f91b51116406404385fd0122060c4364041807e193402040d58006164c1c382af00b60ab40c8804f1106057c07e816b236a0d7415d81eb01aa134c0488403154603d409a418390aa08246e24135855e128c02d85fd061a04d40d74003855a14ec0c8805b055e220c32681830c4e000c2d482eb030e06120d7cbb501161f8c0f381f703de21620c1c2ad0a7600fc02d82af11061934075c49f01d5059e0f184df2255055e0ab81df03e6351a0abc2071a9505560aa8d4103de3cda0aac1f503da350a012c35504a64454384875d0049051e0a283f481bb037488241299d163e142558f7e8237337c71681df1c4d04462558d31042a3542076cd69095635c2074cf3b1a8e07c47a240d9859a415a058c1c71cd102ae07d80e502523c7407140178376109c0d28004802b004400a8523002d01e688080e9015631844798078802f005c0e4814707a502ae05585cb00f502ae4458c60811708447a6408581da06940dc407f850e207a03cc8ad00f1019e21781330842109c1c3822900ce42ac191807f010a22fa033c6770cf20b8418e814f0b86361c188905700ce044402d8dc30546372a03fc66705c2155421781af084e13a425183870936435c03f822b02cd01fe251822909ae02ac06c807f220a093c2ac8159011605c2055c387094608a426b86850b0e441c082816d0ab2022e3898bc702920f1c82b408580b6046c86b404b82720c0c04280190336022c26b850121ae012c0df844d08ce04e4342875502da40ac1638475037a415c21184c48117058c03e868521ae11343ed80a108ce05b43aa87c320561a0416384750bae06f40c1400982c603640589105046211346308019070e128404584670d4e1d543af815902ae055481587610d7e1c2c23f847d1f4202ac0e381f905fa00248bf8510822304442c341bf8d0a04120a1cd87001e0d045de411b85ee00642aa80b720ae3f74478813882233f740298148811b07640eb8e11083e383a00cc4a3070e435c00c808d011e161a06ec08b011e01fa046c49b220d0066046888b099a04c4114850105da046c06e84930031037606e81bf083a0b147f0830b00b6050c2118c6f18f10066046918f099a04c41148501111603e424d831309de04442058f0700ca006411c805b054a02dc7d290210946000475491cd1a9908e6046918f099a04c41148501111604442058f07053d08ce6bb825d1a09089e1118eb91d8a077c6894223844607bc0f98d148447343c0f48eba8443339c0f78e38843f373479381dd1da908467aa84ab1cf9082e0ac8fdc840f07bc7ab420389420512100c3a710c107fe1d2886083fb0eac43041fb875a21820fcc37710c107d61c8886083e70e5c43041f1872a21820f7c39910c107b61cf886083d30e8c43041df873621820ecc39d10c1075e1c9886083a70e8443041cb887221820e3c37910c107162c78860838312a423041bb89520f92079c4a901e503de25480f681eb12a407a4005897600120dcc4bd000906d6260800483670f5400241b187b600120d7c4e7000906ae272800481db03b400241a988ba00120d2c4c90009066e26180048333116400241938cca00120c6c5cb0905050e33381428317172c311404f8c9a09ba01dc03b009d061e1758200806f00dc0334185854e0a0a0c1c4c520ad05f632f8ea0815f02bc43041739e1a3c142558e768133091c29280ca809708b411580988027004c02541718026391a0b3c01302cd05b6009827e8137004c04d41638026074a0a8c01304850526009856a827f004c37e4139802612b209bc01310c504a600990da824f004c15a4119802625b208ac013053504160098ab281f7004c52740e5802620b2071c0131109036600988888173004c58a40b38026294a058c013136102b60098ab68147004c4b240a1802626b204cc013120d022e00988fe8107004c4b0407f802620c203dc01305be45347234059857a249201cd057225e0d4c25088608003004c1c38059044a01fc03d8e4702b2440405984a110c20d4c08287810eba2d34101800100960b7c04d803905fd01ee009905700f6179458a407b8d0a004c88080b300f6278c2eb91510b3a0e1c02c8b130026176c4b2822b092612840e98ab710c21134608875b0eaa1d7c3a486bf0e1616bc12980b102a632a4529407f8026221444085db111101f60098d9280f7004c4f185d722a2144c2ce838700b20894046808f04060bb4096807b02e606840c58c210c3901ee2ce857b124619d42e7883480b3004c47f805921a1017e6138083017a446c84c402985820ae2009c86505422734341801302fa017c2a280290cae1a2c63085550142258c55781530e19004e02f91490026151401486570b921a2c630807b01b2155404784c312c63efc002407b8cae1a2c630825b105d017e345805f0142054c2a28029155e258c85b870b0f76)) (q (ReplayFast.packedGroup 6 0x4122025c2eb0ca9002e00089db083e002c22480150cf20fe404888bf01e6108402d80048017112400a800b0cee0fec45f842100b62d4400281b88017002c20c400f80e21f3a006c8e5116201fc2ab89a51041002e0008449002a0e1c6288409083a108420f8b5103721e44002901900b6407c030818d001a002c0078189048e024c0db85250cba032c022c497038100461c38c51001a004405340358002383c068817c8063056443c91f7107d00560968014804f18f431f81e2803708b41158908802f31441594015809e0284044844900020bb419a80a1002a068402787730112006c0328497070e016c19780f918a20c4c4ed8225034608a430e8661012e186430b801717ea0c444ee80cf0c6a05a436980af007e009c6ab805d1ae5009e0188034802f03e41c38675034a042c01381410a7a012c0ad85c100ea005a013cc510626456c8da87bf044e009c018803503d20a2c6ed403585163762018c1ef03be0a2c6ee40278466009c0f98066804f01ec6b1401b80020bb419a804f002a1dcc05081a1065e314411281a3209219840ab861700ca006c3df8030803701040a08425085a171c0678310802b0bb419a82250002013c176832f066a006c78380d316fe048408b89db035a19d4824804d0622277448c80cf002a1472010c0011ca2198200dc001014231444ed801b0b4a2b3400fc16f0f36042200dc229013a0284027808908920bb419a803501f231441898369003601042128cc90042007c6e38e9f004e20f200fc1ed003d008668d8d0b1f3e234c662401f9a8e2244752401b800208a424b808913b603e4042831300b61874061801b003e0114010883d1b663a343d881590ded011602d8ccb1a4233bc6898027024a015436f81db0e2a34ec08a8f8d04d634ba00fc05b01120e1c18981ed03b2007c3e28cbf1982333c6668cbb032e13cc661826b1071007e35c86bb0e2a1b8408a81251a2a339c0cb87f88037021418980a30036331c68e8d591a1a009c2798055147a056434b401b808a007c00d8dba808b07bc02d80450d561abc8118717022a20f471b8eaf1b5a09ac212816102f6015a051cd571d663fc476c409d8142013c01a80658002002c1768497013a036c6c5823d017900d60008065192a002c007803513b6022422480a300b6010424b838c8147000424b824481431294000404f8002129400084a3017e013c465407b9abe12ac67e404f800208a4176833511163dec251887b017e1df4269805b0c9a41240d18197035a090444187bd014203dc8ec807b081e100402740a1836605fc0d487708137276c0004093800223142d286170c1902262518000810b08d4000408389ba02c2040ccd903de383a03ec497000101ee8ec840b089101e60008615174901c634287d080d320643ea88e10fc1018e008856902dd01760eb8d60807f00fc0f481d903e6354a01fc03f1ab607d46b240599eea07c46b9404b8096016402e806303a6019e0768d0080c73d942558e8280bb07a40ec813c80b301640f481d91ab101666b881d31ed1012e1198f6703da04a201fc1ed03de3d8a002c005021d00e6210842b008100c66a181571e9207a47a24025871a0102009c68712a100260f1894109ba2562002c86d03e200fa000cc3f0112440422f8009000a1a1408c8c610002441c2c381391fba0b8400980b30e26018c0b881590071004e00291070d0a117c16880ad089a3f74000858718c20064250802f08ce458c0a34009a202124c004800518c2440434288ad1fba000412480dd0b0e441c11680ad0d4e3f1c0ac875500e205c2004c00518c244040098685115a3f74099805b0146000412480dd0b0e441c11682c30336124c25080ad02c6002422684d70d4e119c280815302b21d6c3aa843102e21cec3a48b4b0a06051c05985cf01ea243429f834d027e15fc0ff4013800a1a140008249220e44042c380dd23461c243ae8493182201f2000cc611116318417680050026440400c825b057a42ac02c822921fe415c24984a100020bdc218842319121c4c20e910702921a140a280ad08d603ac3ad81510e9202ec1f88085025d004e012910100f205c463082ed000a006400982bd04aa12840978707038a02dc3bf8df920ad00961058170800b4404012910718c20064265838721a2019c04085cf01c60174050800504b60bb406081311f363e7482b88430c42064c0e180310f2e23b41a682f7033e0742018c2ed051e016c097400598c2173c02e80a10102038c1c390d10032441c072800500b612840188071115d00c663081330106038c88380b90926012a002c5cf00ba028404080e3099600641648703205601a40828071006206640d59057229e0012038d02b089e037c12580d880d3006481e4067804a0e1c86884cb18c2441c0b8849300ce039403480a100ba041c2e58137007101a6033810521a208b4456816c80cf05c4868801900e20bb403d80130262060407181370142415c0e1829d1cd623b2012c38718c244044568c612202024c302860321a2009400c910701f6019c0a982530e121d74101846880cf4344630806702a2142482b825b09e22ecc03480aa80cf3184868890d124619dc02c8067192a128404d80ab997202aa049d0d118c2440409980fd18c202e407d91070926006408284a1028a024a07ec22d045602842d18082804b) (ReplayFast.packedGroup 6 0x40448c5100de125c04d80168047000406d8877092e026c00c811b1c5a337c3c681d31c4100660008003018a198430d8497184e022404d8387000a112417082db017a04ac02f8423178e018a007c001092e034c000808918a201bc062809b001e169400bc0170045003e02180c50112026c00c875b001e1cec0118a9b15be00ac0e3834d040100660448c5100de001c2358467069a00b4226802b1529003e0448c5100de001c04d875b0e76215c0288e2d03f607f4224834d005a071c0498a948017000406984970006314404480850016003c3308617003200ac1a68029039600bc037846b0ebe1c2c01a853f02a60684129833505c23e4a01ac5cf0a5100a6000849701a60324006800b0136003c00c802b0f1a0d343308633002a03143e98077000631440448085005201bc408894315362b7c434844d08d608ac0e38fe30eba1a9c6f28e290a9a15240ee81db04d2086a014c00100160064015834d0cc2185c0018015010a31440bc8029126e201c52b8a37006708ac2e79121136900ae00086610c2e008429e81a1070500a600081790016006433086330c2e000c628809b069a1e3401287f3146624c46f285cf04d614fc0c78e00804b00940e38a24804b39a42798dfc803300043308633018a3144044809b00320094011834d03ca00a45378af1154202c2014c003002a02146288687110e258c542882f02b222a2012c0c50032008c0f28845000219843198c5110ce304401687551c4637ec3b081f30079008e0018089002a0214628806f1022250c56c8a9b102621a200ccc510112026c0e5806f002f1a145708adb153e00b4117400f835a000c13a833505c20c42006c00d001e002e0058006801f000400680d3092e026c0078e15035a06740238e0a801f02340f98e0d0f1a383a006c0010192034c24b809b001a001420f82e1066a10840d68195084607840f18de118a2026c00a808502ba001a006c015018a1f4c06480d301360c4c7088ea51c9a3734003806d0202008c09286df0dba1b0c4ea9023012a44b483d8687028a209407580088007000400a831304c6016c11e9049235e0014006800f0032005c0018ea5004a03240d681a70fa639346e6821f172100967528d4701b61eac59840038002000c8d7823d000a016c00c8c73092e193404d801501ae00e4074838d084a04741a38087011606d200bc001000600648d7823d000a016c062822501ae3c9c074842d041a3d62001c001235e08f4002805b003231cc566801518a20da400b82eb2032031411285d31b4a035c0018204802f005c0078691000d005e00091af047a001402d8019092e026c3c68f45069a003c824857f159a0054042838718a21fcc0478016803300040078007235e002e0e5800a802f01a43e7400f800200348d7823d000a412402d8e11001e38340f681f519b2383c0d6842d1c16083470b400f800246bc11e800500b600347088497159a412404d801518a21e341b4808101ae06b446c80c519420e0c0a1400d800246bc11e8005159a016c00a838718a235ec1928001094a125c04d8015070e31446bd80d30049002e3438009802a02146288a85011e20ba003c019002a0214628806f011e2042002c007084203442118009000a38cc709805b0622086470d4009800e13fc00a808511b6023c8638810800b00040038423083e034406380d7092e10840028cd900b60c4400740058002003400585a5000e13fc06b80d110ee108c22489db18a202140f8800900b6001470b818b0b7a00a4128906b02b208b40734009800200340f8800b0b4a001c27f842301a2031c24b844913b63144188888d0316073c004802b002e38141098e1e805702141158c5104a2440a00bc26904ce378c4c48dde8013238c0048687038e24ea006c0010016001c27f8423083e0344063844913b6048c01a8de51c56016c188888d1c32062c33f826900e5002e000800709fe108c20e841f01a2031c06b8497089210844ed9049062222340c581cf00160034007801700a2077c0048de504d2386200bce351c3a37a415b867f1561003e66e8cd304e6336c134867c801b003400781df19ca09cc2a78b0a801f38d470e8de90f4500367128e071c3238ac2d8867f1621002e66c8e0f03be3852002c001000e13fc00a84210892107c20e9019080602440798004800f022400080150892002c1a681650806101c1fb8007117e0c4433682eb0666108420f842316a206340a789db037200343308617001e14fc84a81a1002e03347808df5095600ac0ef8e750aa23a22015c25902e5005e00086610c9618cc0f1816708a2005c734908b0eaa1d943b08f8b1f7611fc08880a903be09b43f68952801f0004330864b002a0e1c628809f12922a8c05e8189002a003c07080b50fbd003e64c82150ad9003600089db070e314432e85a501e2027c4a480450131001e00080150892002c201800d023e4064824864d00b60fdc20381650842108c0a78b51001e040c0cb8259000d003e00a838718a200cc29d8537005602945da800e806700541c38c51013e252455191cb176a00ac007400d800241242bf805b0892002c1fb840708060d346288431002a010c20f81ad0842034c019807d084607ec6f58b5113b62b340ce836f0e7206345da80070d7a003409d87c88017000422480150016012c19a88bf035a))) (q (q (ReplayFast.packedGroup 5 0x71c0ff847d03962872006c8070a5a200a005c001000a054c044809b002a02143308617001a093423580170eb600e439d804301a6002c10081fb06ea038429f8021215e0e0c0b285eb032a007471785ed104100360008079092e000c04d8c51001a00e40db816f003205843cd8040800b00040428b4d0eb61cec3aa808f001e031424b80030136008c00f85ff0c66009c33088c5000a072c0188afe800b15fc0a98003013600540fd8043004a001406d8e5b00222b040cb84231c86085c72e40058002125c00180890186309c7108701000a11242058409223d00960008497000600541c38c51013e2a8c1224023800202140478153018a022462880a9004600ac33086170072034c012853f004242bc1c181650f3607340ca8e09041e380a012c001010a2d343ad877f001e031424b809b004a00d201cc0030136005406d801102dd00d60f181e50a5a05d2015c001015202145a6875b0d4a1cec3bf8153001e031424b8003013600542bf85a503f6010c06d80111582087401281e303ca14b42fd85dd154900963aa80030112026c042844d0dee1a440184023800202140a9800f018a000c04d80150016072c06d801102de1694343888702b22bfa00fc001010a2d343aa8761001e125c628809b002a0e1c00f80230016072c06d8d7b071a08842798f9903c9008e0008085011e054c0448015070e314401586610c2e008c29f80210b9e059465c8de6804700040428b4d0eaa1d8400780c5092e00942268023090100ae0008085169a1d543b0875b0e76003c06284970afe1694015401f800202145a687550ec21d6c39d808f02a6003c06284970186005c2bf85a5003e00ae0ff8023004b1a440f2402381360214226847f038e137443e815915e9007e0008085169a1d543b0808f001e125c04d81cb03ca009422688ee802f000406180c9092e000c04d8c51036e05bc01181610f3600fa007c001018a125c0018c510112026c00a8085000e01bc40880170b4a2314319800f001600ac23587550ec200d406d80a9007226d40a9801e8073000c044809b010a181c115893511c6120201ac001000e3144044806f092e031400b85a5001e002c015846b0eaa1d8400188c50c6600541898811013602141c38d7b00220e340b7822302a600ec4da806b0c0e08ac49a88e30d8a1202015c09b002a0e1c628834d03b207b401f86b719c5003e00080c5002e16940448c5100de001c24b8003013600541c3800f004635ec008838d02de054c014834d028a024c2248a411486014402c402980020054044881118a201bc00384970006026c042846b136a1d6c115873b126a250406a8942802f) (ReplayFast.packedGroup 4 0x5da008c089082900367db800d0eb5003e044809b0d222b82006c73b0efe14b406a81cb15b5002e0008009092e000c04d808512c62c2c57f8ab504561914016814c801300040018015010a1694462861700160d34004800d105e258c0198a50801b000424b809b00161e342d2800501a20224348800715c22a7c02881c71c51002600084970136002c3c6834d0b4a001406b800318a20f9c8ad816f02a6002401786910051002604483e70892001406880d715d600240bc811a8017000446286170c3603bc2d2800501ae125c001808901360054042810900420034561853d02a605140e6867707ba0c9c16c801b136a1b62002c001092e003c002834d0016051401680110d0e003457f40118d22003a006c0010006005404285a5012600843fb8a3b1256054c8cd400b98a20224881400598a202248818001001e125c04d8015000a002c3308633001a1a444108807010620ba006c001001e001400586610c66125c001809b010a26d4115869112c6255404189368017000400180850afe1694005808f136a4454302822b0a62004a005c0010b4a15fc24b8c51013600543488821001a0122002c001001e031424b800318a2026c00a8085070e0014005857f0b4a1f34006846b1f6e01241268112801b1d6c3aa877f0e761d84006844d0c86)) (q (ReplayFast.packedGroup 2 0x400588c50c2e16940778005002a00dc00480d1092e000c0448085001a1a1c0038811128621a403b822b00a61a9c52181530fad0036044814a8017000424b8089001608dc0058009089a1a1c0018089013602140038ad912862b7c23391f70ea9002e34280098002125c04480090016003c008800d005a) (ReplayFast.packedGroup 0 0x616a4000400380020afc00084a50112314488180090d0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28166 : (runProg 6 (evenMask 217) (s28166,get4 s28166 0) p28166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h23 h64 h76 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s28166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5022,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1126,(R Z5679 u127 127),Z1126,Z1126⟩,⟨Z1960,Z6382,Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z7100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R Z5785 u127 127),Z1387,Z1387⟩,⟨(R Z2213 u44 44),Z6584,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3237 u61 61),Z7361,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z663,Z5424,Z663,Z663⟩,⟨(R u23 Z1564 23),(R Z5862 u127 127),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R Z2504 u128 128),Z6774,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,Z7615,Z3550,Z3550⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5550 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6134,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2667,Z6887,Z2667,Z2667⟩,⟨Z3782,Z7840,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5048 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z5700,Z1197,Z1197⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6428,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u121 Z2960 121),Z7147,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z479 76),Z5336,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1422 84),(R Z5804 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6652,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3325,Z7446,Z3325,Z3325⟩⟩,⟨⟨Z704,Z5444,Z704,Z704⟩,⟨Z1635,Z5970,Z1635,Z1635⟩,⟨(R u121 Z2550 121),Z6801,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,Z7685,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z1008 84),Z5577,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1834,Z6200,Z1834,Z1834⟩,⟨(R u84 Z2702 84),Z6923,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3829⟩⟩,⟨⟨⟨Z87,Z5220,Z87,Z87⟩,⟨(R u121 Z1277 121),Z5733,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6474,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z3031 57),Z7217,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z574 76),Z5371,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),(R Z5822 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2347,Z6717,Z2347,Z2347⟩,⟨Z3413,Z7477,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),Z5489,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6840,Z2610,Z2610⟩,⟨Z3665,Z7747,Z3665,Z3665⟩⟩,⟨⟨(R u23 Z1027 23),(R Z5622 u120 120),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u108 Z1861 108),Z6260,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2767,Z6961,Z2767,Z2767⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5285,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1340,Z5768,Z1340,Z1340⟩,⟨Z2131,Z6524,Z2131,Z2131⟩,⟨(R Z3119 u128 128),Z7276,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z618,Z5401,Z618,Z618⟩,⟨(R u126 Z1530 126),(R Z5846 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6745,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3472,Z7568,Z3472,Z3472⟩⟩,⟨⟨(R u84 Z892 84),(R Z5506 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,Z6058,Z1750,Z1750⟩,⟨Z2645,Z6864,Z2645,Z2645⟩,⟨Z3716,Z7798,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z5651 u120 120) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u103 Z1911 103),Z6328,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2836,Z7043,Z2836,Z2836⟩,(R Z4976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5027,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5688,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z1965,Z6398,Z1965,Z1965⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7113,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5312 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5789,Z1391,Z1391⟩,⟨(R u108 Z2223 108),Z6600,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7382,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z684,(R Z5430 u127 127),Z684,Z684⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5866 u120 120),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u57 Z2518 57),Z6780,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7625,Z3569,Z3569⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5556 u120 120),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1805,Z6150,Z1805,Z1805⟩,⟨Z2672,Z6891,Z2672,Z2672⟩,⟨Z3789,Z7852,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5052,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z5704 u127 127),Z1235,Z1235⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6442,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 Z2964 121),Z7156,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,Z5343,Z493,Z493⟩,⟨Z1427,Z5809,Z1427,Z1427⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨Z3351,Z7452,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z5462,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1646,Z5982,Z1646,Z1646⟩,⟨Z2563,Z6810,Z2563,Z2563⟩,⟨Z3633,Z7696,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z1013 84),Z5582,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1842 u44 44),Z6214,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u84 Z2712 84),Z6936,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5233,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1288,Z5738,Z1288,Z1288⟩,⟨(R (R Z2082 u72 72) u120 120),Z6490,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u121 Z3046 121),Z7225,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5382,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5832 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z7488,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),Z5494,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6026,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2614,Z6845,Z2614,Z2614⟩,⟨Z3675,Z7752,Z3675,Z3675⟩⟩,⟨⟨Z1067,Z5636,Z1067,Z1067⟩,⟨Z1888,Z6276,Z1888,Z1888⟩,⟨(R u126 Z2803 126),Z6994,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4927⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5295 u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1347,Z5772,Z1347,Z1347⟩,⟨(R (R Z2161 u46 46) u58 58),Z6536,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7297,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z631,(R Z5405 u120 120),Z631,Z631⟩,⟨(R u126 Z1539 126),(R Z5850 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u103 Z2432 103),Z6751,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3495,Z7590,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z901 84),Z5517,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,Z6068,Z1759,Z1759⟩,⟨Z2652,Z6869,Z2652,Z2652⟩,⟨Z3737,Z7809,Z3737,Z3737⟩⟩,⟨⟨Z1105,Z5658,Z1105,Z1105⟩,⟨Z1925,Z6348,Z1925,Z1925⟩,⟨(R u103 Z2863 103),Z7051,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5039 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5692 u127 127),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z1971,Z6408,Z1971,Z1971⟩,⟨(R u121 Z2952 121),Z7132,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,Z5318,Z460,Z460⟩,⟨Z1395,Z5794,Z1395,Z1395⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6622,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7415,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z693,Z5434,Z693,Z693⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5870 u120 120) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2530,Z6787,Z2530,Z2530⟩,⟨Z3581,Z7633,Z3581,Z3581⟩⟩,⟨⟨(R u84 Z1000 84),(R Z5565 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1819,Z6172,Z1819,Z1819⟩,⟨Z2680,Z6895,Z2680,Z2680⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5056 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1248 57),Z5712,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6452,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7170,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5349 u120 120),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u84 Z1431 84),(R Z5813 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6688,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7462,Z3357,Z3357⟩⟩,⟨⟨Z800,(R Z5470 u120 120),Z800,Z800⟩,⟨(R Z1656 u128 128),Z5992,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2584 u58 58),Z6815,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3645,Z7738,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5586 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1846 108),Z6232,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2735,Z6940,Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨Z247,(R Z5246 u127 127),Z247,Z247⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5751 u120 120) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6500,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7255,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5388,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1481,(R (R Z5836 u120 120) u127 127),Z1481,Z1481⟩,⟨(R u126 Z2393 126),Z6730,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7502,Z3441,Z3441⟩⟩,⟨⟨Z859,(R Z5498 u127 127),Z859,Z859⟩,⟨Z1724,Z6040,Z1724,Z1724⟩,⟨Z2620,Z6853,Z2620,Z2620⟩,⟨Z3692,Z7757,Z3692,Z3692⟩⟩,⟨⟨(R Z1074 u69 69),Z5641,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6294,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u126 Z2816 126),Z6999,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5299,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,Z5777,Z1367,Z1367⟩,⟨Z2187,Z6550,Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z7306,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5409 u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u126 Z1545 126),(R Z5854 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2462 64),Z6761,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3503,Z7595,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z905 84),Z5535,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,Z6094,Z1763,Z1763⟩,⟨Z2659,Z6875,Z2659,Z2659⟩,⟨Z3754,Z7821,Z3754,Z3754⟩⟩,⟨⟨Z1112,Z5665,Z1112,Z1112⟩,⟨(R (R Z1945 u46 46) u54 54),Z6356,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2885,Z7060,Z2885,Z2885⟩,(R Z5001 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5044 u120 120),Z35,Z35⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5696,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z1975,Z6416,Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z7138,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5324 u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5798,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2279 108),Z6636,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,Z7421,Z3318,Z3318⟩⟩,⟨⟨Z700,(R Z5440 u120 120),Z700,Z700⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3586,Z7651,Z3586,Z3586⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5569 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,Z6188,Z1825,Z1825⟩,⟨(R Z2691 u20 20),Z6900,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1270 121),Z5723,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2047,Z6462,Z2047,Z2047⟩,⟨(R u57 Z3021 57),Z7195,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z529 76),Z5357,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 Z1435 84),Z5817,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2342,Z6713,Z2342,Z2342⟩,⟨Z3375,Z7469,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z5479,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6823,Z2598,Z2598⟩,⟨Z3653,Z7742,Z3653,Z3653⟩⟩,⟨⟨(R u84 Z1021 84),Z5606,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z1855 108),Z6248,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2758,Z6949,Z2758,Z2758⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5275,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1322,Z5759,Z1322,Z1322⟩,⟨(R u121 Z2121 121),Z6510,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3089 64),Z7265,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5396 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1495,(R Z5840 u120 120),Z1495,Z1495⟩,⟨Z2402,Z6738,Z2402,Z2402⟩,⟨Z3449,Z7541,Z3449,Z3449⟩⟩,⟨⟨Z882,(R Z5502 u127 127),Z882,Z882⟩,⟨Z1739,Z6050,Z1739,Z1739⟩,⟨Z2633,Z6860,Z2633,Z2633⟩,⟨Z3710,Z7762,Z3710,Z3710⟩⟩,⟨⟨Z1079,(R Z5647 u120 120),Z1079,Z1079⟩,⟨Z1903,Z6316,Z1903,Z1903⟩,⟨Z2826,Z7017,Z2826,Z2826⟩,Z4957⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5304 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5781,Z1379,Z1379⟩,⟨Z2207,Z6568,Z2207,Z2207⟩,⟨(R u126 Z3209 126),Z7354,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z652,(R Z5414 u127 127),Z652,Z652⟩,⟨Z1554,Z5858,Z1554,Z1554⟩,⟨(R u108 Z2485 108),Z6769,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3531,Z7605,Z3531,Z3531⟩⟩,⟨⟨Z910,Z5544,Z910,Z910⟩,⟨Z1773,Z6120,Z1773,Z1773⟩,⟨Z2663,Z6883,Z2663,Z2663⟩,⟨Z3775,Z7830,Z3775,Z3775⟩⟩,⟨⟨Z1118,Z5672,Z1118,Z1118⟩,⟨Z1952,Z6366,Z1952,Z1952⟩,⟨(R u64 Z2898 64),Z7073,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z5012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5023,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,Z5680,Z1127,Z1127⟩,⟨Z1961,Z6390,Z1961,Z1961⟩,⟨(R u57 Z2945 57),Z7102,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5309 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5786 u120 120),Z1388,Z1388⟩,⟨(R u108 Z2217 108),Z6592,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7372,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z679,Z5427,Z679,Z679⟩,⟨Z1566,(R Z5863 u120 120),Z1566,Z1566⟩,⟨Z2507,Z6776,Z2507,Z2507⟩,⟨Z3563,Z7616,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z945 84),Z5551,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,Z6136,Z1794,Z1794⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,⟨Z3783,Z7842,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5049,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5701 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6430,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u121 Z2961 121),Z7150,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5337 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1424,Z5805,Z1424,Z1424⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6654,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3326,Z7447,Z3326,Z3326⟩⟩,⟨⟨Z758,Z5447,Z758,Z758⟩,⟨Z1637,Z5974,Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z6804,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,Z7690,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z1009 84),(R Z5578 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1837,Z6206,Z1837,Z1837⟩,⟨Z2706,Z6924,Z2706,Z2706⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R Z5221 u127 127),Z141,Z141⟩,⟨(R u121 Z1279 121),(R Z5735 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2058 103),Z6476,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z3032 57),Z7219,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5379 u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1447,Z5828,Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z7478,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),(R Z5491 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6020,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6841,Z2611,Z2611⟩,⟨Z3668,Z7748,Z3668,Z3668⟩⟩,⟨⟨Z1032,Z5623,Z1032,Z1032⟩,⟨Z1867,Z6266,Z1867,Z1867⟩,⟨Z2769,Z6972,Z2769,Z2769⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5290,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,Z5769,Z1341,Z1341⟩,⟨Z2136,Z6526,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7285,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5402 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u126 Z1533 126),(R Z5847 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6746,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3473,Z7578,Z3473,Z3473⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5507 u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,Z6060,Z1754,Z1754⟩,⟨Z2646,Z6866,Z2646,Z2646⟩,⟨Z3722,Z7801,Z3722,Z3722⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5652 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1914,Z6330,Z1914,Z1914⟩,⟨(R u23 Z2838 23),Z7045,(R u23 Z2838 23),(R u23 Z2838 23)⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5031,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5689,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z1966,Z6400,Z1966,Z1966⟩,⟨(R u121 Z2949 121),Z7118,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,Z5315,Z436,Z436⟩,⟨Z1392,Z5791,Z1392,Z1392⟩,⟨(R u108 Z2224 108),Z6602,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7390,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z685,Z5431,Z685,Z685⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5867 u120 120) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2521 57),Z6783,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7626,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z997 84),Z5557,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u103 Z1808 103),Z6162,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2674,Z6892,Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5053 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),(R Z5705 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6446,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7157,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z509,Z5345,Z509,Z509⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5810 u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2310,Z6680,Z2310,Z2310⟩,⟨Z3352,Z7454,Z3352,Z3352⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5463 u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1649,Z5984,Z1649,Z1649⟩,⟨Z2576,Z6811,Z2576,Z2576⟩,⟨Z3635,Z7698,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1014 84),(R Z5583 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1843 u44 44),Z6216,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2713 u120 120),Z6937,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z5243,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1290,Z5741,Z1290,Z1290⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z7249,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5383,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5833,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7491,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),Z5495,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,Z6028,Z1706,Z1706⟩,⟨Z2616,Z6846,Z2616,Z2616⟩,⟨Z3689,Z7753,Z3689,Z3689⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5637 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6284,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 Z2806 126),Z6995,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4928⟩⟩,⟨⟨⟨Z387,Z5296,Z387,Z387⟩,⟨Z1349,(R Z5773 u127 127),Z1349,Z1349⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6538,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7298,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z632,Z5406,Z632,Z632⟩,⟨(R u126 Z1541 126),(R (R Z5851 u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u103 Z2438 103),Z6756,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3498,Z7591,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z902 84),(R Z5518 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z6070,Z1760,Z1760⟩,⟨Z2655,Z6871,Z2655,Z2655⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩,⟨⟨Z1107,(R Z5660 u120 120),Z1107,Z1107⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7055,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5693,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z1972,Z6410,Z1972,Z1972⟩,⟨(R u121 Z2953 121),Z7134,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z461 u12 12),Z5320,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1398,(R Z5795 u127 127),Z1398,Z1398⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6626,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7416,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z695,Z5436,Z695,Z695⟩,⟨Z1606,(R Z5871 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6788,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3582,Z7645,Z3582,Z3582⟩⟩,⟨⟨(R u84 Z1001 84),Z5566,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1821,Z6178,Z1821,Z1821⟩,⟨Z2683,Z6896,Z2683,Z2683⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1250 57),(R Z5714 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2041,Z6454,Z2041,Z2041⟩,⟨Z3018,Z7171,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5350,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1432 76),(R Z5814 u120 120),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2325,Z6702,Z2325,Z2325⟩,⟨Z3359,Z7463,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z803 76),Z5471,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1657 u128 128),Z5994,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6816,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z7739,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5595 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1847,Z6236,Z1847,Z1847⟩,⟨(R (R Z2740 u54 54) u61 61),Z6941,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨Z267,Z5256,Z267,Z267⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5752 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7256,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5389 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1484,(R Z5837 u127 127),Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z6731,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7512,Z3443,Z3443⟩⟩,⟨⟨Z864,Z5499,Z864,Z864⟩,⟨Z1726,Z6042,Z1726,Z1726⟩,⟨Z2623,Z6856,Z2623,Z2623⟩,⟨Z3696,Z7758,Z3696,Z3696⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5643,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u103 Z1898 103),Z6298,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u126 Z2818 126),Z7000,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4947⟩⟩,⟨⟨⟨(R u1 Z401 1),(R Z5300 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R Z5778 u127 127),Z1372,Z1372⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨(R u126 Z3206 126),Z7322,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5410,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u126 Z1546 126),Z5855,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z6762,Z2463,Z2463⟩,⟨Z3505,Z7596,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z906 84),Z5537,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,Z6100,Z1764,Z1764⟩,⟨Z2660,Z6876,Z2660,Z2660⟩,⟨Z3756,Z7822,Z3756,Z3756⟩⟩,⟨⟨Z1114,(R Z5669 u120 120),Z1114,Z1114⟩,⟨(R (R Z1949 u46 46) u54 54),Z6358,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z7061,Z2888,Z2888⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5045,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1151 23),(R Z5697 u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1976,Z6418,Z1976,Z1976⟩,⟨(R u121 Z2957 121),Z7142,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z5325,Z473,Z473⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5799 u120 120),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6644,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3319,Z7429,Z3319,Z3319⟩⟩,⟨⟨Z701,Z5441,Z701,Z701⟩,⟨Z1623,Z5960,Z1623,Z1623⟩,⟨(R u121 Z2544 121),Z6796,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,Z7659,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1005 84),Z5570,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1828,Z6190,Z1828,Z1828⟩,⟨Z2694,Z6915,Z2694,Z2694⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1271 121),(R Z5724 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6466,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z3022 57),Z7197,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z5358,Z535,Z535⟩,⟨(R u76 Z1436 76),Z5818,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2344,Z6714,Z2344,Z2344⟩,⟨Z3376,Z7472,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),(R Z5480 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6006,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6824,Z2602,Z2602⟩,⟨Z3656,Z7743,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z1022 84),(R Z5614 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1856,Z6250,Z1856,Z1856⟩,⟨Z2761,Z6951,Z2761,Z2761⟩,Z3864⟩⟩,⟨⟨⟨Z291,Z5279,Z291,Z291⟩,⟨Z1336,(R Z5760 u127 127),Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z6512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7267,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u76 Z593 76),Z5398,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1496,(R Z5842 u127 127),Z1496,Z1496⟩,⟨Z2404,Z6739,Z2404,Z2404⟩,⟨Z3469,Z7547,Z3469,Z3469⟩⟩,⟨⟨(R Z885 u20 20),(R Z5503 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,Z6052,Z1741,Z1741⟩,⟨Z2634,Z6861,Z2634,Z2634⟩,⟨Z3712,Z7766,Z3712,Z3712⟩⟩,⟨⟨Z1082,Z5648,Z1082,Z1082⟩,⟨Z1905,Z6318,Z1905,Z1905⟩,⟨Z2827,Z7020,Z2827,Z2827⟩,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5782 u127 127),Z1384,Z1384⟩,⟨Z2209,Z6570,Z2209,Z2209⟩,⟨(R (R u126 Z3210 126) u128 128),Z7355,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z653,(R Z5415 u120 120),Z653,Z653⟩,⟨Z1557,(R Z5859 u127 127),Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z6771,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3538,Z7607,Z3538,Z3538⟩⟩,⟨⟨Z915,Z5547,Z915,Z915⟩,⟨(R (R Z1787 u3 3) u39 39),Z6124,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2664,Z6884,Z2664,Z2664⟩,⟨Z3776,Z7831,Z3776,Z3776⟩⟩,⟨⟨Z1119,Z5673,Z1119,Z1119⟩,⟨Z1953,Z6368,Z1953,Z1953⟩,⟨(R Z2901 u54 54),Z7074,(R Z2901 u54 54),(R Z2901 u54 54)⟩,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5025,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1128,(R Z5686 u127 127),Z1128,Z1128⟩,⟨Z1962,Z6394,Z1962,Z1962⟩,⟨(R u57 Z2946 57),Z7109,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5310 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5787 u120 120) u127 127),Z1389,Z1389⟩,⟨(R u108 Z2221 108),Z6594,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7375,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z680,(R Z5428 u120 120),Z680,Z680⟩,⟨(R u23 Z1568 23),Z5864,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 Z2509 57),Z6777,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7621,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z947 84),Z5552,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u103 Z1797 103),Z6138,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,⟨Z3784,Z7846,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5050 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1219 84),(R Z5702 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6432,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z2962 121),Z7152,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z482 76),Z5341,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1425 84),(R Z5806 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6664,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3335,Z7448,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5452,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1638,Z5978,Z1638,Z1638⟩,⟨Z2556,Z6805,Z2556,Z2556⟩,⟨Z3613,Z7691,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z1011 84),(R Z5580 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1839 u44 44),Z6208,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2707 84),Z6925,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z5231,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u121 Z1280 121),Z5736,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2061 103),Z6484,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z3033 57),Z7222,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z577 76),Z5380,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,(R Z5829 u120 120),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6721,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7481,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),Z5492,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z6022,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,Z6842,Z2612,Z2612⟩,⟨Z3670,Z7749,Z3670,Z3670⟩⟩,⟨⟨(R u23 Z1038 23),Z5634,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1871,Z6268,Z1871,Z1871⟩,⟨Z2770,Z6982,Z2770,Z2770⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5292,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1343,Z5770,Z1343,Z1343⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6530,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7286,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5403,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1535 126),Z5848,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2428,Z6747,Z2428,Z2428⟩,⟨Z3475,Z7588,Z3475,Z3475⟩⟩,⟨⟨Z897,(R Z5508 u127 127),Z897,Z897⟩,⟨Z1755,Z6062,Z1755,Z1755⟩,⟨Z2647,Z6867,Z2647,Z2647⟩,⟨Z3733,Z7803,Z3733,Z3733⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5653,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1922 u69 69),Z6340,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u23 Z2840 23),Z7046,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R Z4988 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5690 u120 120),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z1968,Z6404,Z1968,Z1968⟩,⟨(R u121 Z2950 121),Z7129,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,Z5316,Z440,Z440⟩,⟨Z1393,Z5792,Z1393,Z1393⟩,⟨Z2241,Z6606,Z2241,Z2241⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7406,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z686,Z5432,Z686,Z686⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5868 u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2522 57),Z6785,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3572,Z7630,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z998 84),(R Z5558 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1815 u67 67),Z6164,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2677,Z6893,Z2677,Z2677⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5054 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),(R (R Z5706 u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6448,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7165,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5347,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u84 Z1429 84),(R Z5811 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6682,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z7459,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z796 76),Z5464,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1654 u128 128),Z5986,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6812,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,Z7734,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z1015 84),(R Z5584 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1844 u44 44),Z6224,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2719,Z6938,Z2719,Z2719⟩,Z3840⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5244 u120 120),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1302,Z5748,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6494,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7252,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z583 76),Z5384,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5834 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6728,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,Z7494,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),(R Z5496 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨Z2617,Z6847,Z2617,Z2617⟩,⟨Z3690,Z7754,Z3690,Z3690⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5639,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6288,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 Z2807 126),Z6996,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4932⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5297 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5774,Z1358,Z1358⟩,⟨(R u108 Z2164 108),Z6542,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3199 126),Z7299,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z635,(R Z5407 u127 127),Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z5852 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6757,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3500,Z7592,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z903 84),(R Z5520 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,Z6074,Z1761,Z1761⟩,⟨Z2657,Z6872,Z2657,Z2657⟩,⟨Z3739,Z7815,Z3739,Z3739⟩⟩,⟨⟨Z1108,Z5661,Z1108,Z1108⟩,⟨Z1931,Z6352,Z1931,Z1931⟩,⟨(R u64 Z2883 64),Z7058,(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R Z4999 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5041 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5694,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z1973,Z6412,Z1973,Z1973⟩,⟨(R u121 Z2954 121),Z7135,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z462 u12 12),Z5322,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1401,Z5796,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6632,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7417,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z696,Z5438,Z696,Z696⟩,⟨Z1611,(R (R Z5872 u120 120) u127 127),Z1611,Z1611⟩,⟨(R u121 Z2538 121),Z6791,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3583,Z7649,Z3583,Z3583⟩⟩,⟨⟨(R u84 Z1002 84),Z5567,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z6182,Z1822,Z1822⟩,⟨(R Z2689 u20 20),Z6898,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5205 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1265 121),Z5715,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2042,Z6456,Z2042,Z2042⟩,⟨(R u57 Z3019 57),Z7172,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5351 u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1433,(R (R Z5815 u120 120) u127 127),Z1433,Z1433⟩,⟨Z2330,Z6708,Z2330,Z2330⟩,⟨Z3372,Z7466,Z3372,Z3372⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5474,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1658 u128 128),Z5996,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6817,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3649,Z7740,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1019 84),Z5596,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1849 108),Z6240,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6944,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5261,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5754,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u127 127),Z7262,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5390,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1485,Z5838,Z1485,Z1485⟩,⟨Z2396,Z6732,Z2396,Z2396⟩,⟨Z3445,Z7526,Z3445,Z3445⟩⟩,⟨⟨Z869,(R Z5500 u120 120),Z869,Z869⟩,⟨Z1729,Z6046,Z1729,Z1729⟩,⟨Z2629,Z6857,Z2629,Z2629⟩,⟨Z3707,Z7760,Z3707,Z3707⟩⟩,⟨⟨Z1076,(R Z5644 u120 120),Z1076,Z1076⟩,⟨(R u103 Z1899 103),Z6300,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R Z2821 u120 120),Z7011,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u1 Z402 1),Z5301,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,Z5779,Z1375,Z1375⟩,⟨Z2200,Z6562,Z2200,Z2200⟩,⟨(R u126 Z3207 126),Z7325,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z5412 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1547,(R Z5856 u127 127),Z1547,Z1547⟩,⟨(R u64 Z2464 64),Z6763,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3527,Z7602,Z3527,Z3527⟩⟩,⟨⟨Z908,Z5538,Z908,Z908⟩,⟨Z1765,Z6108,Z1765,Z1765⟩,⟨Z2661,Z6877,Z2661,Z2661⟩,⟨Z3763,Z7825,Z3763,Z3763⟩⟩,⟨⟨Z1115,Z5670,Z1115,Z1115⟩,⟨(R (R Z1950 u46 46) u54 54),Z6360,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2895 64),Z7069,(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5046 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5698,Z1182,Z1182⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6422,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u121 Z2958 121),Z7143,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5326 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5800,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6646,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3321,Z7437,Z3321,Z3321⟩⟩,⟨⟨Z702,(R Z5442 u127 127),Z702,Z702⟩,⟨Z1633,Z5962,Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z6798,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7665,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5571 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1830,Z6192,Z1830,Z1830⟩,⟨(R u84 Z2696 84),Z6919,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5218,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),Z5725,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6468,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z3029 57),Z7201,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5361,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5819,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2345,Z6715,Z2345,Z2345⟩,⟨Z3380,Z7473,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z821 1),Z5484,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1672 1),Z6008,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,Z6827,Z2607,Z2607⟩,⟨Z3661,Z7745,Z3661,Z3661⟩⟩,⟨⟨Z1023,Z5615,Z1023,Z1023⟩,⟨(R u108 Z1858 108),Z6252,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨Z292,(R Z5282 u120 120),Z292,Z292⟩,⟨Z1337,(R Z5765 u120 120),Z1337,Z1337⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3105 108),Z7271,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z599,Z5399,Z599,Z599⟩,⟨Z1497,Z5843,Z1497,Z1497⟩,⟨Z2407,Z6741,Z2407,Z2407⟩,⟨Z3470,Z7550,Z3470,Z3470⟩⟩,⟨⟨(R Z887 u20 20),Z5504,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,Z6054,Z1743,Z1743⟩,⟨Z2635,Z6862,Z2635,Z2635⟩,⟨Z3713,Z7767,Z3713,Z3713⟩⟩,⟨⟨Z1088,(R Z5649 u127 127),Z1088,Z1088⟩,⟨(R u103 Z1908 103),Z6322,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2830,Z7029,Z2830,Z2830⟩,Z4964⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5306 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R Z5783 u120 120),Z1385,Z1385⟩,⟨(R Z2210 u44 44),Z6576,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z3221 64),Z7357,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z654,(R (R Z5416 u120 120) u127 127),Z654,Z654⟩,⟨(R u23 Z1558 23),(R Z5860 u120 120),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u108 Z2491 108),Z6772,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3542,Z7612,Z3542,Z3542⟩⟩,⟨⟨Z917,(R Z5548 u120 120),Z917,Z917⟩,⟨(R (R Z1788 u3 3) u39 39),Z6126,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2665,Z6885,Z2665,Z2665⟩,⟨Z3778,Z7832,Z3778,Z3778⟩⟩,⟨⟨Z1121,(R Z5677 u120 120),Z1121,Z1121⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z7075,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z5018 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5026 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5687,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z1963,Z6396,Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z7111,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5311 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5788 u127 127),Z1390,Z1390⟩,⟨(R u108 Z2222 108),Z6596,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7381,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z683,Z5429,Z683,Z683⟩,⟨Z1580,(R Z5865 u127 127),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6778,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7622,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z952 84),Z5555,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u103 Z1803 103),Z6142,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2671,Z6890,Z2671,Z2671⟩,⟨Z3786,Z7848,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5051 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5703,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6440,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z491,Z5342,Z491,Z491⟩,⟨(R u76 Z1426 76),(R Z5808 u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2289 108),Z6666,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3337,Z7451,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5461 u120 120),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1640,Z5980,Z1640,Z1640⟩,⟨Z2560,Z6808,Z2560,Z2560⟩,⟨Z3620,Z7692,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1012 84),(R Z5581 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1840 u44 44),Z6212,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u84 Z2708 84),Z6933,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5232 u120 120),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1282,(R Z5737 u127 127),Z1282,Z1282⟩,⟨Z2067,Z6486,Z2067,Z2067⟩,⟨(R u57 Z3034 57),Z7224,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5381 u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5831 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7482,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z5493 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6024,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6843,Z2613,Z2613⟩,⟨Z3671,Z7751,Z3671,Z3671⟩⟩,⟨⟨Z1058,(R Z5635 u120 120),Z1058,Z1058⟩,⟨Z1879,Z6272,Z1879,Z1879⟩,⟨Z2771,Z6993,Z2771,Z2771⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5293,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1346,(R Z5771 u120 120),Z1346,Z1346⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6532,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7294,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5404,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u126 Z1536 126),(R Z5849 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u103 Z2429 103),Z6749,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3489,Z7589,Z3489,Z3489⟩⟩,⟨⟨Z899,Z5514,Z899,Z899⟩,⟨Z1757,Z6066,Z1757,Z1757⟩,⟨Z2649,Z6868,Z2649,Z2649⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩,⟨⟨Z1103,Z5657,Z1103,Z1103⟩,⟨Z1924,Z6342,Z1924,Z1924⟩,⟨(R Z2846 u39 39),Z7048,(R Z2846 u39 39),(R Z2846 u39 39)⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5037,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5691,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z1969,Z6406,Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z7130,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,Z5317,Z459,Z459⟩,⟨Z1394,(R Z5793 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z6610,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7413,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z689,Z5433,Z689,Z689⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5869 u120 120),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2525 57),Z6786,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,Z7631,Z3574,Z3574⟩⟩,⟨⟨(R u84 Z999 84),Z5559,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1818,Z6168,Z1818,Z1818⟩,⟨Z2678,Z6894,Z2678,Z2678⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5055 u120 120) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1244 57),(R Z5707 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6450,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7166,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5348,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1430 76),Z5812,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6686,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z7461,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z797 76),Z5469,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1655 u128 128),Z5990,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6813,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,Z7735,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z5585 u120 120) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1845,Z6226,Z1845,Z1845⟩,⟨Z2731,Z6939,Z2731,Z2731⟩,Z3841⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5245,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5750 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6498,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z7254,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5387 u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1475,(R Z5835 u120 120),Z1475,Z1475⟩,⟨(R u126 Z2391 126),Z6729,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7496,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z856 65),Z5497,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z6032,Z1723,Z1723⟩,⟨Z2619,Z6849,Z2619,Z2619⟩,⟨Z3691,Z7756,Z3691,Z3691⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5640 u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6292,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u126 Z2815 126),Z6998,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R Z5776 u120 120),Z1363,Z1363⟩,⟨(R u108 Z2177 108),Z6548,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3204 126),Z7300,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5408,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u126 Z1544 126),Z5853,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,⟨Z3501,Z7594,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z904 84),Z5525,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,Z6082,Z1762,Z1762⟩,⟨Z2658,Z6873,Z2658,Z2658⟩,⟨Z3750,Z7817,Z3750,Z3750⟩⟩,⟨⟨Z1110,(R Z5662 u127 127),Z1110,Z1110⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨Z2884,Z7059,Z2884,Z2884⟩,Z5000⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5042,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5695 u120 120),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z1974,Z6414,Z1974,Z1974⟩,⟨(R u121 Z2955 121),Z7136,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z467 76),Z5323,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1407,Z5797,Z1407,Z1407⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6634,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3317,Z7418,Z3317,Z3317⟩⟩,⟨⟨Z699,Z5439,Z699,Z699⟩,⟨Z1612,Z5954,Z1612,Z1612⟩,⟨(R u121 Z2541 121),Z6792,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3585,Z7650,Z3585,Z3585⟩⟩,⟨⟨(R u84 Z1003 84),Z5568,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1824,Z6184,Z1824,Z1824⟩,⟨(R Z2690 u20 20),Z6899,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5206,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1268 121),(R Z5722 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,Z6460,Z2044,Z2044⟩,⟨(R u57 Z3020 57),Z7194,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5356,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5816 u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2334,Z6710,Z2334,Z2334⟩,⟨Z3373,Z7468,Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z5478 u120 120),Z811,Z811⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨Z2589,Z6822,Z2589,Z2589⟩,⟨Z3651,Z7741,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1020 84),(R Z5605 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 Z1853 108),Z6244,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6945,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5270,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1320,(R Z5758 u120 120),Z1320,Z1320⟩,⟨(R u121 Z2119 121),Z6508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7263,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5395,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1487,Z5839,Z1487,Z1487⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩,⟨⟨Z881,Z5501,Z881,Z881⟩,⟨Z1734,Z6048,Z1734,Z1734⟩,⟨Z2632,Z6858,Z2632,Z2632⟩,⟨Z3708,Z7761,Z3708,Z3708⟩⟩,⟨⟨Z1077,Z5645,Z1077,Z1077⟩,⟨(R u103 Z1900 103),Z6304,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2825,Z7014,Z2825,Z2825⟩,Z4954⟩⟩,⟨⟨⟨Z410,Z5303,Z410,Z410⟩,⟨Z1378,(R Z5780 u120 120),Z1378,Z1378⟩,⟨Z2204,Z6566,Z2204,Z2204⟩,⟨(R u126 Z3208 126),Z7330,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5413,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1553,(R Z5857 u120 120),Z1553,Z1553⟩,⟨(R u64 Z2474 64),Z6764,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3530,Z7603,Z3530,Z3530⟩⟩,⟨⟨Z909,(R Z5541 u127 127),Z909,Z909⟩,⟨Z1767,Z6118,Z1767,Z1767⟩,⟨Z2662,Z6881,Z2662,Z2662⟩,⟨Z3773,Z7826,Z3773,Z3773⟩⟩,⟨⟨Z1116,(R Z5671 u127 127),Z1116,Z1116⟩,⟨Z1951,Z6362,Z1951,Z1951⟩,⟨Z2897,Z7072,Z2897,Z2897⟩,(R Z5011 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5047,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1191 23),(R Z5699 u120 120),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6424,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u121 Z2959 121),Z7144,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z478 76),Z5333,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1421,(R Z5801 u127 127),Z1421,Z1421⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6650,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3323,Z7445,Z3323,Z3323⟩⟩,⟨⟨Z703,Z5443,Z703,Z703⟩,⟨Z1634,Z5968,Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z7671,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z1007 84),Z5573,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,Z6198,Z1831,Z1831⟩,⟨(R u84 Z2701 84),Z6922,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5219 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),Z5730,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6472,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u57 Z3030 57),Z7208,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5370 u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1438 84),(R Z5820 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2346,Z6716,Z2346,Z2346⟩,⟨Z3410,Z7474,Z3410,Z3410⟩⟩,⟨⟨(R u65 Z840 65),Z5488,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6828,Z2608,Z2608⟩,⟨Z3663,Z7746,Z3663,Z3663⟩⟩,⟨⟨(R u23 Z1025 23),Z5618,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u108 Z1859 108),Z6256,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2766,Z6954,Z2766,Z2766⟩,Z3868⟩⟩,⟨⟨⟨Z293,Z5283,Z293,Z293⟩,⟨Z1339,Z5766,Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6516,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3117 108),Z7273,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z609,(R Z5400 u120 120),Z609,Z609⟩,⟨Z1498,(R Z5844 u120 120),Z1498,Z1498⟩,⟨Z2413,Z6743,Z2413,Z2413⟩,⟨Z3471,Z7559,Z3471,Z3471⟩⟩,⟨⟨(R u84 Z891 84),(R Z5505 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,Z6056,Z1744,Z1744⟩,⟨Z2642,Z6863,Z2642,Z2642⟩,⟨Z3715,Z7768,Z3715,Z3715⟩⟩,⟨⟨(R Z1097 u30 30),(R Z5650 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u103 Z1909 103),Z6324,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u23 Z2832 23),Z7040,(R u23 Z2832 23),(R u23 Z2832 23)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5307 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z5784,Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z6580,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3231,Z7360,Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z5417 u127 127),Z657,Z657⟩,⟨Z1560,(R (R Z5861 u120 120) u127 127),Z1560,Z1560⟩,⟨(R u108 Z2498 108),Z6773,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩,⟨⟨(R u23 Z935 23),Z5549,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6128,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2666,Z6886,Z2666,Z2666⟩,⟨Z3780,Z7835,Z3780,Z3780⟩⟩,⟨⟨Z1124,Z5678,Z1124,Z1124⟩,⟨Z1957,Z6374,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7097,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z5020 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28166 ok28166)
