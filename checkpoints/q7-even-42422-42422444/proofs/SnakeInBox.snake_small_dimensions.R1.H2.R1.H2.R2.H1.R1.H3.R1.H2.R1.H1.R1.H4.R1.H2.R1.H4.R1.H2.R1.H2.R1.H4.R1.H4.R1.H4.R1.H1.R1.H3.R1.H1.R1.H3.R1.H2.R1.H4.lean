import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 747680008495218710) (lf 57349)) (node (lf 15302172804) (lf 126450682626076) (lf 15302172804) (lf 15302172804)) (node (lf 114912455598217) (lf 1053968763756265524) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755045) (lf 8781388844198808289288) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 109960357789828) (lf 136348770959388) (lf 972868784883023904) (lf 109960357789828)) (node (lf 3154468903) (lf 117656200593436) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 126452293746746) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 7010429357724455305228) (lf 7584210993) (lf 7584210993))) (node (node (lf 14027202705) (lf 136348770959412) (lf 8781505954281794551846) (lf 14027202705)) (node (lf 135802505322663) (lf 1035940071326973992) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1080980467258097748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 8191210129628363997196) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 1035944471856726100) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 117656200593452) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913288357382577569822) (lf 6493920521460625080328) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326257) (lf 8781397857995132813332) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597573) (lf 3441003) (lf 7305793441184017317910) (lf 1597573)) (node (lf 22542605918217) (lf 109955995041820) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 7896107283534492270646) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642281) (lf 7969759126551875895304) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143932933) (lf 125353386082344) (lf 118754235842592) (lf 42333143932933)) (node (lf 8781505959783715651750) (lf 119852807585832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948559) (lf 9150548940839411433544) (lf 16174948559) (lf 16174948559)) (node (lf 1666396739890462770) (lf 675616916899020812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 1080963975187660854) (lf 855777394668585002) (lf 1220629)) (node (lf 3825639465) (lf 1035947767908483112) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 1053959969005453398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 7231799298206673846292) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 117657073336406) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 963870381587218484) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 855765300040679444) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 747682203089240090) (lf 1409392645)) (node (lf 57727649128457) (lf 1080963973643681820) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 963870384271835190) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139978) (lf 7231979435594699227144) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81605370723245044590002182) (lf 109960223064108) (lf 7969786163542802956324) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 8456142888) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 1080973870188331080) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 855760899175350284) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 136348770959418) (lf 8781541992974418231352) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 100059182432300) (lf 12819292335) (lf 12819292335)) (node (lf 8120901705) (lf 1035953267077333092) (lf 8120901705) (lf 8120901705)) (node (lf 3522845) (lf 7453178241490100633620) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1117018061242564708) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489772093574) (lf 1026930672914726964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603338648727339076) (lf 6789095448238279049224) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490121) (lf 8191327227616722354196) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 100059182235659) (lf 7969822186842263846938) (lf 73735)) (node (lf 1053937981793255562) (lf 954875276826345500) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465227) (lf 1035937872303685690) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 7674755336560062316552) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 9328607284) (lf 765703203097755686) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 136347495383080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 1080976069211586636) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712122552) (lf 747674510937079820) (lf 16712122552) (lf 16712122552))) (node (node (lf 5972877321) (lf 1117002667811340360) (lf 936857581124190278) (lf 5972877321)) (node (lf 13624729795) (lf 963880277192015916) (lf 13624729795) (lf 13624729795)) (node (lf 1558297154224275482) (lf 6051162634893771505672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 972858889278324756) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 1117024658312331376) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1117009263874179124) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 909801896485847048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 828744798566613014) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3375461) (lf 7453250300183650320406) (lf 548869)) (node (lf 88859811120682653817520134) (lf 8456044572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1080992560946430004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454243913) (lf 7305658325498614562824) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 106507) (lf 9060122664) (lf 101162049536032) (lf 106507)) (node (lf 7449468967) (lf 125352782102556) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 136347898544186) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 7674512144379207122956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 100064886734902) (lf 891803992664358950) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 981901273039798312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 8855419057754612645974) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 8781541968785162420236) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 1117009265149542484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853765) (lf 1080989262411497516) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 7305577260705321746440) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 765693307493105684) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3162479) (lf 882787997316579350) (lf 1204363)) (node (lf 57727649128487) (lf 126450682724380) (lf 57727649128487) (lf 57727649128487)) (node (lf 129206509478091) (lf 900819989488533558) (lf 129206509478091) (lf 129206509478091)) (node (lf 108807751488355205487591464) (lf 7305703361494888349704) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017446539126980612) (lf 126453166161960) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 8456077352) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948557) (lf 981894678385999944) (lf 16174948557) (lf 16174948557)) (node (lf 1859795) (lf 6789095450437302304780) (lf 1859795) (lf 1859795))) (node (node (lf 5704687637) (lf 100064887291958) (lf 972870984980430890) (lf 5704687637)) (node (lf 16711622839) (lf 1035953265466703912) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 8855464095949909688410) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 7969669061156398088212) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1080983766665396314) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 1053942375476805684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181459491) (lf 7305586267904576503816) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 882786897804951572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 882790193923620890) (lf 4630814725)) (node (lf 89464347826477860678565896) (lf 117653516009500) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1495239061920104460) (lf 981884782781349942) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 117657073008684) (lf 7305739405685070168100) (lf 1433745)) (node (lf 12282388627) (lf 954863182198259752) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 8486466156383682871372) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 972854491231813644) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191810515078) (lf 918844284475113544) (lf 1071957873766760504) (lf 963857191810515078)) (node (lf 1564849) (lf 128649974415404) (lf 1564849) (lf 1564849)) (node (lf 136903762043093) (lf 9150639029324633423974) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 693635713455046676) (lf 3277089) (lf 3277089))) (node (node (lf 2214846493) (lf 1080990361923141643) (lf 2214846493) (lf 2214846493)) (node (lf 48933166964805) (lf 1117002666804314164) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727093284) (lf 7453178234893030866952) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260747) (lf 693636808134836246) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122439) (lf 109960491499548) (lf 8191246166121964421146) (lf 1122439)) (node (lf 26941055131661) (lf 981901273039798300) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 109959619084346) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 936823496263729160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 116553870114827) (lf 792724800862027814) (lf 5435957261)) (node (lf 101717107957927) (lf 963880277192015912) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 8855401042256591503444) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523604031) (lf 7453250294686092181516) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972959253) (lf 981896878281670732) (lf 1071965570348154950) (lf 5972959253)) (node (lf 15235375299) (lf 109959619084332) (lf 15235375299) (lf 15235375299)) (node (lf 122610245066907) (lf 7010393326728413020168) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326251) (lf 6125057704176870785044) (lf 3326251) (lf 3326251))) (node (node (lf 8338730055520019054755) (lf 136348502573176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1035945568885194804) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 74773770272776) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 82470351667222) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 7231952421693516349462) (lf 548875)) (node (lf 127005875364007) (lf 117653515894812) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211803272) (lf 131949851967540) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731273269289) (lf 747672311913824264) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155211) (lf 9328607272) (lf 107759119400992) (lf 1155211)) (node (lf 12819243183) (lf 128651317035036) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 7896161336625625464904) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124760752) (lf 8781316788803793485836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 936839988938145830) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1080980466318344232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 8855464093750886432854) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 1026938371845161046) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 126452293746732) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099679) (lf 8191020976244990836744) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 7231952420594004721684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3342703) (lf 891795196571336726) (lf 1597587)) (node (lf 31339370061861) (lf 8456142876) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314768067) (lf 8043735279319965663286) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 8781442887394336833544) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112159850864778) (lf 131950724382760) (lf 7969741127546529169444) (lf 112159850864778)) (node (lf 91882494582086001678942224) (lf 116553870114856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027399313) (lf 1026930674659786824) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 7453178237092054122508) (lf 2023543) (lf 2023543))) (node (node (lf 14228299922) (lf 116557561364538) (lf 1071953475720249392) (lf 14228299922)) (node (lf 1414164371814629402) (lf 1080990361923141672) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882133) (lf 1035947769519194202) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 6051225691885624573972) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 109955995090996) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8191246162823429537812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 6789140494130157486106) (lf 13221568645)) (node (lf 58827831877675) (lf 8456192028) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 9150639002936354357302) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897071) (lf 8191237149027105013768) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695883) (lf 128652189450284) (lf 7305793448880598712356) (lf 1695883)) (node (lf 11363446580124630417428) (lf 1035927976698888232) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7010501415318493364236) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214780949) (lf 963880280748900424) (lf 7969885260326791331908) (lf 2214780949)) (node (lf 1597507) (lf 954863182198259756) (lf 1597507) (lf 1597507)) (node (lf 14564368585) (lf 9150666053121420951658) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 765693303332274196) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 126452897923174) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 1053954470104891444) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909249589412) (lf 693629116385280008) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457357) (lf 7010456384819777716246) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 117653515763723) (lf 828752495148040224) (lf 1122313)) (node (lf 1351106279510458380) (lf 1080980466318344220) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 1080980466318344250) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 5534689831825006821388) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288604689) (lf 117657073008692) (lf 7305739406784581795878) (lf 3288604689)) (node (lf 135802505339063) (lf 1053952271081603112) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112082825364) (lf 981901275455766612) (lf 117112082825364) (lf 117112082825364)) (node (lf 1040497) (lf 7010555458514021908492) (lf 1040497) (lf 1040497))) (node (node (lf 5972959241) (lf 1117004865827602443) (lf 972891875701358672) (lf 5972959241)) (node (lf 55531042054213) (lf 963886874261880876) (lf 55531042054213) (lf 55531042054213)) (node (lf 122060489179290) (lf 8190984947447971807240) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457325) (lf 7305649324896429572116) (lf 3457325) (lf 3457325))) (node (node (lf 55528894308389) (lf 100059182333980) (lf 55528894308389) (lf 55528894308389)) (node (lf 99135754527527676485861384) (lf 117656200593460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805189808295) (lf 6789140484234552836104) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 6789140491931134230550) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 7969849206241004863510) (lf 1106053)) (node (lf 1035927981531652230) (lf 136347495268380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1080963973643714614) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 7010528434717234380808) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 116557292929064) (lf 108858631045152) (lf 1155085)) (node (lf 16040452267) (lf 3490021416) (lf 16040452267) (lf 16040452267)) (node (lf 14027448525) (lf 8412679177889687191624) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 963870385144250422) (lf 792726999885283370) (lf 14161207443)) (node (lf 66524279136309) (lf 1035945568885194792) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 8855473100950141190230) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 6272568606372032331796) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1117010364392734806) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 131949851967532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1818840) (lf 675614713043927048) (lf 1818840) (lf 1818840)) (node (lf 3440955) (lf 8191183112428646236180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3424627) (lf 972859989864153110) (lf 872488965)) (node (lf 57728185999397) (lf 963870381587218460) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058123378647646346) (lf 8412679167994082541622) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 7674674271766769500168) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 9060728872) (lf 765702103586127908) (lf 385035)) (node (lf 16174686353) (lf 126450682724392) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8855491107652069310536) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 738667307118886924) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 126453166161978) (lf 882806689014251576) (lf 1237015)) (node (lf 69823216705583) (lf 128651317035048) (lf 69823216705583) (lf 69823216705583)) (node (lf 8120901719) (lf 1080983765792981082) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 6789095454835348815892) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 1080989263955099748) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 8456192052) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442819) (lf 6051225685288554807304) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 8191264177221939052564) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 9328492572) (lf 8191102050933888303130) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1035937872303685660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260748) (lf 1116992771602710582) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438291503) (lf 7969885227341442498568) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 9060728876) (lf 1071946878650482724) (lf 1433759)) (node (lf 34638441930791) (lf 109955995090984) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 1035940072937799756) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121032761) (lf 6272640659568023879692) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214780937) (lf 1035937874518523976) (lf 972885278631592004) (lf 2214780937)) (node (lf 13356277955) (lf 100064014286892) (lf 13356277955) (lf 13356277955)) (node (lf 1117012018962530504) (lf 5460866824533992112136) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326247) (lf 882786895388737556) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 1117021359777448042) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 1026937269984591924) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 828737101985218568) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 693636812966674454) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 126453166161948) (lf 999889283538255904) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1026938369496236060) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 119855223881786) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 6124985642184786214924) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456909) (lf 126453166161972) (lf 8191183122324250886182) (lf 11879456909)) (node (lf 105015642841255) (lf 954875276826345512) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 1035944470984310868) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028833030733832) (lf 963886877550231636) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 117111478853827) (lf 1026938369496236076) (lf 117111478853827) (lf 117111478853827)) (node (lf 52232909938767) (lf 666607513789169672) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211569) (lf 6494001592850987663380) (lf 3211569) (lf 3211569))) (node (node (lf 15302172834) (lf 116553870016540) (lf 15302172834) (lf 15302172834)) (node (lf 119311039013063) (lf 1053967664244621364) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108012517094375590) (lf 7674584199774221926408) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 738672809240461334) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8781397859094644441110) (lf 90117)) (node (lf 56628540153895) (lf 128649974317084) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 1080990361923141684) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498697) (lf 6272640657369000624136) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 109960827576454) (lf 9060728860) (lf 91266444738592) (lf 109960827576454)) (node (lf 4228243499) (lf 1117012562409111580) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1117021358502264890) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7231790286609372577804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936845489248239752) (lf 9060728884) (lf 7969876236634862157862) (lf 936845489248239752)) (node (lf 135802505322647) (lf 1117004865827602472) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 1117009264277127252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 855760901994168332) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1053958870366240852) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 1117012562409111596) (lf 117111747322053) (lf 117111747322053)) (node (lf 12913288357382309134366) (lf 6789068426640514777096) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3375413) (lf 7305676346494193844244) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3457387) (lf 7674728322658879438870) (lf 1204359)) (node (lf 57727112241189) (lf 117653515960348) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 8412616117599299239990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129453998121) (lf 8191120055436793167880) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 125353654517800) (lf 122052770775072) (lf 42334217805837)) (node (lf 1450033) (lf 125351036813352) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 963880279876485192) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651))) (node (node (lf 3556941843) (lf 1116992772206690358) (lf 8781505956480817807402) (lf 3556941843)) (node (lf 66524279119913) (lf 1053962166686400552) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 9150666042126304673878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 7305586274501646270484) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 1026940571136852058) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 47834058006599) (lf 981884780365135924) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913040483) (lf 6789077433839769534472) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 7305793440084505690132) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 765696601867157530) (lf 2483134469)) (node (lf 57728185999369) (lf 100064014286876) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 8412697182392592056374) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139946) (lf 7453340364479616499720) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187979) (lf 109960491499564) (lf 792723701350400036) (lf 1187979)) (node (lf 3557187603) (lf 100059450884136) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 1117002667207360584) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 882782497342226444) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 8456192011) (lf 909828286778523704) (lf 118209782145171)) (node (lf 12819292319) (lf 109955995041836) (lf 12819292319) (lf 12819292319)) (node (lf 12691900403601495457864) (lf 9150666049822886068324) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178785) (lf 7674539170375017906196) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 125353386295396) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489704943750) (lf 1035937872303685684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727339044) (lf 7010456377123196321800) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162443) (lf 972858890352525332) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 100064886702108) (lf 8191183115727181119514) (lf 188423)) (node (lf 128654538793098) (lf 1117004865827602460) (lf 128654538793098) (lf 128654538793098)) (node (lf 5436465223) (lf 1053952271081603130) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 8191264170624869285896) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140957193) (lf 109960223064116) (lf 6789194543922755797030) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 8456192040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522401300) (lf 1117004866230616140) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708208312) (lf 8781397853597086302220) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5973155863) (lf 1117002668079775816) (lf 8781587036667273412678) (lf 5973155863)) (node (lf 14161600707) (lf 1026930672914726956) (lf 14161600707) (lf 14161600707)) (node (lf 1558297154224209946) (lf 6124949611188743929864) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 999880487445200916) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 131950456062064) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 116556688949300) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 936823494652723208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 891795194289324054) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 765694407004733462) (lf 548871)) (node (lf 88859811120685952419553286) (lf 3490021404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936859236700815496) (lf 1117021358502264884) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243881) (lf 7453232278088559411208) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 221195) (lf 9328558120) (lf 891820483057057824) (lf 221195)) (node (lf 7449600047) (lf 1117019159478976540) (lf 7449600047) (lf 7449600047)) (node (lf 44535523156041) (lf 7896125307828606435400) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175186128) (lf 7969660049559096819724) (lf 16175186128) (lf 16175186128))) (node (node (lf 1812127763) (lf 900819990092513334) (lf 909818391173873702) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1026937269984591912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 9150566962934502342742) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 909804097522712588) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 116557293273172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 1117018059967332396) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070879) (lf 7453151213295266594824) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 7969786154746709934100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3260783) (lf 7453376400973216923670) (lf 1335435)) (node (lf 31338833174537) (lf 128649974415388) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221763) (lf 7896125297933001785398) (lf 120410282221763) (lf 120410282221763)) (node (lf 108807751488355205353373736) (lf 7453277314084833198088) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112709673787525) (lf 131948911853575) (lf 7010510435711887654948) (lf 112709673787525)) (node (lf 62125695672337) (lf 100059182432296) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432081) (lf 8486529204579442917448) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 109960223064122) (lf 828759095439196208) (lf 46732801187861)) (node (lf 16644513974) (lf 1080989262411497512) (lf 16644513974) (lf 16644513974)) (node (lf 9076798001593970114710) (lf 9150612001129799385178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 8191029990041315360788) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 1080963973643681844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023779) (lf 7453160220494521352200) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7453376399873705295892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 891797393312579610) (lf 9463472261)) (node (lf 1400875) (lf 125351036928028) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1026920779055136822) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 7453367386077380771848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 126452897726508) (lf 7674674287159932289060) (lf 1695889)) (node (lf 100067571941522) (lf 963870381587218472) (lf 100067571941522) (lf 100067571941522)) (node (lf 14430134467) (lf 8855401037858544992332) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 76972793528332) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 954873081225707592) (lf 972881980096708670) (lf 963870385950048390)) (node (lf 12819308721) (lf 131948911951916) (lf 12819308721) (lf 12819308721)) (node (lf 14564384969) (lf 9150666050922397696102) (lf 14564384969) (lf 14564384969)) (node (lf 3293473) (lf 8781343814799604269076) (lf 3293473) (lf 3293473))) (node (node (lf 2214830097) (lf 1117019160485757030) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 109959619084340) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909316706469) (lf 7674539163777948139528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 6125012669280108625942) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 112159514787868) (lf 8191327230915257237530) (lf 1237127)) (node (lf 24741897609229) (lf 1026937269984591900) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1117004865827602490) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 972852293282758664) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 116557561364532) (lf 8781442903887011250214) (lf 2214731785)) (node (lf 101717107957911) (lf 981894675969933352) (lf 101717107957911) (lf 101717107957911)) (node (lf 118761551708356) (lf 9150548947436481200212) (lf 118761551708356) (lf 118761551708356)) (node (lf 69826438225983) (lf 7674611223571009454092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3825377289) (lf 1026932874555457612) (lf 972888577166475338) (lf 3825377289)) (node (lf 1613893) (lf 1026932871938015276) (lf 1613893) (lf 1613893)) (node (lf 122610245001371) (lf 7305541231908302716936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 6493992585651732906004) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 136348771008632) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1053959967663112244) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 6125057697579801018376) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 6125057705276382412822) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 7969822184643240591382) (lf 286739)) (node (lf 819750800901554310) (lf 119852807585820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 136347898544180) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 8781397851398063046664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1269899) (lf 109960223064104) (lf 909835981346619424) (lf 1269899)) (node (lf 16040468655) (lf 1117024657037197340) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 8412670170690432434248) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16174940336) (lf 5682272791614206427148) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 8781587019075087368230) (lf 14161191059)) (node (lf 1515577) (lf 1117009263874179112) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 9150611998930776129622) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 675621310113693716) (lf 3293453) (lf 3293453))) (node (node (lf 119857371897994) (lf 1035945571099918422) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182341) (lf 1117021358502264876) (lf 125908377182341) (lf 125908377182341)) (node (lf 1004422578034032798) (lf 666607518621007880) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424567) (lf 7305739396888977145876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3482023) (lf 909809595080851478) (lf 1597603)) (node (lf 26940786647049) (lf 100059450884124) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 8855392018564662329398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098538) (lf 7231952413996934955016) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112159649513604) (lf 136348502523944) (lf 747687705076613156) (lf 112159649513604)) (node (lf 11216124826914795126800) (lf 117653515960360) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178546321) (lf 8855473093253559795784) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523817079) (lf 7969687071156861091852) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558232961156) (lf 117657073008698) (lf 855785091249979448) (lf 116558232961156)) (node (lf 1414162721943142426) (lf 1117019159478976552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973401685) (lf 9150639022727563657306) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 6125012668180596998164) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1035953265466703883) (lf 4228112411) (lf 4228112411)) (node (lf 127008023060679) (lf 116553870164020) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772475619) (lf 675614717875765256) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 891794097059708948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 9060057099) (lf 738675008263716890) (lf 10000375941)) (node (lf 58827831894059) (lf 954873077803057180) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 1053942376819408950) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 882780300735184904) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302663) (lf 136347495268359) (lf 882795693897973796) (lf 1302663)) (node (lf 1387137825643986964) (lf 1080963973643681832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 9150611993433217990732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117028512710705334) (lf 7453223273088327909388) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1543675913) (lf 981894678989979720) (lf 891820485338775620) (lf 1543675913)) (node (lf 4765294659) (lf 963870381587218476) (lf 4765294659) (lf 4765294659)) (node (lf 16711885013) (lf 1080992561886003306) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 792714901499150356) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 126452293746699) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1117004865827602484) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909249589412) (lf 738665108095631368) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490125) (lf 7305604289999667413014) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899020805) (lf 117657073008668) (lf 882795691481792544) (lf 4899020805)) (node (lf 1351104630041640972) (lf 1117009263874179100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 116556688949306) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 5682263784414951669772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436088337) (lf 119856096297012) (lf 7453313359374526644262) (lf 5436088337)) (node (lf 101717107859607) (lf 1080973869248479272) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551593620) (lf 9150611997831264501844) (lf 118761551593620) (lf 118761551593620)) (node (lf 991345) (lf 7969786150348663422988) (lf 991345) (lf 991345))) (node (node (lf 5973155873) (lf 1117004867103031372) (lf 1071971067906293840) (lf 5973155873)) (node (lf 55531042086981) (lf 1026937269984591916) (lf 55531042086981) (lf 55531042086981)) (node (lf 120410617757850) (lf 630578721601978376) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506477) (lf 7674584206371291693076) (lf 3506477) (lf 3506477))) (node (node (lf 55528894341157) (lf 3892641820) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 1117012562409111604) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720846534) (lf 7231862342004387381256) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178841) (lf 7231862349700968775702) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 8191210135125922136086) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8456077340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1116992771199549494) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 7231889363602151653384) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 24740957921293) (lf 116557561364520) (lf 999910174259494944) (lf 24740957921293)) (node (lf 12819226791) (lf 100059182366760) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 8486466154184659615816) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 7010591503803715354666) (lf 12013756563)) (node (lf 3825655849) (lf 1080981565829988392) (lf 3825655849) (lf 3825655849)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1117010364661170262) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 136347898544172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1818832) (lf 6051207670890045292552) (lf 1818832) (lf 1818832)) (node (lf 3473723) (lf 828743702276407316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3506547) (lf 8781623039076013375510) (lf 1409359877)) (node (lf 57727112224777) (lf 981884780365135900) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 8486466144289054965814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 7969822176946659196936) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 8456044555) (lf 6789194542823244169252) (lf 385055)) (node (lf 131953275027600) (lf 128649974415400) (lf 131953275027600) (lf 131953275027600)) (node (lf 5839167571) (lf 9150639012831959007304) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 747674506507845644) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691175955) (lf 128652189450298) (lf 7674737348549831868472) (lf 3691175955)) (node (lf 11732412989545260630046) (lf 1117024657037197352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426865737) (lf 1117012562812010586) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 7010456383720266088468) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 1080989264223535204) (lf 6375858207) (lf 6375858207)) (node (lf 7896134315035445444742) (lf 918844280247222324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772442787) (lf 6125012661583527231496) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 909808495569223700) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3489890315) (lf 6789167515727921758234) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1080973869248479260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 954873077803057210) (lf 112713499443340) (lf 112713499443340)) (node (lf 110620845065368920025317422) (lf 8191246156226359771144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 9329164332) (lf 6789167522324991524902) (lf 1695903)) (node (lf 34638441930775) (lf 116553870164008) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522516036) (lf 9150639015030982262860) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13872496543862660726840) (lf 6494001588452941152268) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825475607) (lf 1035937872303685643) (lf 909835983359918150) (lf 3825475607)) (node (lf 13624713411) (lf 117653516009516) (lf 13624713411) (lf 13624713411)) (node (lf 1794139) (lf 5534653800828964536328) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 891794094777696276) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 128652189614186) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1035944469373550644) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 855758700152094728) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 738672804677025814) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79174032212100) (lf 128652189450268) (lf 90166933094432) (lf 79174032212100)) (node (lf 3288719399) (lf 1035945568885194780) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1117018059967332410) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 6272559594774731063308) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 131950455947316) (lf 828753597881057318) (lf 14026940557)) (node (lf 105015642841239) (lf 963882476215304232) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 9150639019429028773972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 7969822179145682452492) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 963886877818667092) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 1035945568885194796) (lf 125907571876035) (lf 125907571876035)) (node (lf 69825364451415) (lf 6051198663690790535176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 6789149498030877360148) (lf 3244337) (lf 3244337))) (node (node (lf 125355399856260) (lf 117653515862044) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 1080989262411497524) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 7969732104954111623176) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 6494001593950499291158) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 6494019608349008805910) (lf 155653)) (node (lf 88858040197222780681601030) (lf 131948911853596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 1117019159478976564) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273498665) (lf 6494001586253917896712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 109960827576452) (lf 9329164316) (lf 96764002959392) (lf 109960827576452)) (node (lf 7449468971) (lf 119855223881756) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1117024657037197370) (lf 16040714439) (lf 16040714439)) (node (lf 7584161873) (lf 7305577262904345001996) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 8456142859) (lf 7453376409769309945894) (lf 1204243)) (node (lf 135801968320663) (lf 112158642372648) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110882003) (lf 8412697199984778100822) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211529) (lf 7969885229540465754124) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840344261) (lf 119855223881772) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658223678075989245982) (lf 7010429355525432049672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391797) (lf 7453250299084138692628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3506539) (lf 7969876227838769135638) (lf 1335431)) (node (lf 31339370061863) (lf 119852807651356) (lf 31339370061863) (lf 31339370061863)) (node (lf 113813212455107) (lf 8855337975369133785142) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500509225) (lf 765686710423339016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 126452897726504) (lf 130849266532384) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 126450682658856) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178579145) (lf 8855419050058031251528) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 3557007381) (lf 1116992772475125814) (lf 891806191687614506) (lf 3557007381)) (node (lf 8120639541) (lf 1117012562409111592) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 1080981566769725526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 7453160227091591118868) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305586188) (lf 1035947767908483083) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630687899719) (lf 1026920777309929524) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 7010438362724686807048) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 7674728321559367811092) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 828746997589868570) (lf 4630618117)) (node (lf 89464347826477860678582308) (lf 109955995090972) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535388872717) (lf 8855419040162426601526) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857655943338) (lf 7674701293364533772296) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187975) (lf 116557561364524) (lf 8781442902787499622436) (lf 1187975)) (node (lf 3959873587) (lf 900819985864507432) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 891789696731185164) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 9329164346) (lf 936849884542795832) (lf 118209782210711)) (node (lf 105015575691422) (lf 116553870114860) (lf 105015575691422) (lf 105015575691422)) (node (lf 14564384981) (lf 1080989263351119972) (lf 14564384981) (lf 14564384981)) (node (lf 3211553) (lf 7969687075554907602964) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 125352782102539) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1053952271081603124) (lf 1646665) (lf 1646665)) (node (lf 13134550210374361710628) (lf 7231817306008113594376) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195211) (lf 999880488116797460) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 9328607260) (lf 828747000811290650) (lf 319495)) (node (lf 128654337392778) (lf 112158642372636) (lf 128654337392778) (lf 128654337392778)) (node (lf 6376005711) (lf 1080973869248479290) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 909801898499457032) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731789) (lf 109960491499572) (lf 7305703377987562766374) (lf 2214731789)) (node (lf 93696104703966975552176150) (lf 918844280247222312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530437) (lf 8043744303011894837332) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711876792) (lf 6789167508031340363788) (lf 16711876792) (lf 16711876792))) (node (node (lf 2214764553) (lf 109960223506504) (lf 972886378143219782) (lf 2214764553)) (node (lf 15235342531) (lf 1080973869248479276) (lf 15235342531) (lf 15235342531)) (node (lf 1558295504352788506) (lf 6272523563778688778248) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 81370840039444) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 131949851967499) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 981902372551442484) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 972852292208558088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 936831191234117654) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 7969786155846221561878) (lf 155659)) (node (lf 88859811120685952352403462) (lf 100059182366748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 128651317035060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 7969741112153366380552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 352267) (lf 100064618266664) (lf 936856480001851424) (lf 352267)) (node (lf 11879702699) (lf 126452293746716) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 9150503904843137646664) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175186096) (lf 8191020978444014092300) (lf 16175186096) (lf 16175186096))) (node (node (lf 10134659219) (lf 900819990360948790) (lf 8781559997477323096102) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1035944469373550632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 981902374967394390) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 972854492306014220) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820755) (lf 116557561708628) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377247941) (lf 125352782102572) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 7674512142180183867400) (lf 14967038159) (lf 14967038159)) (node (lf 3522869) (lf 8191147083631627206676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7674737329858134196246) (lf 1597579)) (node (lf 57728185999399) (lf 131948911951900) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206375243971) (lf 9150503894947532996662) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 7969786148149640167432) (lf 1925227) (lf 1925227))) (node (node (lf 79174300680324) (lf 131950455947304) (lf 7305658340891777351716) (lf 79174300680324)) (node (lf 62125695639569) (lf 109955995041832) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579089) (lf 8855464086054305038408) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 7231817308207136849932) (lf 1728691) (lf 1728691))) (node (node (lf 10000416900) (lf 109960491499578) (lf 855780693203468336) (lf 10000416900)) (node (lf 34638576050203) (lf 1117018059967332392) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1026940570264436826) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 675621314945531924) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 119855828156506) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 1116992771199516724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772459235) (lf 7674521149379438624776) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 7674737328758622568468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 972862187813208090) (lf 10000343173)) (node (lf 25841543503907) (lf 131948912001052) (lf 25841543503907) (lf 25841543503907)) (node (lf 1495239061920055308) (lf 9150620988537844842550) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574827) (lf 7674728314962298044424) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302667) (lf 126450682658827) (lf 7969822192339821985828) (lf 1302667)) (node (lf 1387139475112869924) (lf 981884780365135912) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 6125057699778824273932) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851398) (lf 963880277192015879) (lf 7453376426261984362564) (lf 963870386419851398)) (node (lf 1515697) (lf 136347495333932) (lf 1515697) (lf 1515697)) (node (lf 16711885015) (lf 1080990362862747750) (lf 16711885015) (lf 16711885015)) (node (lf 3195173) (lf 738671705165398036) (lf 3195173) (lf 3195173))) (node (node (lf 1297054836638056464) (lf 1117019159478976523) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 40136939708425) (lf 954875276826345524) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369781444) (lf 7969687068957837836296) (lf 15369781444) (lf 15369781444)) (node (lf 3342667) (lf 6272586621870053474326) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 116553869918219) (lf 972862188887408666) (lf 1368199)) (node (lf 26941055082509) (lf 1035944469373550620) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 112158642372666) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 999873891047030792) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 117656804573236) (lf 7010591501604692099110) (lf 3288473609)) (node (lf 105015777091751) (lf 1026930672914726952) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761551708308) (lf 963886876946251860) (lf 118761551708308) (lf 118761551708308)) (node (lf 14093884494345342271550) (lf 7969759128750899150860) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5972860937) (lf 1035940071326973963) (lf 999910174930747466) (lf 5972860937)) (node (lf 46734412161093) (lf 1117004865827602476) (lf 46734412161093) (lf 46734412161093)) (node (lf 122060489244874) (lf 7453115184498247565320) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 6789140490831622602772) (lf 3391789) (lf 3391789))) (node (node (lf 29140078370853) (lf 2953117724) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 1080981565829988404) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941351) (lf 6272631650169745866760) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 6272631657866327261206) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 828744801788035094) (lf 548899)) (node (lf 1035923583015338118) (lf 125351036813340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 918834384642457654) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227529) (lf 6494019600652427411464) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1400971) (lf 109960491499560) (lf 936857579513495584) (lf 1400971)) (node (lf 11745452199) (lf 131949851967516) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 9150539933640156676168) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 675616912067182604) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 1071947978162110502) (lf 10403111059)) (node (lf 31339772813353) (lf 116556688949288) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631447) (lf 1026938371241181270) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326221) (lf 6051207677487115059220) (lf 3326221) (lf 3326221))) (node (node (lf 119857170497674) (lf 1035945568885194763) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172896167502018) (lf 128651317035052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967054545) (lf 8781316786604770230280) (lf 14967054545) (lf 14967054545)) (node (lf 3359035) (lf 7674674278363839266836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7969930271034297679894) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 900819985864507420) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 954863185017077814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545428901930) (lf 7305739390291907379208) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 136347495235595) (lf 7453250307880231714852) (lf 253969)) (node (lf 11216124826914795094032) (lf 119852807651368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948497) (lf 9150620998433449492552) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 8191048000041778364428) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 119856096297018) (lf 8781505964177399201848) (lf 116558232961156)) (node (lf 1564735) (lf 126452293746728) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 1053962168028708954) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 1035953267949748324) (lf 6375596059) (lf 6375596059)) (node (lf 127007486173379) (lf 131948912001076) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007363) (lf 8781325793804024987656) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 7674755343157132083220) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 9328459804) (lf 6272640667264605274138) (lf 11074117765)) (node (lf 58827831861283) (lf 963880277192015900) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362968260804) (lf 9150666024534118629430) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438324327) (lf 7453376393276635529224) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 136347495268363) (lf 891802893152731172) (lf 1433735)) (node (lf 1387139475112755220) (lf 1116992771199516712) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 1026932873683042380) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7969732107153134878732) (lf 2039929) (lf 2039929))) (node (node (lf 3825393685) (lf 981894679258415176) (lf 7969930296323065118788) (lf 3825393685)) (node (lf 5033730115) (lf 1026920777309929516) (lf 5033730115) (lf 5033730115)) (node (lf 136903762026697) (lf 1117021358905032810) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 828743699054985236) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 1080992562758418538) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 112158642372660) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369535652) (lf 747672307484590088) (lf 15369535652) (lf 15369535652)) (node (lf 3539277) (lf 7969687076654419230742) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2751602697) (lf 125353654517788) (lf 891802890870751264) (lf 2751602697)) (node (lf 1351106279510409228) (lf 116556688949276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 1117010363385823290) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913600174) (lf 666609712812425228) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436219409) (lf 126452897726516) (lf 7674674288259443916838) (lf 5436219409)) (node (lf 135802102669479) (lf 1117002666804314152) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1026937271729553492) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 792710507210866700) (lf 3187075) (lf 3187075))) (node (node (lf 5973155849) (lf 112159246762060) (lf 5973155849) (lf 5973155849)) (node (lf 97926090784102505085681668) (lf 1117009263874179116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999919527894007962) (lf 5534689829625983565832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522861) (lf 7969732111551181389844) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 109955994943516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125765) (lf 119855223881780) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846502) (lf 7305649318299359805448) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 7969732112650693017622) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 855766399552307222) (lf 1204357)) (node (lf 26940786663461) (lf 100059182432284) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 100064014319670) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731139051561) (lf 7305676339897124077576) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 42333143965709) (lf 117656804573224) (lf 111057654333472) (lf 42333143965709)) (node (lf 16040452263) (lf 109955994976296) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 8634040106774604464200) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 6789077436038792790028) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 828755796904312874) (lf 14161240211)) (node (lf 66524279136297) (lf 1117010363385823272) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068439) (lf 1035945570495938646) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 6789077440436839301140) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 117656804900950) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 900819985864507444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14899937488) (lf 6124994647185017716744) (lf 14899937488) (lf 14899937488)) (node (lf 3506491) (lf 7305766418486741418004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 999881587628425238) (lf 2483101701)) (node (lf 31339370061833) (lf 1026920777309929500) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 8191183105831576469512) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 100064886702124) (lf 7010555471708161441828) (lf 647199)) (node (lf 3691421747) (lf 131948911951912) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1053952272424058952) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 765688905285763084) (lf 8523800663) (lf 8523800663))) (node (node (lf 3691241495) (lf 131950724382778) (lf 7969885253729721565240) (lf 3691241495)) (node (lf 11732696719070564040734) (lf 131949851967528) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 5973385289) (lf 8855473108646722584676) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 7231817312605183361044) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 954873077803057204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 6272586614173472079880) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 8781559987581718446100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 9328558108) (lf 7010528444612839030810) (lf 13221798021)) (node (lf 129204361715875) (lf 1117002666804314140) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968211596) (lf 963880277192015930) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361578709332299202606) (lf 891787499989942280) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695919) (lf 100064618266676) (lf 7010528451209908797478) (lf 1695919)) (node (lf 31339772698647) (lf 128649974464552) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522515988) (lf 1053954471447314508) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775325369) (lf 6789149493632830849036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959255) (lf 1053952273296474184) (lf 8781560015069509140550) (lf 5972959255)) (node (lf 14161584323) (lf 136347495383084) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 909808493555613716) (lf 3457321) (lf 3457321))) (node (node (lf 15235063971) (lf 1117024658043895920) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 1053958868151468084) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 882780298318970888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 747680004065984534) (lf 3260753) (lf 3260753)))) (node (node (node (lf 900799099506311300) (lf 136347495137287) (lf 792724797103849504) (lf 900799099506311300)) (node (lf 4228259887) (lf 1080981565829988380) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 125352782102586) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 6493920523659648335884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456905) (lf 131950724382772) (lf 8781478932684030279718) (lf 11879456905)) (node (lf 100617327796375) (lf 981896874993221672) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 1053958869493825620) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 828739304229896204) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 1035944471588290644) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747289283) (lf 1080981565829988396) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364418639) (lf 6124985639985762959368) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 7969741118750436147220) (lf 3260721) (lf 3260721))) (node (node (lf 125355399856260) (lf 119852807553052) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 1117018059967332404) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 8191093033839028895752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162463) (lf 6789149499130388987926) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 7010528442413815775254) (lf 286725)) (node (lf 88859811084653856798556166) (lf 136347495235612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819716) (lf 126452293746740) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66528037642343) (lf 6789149491433807593480) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 9328492584) (lf 972878680487821344) (lf 1138699)) (node (lf 4228243495) (lf 1117018059967332380) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 131949851967546) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 7453151215494289850380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 9329164340) (lf 7969885243834116915238) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 963886874261880872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 8486484176279750525014) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 891789699013197836) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377215173) (lf 1035953265466703916) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070935) (lf 7231790284410349322248) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 7674611227969055965204) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3539307) (lf 8191237156723686408214) (lf 1597575)) (node (lf 26940786663433) (lf 125351036878876) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 9150485880549023481910) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807456308923179341512744) (lf 6789194527430081380360) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000833945388945089052676) (lf 126450682626059) (lf 6494001601647080685604) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 136347495268392) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 9150566955237920948296) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 5704491029) (lf 100064618856502) (lf 909820590197129258) (lf 5704491029)) (node (lf 8120639529) (lf 119855223881768) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 1117010363788755030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 7674521155976508391444) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1053962168901124186) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 1035927976698888244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 7231799291609604079624) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 8191237155624174780436) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 855768595756744730) (lf 4630683653)) (node (lf 89464347826474012186542088) (lf 116553870163996) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1495239061920104516) (lf 9150566945342316298294) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207784521898) (lf 8191210127429340741640) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302673) (lf 117656804573228) (lf 7231952429390097743908) (lf 1302673)) (node (lf 12282388643) (lf 918834384642424872) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 954875279644983372) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 909804095509102604) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 918844284206678088) (lf 972878681561825336) (lf 819742003734659206)) (node (lf 1564857) (lf 117653515960364) (lf 1564857) (lf 1564857)) (node (lf 119311441764553) (lf 1117018060370149476) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244321) (lf 8191048004439824875540) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 1080990363466727526) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1080973869248479284) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 1071938082557460500) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 109960223064092) (lf 8191210137324945391642) (lf 581639)) (node (lf 26941055131685) (lf 963886874261880860) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1117002666804314170) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 7969930263337716285448) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473613) (lf 112159514787892) (lf 7969786164642314584102) (lf 3288473613)) (node (lf 105015777091763) (lf 954873077803057192) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 8486466160781729382484) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735103) (lf 7010528436916257636364) (lf 8523735103) (lf 8523735103))) (node (node (lf 3825475605) (lf 109960491941960) (lf 999907975907491910) (lf 3825475605)) (node (lf 14161633475) (lf 1117002666804314156) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066955) (lf 6493884492663606050824) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 1071938082556870676) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 131950724497520) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1026938369496236084) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 999873890375434248) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 972859988789952534) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 792716004769005590) (lf 286731)) (node (lf 127005875298467) (lf 116553870049308) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211819656) (lf 1117024657037197364) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500754985) (lf 8191102041038283653128) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 614411) (lf 100064886702120) (lf 999906875724562464) (lf 614411)) (node (lf 11879702695) (lf 1117021358502264860) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 918844283602698312) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507124760752) (lf 666609717644263436) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 7969930279830390702118) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1053958868151468072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 8486529212276024311894) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 1071933684510949388) (lf 3195149) (lf 3195149))) (node (node (lf 86871821664394) (lf 981902375839809622) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 1117019159478976556) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 7969660047360073564168) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 792714905257377812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3309935) (lf 7969885235038023893014) (lf 1335443)) (node (lf 57727112241161) (lf 136347495333916) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 918834387998048310) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 792708308187611144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918813498284261508) (lf 131948911853579) (lf 7453232293481722200100) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 112155286732840) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948553) (lf 9150611991234194735176) (lf 16174948553) (lf 16174948553)) (node (lf 135255098540210) (lf 7305604284502109274124) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 116558232961156) (lf 112159514787898) (lf 8781541988576371720240) (lf 116558232961156)) (node (lf 1414164371814629418) (lf 125352782102568) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603593) (lf 9150621008329054142554) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522841) (lf 693635708623208468) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 119856096591962) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 100064014286900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 7969669054559328321544) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7969885233938512265236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 84669374922778) (lf 11074084997)) (node (lf 32438747504683) (lf 136347495383068) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1035927978309894198) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 7969876220142187741192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 126453166161964) (lf 828752498369429540) (lf 1433739)) (node (lf 1387139475112869908) (lf 1026920777309929512) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 963882478899740748) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 6789140486433576091660) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 963880280480464968) (lf 7674737355146901635140) (lf 7896026205551422750854)) (node (lf 12752191664) (lf 8456142892) (lf 12752191664) (lf 12752191664)) (node (lf 136903762043081) (lf 1117019159881777254) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162407) (lf 747678904554356756) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1117019160754192486) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 1026932871938015284) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369781412) (lf 8191047997842755108872) (lf 15369781412) (lf 15369781412)) (node (lf 3440973) (lf 6789095455934860443670) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1630343) (lf 116557561364508) (lf 747687700647411744) (lf 1630343)) (node (lf 1351106279510458404) (lf 1053958868151468060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 963886874261880890) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 1071931485487693832) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5435957257) (lf 117653515960331) (lf 7231952430489609371686) (lf 5435957257)) (node (lf 105015777091735) (lf 1035937872303685672) (lf 105015777091735) (lf 105015777091735)) (node (lf 972894631594852500) (lf 9150566961834990714964) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1040505) (lf 765688909446594572) (lf 1040505) (lf 1040505))) (node (node (lf 3825475593) (lf 1117004866834595916) (lf 1071967769371410506) (lf 3825475593)) (node (lf 55530505183301) (lf 112158642372652) (lf 55530505183301) (lf 55530505183301)) (node (lf 122060489244826) (lf 7969624018563054534664) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440941) (lf 7231862348601457147924) (lf 3440941) (lf 3440941))) (node (node (lf 55528357437477) (lf 3489988636) (lf 55528357437477) (lf 55528357437477)) (node (lf 99135754527527676485877828) (lf 1117010363385823284) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143297191) (lf 6493992579054663139336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 6493992586751244533782) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 8781478923887937257494) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 131948911886364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829040083011) (lf 1026920777309962294) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454227497) (lf 6789167505832317108232) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1663115) (lf 112159514787880) (lf 972886377069330464) (lf 1663115)) (node (lf 12819226795) (lf 136347898544156) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 954873080621727816) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 6051207673089068548108) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 7969786166841337839658) (lf 12013723795)) (node (lf 3825655861) (lf 1026938369496236072) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 8634112172065223917654) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 1053959969877868630) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7822338331541218279556) (lf 1117024657037197356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14899937488) (lf 5682272789415183171592) (lf 14899937488) (lf 14899937488)) (node (lf 3391803) (lf 7969822183543728963604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3391859) (lf 936831192845123606) (lf 1089541)) (node (lf 31338833158153) (lf 954863182198259740) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478226456714) (lf 8043744286519220420662) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 7453313342881852227592) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 136348770959400) (lf 7969759141945038684196) (lf 647185)) (node (lf 16174686383) (lf 125351036878888) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 1035937873914544200) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147479) (lf 693631315408535564) (lf 8121147479) (lf 8121147479))) (node (node (lf 14228299908) (lf 126450682773515) (lf 7674728341350577111096) (lf 14228299908)) (node (lf 69823216705591) (lf 1117021358502264872) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973401673) (lf 9150666044325327929434) (lf 5973401673) (lf 5973401673)) (node (lf 3293467) (lf 6493947549655459119124) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 1053967666459263076) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 136347495383092) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7969903248337021779988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 9060057116) (lf 6789149501329412243482) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 981894675969933340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1080963974583681078) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076833839) (lf 7674737322161552801800) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695879) (lf 136348770959404) (lf 972867686445547556) (lf 1695879)) (node (lf 1499191) (lf 100064014286888) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 9150621000632472748108) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032793) (lf 738667311682322444) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972877333) (lf 1026930675263766600) (lf 936856481612562500) (lf 5972877333)) (node (lf 5033746499) (lf 1080963973643681836) (lf 5033746499) (lf 5033746499)) (node (lf 16711885001) (lf 1117024657439916144) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 855765297221861396) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1117021358502264843) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 981901273039798324) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 792708304429383688) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8191048005539336503318) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899282953) (lf 126450682527755) (lf 972867685371379744) (lf 4899282953)) (node (lf 1433647) (lf 981902372551442460) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1117012562409111610) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317645164718) (lf 6051198665889813790732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940489) (lf 126450682724363) (lf 7969822193439333613606) (lf 9731940489)) (node (lf 135802102669463) (lf 109959619084328) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 9150621005030519259220) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 7010591487311040937996) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832359645192) (lf 112159515197516) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 97926681079912863791333380) (lf 116556688949292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 5682263782215928414216) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 738671709728833556) (lf 3178801) (lf 3178801))) (node (node (lf 11074289796) (lf 112155286634524) (lf 11074289796) (lf 11074289796)) (node (lf 110514274869385) (lf 1035953265466703924) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 7453223270889304653832) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 8191093041535610290198) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 8781505945485701529622) (lf 1335429)) (node (lf 31338833174565) (lf 3892740124) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 7822320307239519846454) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 7453250292487068925960) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957888517) (lf 119856096297000) (lf 114356189265952) (lf 24740957888517)) (node (lf 16040583343) (lf 116553870049320) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 8855401035659521736776) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 7969669056758351577100) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1053942377691824182) (lf 7453340383171314171946) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 117656200593448) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 9150639020528540401750) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 7010438369321756573716) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 117656200593419) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 954863182198259764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1769680) (lf 6272568599774962565128) (lf 1769680) (lf 1769680)) (node (lf 3162431) (lf 7453340371076686266388) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 738675003700281370) (lf 4630585349)) (node (lf 57728186064937) (lf 1035927976698888220) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388921925) (lf 9150548930943806783542) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 828737105206640648) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 9328607276) (lf 7305703376888051138596) (lf 647215)) (node (lf 3959857203) (lf 136347495333928) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 9150666034429723279432) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 828739301008474124) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838921751) (lf 136347495383051) (lf 891813888269008952) (lf 5838921751)) (node (lf 96114251522628260181950494) (lf 136347898544168) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8120901717) (lf 9150621013826612281444) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1117018059967332363) (lf 12819095707) (lf 12819095707)) (node (lf 8486466154191170060422) (lf 963880277192015924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 6493947543058389352456) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 936830093333495828) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 100064618266652) (lf 8191120065332397817882) (lf 1105927)) (node (lf 95668988559498) (lf 109959619084316) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 1026930672914726970) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 8781541966586139164680) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7600842271574581133446) (lf 100064886702132) (lf 7453250308979743342630) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 131948912001064) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544182333624451366932) (lf 9150666036628746534988) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712122584) (lf 7453232280287582666764) (lf 16712122584) (lf 16712122584))) (node (node (lf 3825393673) (lf 1080973870792310856) (lf 7969930297422576746566) (lf 3825393673)) (node (lf 15235326147) (lf 8456192044) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224275530) (lf 630578716770140168) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522857) (lf 936830091722489876) (lf 3522857) (lf 3522857))) (node (node (lf 11476983971) (lf 1117024657037197323) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1080980466318344244) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 891787497707929608) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293521) (lf 792716001010778134) (lf 3293521) (lf 3293521)))) (node (node (node (lf 900799099506311300) (lf 136347495137291) (lf 828753594659684384) (lf 900799099506311300)) (node (lf 7449485359) (lf 1117010363385823260) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 6789068428839538032652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940553) (lf 136347495333899) (lf 855775195645329446) (lf 14026940553)) (node (lf 105015642742935) (lf 1026932871938015272) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 7231979437793722482700) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 1035944469373550603) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840311491) (lf 1117010363385823276) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913148743045081579550) (lf 6272559592575707807752) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 747678908983590932) (lf 3309873) (lf 3309873))) (node (node (lf 125355399856260) (lf 125351036780572) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 125352782102580) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454243941) (lf 738665112659066888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244383) (lf 7969741119849947774998) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p34660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfa1e1c06f07851e9e40187a68ea70a1c03281b325361d4c90d4757a5221d5a3d1c28703660cb490d833f0ea71d4c41e87a28f9b1ea43e6473190921cc2973c47b08b14b9604480e704da010c05252e38126070496a52e183ae07ea928c3d124a11d8e3b1825aa30302548c052df853219e296ec069009e01fa38ec82d10021602060c71d018148b6025806924594b6e02791bca5b3040423b80dea5af1bcc69c52d582024b4e23c80de80f7009400f807a810b014404252d189ea160a967c4af0d254b360469240a5971ecc38152c98e661ed2963c4f50b251c6606087c50e314b161ab92a2a47f48fc06052c38502486a960c7b50f8b212c3e252bf812a0a3406f4437812e10da38bc06101821c5c424870300f2001c94f52bd8dd6161295dc2ff068910ee04b843aa5731a0c24a52b780da0a3c06f52b587be123a959c4a90d254ab60d9808b25594ac623c8592a55f13d492052ad82164aae16f9240a55316f40fd52a588c201841ab92a4a54f0184952c3d307511c6e060871b0e0e01e2390c72101814a8e31784228df7018437d474f8e9e0eb2950c71701814a7e90f8206a45f48bc0604837909a20dc350529d80b204b294dc32d067548fe91f820aa45f1c743d2c82d0f491bde00b80c1245e1bda3b3c8030ecd4a661498678a52f01ac0e2850d02914a4e0d9808b25251ebe41e87aea52b043491047bd8f521ef2949c33b030a1e9c948c8030e6d4a3e3778a5ea3f747ec936528d83b207da945c7190181463e0608495231e1c5a944c2930d154a1e0498105032948e60eb9238a50b1bbc6a24257865a095a906c06d24194a0e04682568f2f21343cb527180d249c2940c7e10f521c5293fc76710061c4a92bc09101f2495a93ec6ef18191bfe37f87e0a4f729bc5ee8127145529be092812914dd49e61478212a4ef1e243aec8330eb91c0638087eaa41b0a3c906471f8e3e03023f2c84d0fc949d615f82cea4e70afc198527181fa4912937c4a90d1d354e3798d52a4db0afc166526b8dde302a934c1bf0689499e1628337066149965c1857b16fd498e23d80dea4c3121c2cd522180d6070c910525b857e496a3b1c0c1245e1d8a3b0c8490ec1497e2ca8526a4bb20f43a94707907a1c1a37ac0c10e2e1bd43a181cca483018c06092410281496e16691f506611e5642887948e1f212c3875259a42e0ac2913c6a1244e202292bc05501594926046806503aa492412c875124ab212c3b1523fa47e1d4a929c065249148ee06080a70e2e2124386474f8f7a1bfe06086ff0e411bf63a787570dea1bf438187bb24751ede38d80c08df7030438b871b0dea1bec38187b7247748ec03c525181820ea438d924f907a1eda926c75710061eea925c47f0b2549260ea8206a48f0d5c27e83aea47b48f40604779814a0abc387884b0ef14916026807aa487025c23a80de8e4b20f439252418e4a48fe41e871aa47b1c7c159877f8dfa1dfa91dc009075148e614d806d05da084a39ac82d0e6948a6914874ea46f0a6c186523590921d3a399c84b0e651ece42487b2a4671f5c247523181821ccc917c84b0e31064e0498192a45b03dc03d522b821a051a393c727105a1d52914c8490e05489e4288834840302541005225833621628d1c0972345488e37e8756a4430bbc0a3521f8eae030437e871e84030a5c13141f983f2007c100521d880602020cbc093032d486e0ea8204832f04540cb5219855e485e060877710921c5a90acaa724271bbc5545211818e03241a2520f80da0a6c906c1d7042502060348080a41713a409952098042481e01981f680fb014403e520597361bc45cb52038126065a900c38309d547d68fa8794a3ff07840f186aea3fb155436f47018e0221128fdc83f0f0b21343c244ff8d820e9427f51f98d960ca437151f7a34e00d23c7c8510f1d47d64288782a3e712f426e51f1827e0b8a41cc8390d4147be256868ea3db1cec3f3c8410fcd1cb6380872ca3d701dc29b8daea3d312a434551e78ac20cc48f2c7fb100e1e723fac8510fe9478e27f91e18fc61fbe42887eea3bf0b3c39d878790821e1a8eec6ef1719476e15c82b701bd476625f8560a3af079c14c8260a3ab04fc28051d3852e097a8e8c29504c1473e1c68454a39b1a8c8e5c5530dbd47262178454a38f14bc8e2c4bb09b5470e00e8031072d47060ec825ea37f146c289811ea37b01a407e807aa3770444096518b86c2462a8dcc09708fa0d8421d51b1821a04b2733d1b11cce0f4472c51b1a36239a41ea8e56a36f04b401781fca36b0ac48d9c74f10921dda3cfc8490f3d46c61f383cf1cb946be03783bd0d9a0eea8d6c7b9235720b439351a981a2035c01a51a783b6077435745238d9a148c037847d07794696037847d0775468e23f843aa34301bc36f86c70d920f0a8cfc68b0d260a4c8cec48701bd466e35186a90a494666034807a8ffb21243fe51978aae1b928cac06901fa01fa8c9c48f23231ecc8c7c8490fad46361498676a317025c23e84328a5314a43528522a30b025c1ad9184a31311dc03783f306b20ef28c3c06908ee0fec1de407d80d203fc200807ca30b113c23a8432a30711dc1fd83baa3030a64131517f83be097a8bec4190c69202e426880aa2f710642b25179893a12c406f484f90a2213a0c8c11d032145de26284c7006945d60ef82950435) (ReplayFast.packedGroup 6 0x4f5c4ca84bb0a5e4e5c26e8877025623da9cbd3970fd14f5e36484c90b0e4dc4290842b084e0ef29eac08f01120db422587cf0fce471c4ca93d38b0e16629d5c4ed27564f463fc939793a61bc49cb89c8a79f130c27653cd885e4dc29e5c7e51016170434d84daa793130c27853c78da214aa9e2c6d106154f0e1c384f2a78312bc2cf435d8d52173c2e6805d06ba0e5a9dfc4c109d94ef61c685d2a77747d493a53b98b5a19029dbc42f0ad94ed61c385cca76716c401a53ab8116023c25c84c327554ec63d687d8a75f16c42d78034a75b09c446653ab8aca26929cac08f01124e52224c44912d94ea609581a2a74f16b42e753a58fa21fe29d1c2bf06654e860ec8260a73f023c0469398a73b1bbc4e9539b88f212d406f5397a72e23329ccc5a50c6d4e5e04680890ee209c415187d1011e1a4c9cac489089212a44b65393897a1592934c29724d14e463e8873ca71f01943dd924f24461edc0078206a71b023c2368806a71700740fb538986b20fd41dd538780ae02ba19fc32d067d419e21b843b06b6117280dc05903f93f467e881b120353f469c38fd10372419a9c3c1b7036606ec7eb5385a6da3f5a80dc1b50366406a9c1c70f0f694e061ab83d926ff0ea4965d2cb00f14df603184fd107646b40a0537b807e03b412083e500f14de62d98640867709f438f87a706753b1e9bc8de101c63b1a9bcc0eb01ca35b22b4c1bd022a063a0c8c56903214c3606580c9261a4dde2d98674a6eb19f42ec865aa6e706f40a353718992161c2b6536f86b2146c98e536d831e064c08e856ca6d7101404153638a220fe40a5936326294da6344931f8cee4c7c33a52ed8b764bb29b3c5e50bd61aba9b2c2df25f14d8e17582f726c30d941b186ae8ec70234141832d0ec548a69148206a6bf4a9c1cb535d88ee0ef29adc3f907814d6624183c2a6af0b5c1a2535588ca201a9a9c029028d4d461ac851126294d3e017812ca69b1c2c9a5c7e109294d260e28146a68f1a247305345a4424d0e00e9198a683006c8cc533f8b5a173299ec5a30b8d4cee14881c725a946760e3919ca67319dc33a93378b66191a99ac54709824802999c353074d4cc633180dea65f13d40a4532d80ba0e5a979c1c300d64bca995c7d1088d4ca6103801507514c9e243930ca64b0c0c17d86aea64709ec2ed867f0cb5467614f919ca64316b4323531f8b6617e298ec48307754c6e0e38592a6330afc1975317888a029a98ac47707754c4e1ac8396a62300cc1cc51b584f6176c33f91b5040d4c3e27e8140a61b0a7c33b530b86b20f0a984c05301594c1e3838078a60b0d641de53038df21e0a980c5dd25ff0d4c1d452fd88ee0f0a97dc29f25b3121406f52c5894a1a4a0eec1f703ba191a95ec3fb25b94ad692e87daa55b03ec22980aea54f0d7c1ae86aea54706d440352a18f1e1e0a94fc04d233149363a481cc8ef3039c021826d0ef10c3e1878148a493013c8cc430f8da20c22183c3070d4e0c3a923d24d07511de60448778a48b019494f523f80ca48fa37ec0670df9148e29185248f4701943d14257811a095a8dbc0ef256921462328494909b09f415a484b811e4a8a424c08f2589210623992bc907b0a1c956483b88d6491a41cc059236d20d603792d89067118c953483185024922417c05903ed01e60308078830b022c0c2420580ca0812054c089015109660468258830f022c0c3418b8116062a1d5c06707550ea603383a8814b0224052441f811e107a1d3c067074d0ebe03383ae875b019c1d6418981160622104c06504110836032820c840f0194103420b80ca082a0a0c06302811076047841c8843023c21040a78112029a12dc08d04b5108e0478422905b01ac9224829908220e23c9c8410f252036420880c8edb21343b64739909a1ce200bc83d002d201e42492a08f87212441447ab90921f0a3c6c7ab0f191dd63d587748ebf1eac3af47418f561d02397c7ab0e5d1fee40387fa8fd7201c3f547d3900e1f4a3e0c8070f811cfe403873e904720cc41148179066205a3e8c8330fa11efe41987be901f20cc40746f990a21be240fc851103d205642888148f531ea4418481d8f522072402c7a910091f863d487e08f631ea43d84803900620ba40dc8031035200641688008e9320b43a447ad90961eb23a6c84b0e991a8641d86a08df320d435040178df2005a97cc32d03660a0c19d52c380ca4b0a977c1a925dd49e60369278a5ef1b1c8fe51d7812a475a8e8c09523a1474e04a91d2a37701648dd51c1812a47028c1c06f230510ce04b843281670244059421380da084a21ac097086910e604b8438843701b410d421780da085a10ac06d04290866036821884bf025412f4261812a0982131c09504c545fe04a917e84cb025413243bd80de0ef20a3c06b028d0536035814c829f01ac0a7408380d2020a057c091015d02c604880b0829701ac0a5414980d6052203fc06900fd06460498190831f024c0c74195812606521dfc06f077d0f0603783c0877701bc1dd52f58d8e1b7a8d2c361234946560279194a2eb01b48ba52f3853e498a978cd8b033a35b2915c06b24554bbe045810903320612976c5b900694bae13992e98f121dc64198770815b0244056529b8a9e4a4636486dea45f48bc0cd81991d0d48be763819d1eb9486e13e80f1055d15e62bd8579245e)) (q (ReplayFast.packedGroup 6 0x39da753c0c3268126d64da88a30c0222a24dac60f0c3626d24c7c091012650c479d497b833e3f224b4c26b04ce3bc2435c86b030225a249aced104d242f20bcc1790655245604b8091121b12a422c48f983de23ce2d285c291e3239412880cf019a0d14a168f3a91cb025475388e5033606747a848e59d4e024404a8e7b03323af246fc6170b8521762d282510c650b8e20c855e82f3033c015821326a624540bc82e310ba049446f485d8036030c8cc885c91c31524948485d911e024c09288e1111623cc0c0885d027e055c0a988f10a92373242ec0931f96365c101807711f24bdc47242e38052006c09680cf0056084c061919910c6217442a8553252221cc09f91eb10d24f0c97b887503fa21e40f882031fd505e648a8029003604b41899353012a024c0bc886310ca217416282cf0f061e3c2a982e3252221ca171c2c505c5223e04b8093286505e60bc89150052006c09693530122024c4478553277e24cc466c13f2881223e0bc89150052006c09688f7131d05e648a8029003604b4061919906264d4c04880931212237c4479441057e0b3c3c5872d0e7e24d40bc81590aa6363a0bcc1a102f2060403b891b119a243249ac52d02ba4f3c0d0818112352456014801b025a030c8cc831326a6024404988eb126a242443188df122a0afc167878b0fd65104a21943d1232025c25e9371123523ae4bd8127024a23aa4bdc85d025221ba49ac9350052006c096831326a6025c04a8093126221bc47582c5059e1e0c3c7898f26e225ec171c6c5027e3c6417149358052006c09680cf0056084c061919906264d4c0668095012624d4432885d10aa0b1416787830f161e3c3f58f1f1eae35f46ba82df068a36127abc2c502b205c478c82e30d2e137278fcf4f1af23c4c16f82271eae0d2c7a949358052006c09680c323320c4c9a98f1f11c20af4167878b0fd6025c0488093288204fc4999371126a12f4a21c4dd02ba05846bc4f1f8052006c0968f1f131d51067888e7103363c4a4c7d3530626033c015821327da0b1404a809328860b3c3c194411e3204fc16f898f03023cca78ccf19065a3c42a21c09311e623c40c0813f1e215106162878f0f2a0cc40c0898f287f1b148f84f1f8052006c09680cf018646641899353019a025c04994250ae215cc2bb84b9068a0b1488f88f113420b3c19b878b1e3e36143f5816109b950f625d853309b9447e362813f0a66049c28091e109b940261288419223e402416f90dea877169412884190c6d50e626e9437859e50d63c687eca867130c2b95431a0860b7c7888fc9033e3a4aa17c617116d4d4e0669352a087024404990411e66067c7524f3583de21da753c091012a024c7539043033e3cd2a16c91f066e276aa14c9af066e246a9c0c4692701509e06780c305753cee04880931d833b0479d541da84e50a446f4ec1a83a3d5c0ce8ec0a08f1bbc4424f3b9e76411aa15c09101264114754819f1e7150a6191888ea84f0c6418e888aa84b025c0499423899215ca950d2a105c5508637789288e031c0426e541f8d921b8a49ec6f312793cee79d819f1d5550760cc819b1d013b260ce8ec8a8370a540ef8214a8330a3ca08541796162be41b78ae6a82b07940f386aea827023413c871ea823075c10a540f88d20d5c1d792c10845503623683570bbe0ebaa05c5df07595026224843aa80f023c2358806a80b090411290faa8070a1c0dd87b6a803039c0788d5ea7ff15bc8c253fd890a0f0211ec28d238108961128e2f045643a2112c23f044a08f470853fb8dde1bcc6a653f98de61bbc66053f7893a165a9fac5a50b8d4fce1b9836d12ad4fc6220843f1d054fbe74581611ce14fb6364854d0dbd4b2e23183d325960eb29f5c441014d4fa62ae841ca04b0fa41ef90249db309e413d8ed8a7cf016409953e58bde086a9f1c1b1021606129f0c095052e037a9efc6432371041e083810b1ce54f7602e8034a507074c1359282a7af16d49d6c6cf0d5d4e7613c81d304ce09629cac4710bb20ea29c8c0dd0196085400f807ea2471a0c15a49d3837a04540a749cd8a16272624183c0914f11f44534995814611349c881a292ff15142a5839692db03e4057495b84a2193489148778b46170a40ac81510111126264856e826f043c0c74131826e0074098439f92b61f4c047808910ee0e7c2cf84890946112243bc95b0e7e022443b808b034621dc9ce89cd0aa6049c4bf495b93a61dcc9eb897f0de227249d6939d139a1a4c96793950952256c1cf87cf12da15343f3836d238e26529d6c089011a0a8c9d653d7a73a27344e986f11392154c9e0839ea7571aa42e65397898648024d9c5890869269626184ea926f0a648e048f78aa64f3a466c557279d229e1b083bc873f0e7c9d5812112b64e744e688a70d4a1b24275899512fe12ec297939709b9229e090939d139a022404686e30626229c47b89370f121dc446681ed04e524de93a8936873f23344ad93ab02420dac1cf89b312fe4e744e69397238e13844ca84bd27ae26924d9c36b02420e344d988f7011202340f982730ede1e1c40682d30d3a171a1cfc36b0112023c4b693ab08961f543a081210116068c43b4395872a00841cf53db81f602ba9ecc35b072d4f5636f86a30b9d4f463c682cca7574e744e6895b275625fc047808b27a24e4c4d293d512da) (ReplayFast.packedGroup 6 0x1ac034816720b705446d1505980d605ac0348d991af205546ec4f1d80460064097416b82d605bc0ac81651e3905ae0b58f5502be3c4a0b5c15302d63f8282ac20d0e4e0502829cdad02a236326f3c06b00d236c46f381511b21414610e8e2ea08f05640b28f26a0870f6481b501f845237ba80bcdd50452375a808c22f048241f2803c12924ea1e2c3f5943ca0073e3c6c0822f1ef13f5ea1a92749f9f089c11090ba9f9b01bc0368fc98b5617e2788d199003e084a77fc63d0c7e17ca77bc27b24891bf637e82069de306f428881489dcf0d4c1e483a69dcb074475ac289040d3aae27581329d3b123c749d3070fb50aae02582aa94d7014490e44ef8042009c016803322ee13ba4edd1a90779275624283bc935342141139082934f0a6c95d49a18196032433c499786b610ca4c7c109033a061a4c1c113098604ba4bdd1ff042520c62ae818a8ed306c40858140855b0a0410642ab81ee01fa12cc08f0c5e075412c9245040e20c43ac82ab0f52196a12cc97b04b21da492a87a925160ab432d497b85520a9c778865a92ef0e4c02c85d292b7120431c8369086925160bd84130ae11fe641187f8927b207c3c1493b882618c249cc939024a04a45354939944e049c5ec49379ee23dd427d8f1492671304498c6d10d5d24be20692fd08212496026808092370dc427187e90fda203c3c685c70d3a0b42484c6970d3250e2478c4c90ada229c29544d78d36135c2e348dba64224dc32048d1885e116a467c5ab0b9923363e988109193173c2e6805d27b123163688520917f0dec1c58034917b015c0594891812e025499b48859c0e43bc1e690f090f7273c30588b690e71694431c5c30dc74f4440941dd83ba1b8c4a0886312792196914807890c7077437189411212224418e80cf0056084c0bc88bf26a60334048891510ca24bc0518e9d1dba0b7c1a28ef68dc70774484817926a60244014801b012623c443289330dc6154c498812f11091b8e0bc88f11266227c484935301a2033c06686e30d8e263449c8679068a251449d8655027e407c80b82d9200507760bc935310c60774478889f10e6232445e86e3131a21ec46848bd90b20244014801b0126154c09788c5110b049c466487b8c5a4d4c06880cf019a1b1c4678679068a236c32a8337203e44d416e910090e705e444f9353019e033404a88bd10e621ec1288345110a0cdc492487391e221cc0618097005a00a400d80952642263443a86e30aa6155c437812f10d201fc1cd813f06e23c846d3816b202122f60bc889f11e24d4c06880cf019a024c4ad855b0302246c371898d068a164c45e897704a2265c2bd89da92ef0254049905b20aa0b6482e491b8052006c2a9812f1235256e0bc889f12ee256c128897b131a1b8c2a98982931b025c04a86a30c8d260e014801b025e4d4c06780cd068a263a4bdc8f1012e024c4d38997111e15c42b99449130525de19b8977285223c404b80930ae215cc4d09449131925de447942892b7227c9a980cf019a02541a289249253049ca1e4925a1ba401c16e911a83bb218c0ee817926a6034406780cd012a235c4408925122a278449489ab111e3cec1a289eb0cea256c4ec492991ae220406780950056024c0c0892913b2094482d8fcd05ba084c82a492991ae025c048801b012a00ac04993211382116432384a30b66258c4e78603120207fc0f99052924b4d4c06780cd012e024404a809312e6028c492825113b24c8449489ab03023aa474982db068a3aaa494c9c112e6033c0668091005a006c4478989073a0d144f58373066e3bfa492d353019e033404880951dca3a6416d83451dcd247e0f785c89237024c0489433208650ac16e897b1e21246604b80930ae1243e36386e091fb0d5c37b48e79f9e3f240b78d96917b418c7eb82dd20b1227e067802b0425218e0ee8925117a05e49a980d1019a025c016809310c6227c2ad818111e2246447385530dc61b1c1e189290b2615ec9c2906b09f641a2473c8f110c6239c45e48f18a9a507a473c9290302156c06880cd0122025404989190b2615ec82f8eb504a2028c48f8f3b121d227e43180970052006c04a80931236223c2b986a9025e191c47841dda84205e49a081dd288921ae35485ce83bb411c447889f0dde1bcc048809310d6077448a8977014650c4a0e8ea883bb025c048801b012a024c4d488fd13aa060418c81dd1d5209ac828486b8dde1bcc04a809310d626a447e81810632416a435c91510d60c64483486b81220254049905b1dca028c435489f8de602540498251113e239c18c905b030221ac48a89a891cf23f448a88e6a88b4d0482394470dde05e49a98097012651149b885710ae62684a24c5770972447aa22c6ef289226bc4bb81812889512637980950126245479d89a913aa0604128905b063a22c2a22c0cf012200ac04980a32889511e377898ca88b084ca1954438946167a79dc097012a4c84048802d00363cea4adc33712b5227e04b8091012a028c7748ee508320c7444f54339d523a4c16e8ea4a86306044d746a18fd61a82a16cf551e72066c73f53418dde236a79dc45b08b2128c1cd498f91ca3cec196898e93cf1bbc4f351eb8aa213aa85ec5c31f97203c3c44f57857a04941674f51857a0b3a769c0a308323b4a78fc545277d3c6632e8ef190061c7a75ecf4d0336))) (q (q (ReplayFast.packedGroup 6 0x37546f185dd1e3e16544c984fd1bcd017e0a983c501a603140368069004e008c00c805f07323f3436783471baa376c057818f05be36dc42f405f8bae054c090806d00d2017c6ea8de328a6113c2ca8d5f1bc2379c1a68469107606e46eb87bd1b2925f60138019073625f42d58fcd24a61b742ac497d80da01a4a31897d0bba37524bec97d025223d2a31c0691bd151860a88712a6831c4c0a893409c5f07447175341a8420f4c9a0545f8ad6480aa2ec089011a0354034802528b2097c6b2545b8e26054ca2d4eb3833e0664759545b8e26055c389806902a23792a2ac71302421bdaa29c01925595086389945502425084a295459818a00640565457844242faa2ad45302ca1c4aa29c06f00d21c4c6ef806900de01aca28c1511b51513e0cf80e5014d513636f944b8d4a13b2a24c5cd28571aa427854299bba01a41e58de89b2b022413d80e70e411c4e6ca806f00d21c4ca198d88a4a701bc03686cd0bf11c4e3898d9524a54e0e1e8942aa4a7494c03483cb2866361a929c0692866364a733c019004a07da6cace6707ca36540378023003204b47d9508d8d9a14aa813c26d0151399e03787131b2a01ac8134d9587b20f343898d95079a1c4c1ec81592121365603590288e27399c38983c500d6009c00c92531b2a0e5c274908d07b24e0c796508d80d20f140138019072e13a40358d751b2613f44bf85531332189444e4d959cce42346ca540180d601a40d781b91b3136563899253280250a46ca83d9270705647b24d95837210f423780d701aa01b4034805f1b1a35f49c18d93089e114c25485dd1b1635646bc883b06ae03943da924f0f8a1edc20f82890c5a19d46ca542980d201aca0fcd7507b23cb2a00d25300d20f4c37fc3d11b25124e37f8492a70702240478d5908a2362a929ce67211a01bc034806b2433362479181591eb5482e3f690978f1a0b5282ec3d507c23922816d4451b1d39a61ec83d71f85399e726871287c70f8c8a883ed22a50f8e1f194489cb30f341ec83d722b139362bb859890a7075492247139c9a1c4c42983d707b201ac8508e5782b240e2729c1f305aa38867e585c890a73934389806f00d6214c8178159212d232e140925290a71c4c1f6806f00d642640ac90308e27393403780690e26399c72e806f00d2399c735806f00d2399c1e78e688e27393482e8e4d00de01ac034871310a6232c1ea8da902ba377a465c85300d601a46d9815d1bd1231e72e83c91ca5214e03780691cb2512c03480c5078a035c25b8e571ade009c00c83991cd601a46f2885300da01a4706806f1cb21774072808900d636bc0d580d5004a09ec11488c704d2097c71048c78cf6017c4659259283e231a72bc01927b51c4e726871300de01a472b8ed9a896396272bc06f00d2395c72483e11cb9395e03483c907aa394a717c21d1ded1c4e9c18e4d087a113c22988530e260094417485380de01a41a68e2f1c520f5471647139cae01a4a0080d500d6009412f88531db240b438991679b3637ec0ae8dd28e2701b40358069008602a4389877f055e08747068dd5211f05746ce502d80da01a413d82791c053b66034940100de01b4035805f1ad6357c6b08d6d1ac6356c76c81ab043a11a490c4e5781aa01a4012825f1cae35841338d64a0471efc1f84e5784d209b46f64e4da70601bc03490231c9a165472d8e6d079642347284e4da706408c72b8e4d205a0f1c034908d1ca540b69c190231cae39340348e68918f0e8c4634e4d80d20f441e5908d1c99395e811938300de01a472b902d07ba4234724502da04601a40378e5ca047408c1e683e507be01bc816859522cd40b6037806b205a056484a5023a0464e0a846c4e91e39408e0118019241601bc035902307a6409ea149020a047409c81181592119409e2ca902702b2423aa25ce4f079639aaa24c3e522c9511e3c28f50a7074e0c03794471f5a01bc0348d8907d63ecaa23d38300d201bc6c48fb11f660fb42ca8faea7074e0c1e983d907ae3f0c7df85951f894e0e0348d9100d24e0ca22c3d51b254e0e0348d8f0b2a4e0c6c654338046006409654318f121d74123542b87963932828c5ab0b9d412e35486a30a4d17ee8288e108bef17ec35185f69d5f3abc825819d1d893abe0cf81991d5d50a60ac908aa84301bc0358fe302a63d6aa0fc6cd1f99507621786408e331c6420e52c1a58210729ecc35708394f466db8d791ab2066c6bb4db7a7a2357c0ce8db6a7a3067c0cc8d5ca70b07cc2e4538380de01a46c983d11b114dfe00a800726fd4dde037806b00d236cc1e88da8a68301bc0348de907a2377a835c3a51cb941662d185c0913312ec27f46f780d601a482c413da0d6226209dc13d02761bda99bd383014d4c1e36583290dc14bf609484e2a57701b403590e582c205c47ee4feb89f63faa856d0ad0466439283ec6c920f948a698182cca43b08741108e2ca26b1b8c43b511b9fea37ec0ac9076a2033ffc0ac90809e2f01b40358069220236740b68f16a20301b4034816102ae35f286ec2bd03e2168c43b86c3244d42ee0b08feaa0fb01bc03584c10a4d41ae4be8203122141a62fc93770bf5245e4c989170406227282ed05d00d601a46f290639b32058c6ec505d80d601a482e8e3b02ba368a82ec06b00d205cc0ad8daea0b305ac82c905d20bf360c0ad8d74a0bb) (ReplayFast.packedGroup 6 0x50e2ab7c129292155b60949436aad71734ab4c05d03ed559e08c814aaacb11fc21b556389961abaab0c475086d557e3fa8560aa270af40f69512aabb22fc2e654fb825253eaaadc47f086955661b691c6aaaf1324a9c55558b56553aaa9c3b3081d55462d585d0aa9f0ecca68554d803e00cc1cb53ad8b564eb2aa5c24b013209ca471c05f11c555261dd85f6989f1acc35c86b5189d551e6058bd308322fcaaa2c0dd01960aeaa62d4c508b5550e1c6954186b610d2a9fc55528e154f60f682ccaa7716c42d589daaa7317e42fa94c7890a0eea868c4bf298d3fce86884fd1fe51fc63c287f0aa6f0d6c21c46e38d321b8aa9ac4752a6752ec21a55319f9621daa97c0a323bd54b6147868caa5700c4010812caa531b3c2db86aea29f1aa4352914eaa4f07cc550514f841e17f21f0c3e707c20f548a7551f8f0e2034169951f0b8d477e15e8125062e477c0d1552580b60e62a91c6cd0d5d0b0e1618016aa4353fc9fa551f86d6048427854018d9e5002a8ed4bb0871546e0f68b0aaa331924151868eaa2f203c79a551582521372a89c315059953bea778a30aa2311d4a8853cb86e64f2aa88c4a9086d543e5ac813f170150dea1b84e2aa1b206c3dd550b83e22aa2a84cbd50dde2f4aa83c1eb06d65242a82c2bd0d861be29d9c5d50b9e0e449d9550380be252aa80c2bd059953fe7e582d4a5134a243495299a5321a4aa7ec6cf0619231626488c4a9f750dca3a54f98db2170aa7bc6cd07661482466c4a50d15112e22588cd0b8d53d62ab86dea9e70c4c37054f180aa02caa77c6ef145d53b618a9490a9d741442fb869128c24832a74c0a30895539e257868aa9cb1bbc5ff54e383e6028c13954e18dde2f8aa47d48f04c1537e02a80aea9bb3f2c16954d99022204c3c687eb29b20b4aa6dc4750b2d536634f84e09ecf3d2c7b3819b1d21535e23a94a4a9ab07c443b54d388ea10d2a68c6cd0be5533e1b0847d086953362038051081d532e93a82cf057a305aa64c6250c1a2ca2a63c57b0abd531621d847508b9340e8f2833299ff340c37886ef19fd340e68086f31a05530e01880210265530601081fc894f129c06f54bf899600d2a5ec7f90ac952ee1b4835b0b9952e635486a30a4152de1c288ce832f06f40cb54b583d6174aa59c83f29631e143f282cf295f1a7c26e54ad8b5652ae36385f2a953133435754a78f0e1fdaa52c4810d1d523e146948ea3eb4e8c8fa926ca9470dc48e354a1874a3ebaa4fc3850ba5527618c8f50a93701bc03489651386354e25283850815278e4f186f10dde35424f1cd531aa927764ee86f10de627a24eec9e30dde2772a4cc4a90b35525e37786f318215256a4594938de21bcc609526ba4d630328f6d1ed0341524690584e2a91f0a64346548d87f217daa45cc110dde303a09ac10f0269514e14c8674a80b1acc35c8bae9d3b03bc74e525380e250123b1c1b30ec540460779452935312049294969a02226a249ac9691269522607a9122a8070194a01538388ca160a965c0ef25954df60dc937c867f0a0c19f537588e24dd28dac2292369409e02190269f9f08ac7e74e5987b24e0a1f1ce5907c520c60da8830a81711c4a05531781d24c5a88fc4bb223d095e141825690a303cc428484d81e22132424c469109121060dd88409077019c41d546983c251a29a0c4612681521e0e0945ea89f0104a2749a78386269a778c1151de152162ff8876a7cb0a749f25373822a4dca83ec297238115262a4907c832307040c851d78c76475a8bfc29522fd520e21b843509860d6c27854818bbe1bf2a3fc08b011a4e8aa3ec0c9019609840198434a8f7120c2859388a8f307cc139547783ae084aa3ac1292879237e0f888de8d03023c04686810c6951ce2a384eaa8e313ac35286de9e6b181479a546f851e0862a36c60503de1d6e123887710161d6aa35c02f003a07f2a34c2e9042d4dfe0eb821684134dfc10454678d5617e290dc3530755413607d80b09d93099c90d46fda6fe1bf2156c1d505593ace7598ec92099519636086b70d7a353aa2cc61528b1518e30a86090c3e34faa30c6cf0b5617caa2ed45d0c0e1884577545d95ea182c65a545ba8b232bc3108aeca8b3188c30f8b2ca8af0dcc1b88ae4a8ab33dc1b98cd6a8a70fa424a5429898615baa10c1c1026d500635792a7276316dc01a537786b24c529a0c355087e1072929c63d281147460ef91d0a15b42b41139456809301241ee85bf06ed410e2dc842d0c81289e8218a27141607c450a4a2783da07bc513504393da27fc0f989ee8ce317dc2f983050d9a053a337c66f01ba19c27e6c28f04293b9e13e80f50d0e463a75ac0570159379e1ed844501d2118c1a98de723263b9a6f3c3db088a0114074853306ea4ec42474d9581060204065897d80420eea389c5df1d69017e035942100be1c4c4be83d707b240e24bec06b00d236bc1ea8db28e27017ca10871312fa0f6403581651fd125f6035806900be5164a2e8d5b00d601a402f897d0b2a36c4a008d9901ca36546d94ddb8aba36aa6cac06900be01ac0368d9d2842177423794551cce366c717834d1b4125f6035806900be25f49bb8dac92fb508402f806b07a6410a02fc71302a6017c389942100d20544a14485f897a136a02fd341078a516ca2a94210e260484036806928c2054ca31897d00be)) (q (ReplayFast.packedGroup 6 0x10bc2b956d1821a052ab67c29d0431536e0e1814ca0c31624a6d856c9df73bec843819f03363e5ca109060ad9b04ac7a846e38d2a1b8a18cc2bd063253eab65c461092107fe02e81fead93083c0fb56c7824e138ab62cb6d0dde2dbab61c47f08655b062d985f48afb15f406056bf86860d3ab5ec4cd0a4d5aee02e9116a3cb47942b056b98bbe176c89f471b80c21c6aab8c2990c7a098a024c43f009151a6a3483c32ae200cc17a8216a5a703fc03481c725a55ade04a829501bd5ad62348357074d4dbe1f9936e821304240d48186ad67098c12f81e70c81521e08a9486a61f06e498754538c7a514ab58c16502b23c6ab57c5ad0c855ab60ac8ff4ad5703b403c56a983e2563ab53c63d08695a9616b832aad47034c011818ead43054c0a88de8ad3f0afc37c569da856174ab4dc387119d5446a889066ad33071c1a2569785325a56a0a8260ad2717bc8a5548984fe522219fc1b3067d409e07390268277018c09d433b835a0cea923c5df248e1c4ab48c4a90cc210d2b47c05b2d1b470c097568b824a49d2b44c04d00fd5a1e2ca86dead0b020cb185683897e06042b05681a3b61a3ab3fc05b072d4a6694c868aacfb190c8bf85fcacf7024c04b85729db30f8c76c56798286149cb0d8524acef050c186567588d615749ec5673ac0e582ab38c29d0d1959be35286a7023d59b607b80aeacd716bc1c085ccac5758ac2ea566982ca05446d049518a7215044a856678bda1aba013c019004e0e5ab32c6cf0bf1598e02d8132abdf16c42e755638da2558aa32d4652bdd5986332964b0d1d09be128826eacbf161c224505ba19e3bf4135911c9bb305ac6ec905b1b0559761289617127b24f4319565b874a349ab2cc78d108e1b6ab2bc4a908b958d65588aad06da2abaa54c381098a13c2a52c6610c85230e36694a8910f221c03b88c2a22f025cb1a50b789365292779d0b7222e3bcc13590c0acab0a8406f50b7a16e099c1368eeca16f3b5413490b69263581c49856538b5e0dfc2e655578d4a555ab28c5f72bc24692b27c6250c1a2cd2b26c28d04c524c62648930aa935784aa4564b851a0a4c3215649851a097ab23c251065d59160288080ac8706f40a448db8b5a236c2e75207a40e0e5a98bc045262d59060ec8264ac7f1bbcb19556b8d56076cab5563d863658ee1908bacac7309448fa538b805e4e2aae5cd0b2b96347ab1bc05d0b9958d61ad8034ac670c941938ac0ac6358c47b08d8f02b23ca2b18d62f1b5e05947f3562f82a2054c6f2562d8d1a1284b0e562b872e16bc2e7560581f25812b14d60f1699589e1b38432ac4b075cb11c30d0612070c0a456218d5215caad6c0c72b594a4e1419292ac3f0a6c10a5293865a4a4ab0ec29f0cf1586e24183bc9caf428472b8e6a861f0c3c18356198d9e581c3574fcf996e183c57b4e279c4e37c47e790a8848b07b4122561783da49b2b0ac30d2c2704643575611962a217c593560f976e0944605560d87a20fac71a560b8da252a2b04c6470cca097ab03c2c72c0d58164d0868ea55b015c9564e27ac0a389ab03c2c90069224e02f8892a2970a7410a506da252452c196906c84b30a2412c46978d2e136ab02c233043a381ab01ce3f2256089c87d56018da2133416486ae89ff12fc2bd84feabff31cc9368be2abfb1ab41844e27a1c63f3c71355fb8da61abaafcc1c5060d4f1e0a293c6abef258402f86ef12c908961128243047e08b470255f58222044c35755b78d6656daaf9d5eb21c608bc713476383aa1d8aaf8c58f028a14aaaf7c6b51a3957b63778c86abd708a41208e06abd357ac29e95e8abd733b429b8c96abd314cc65155e79a4a14d46604ceb99d614f42998ca0884b109422c55e58952167a212d067084a468aaf1c5390a822d82af0c6cd0be9577e64f86f1194533ae675853719294d2671082cc8a43149c9a48520abbb1acc35b8d24abb71acc35c8c56936726cc2b955d9971e07cc60255d783e607c455355d586b20efaae9c5a50c6157463018d4aab9f12bc20755cd8c32186c3098af2ab971064666496180be25828eac57b23a9572641f86daa3ab12fc8ea55ab86e656aaae3c54b288557160f88a9e981330343788c08923704a448d55c38de22f8aae0cb9703e6303aadfc80f0b9156f666186f1197d56e6adc8d3aab77152c9e055b98de234daadbc6bd0d7e30faadac7c50fb156ce36394f4ab6356445e5558b8b4a07cc15e958aab5f155ca2155ad8196164aad5c371191956a61b7861d123d45ee251840e893312ac24c80de8ff31fe48bd55a78d3e54f2ac7d58f059953760f994dd27e94a4e0849292ab4b18c43fc8562ab471a1c92c46e38dc6170aad0c6cd0d5e4ec62da93b0ab3f0df4278559d8c362aa2acdc2a304dd56661d98406ab2f4a0424755958f561c32914c2bd063248a2aafd55f0f054c0e98182d2aa1707cca85559399e2564615e831729f5563e7e593f4a74b4e9422347f1859e1fc428046a18d421382ac6c0c1100215faac5c6f9101223caac4c2bd062e04a4167552783e2549aac3c2bd0d8a20a23e0c7c11021542ea858b4eab0b0dc466355838b4a18caac0d2e905a955fe0f98872aafb0c6c5ce557b840651b2253c2030bc5125e24b84a6aaf31fe431852d980de4b62abbc60310ed55d60f99500aae704fc0bb5571a6c20f0aa1cc2bd097a) (q (ReplayFast.packedGroup 6 0x29c052824d049e019c40381231c6e157471e424f9cb6157472a424d882a398c2378e54824709dc12781231c46157470f412384be00bca0a82f70295005e072950f1e3e590c0c281670322010408880891b9e371c6e08dc9035e019c1ab81cd0e8e1d143a1870f280e029413b8123002e073c126825f1b79048eb218105024648846e18a1f067228c21d1cf1f0aa647e42cc96f902d236ba0c8c165030b0394a878f1f022206442cd859f0aa2154ca3d88e70dfe00e452b81cd0e8a1c3c053859b0b3e51ec01c8a5701ca07343a2870f014a01dc0c2848b1f5a0e8c4fd4a57835206acb8196432df63c9a0c2c43d00c2166c2cf947b01ca02240e687450e861ccc40382772d4a590c94b9703005e04140c2825f030e093c7c2855b0e311bfea8781110322167c2a8855311ce166ca3d86fe91cf4a3c52e471988fe265a0c8d50f1e3e04440c888e7150a295c0d481af0e32590c7a34a5781ca543c088819111ce00e454285990aa205bc78f8a5526ee13940ac8061011207343a387450e861c1c3878079014e02945b2964328524ffc52b8dcd1f323ee41a684151f1a0a944034dcd8af6297a5b2cf2b1e46417c237834d100e0a9478d4a8582b2165465281711e51239e7348f1f0b3236442a884e526ee29546c484fd1aea590c6bb942927fe3bec52b419181ca543c78f811111ce590c0c885530b2a2a1438c81cd16ca1d0c6ba8d910ffa11bc27e85830dde29fa5b2ca8507b2590caa04a85ac860f149bb8f3891cf3c7c1e2937701ca543c08888e7035207343a187fd150a36246e6859928523ec42a991851f5611ac5b24dcd8b2a05c47d74a8581ca0444a878f1f11ce06a40e687430ffa2a146e68e698b2a32947e94dcd8b3250a46c88553230a11bc5b28d8a950b2a1407281112a1e3c7c47381a9039a1d0c3fe87450e6639a42cc94290aa646140ac8fd5038637340a48105030d3f560d48f2b1e4a11bc5b24e699e3e165423c81c7279e164a542c0e50222543c78f88e7035207343a28733150a39a27e9cd8f1f8b05746ba4e69a83e042c0c3855b230a37342ca8e6920592a1603380e50222543c78f88e7035207343a287330e860f149bb8089194a50a48c292871b9a29dc0c483a3100e0ce45424dcd9b9a0f646c88efb8aba362a6e6cfc50aba3eea652cf1f0b2a071427684c702912d962ae8a830dde1602473c3c526ee373238cc1af03563caa088cca51e3e543c088819b033e0d1cb8042b3a82a474a088c19b2a1e026408882b300b613a42cc9421025a0434473815d02b63bea0c8c599032213b2159d50f1e3e066c0cf970102230d3408885990a8a543c38c8b650aa613a41e293771fa6590c0cf928705663ce679c8d88856706b4072808900ce59546ba8d911b26360423784fd04fa201c7ea877722fe35fc1348b7f0c3e0acab2ac3d92a83056479652879b0a3e741ec8fa09fab019c0d680c1100205646c88d7d09fa0b7c2bf92410ab64a1a7e9c19b033e37366bb8f3f07b23d22088cb65078a1c640cf819b2a1e16540888f1f09da4ddc0c88f3f1aee0f5c7a24111a8421c645b2950f0336016c2ca81111fa604b49c585cf1b9a16ac8c44dcd821a37327e9c05b078a3cde1cc803102590446273805b0e322d94a87819b069a017c1be84ab025a16541e2802f005204340888fd31b9b3cdc0ac815d1b993f4e23c91af23124c5435785b30b1e17942f482652ca93cde6cb8fd507ae3f4a65cc3f326ed2d965b28ca589d2166402d950f2842066c096810d194a05c40ae8d96994b37340ac8fd496cb1c640cf819b2a1e0dac78f954109da15442a985951e6e12a41c6844f0ada56f43798c9f16ca31945e38cad194a5bfc35b9275057e07cca6e84bf0f0647d465c86f9049616843234f379f0e1bbc79b5705818e036c25b5541aa1e067c0cd84e50b3206446bb81711e891e9623a95408e33543c2cf85510a8a154c27487a50e313e1e5b380a319191bfe6c486ff1b191c660cf859f0b3651ec0cd80e501123e1cb8181c12c86064c2ad856b03925c04b52834d068e36246c68d8b1b023614033846306ae110413e8718adf70f4c7914f87833e066c5e48c6716ce5bfcb809275069a1e0c3ca93a304d25bea3d2d50f033e167c27484e50aa615142a8859b28f6066c3778f871aee05bc3d24f87833e02640e096430326063c2b5801d0062046c22c83991e6e5c146c48d8d1aea362c7c38441275a333c1d28cd8ae0b067cb52d04707a63ce60ac8f229e6f2da40518c8e8f4b067c0cd80e50132022479f8f431e72019c231834d068e3cdc760827d035a03043d296a506795bce00e96f2ae073cfc7a183d31aed0cc61628330ae035bfc82f96431e715bfe189816f20be590c6bb56fd8382063ab7dcf372c865ac2b7cc1c502995bde0b3905ead635ac4b348d80adeb2c040518aa4a0bf05ac82f550f80a25bb407f859f0aa2020290bc27f242e52227c3d50f014630bc09f8cce9f0b3e1c2208f84ade700c41cc56f182a2056c73f56ef80fa167ab76c05100fa01fc201859e8f631ec438a536b81fe4daab75c04f0b9a07f2b74c1df052a084ab73d4772dcb013cb71c0c92331590e08a9642adc305340a580c7003a01fab6fc47d06c20f0ab6ec5db1dca1d6440e8626adb74e3c1d496d98022005492256d7847635f2b6ac35b2ab5197e239865eada7) (ReplayFast.packedGroup 6 0x67494e8d9084a7025c731835708d200b400d83a9078a0f2c12a8e50813b1b1c2eb8097005a006c04a809308de13f404e8dc91c3e0cb41418253075e0eb41a983c51c9609568e5839a84a7024c04b8dc9012a387c0488d6d0f6a4954399928327c637dc41c92f0813b175c048809310761ed43998253013a3574196810b1061094e41d87b9100246ac27e846f036e02540498dbd021615743b489bb066e161204ec5d71076493c23781b700ce0344067808701260a0c04e87b701ce03a46df8dcb113e4da42fb413b8bae025c0488087012a024c6b48e431b86386409d8da5013a391a09dc0971c8602446b486c7005a006cad991cb0dbe0e6c2ca8e591c82115c050c443129102760d8810b06ae11a427e855d26fa20eca0787b50e661f144188187083a094c12a809d014204ea70ace1513c122c645889c09c93270445888b70c3a3856a0f8962937702540498dbd1b3e388c41d92c9106122c6a1789e0914735946f6826d1c29224606780cd05da0d120bcc8a302f222444ec80951c3a025c72a862f1cbe270406880cf26722454a0f89732842258c1b78e4882f31b1c370930702f1228e9ff88b111461814301941f1129228e067801b00564ddc45148b1937618142ff88b0937726ec30588a2a84300b400d8973073a106444789aaa83f00b400d84af122a103c75f840aa7ff22a4067801b00564dde10a8e09044607f46fa533781a2033c97a8678a62350c416852c5894a0e1422e85d524ae4b12977c4bf0832561c4108630a5cb0e34a1593bca51f00c426792878ae65bf42b65269884e16242b6524d812a025c99052478dde2f2a8bed17d17c1489e2a585870b2d485e3778c10a3c715745f9517d86e62f4a8b7d2b70be944168828bd8a2bb1bbc67a510d8d3a0b32882c1ef168943a691385c0a0bf09ec1035013881a103c8098453270d41262d19504a08b03a4b5a8441266d40f60958a5c94e729cc0948a2ea05b12cc34950198cd21a32809c0fb01ee103a806c0f5242d3f5636783109fa73e6420c917d0d3652f27ccc4192b493e3615f8f8584a20cca7a7c5b30c85129e36184a69e8f5b3ca37868c9e8b43ec80a82df2265091693b82449e7307c418a82bd10e53cce28591a49e4f15cca10856c9e47007c9884f1b80a602ca77dc38d09d53b0eb39803485c3080c16282e08bf73b0c2fd8dfe9d873b0c113822121853b0e859823321d13afe1ce855107313ab60d881b520793aa6284897a8097012cb364ea580aa4f6a091c4c1277e048c2754e699e3e1514730c05b09d539168e284bb23c538b619b82c5065d0b8e25f82e28177121c05d4da98b66529237fcda90dfe067482242af84da039c92e877b055d385e08781130add376e26094729b9b12a422a4dc78cc24de26d4c19f0dfd368e0cf81991d4934f635295fc96cb11c4a404b5581c601e25a0c1ad01e61c82542c29904c1295e23b83c091cf0894713485986de170242bc8572216456c2ef916e90af215c88285d92219215e2ee85db22b91de63bc819d03323b0a3bccead033e41223a2c7451d091d0e3a18e788e97008403f47479d163d140cd8f608e8b3d6c0cd8f3e8e873ccc0cd8f4e8e233a0c73c8e8508e207441a983c9248d1bfe75f81991d5113661e484d914a50e8e7b28e8f03363d2219cc3a306722cb459d85ff1665181e5968abf03e62a9a245c1ed03de2ff21d1c3a309162cac3038b288deb1bd45d281ed16a91bd60f881ef1681122e300861316610e8e307861b0c4234f219cc3391a86182c69f43398c0a185c6a542f18c3a350a088c2271dc102ee14f8674802f543c00b84e902ce02ec37a82f681cb0bc4072815d02b638ea072c2f11b4605cc6d740bb8176059c00b84e90b32167c088950f00860394135805b069a04b4017964905e20e8a072c0e510ae2164052933b0e221d240e681ad035636940b890188177059c00b84e90222543c19c848b0dea0bdc05d8233046a36ca37ac01700b60aca245c0e52a1e005c274816700b604440d581cd0e8a1c3c97282b305ed0ce619c817102b2403219cc3391b410e8e70b815b1b3d0bde17b81712d5902ee07292e50ef21c4405d924c8673057471642f79bf605746cd42f182e205bc0ac901285674e2c096424d8432085417a91fe83231bbc3798a94830b57d40964167802e048e086805b02590426a0a825e802f543c0c28169002e167c2cc8ca52c61005e0c2816701ca543c088804102a206441d18f1f0112005c2ca947b0246590cb7c9297005e09340d481cd0e8a1d2c3a187330e1e1e9c08480a70ab610f438c82b31c72110471b42b385ae022417782f305e23984722841505650bc604484411caa390c23182b3a5f20acc403833d0dde21f2159c277050e097c701424d9b8e37046e5806708c60bbc1798dc31b7606b414386f48247059c6d68dd9024606b41a38da48247010407281cd0e8a1ccc38780a7087a11046d5847f132e156c2b5898f1b2d005e2728551030a059c072950f022201040a881911e3e02242cd9377002e36c46d48dd9035e019c23781cd0e8a1d0c399870f100e0294091824d1b2d093e0df936c849b0d34b34827d04d236946cf926905e20aca091cdb102f604249ff8dda802f154478f859b26ee13940c2816701ca543c088804103220224b2193ff002e06a40e687450e861ccc387810925de))))) (q (q (q (ReplayFast.packedGroup 6 0x3764472802b03ee0d3409d4855810e14b478f93c112a11d1601680870e8a21bc3f988690c4a2152437c029003604b240cc55127811d163a28086805b021c40c802d0e8b21d430d8854805b021c36b8819111e021c04a802d1b5226d2016c0930122006c014813311d61d1c40c888f003600a4099809111d621e443780870daa00b448a8ebf112a12bc44d93f10e89226e04880931ebe3d0c0cd8e88912b024c4ae85591292597c20c895490df021c36a8093078a18642ac89b7122a597c4b58419134520660488093003600a409988eb111e021c36a802d064a225440c83c50c4a183443787470ab224544bf88cf1151225636b80869033021c40c860f0bae0244049801b005204cc47580d1019e00b401588550e8e225410a87430bba14542a583c290f3025c0488093245e3d0240cc01b005204cc475808701862064191919910de006c01588790f96260243cc0870646024400d802b012621e43a18223045e07dc6bd48198b7a223c33d80870c4e206491a86d90122024c00d8029026623ac43788e511961d0c44d8879819e00ac496821490df21e4437892d919e541c828488f810e1bcc4474897870e4eac8f544078786101a447c9e7010d221e1c38dda8fe715449e14745810e25ac30d88968abf1064abc855e88af08bc1208f788277006c061807f08ae221c1d0813a88af02440498d771af2115c9128d588a871b1ca7943a184d609a47b54087810e034401683a127da0eecad983c28743150c48a897311ae02543a28da913b2021c04b809113d6220405183a113561064774825112810e8648a89731102028c1d080d1012e024401680950126223cb2f857113120eec4cd8577095e1af44a082511dd63ba421f85331c891d1604380d1005a006c015802913b622dc3a287f3095e4a6248cc6a70d5617ca47ec0390c562d5440ec81d0e151136051844c913f12fca824087913e021a458cebd1e61228e75c903f033a3d3244fd30703b9224611782410476429a43dc46911f9021e4a088b70fe6276404382430476090446b826f0ede1e1c93689009077585c974826e8fe7025492689c10c0a185c4e78da913c11f1e2ee8e5e810f077498380868ecf067475d40878f8e273c043924d13b200ac06782150186006c04a894111ae09448cc87668f8f1f1c04347cb83ee41423e3d051003600ac0fb47679c3a1774701474590f627822a1c9e10de227aa28aceaf0e89115e048809507ff228c1ff8d6104ce359a1ffc26904d637ba129c5950d2505e687585dd225d059e35394668277024404a8e7b1cee099c73e40bb9cee16fc74140879d4e077404380bb260e273a05dc1dd0176180c2ff93071c2902ee98389c0813b407c6f5409b9c0618bc7094087819e033404d80870d9e0d12043c0870176026c448809c817703440679068810f059c09d80870272026c0bc80cf019a02ec354852b068a4c1c2d98097135627644cd84fd1cc6106448a8972817717e404d88910175059e04d8097012615cc35286a90bf2224404e80bba83e1b844e088b70c3a258a04ec6e11161021e04d85d702f2025c048802d0036024c043809d1ab636ac09d855b111e15cc35286a90be6059c6d3839b073a507c79d80ba82cf0d5c23483cb08864b041d4413b813a05e406880cd005a006c2c982530d9a059c09d854b0b2a0e6c72c8962827727041ff813a82cf13042a28526813b026c0bc8091005a006c04e84f50a2a1434a12825313820ffc09d84d509d64efc1cc9295078a115c6b781671bc9115e04b85430fe61eccb5a8e3702e637821ffc91513c218548bd8962827726244e08179005a006c1ce8973081a0dcc4b183d51c9d027606880cd012e00a4049814f0b260bfcb109664810f026c04b80950126021c6de8e1f1b3e388c2ae83fe810f026c04b8091012602741ff80871ada35742ae8d70810f026c0bc80cd012e00a4049813b1b92398c23781b5028e175c06880cf012e021c16b86cf05de0bfc71b85f7263e382c1168281247e039c07493471c5504ee04d813b07ff03340148147012e024c36782ef05fe599435485750dc226aa09dc5d702f20334014809302761eec91183ff028d04ee1ab84690bae0334014813a87ff0b5c17f82ad1b761574707413ba65e0eba04ec5d702f2025c048802d0036024c6cb8d5b1b6236ac2ae846f036a0d5c04e841d0f8e1f249278735075e0ea44c784f7078a0f2c6ba8daf1b4e0286274839a813b36c404b8dab0126365c2ae809d123226aa04ec6c7012e36ac0488d5b005a006c21e84431b4e0e648fe839c8137175c0bc8067012e0244043802d003602540498e49260e4d4c09d80a11fa202746cb8d5b1b3e36c46d5855d050611bc1ab84571b5a026c4248423083a36d4316843d08864cdc6d383ff0731026e141855d065a1f2c3e487cd0ece1cd439088310312026c009825688af019c074925084ab493c1d440a1a60e4d4c09d8253111e095422b8095012e387c0488d650d8e00b400d95b30dbe0e6c2ca80a11c35115e129888f0d8e025c048802d0036024c1968d5d1b9256cc36f839b0b2a3714050c4571cb202822c2c7bd16810956129888f0d8e00b400d95b30dbe0e6c2ca8e591259094e06880cd27da164a04ec6c7260e4d4c09d85d7012200a404a8093013a35c46e78e23065a0a0c12987b524aa1ccc94193e31bfa) (ReplayFast.packedGroup 6 0x3a4473c807b2295384607a83c70fb625043438e8e9c1f069c0d581a91ce239cc28681150291380e17f8e789bef07140a44dbf878e3a0c0288dbe9bdf17747474deb83ae39dc0f0807a8a3339ec73b8e7d04ce37ba0f0c01f0066078c0f08deb03be39ec0f580cb01fe03f473e82670a320fdc74785d1017637be11a8aa28a3300cc1dd85190b3937ae1fe850f0776032c03f4db788de36dc7464de580f608526edc0ef00f1373e6e783a89bb303d434384949b9f54343134dcb878a0f448d28e849b930d5c1aa8e851d060fdc0424dc380ca1c8492287cd002a108a429c08d10a5369607f8da5078a4b726d2cdb11d1e19fc1448dc51b8636926e2c2291d1d370e2ef8471249e49741d480150e2536fe1e280808f4b113c3d24dbd81e206bc6cf4dbb805a3a3a6dbc46908c63a1c744809725a536c60788e749b5b39d40d585691ce135c605a85db0452232c3ac87a91b5a18b43178e871ae246e26d6c67f045200b413d932308ce11cc7448e8d1b5a001c0ea8e7b052e4b4c6ac80790e121dfc15a4dad8cfe176c114827b040e49746d2c77b0569367e33f85db045209ec6cf808d001e39ec10382970eb2098c3d4862d0cb5367e13d92451c5e075473b907d1cf524b62ed8003125935c673a81a9035e35c26cbc47d00de19fc2ed822904f64f8473d81d5119646d43ac923504ce1ea43818e770cb618b4a67844f1d064dec95e8d589aef06ec0d98d719d1a15ac7394d6990061f7a432c1af1ce9000e001800f10c9359e08c96189acb06dc738851b2c853576a438e7299273a3c5a2c46300ce0f445a29489047e08a411a8e7f1cf239dc91c8e751d0206b4649939500223b9a649cb45291208d473b823f1cfe39d41148e7924723a040d680f504fe118c03387bb249e200c3db9375011a18b4615d1d11cf52d161e8868301ea118c9a587809683070c0a6850d1d160f547474a6d88c611c47448e91233a256c256930c94cf4dcc52ace73141f06a473a49e79d1e276e11192db1ced2736145846707760ef427a851b0bae3a3437581bb0cba4e0c400882a9383177c1a98471075d26ee9dd92728dff1bfca16450f8a1e141c35745198a2614648ff49b7936e3794843815f1fcd26de831816102ea3f824dac16102da05c478949a3803e266e0639198931f263c13582671d35263e74b82691fdd263628f86ae9313581c9e24981828a1b44292496b92d6283c0948a0a92d704940938b448abf12fc2af496992d23ed42218e8892d3111421f8e8692c70cb412d495d81de3a4c4a04955890a5a4c2f780330785254623183cf0929252e01083bc929310fc4a0862f128f1f643e2841e928310fcb65492d851208bc38b492b8d8e241e33096c091d723ac86790fb044238fa475c8eb045e088c6f848eba15208ec70348e5a8de5ba46d44237846e42cc1218dea846f08dc11c8e10918329b40948a28822304444608d670452358a460c22f04823b6a088cef5022235ca454c2252be6580a448c969202e37a238cc129024e28c22fdd56b03f116fe2df906f045e374a2dfc23b044637520eed00303ba364c1138f7e88af046c0c741dd88ae08a46be4027804e5a1c0ee409d8bf62394448809c89b303fcb44402791d6077423c80270d4a1a8c36386cb0d92263446488a9096a12a42ca939b038a071c0e0858b09b2191c38c8433006200849ed8eab00fe16fc28a813b00fe57a449688c107c6511226cc1dd0b2a1b941a684d88b7f2504b1844d983ba1a8c46484a912561b2c3639175131a009c9cd81c1038e07142ca84b511521b24475868d0c7a241c26c81eb274e16fcb4289419282299c29e8a54928314dc2998a528b7f04ec28a8ec1072a25040b481270ef2055c1e48fe90b7e324a4a0d4410e86057427d82df1eba39d47ac8443185513664c681dd004e1a8c464939b0382241c254892b0b2a071436388a911d6470426c492d82da36da26cd3a7072a13647fa8f7502a241da26cc4d902ba05a478a492ba7b6007c12f44d9a0e641d47a688a309b1241e09888eba396154c0ee898d004e1a8c464939b0b1612a435284eb230a190446d8f232c1123962fd82350476088c70248c9ac96199434648c182763b044608337184214cc60f48c198ba14cc62d41dd8b3e4fb434586630d2607742c995ad038a154c1a68131010605520eec68b0cc61a4c013858b260e07748ed416b826205560b58dd92dee35e40aa8d98915327344e485190dbd226e1ee915e912b03f4041487991920e52433c01f00660e6a013c0270d26219c2a980d290cf219c189886e90cf01ac0348f1d1bb2009c44740d3869a1b92013d3ed01ae034c43385930b2a017c4a78027134a252c03580691e3a21d62999630804f219c2ca86df0d4a12a4013943309d9219e02f84a9128e21d400c93db12ca03540699307121624ac1a288c110ce0cdc0518f0090eb4fb42bb88750dbe472c296805f2a06253c43c8895091212a40138947267e4fcc8e287e90fa2111c20996a30ae1225643a86e1111f0d3434948758aee4fb443a805f10f325944a7857b12a521d635296a30add21be78e86f690d31304a91485587e617323a3c6b924511d1625d853109b9021e25e812709b900b601680870dde241a09dceb30e8d00b600d80c3005a024c44780290e8a04b442a8091024a1d1c2a8807f010e0c940668f1f0292)) (q (ReplayFast.packedGroup 6 0x6f47399409135218b473d81d512c51a1613f8d96867b379406380d9067a39d43cf8d591e2205141798e7f2332007c10a85d7018e46640288e8301060f1402781731d164dac80b8e891d0a3a3c231835301761a146e7479f867a39d406c81e3210e05bc7488e7f05e6086483485ed1d510cf68ba8f11225e3a446f280c71d1e0cf474285d91346457a19ece8f1e2239d48978e911ce2018c06c8deb042a1eb436785e91cfa19fcb788e9104fe39d407882d71bca069c06d82ed05d23a049b086af109a1ddc3cf938d067a3a1c3758e8d0a26159c70f83bb23160fdc22e5175a25e3a440f18d58a25f39c46f280c701b244bc10a82132d26175c7428ebb22bf3a3c73891990f5a020c73a804f00a239f41e2815d1d0602ec745936b06a63a2434384631b9d44be063801f233239d478e8d58a02f036c06383fd12fb25f403f4f11818e03647884de59bca39c406380d9225e35648cc801f009e084c73b82f3202e39fa897cde51ce239d406c816f1cfe44bc17994769bcb457c6f28ebaa2bf031c06c8213003e075c8cc912f1ab137966f280c7041e04e474787ad1cfa08d49248e769bcb031c06c8de4a25f39dc11d8e8ea1d73a2c06380d9210e356473a919902ba05cc00f8e711cfe43ac73c82f3042543ae74590871ab239d40ae8e71037a39cc04580c72332013c73b8051034e0a1c0e88e8f0176088c8759245039627fcaa88a00a1d7421c6ac80c71d1e020c2bb85dd1d0a0fec2ce50879d163ae60b88e7483c73a3c73a816f02e239fc74590a70c9203648438e791d7239c41798213043241a40f1851129a1429e238847308ce11b47428e8d1d123a1c1fc8f32a10f08bc14481a71d7239c473a80eb125a0f141ec83e507d63a1474193511d113d0627e83ac9def004473d83af0bae506a6cbc67f056935c616b821281db01bc01680df27c209dc14d82911cf639e473e808d03aa3d0410380ed1dee1d646b887a907d64c8c744862f1b2e3a1a077c45f08ee3a241f580ef092941d68cc8d589d7b077c73d84f5006600ac01282851d223af48ce8e8d09fa3a142f79073890a0f0a75ec2791d7a39f2837c1c3029d38560168e151d023bfc73d807b1ab25ba479dc2ff05da39c40af8e7e80f7077cb74807b0f59385613e828b1c293bfe13c82851c2b39f4748810108f64ada104c3d9045e177410447b988fe3a323d6c0fd051e08548cc86cf1ce239d43a68e8f004200dc0278051017641bc1768e8120e63a0c7478e8907ba39d4079806301fa020c79d83fd1d0a118c1a98e150f6a1ee492787ad1002388c1bb8e7b087a25a477f955b08723a342ad84fd0afd41ce73a936b1c9d41be73896f11ce901ee03e8101051e3a3c1798e7f00f60854837804f1cee02ecaa88239156e4c1c1928b2ca0df04048cc5069842600bc0a550639bb608ec1218e771cfe0bcc906505588c600f41f58ddb0e161f8407786850929134e03682fd0d5e4a9c08c917709a540fe2308355083d407e33e8e8ea02f08e4747501186ae0ea2801c3fb0e96461a7f0c2df25861d643de84fb24353f461fd8e889f6b39dc05d96dc9ef30f141f283bd06b23a0a7a0c02d0bba176c74292fb1d21041e2eb81071d120a5473d828f1cfa0a74748806304ee504c4018f410cba3d0e33f8e8e9e831bac74685951e77393c73a4107852a39ec046828f1cfa0a74748806304ee037406c80f508ce1a0c390928b0f521ccc32d865d0c5e1bac7438e8d0b26156c2b58e73020e3cc6196818a939b3a44341846701ea175c13b80dd09ea0ecc4e68e7100c606dc7758e79052a17a473d94131006196c32e862f0dd63a1c746858727bd3bae0db806305be00343db924124ba004c106400d801a003c82a49cd876e27323a7c4f50bae0f141d98e8500ce1d3a773c277051e0a4473c8e8103aa0b7c707c20d0e4e1da212cc46d04b11d360d581ad0e0b39c417f8e8083eb02342f78e8500ce3a3c07080cb018e032406181f51ab203fc7218e891cea39f4231868704f2099c11a9259056206bc3c08e8d0fc2383c4a88e8a83eb074c0f585ef1d0a3a3c2eb80e1019600f41ec823b00f24e0438187050e123a1c3b08ee70e9a1dfc73e827904ce4e740fa82b10c5a02ec343835b1d12113c21a4ee782023a24773846308ce3a142f78e909dcf39d40808e8901c2031c01e85d7011a3b9c74292cb09ea3bac14182851d023a442f385ed1e263c760ac8e709e270bfc0a78f01822e584a775c06102b2201c73881a9035a39cc74082ff13a53b9e73a81011d120384065803d00c202342f78e911d1e0a141f58159100e376c73881af1d36175c0f587030e121c2c91a881b0fc23b9c73c85ef1d223a3c11d83eb0cfa189c80880bb27123a2a773c1d3050208841034edb82b2356275ec0fd1d77356475cc1591ce93ace0ac8eaf828e39c2755c29b005e046c75586af2c161b3410d4eab805e0a6c2f382149d4f0f647474e9b8a363a32749c465231d398e74480ff07f2397e73a8d5902e23a2a6b4d1791ad2119c7444d6984fe0f148bc8e890d0612546b4865a9cb315cc2c94e519cea0ff4727c15d1d15392631682609c8f176c7474e45912a39f2721c06901fa037a720c3d307ae3a242ca8e8a9c5706b413e88069c47023414187b69c3f4d848c14e1d86c2460a70dc2431d1d386695393dc9c2b0ea49ca85d70bba) (q (ReplayFast.packedGroup 6 0xd1413082c91cea0d2c31d961506065bc47384eff9dfe0a0473c50eb84ee004c17783449d270d2c73e497f890218e4a044969802605224a3c46709123a1c4b4897f0c5e0d544a34dcb835e3a4a077c5db051208bc10387590fc203ba0efc02f00263abc23385910b6e175c324803300c6405c8758e79051e077c2f8897b1cf63a3c04682850cfa1c7c40388030fae196c316862f1d0e11f49ef8435099210f46e58490a1d7405c015801321d602340478e7b1d0e0a3423e914f9c863aea875c28900c6119c2c881cf0f6e4974106906985ba0b7c73f901f86963a0280bc1ab1ce93cce163914f2a51383e14484fd0bbe383a701c06300ca380c7384e4f88ce11c42368e891d0a3a1c04b88349bcb0a0c73d4d97844e5aaa4edce8513b6176474749db9d0a0d4c23183c50752493c3ed901f10a126a67418e8506a6118c0338097078a1644009847f13523a4473a89db00d203f472192b7257e0a4473c8e7b1d02177c0d682551c45276e244840a935311fc24480130526390c20549a39bb23a3a4bfc59109123a1c4b4897d88c2123a38bc48500260a4c6dd8e42867b0a4c93141e381fe020a05cc01304ee09fc7218e7c8093488c15640138026356402483c512fd004e02480131d120fac747404980263a2402484651d1a02e46cb8d588173004c744804908c23a1c2328e8d13b63a1405c8e8b07fa3cca05cc0131d1201242328e8d038a268c738404980263a242c880491cea078c6ac87171d02070c73880b900263a242c889db1d0a0cf473c81a7018e057474583fd25ba225473b8e2f1cf91c5e0098e890b2201240f18d591cea276c74280db018e1c5c73889a907fa14444be49a9838a43ac7464717867a39e40098e890b220a1c4ed8e851dd613d480b8e4e8173004c744859113b63a1419e8e7901b6023c04580b91d0e39cc1b081bd037e07047388e811d1a3bac27a84f907760ff474541e39cea078c0458e73037a3c720f1c0131d121644024833d1cf2069c747822f03c61c5a2c8c0f31ce901262eb89db1d0a0cf473c80db01b241a46ac917507ee3a3c74185db1d2237944ed8e8500263a2419e8e7900ca069c02496df09ea26a4060880710021f5c247843d2316156c2c8857f1d1926a64ed8e8506c20cf473c828705023a0473d81bf038e26a2024c0131d120cf473c8065034e0364743896906aa123c3ed87d90fae1ebc3e288070092107c1408e770c5a4e8473d517593b63a1406d80c70e960ef2834c5d713b63a1419e8e79034e036c8ba9069077a229c1ac8e871d06023c01f915f0e3545d619e81e31cf141a62eb908713b63a1419e8e79034e036c06c83f51d1e3a0c1178ea9007e3a4438d8de5811a023c73d8e870c7a19e24edc33d1cf2276c73881c31d020a1c0098e891cea03cc8348d5907a6118c6f286fd22bf08bc7475069a0d225fa897c3c7266541a60098e8908c6276c73881bd1ce6022c0d3833d1cf2019473a80f303863a0414387b7249e071474680db01b20f14749867b1e223a2c27b83ad2816175c33b8e9093b7004c7448463067a39e403281a713463a2c73a80f313b613f474681c703823a04739828701161edc92781591ab225fc788c3c508063a3c9808e8293b7004c7448e7501e6118c19e8e7900ca069c06381591ab2276c74081bf1ce6022c6f28f110f6e493c1d683c501053c466f280131d1239d423180f302b235644d18e8b067a39e406d8289050209ec7488e7b1cfa3c441e28403075a3a0c92787db091e12544b4867b28a53c4673a8159112a35626f2c33d1bde39e24edc0131d1239d423180f3067a39e41438def1dd5268e0ae8e7480270cf473c80131ab23a3c6f28e7d13b639d47888e8b1346057473849a39bca39f40098d5913463a3c19e8e79018e070c96d8e811cee466414381d1004241a41034f119bca39f40098d59080a22524d1c7590f7a3c4474780131ab20cf473c83c5080a0fec2008e8b1d0a3a0c2ee921b09ee13ec4d18e8c9bcb3a3c0098d591cea0cf473c81a7045209ec0788f11078a10141fd84011d163a1474185dd06a65b6c6f2846f0eb23a343de81c5075613ec73850698bae17748c38e849e23004c4bf8d5893470714738497f818e020a009ce8f00261d860758e7480271d8419e8e79045e069c0098e850bba0f64b6d81e3850e268c7404013867a39e41178d971d1a1d840d3897f1d0e023c78881e3210e3a444d18e81280649740098e710a2239d4a63816f00624d8c73f4013850e0b7c91f82050bae004c95793fc92ff25fc788c3f9210d3aa61178289125925fe1b0833d1cf208bc06d80d9114e46948d785d712fe3a0c01f83e500f21c0c91a88cb1cf6387c8dc84c92d29387e2d9863d0be925fe8d288a7089e533c78f85b310f11d8619e8e79045e036c0638e1f1d22365c746846f08d63a1474383610ec20f141f288a71d06113cb4884b68ec3387c74880b71b2e3a342378e850ec21c0c2358e8706c201e48438037007e0fe474191a5089e25fa70fc473214e3a340e293ee9bcb02fc19e8e790bba11bc1058e8d038a071c73882df1d011d8691a80bf067a39e43b085d71196081c73d81cf12c603640e28e8d08d6373e743879f8c7a09823b0c76113463a043cf8e8d1b2f07144b149a38386258e78e8e748f3f02fc19e8e7901b615dc2358e87114e0d84b6f83f927de) (ReplayFast.packedGroup 6 0x3a142ef8b208a3f457c6ac93451cfe08b4747451d822a39cc507845f05fe39e403281151ce6022c05f871f0e42200c3e682ed1d22147423e84751d0a3a2428f862d26ea3a3a28fc02f04c1125e22f80cb075220cc24b451d822a39cc04580bf08be0bfc73c80650e421f34176802f0842098224bcd59078a01fa210ce871d22117c04580bf00ca1c843e687b7249e1c7c401862d277210842ae8e8d090611e47428e890bbe0d5c32d83a9091a107a210c45f00620074211842106ae0d5421e8e851d060e641fb83f51cbd0bb622f802f090a121c2408e851d1a3a1c2ae835705d902de17f8e7900ca0454739808b017e041401781b3016e07ec38e87350a3a117c242848709021c847428e8d1d0e1f342ae883106ae0cb424b84228a3b1c7439a80b703f6045473981b305fe39e40458119022e02fc014802f0026147c2eb93671d0a3a3c3b1882b1cf6098428e862d0c7a3a34743846f0aba370a415c1b3017e041401881d5065a214c465818b08d21d442ad8e8724aa10ec316825a8ec7004c114822f1cfa390c6ac451d84c218ec31e86af0ae6147228fc0290046004c06f871d0e6a02dc0fd81151ce606cc17f8e790232045c0828031005e1e7c28f87631d0e20ac13091a31cf6156c7984763806202dc28f877d1d0a07ec08a8e73011602fc0d982ff1cf2019408b81190052008c00980df0f3e1c843e683570cf20194009862d0846156c28e86af0c761d8a28ec51d0b25147e05b81fb022a39cc04580bf03660bfc73c80650062045c08c80290046004c06f879f0e421f3438e8735020a00bc746898d1d0e1574418832d1cf6098431d862d0d5e108c1ab8e850a3e41ca4c6ce73105625fe2b7843a90570194316863d0ec71d8c73d479f8f3e3a34237846b1d0a3a1c3e4d07312fe26323cfc77d1d0a118c74484b50ced1df628d90728e3b02dc0fd81151ce606cc17f8e7900ca022c08c8117017e00c401180290026030422f80df0f923a3438e846308c23a14743851b26ce5b7a38ec031022e046405b81151ce606cc04580bf05fe39e403281fb018200a4011801308be037c3e48e8d0efa1d540178e8925aa03fc73e8d59044e0ad433d871d1d0a11a474386770bae232c3cf8e7a8f9311942378e850e3b4d9c73189d483f7008c014801301c2164406f847b1d1102de08a8e7303660bfc73c80bf004600a401780131d2207ec070859101be3a2423b847908ea3a147468e870bbe1bac2ae80b710561f2432f8849092f18b41308e7a816f164474484791d1a11d4743855d016e1c720fdce91022a39cc0d982ff1cf2019404580bf03f617a406087b71002493c4d384f5092e3a144e0940b1d060f14b228ea71ab1125e27a81151ce606cc01880230052004c28d8e8d0dd621049c1855b0aba3a24743935d092e462a4d3c1151ce6022c05f81b305fe39e403285e90e3e200c91189a71d1a391c37582ff1cf202fc01780130cbe18b41308e7b055a0b5c0a649a78bd200c49ac8e852df20bfc73c85df00ca0454739808b017e06cc38f922305ae0ab4106923f1cf607446e28e77047a39f22f4c117022a11cc238846d1d1a3a1474391bf2dbd07ee00981fb0d9a1b3c0a641fb8bae3a4408a8e7303660bfc73c80650116046408b80bf020a00c400e802f0d5e16cc2d582611cf6075419685e904ae096c3178e870eca03044298735031607ec2ad8e77234607bc74686eb18f91d9608b81150062008c014801308be11cc2338471086a3a347448e85092e46fc98a45e9811602fc082876524aa1cd4945818b08e211b42ad8e8523723a1a17fc1151ce6022c08c8117017e269c16b830505fe0bcc3578e811cfe06cc2f48e8500ce37948ba85b31d2247442388e7b065a299c38f87a725f1299e8e88e7b003a008c014801301c2164406f91991d1211d46ac8e871c3618bc56e45e9934e045c08c83050d5e00bc2f482148be317a42f886ae85db39242114281a2ea3a4423885d701163a3c1ec8a670df502fe13b802f050202fc10941f59d1203fc75d40bf98563a441768e8503ea0a0405f81050052004c16b82c91d56175c2f3866b22ea3a3cb05811909a239c42c98e8d261e4df43958e870f7a18f47a08e7b07a23bfc7444eab850209dc6f2c02f042930ae0fa828104ee00bc324918f050209dc017821303ea0a1473d863f05163a0432482ed050209dc01783010be60852176c1f5050230ac7438de51d220a2c1768e809bcb00c401793e50bde18e41648de485db09dc140802f042600a46158e8708fa02e414082ff05da0552615c1f5050209dc017841318560b248c38e8105fe3aac8c7d37904293aae01885ef20e61334755811ea30f0b240fa828100620a2c1418e911cf617bc31d8de5ac1641ca615c28104ee269e017821283eb0a040fa8e91050a30aa0fac28104ee041401781f508f6121424384811d123a147468e87134e086c16b91831bca39c427e930f235a5ad26f2c02f050209dc4d3821b02320c1417f8e812d2e37928c1c3d31b7e35624d3c1f50bae120474384871d1a1214742828104ee0414017801304c239ec1418e81068a269c16b8f3ba6fa39c20fac28104ee008c014802f0026037c1308e7b04f20a0c73e8e811c86356410a81f51cee3cec906517b842a45d62f39666850339e41408e7b04f639f41438e8105123a4413b802f0026)))) (q (q (ReplayFast.packedGroup 6 0x165474447138c763a140608e790bbe01d473887131b6204648348e7c8e2718ec7428471018239e42ef80751ce206c40458063017e1c7c39092230f7a0cec3ab8e7d1b8a1c4c00a813f075d1d5e03a8e71018239e4834833a8e6f0b7c80f433b8c763a1423880751ce206c405f808b00c61c843de871f2446030473c85df247e08346e2801503a239f41d48e77078a01dc8ca8d58823318ec74280751ce204140118029002603842c880df1d1211e423a8e8d26fa3a1a060c02f018204646d88fcd1cf904660bd80c1067600bc39b829505360a3c73d8e811cfa046414047378182379219dc63b1d0a01d40118029005e004c22f847108de3a44746829d0436037c164811f09a21334ad6428180ea39c40458063065a0cec73a40c182f618ec74280751ce2008c01480130e6e0a7406081f588be118c0fa80de818301d431d817b0e6e0a740fd85e71ce206c40458e8500c602fc0828031003a008c014802f002603048d58281261e1da474684f5090e164c268961904251cdeb3789190be61aa408f472785220a5c73e8e7b1b62089c429463b80ea39c400e863b1ab23944040471d80ea39c4011802900264cec0808e81256e0b7c73c465b87fa167231dc07512c5001e1138d97000e08120c1c1831d2117a61178003247d108639382ac85ff0a3c140c02f1ae1096e920811985ae085a05bc7370f4e4d9203ac0bf020a00c408a8117023239cc04580b705fe01d47488293053e0a6414e8e7d1d0239ec73c8db1065a0194140825b1d0a1df474687c91d0e20c4235923084b702dc03a8e91053a39e412d82991cf6075405f801d01920a4c73e83031bde081a181c22720e9096e05b80751d220a7473c8065022a39cc14f8e81053239ec19681d5052639f46d882ff01ba022c05f810500621d4492e92550e661edc12d818b08d218b41814281816e01d4748829d1cf20a6473d81d5052639f46d8829f1d02037408a8e730232045c05f85d726ce3a14747822910561d5c1034075816e0a0473e828d051e39ec73c84210ea201d42eb88cb13ce457c6ac407588421d4405b82811cfa0a3c73c8065022a39cc1468e7b03aa0bfc04580bf0bd24a2c31d8e850e26279c03a8d588c7702dc1408e7d051e39e408a8e7305223a041468e7b065a045c06e8031078646fc7468e8f0dd6176c6404421822a39cc05b82811cfa0a44740828d1cf60cb41478e7903aa0bfc06e80bf020a00c492a873304b6062c316862f0607156c21d8e86850302dc06e8119022e00c401783031cf20a0474285f10786050c10b4281816e0c0c73c829b1b6210846ac863b05460d3c08a8e73022e046405f802f05e60a0410b463b84823a3a210c0b701924d0a181cdc505fe02dc08a8e73011602fc1818e8d08e6391c73a80651b621c7c3bf88531cf60a5c2108e808c7336c42ef8e2f1cee324c6d28e888aeb3aa4747430380620074017830308ce11c423685e91d123a1474385d70a364c549b78e1d078a3a0c6ac8e8f0cfe4dec7da870910364aa4313430380ca36c417f81151ce6022c05f871f0efe0c0c7408e7508433d0c42643039b62367c74742ff822a29520dac013030703b474740b79cea0c0c74281b51d0e060c74880290046004c21080df01c200c417f80b708e6119c72787651d1a3a2473e862d0a3635a498a42ff83063a4417f8e471cf102de08a8e7303520bfc73c81831d22391c17f8e79022a39cc04580bf0052008c009842101be03842ba80b70e3a3a02181c1831d2215d401480230026108406f80e1016e3a0417f8e79022a39cc04580bf0bbe11c473a81a90e3906d600980b71d0206d40a18344836b0c0c74281831d2211b420985750052008c009842101be038405b8e8105fe39e408a8e73023202fc01883c30bae06d472c8e8c8607060c74882ff1cf2177c40141838aea00a401180130842037c07080b71d020bfc73c8065022a39cc0458119022e02fc018897f0c5a18e4743898d06061e7c357863b068a39ec16b814303aa4b0c3a8925d24aa1f143db825b0306196a181c013016e0c0c740498d8026045c08c80b71d0225fc31c8e870bae4d9c4018e848c7318e418186ae92ff15d401480230026108406f80e1016e3a0417f8e790232045c08a80bf0062587433a85d726ce19ec7428e8f10063a1c4bf8435087a12b4b4c8e8905ae118c1e88491256a082a401c5750052008c009842101be038405b8e8105fe39e408a8e73017e11a40da8e8d141e022c91f96db05ae2d020dac08b036a1c769ab923e8cb718b42d9842320e60d5c74245758052108417f8e790a3b1d8c747430386060d12210c0b71d020bfc73c851d0841147e37885808a3b371473e89e71ab208ac24bc34b1cfd108617f8e790a3e147473d81151ce6046424b8e85090611f42428e8d0aea3a1c74881b50aba18bc2108b22892f196c74482ff1cf2147c28e8e7b08be02dc7408065022a39cc04580bf0026125c74884871d1a06d438f922326ae4b0a24bc1d508be045473980bf003a1c4c2ef875910a61ef40da84971d1a0d5c23f8e868cb7147c28e8e7b08be032c05b8e8105fe39e408a8e73017e00a423b92f308f23a147488e8d0bbe06d4429451f819602dc74082ff1cf2045408c859103f63a2423c84750aea147c73985911d1211d474384791d1a157423b8e910bee39e42c88e8908ee) (ReplayFast.packedGroup 6 0x3a1403a8e7100c602fc00e81ab02b21edc6ac815d249e0d1200ac0751ce2007400a8e7d1cea05648de8d58802b18ec74281071cf2177c0068e8d0092046400a80751ce202fc6e290170181012600a81071cf218ec74280751ce202fc0fd804904163a442ef8eeb1d020a4414b8e7d1cf6371464988cb1d121d643de940d13823a1c8c28e828093037400a81071cf20034746863b1d0a01d47388105016a16446d88e891cfa1c74149828d02823a4473d87290bbe0122105c015020e39e403a8e71017e041414f82991d0239ec0db82df259907ee00a81071cf2003474680b71ce601d473880bf020a15ac743808f03f6082c748829f1d0206dc955420b83f602dc739800d1d1a15ac743855b002a041c73c863b1d0a01d473880bf0bbe3baca078e810c5e0a5c73d41fb81ba00540068e8d00ea39c408280b50b2236c47448e7d0e3a0a4c14681411d2239ec39187c5043500560068e8d0c763a1403a8e7109f63a2c38f80751ce2405c03a8e71020e39e400a82dd1cfe07ec740863b1d0a37bc1058dc51d25082e0838e79017e00bc42991d31cf5005631d8e8509ea041c73c800d002a3a320fdc63b1d0a01d473884f5020e39e40068e8d05be00560fd80151d220a042438def017e041c73c80290a3a48fa00ac1fb020e39e40068e8d016e39cc31d8e8500ea39c403180bf0046177c10587b7247e493c92e8dc5041a39f400a81d125c60ea473b8e8907a64b6c6ac420b801a3a3405b8e73004600a4009808f1d0e11fc2b595ad01bd07ee0068e8d016e39cc00980dd03f6023c743856b0b2507ee0fd8e7d0192041c73c80751ce2018c05f801d0f6e49741058e91053239ec18192c2841718ec74280bf0bbe371410541fb820e39e431d8e8500ea39c403180bf05260a347488e7b0bbe023490f82ac820f39d40fd824d052a39ec04680bf051e39f46d880751ce20a6c74081b7003a05640838d590e9e0202126c00d1d1a07ec14a8e7b053a3a4404680bf051e39f46d880751ce2018c14d8e81036e1c843e6821b01ba04140178013258e096a10dc0b71ce618ec742855b0ad6212474341fb83f601d4738824d1d22086c75d424d816e39cc08e811b005e45ea10dc63b1d0a01d401782131d1e1eb45a28e7c83f7003474680751ce2008c01480131d1211e473a80df01fe3b6a08cc0230052004c070859101be11e4744400d805e003473c81fb053635c40068e7903f60a6c03a8e71037218ec74284fd016e39cc08e811b017e0414017930f0e561ef408c9241011a023c0088e7b1d0e0ebc2eb91d1043618fc18086ae823300bc08c41fb801a39e40178e8103f609346d88e7d051e046608c85d704290936740824d0c763a1408280751ce207ec987872b0f7a1c940068e79037213f405b8e730236018c05f802f2482388c0088e7b075e0a542eb828104363a449e286eb133d093631d8e85020a01d473881fb261e1cac3de8725001a39e40dc84fd00c602fc12692411c463bda126c0b71ce604746d88e7d051e09342eb811883f7003473c82ff1cfa36c416b80751ce206e431d8577016e39cc08e802f042e084c8468106801b01d4738800d05be1084740400d84a639f431d8e8503f63a442ef833b00ea39c40dc84fd017e041408c800d248110861298e7d00ea39c416e8496867718ec74280751ce2041414682911cf63a0416f8421261d07ee1298e7d05260a040fd8e74850300bc046808f1b9e39ea0fdc2531cfa0a4c0fd80751ce206e431d8e8509fa02fc08292410e6e5bc2129c0751ce206e431d8e8500c602fc00e8db104a6356473a82811d220cec390815d0f7a0d167458f1101010cee017808d011e39ec74382ed8c7a2a12140cdb100ea39c40dc863b1d0a13f405f85df1b8a0302129cdb100ea39c40dc863b1d0a13f405f8227031737bc060d38f2db20eba05bc63b1d0a01d47388063017e022c0d880c11cf20a0473e82531b62175c05b8e8d09fa11bc39087bd1e820ebc1e2801506a6491474182272c8a356205bc18b1d0200a4140802304a6030403a817b2cde18ec74280b708d23a1c53685f8816f062c74082811cfa02dc00993570116030473c80751ce206c41408e7d1b62094c2eb80bf1b8a48fa0c5c2811cfa030473c80751ce20b7c0c5428186763a4403a8e710052004c14981fb229e0cec74880751ce206c4045863b1d0a018c05f845f0902121c23d87211d0e3a3474487bd06ae13f48c183a684a701d473880c11cf2094c16f8e8105ae39f405b80130689094e73e80b70c763a1403a8e7103163a041298db71d75094e73e818b1d0236c419d8e9100ea39c40d8808b0c763a1405f8105248213f427d8e8d1d16094c993418b816e36c419d8e91018239e403a8e710362022c31d8e8500c602fc0118029005e004c0c5928b107a0a043e284f509fa39ec74682ed04c2037c316863d1d0e0d5c21181f58ab656b20c5c63b1d0a01d473880230052004c0fa40b79b620cec74880c11cf201d40bd966f1ce206c431d8e85020a004c06e829f05323a0473d82df065a02dc140818b08de118c2ad8e8d1d12164c266925e8677030473c80751ce206c4045863b1d0a02fc2ef84710e261d5c73e8db10c720cec6ac82df0e4e3a023abc7130c763a140608e790bbe01d4738828d052239ec74081d51dce0b7c70784fb06763a34745871f8b22)) (q (ReplayFast.packedGroup 6 0x4c0f08e7d0d0e08a4744847b00fa037c7418299053e0f2c73d8e8126d6232c74587591fc21ef4738932f2435078605c8e8500f63a44747802d00d2004c00a825b1d123a1c2c8846307a20d5c1d4924f0fb6123cb7693f0817701ec7488e75053a5b3ca0d914b28221d3473d801f1cee466404680b91d0a019c74780e101fa03fc73e8e8904f2099c11a84632b4502e603d8e91017202ec1268e77040e39e40f0914a840f3a3c03d8e910e2e39f405c80ff1d121a1c103424d81763a3c03d8e910e2e39f405c80ff1d121a1c06494111cf2081e13d8229040e1f7c3bf8294840f02ec747807b1d221c5c73e80b901fe3a243438db1090a39d412683bd20e60f147288851039f3a6c73840bb9d1e01ec74887171cfa02e407f8e890d0e36c40168069001a175c2f78e7904f608a405d877b0f0249743f08207039e074473b804f006a09361ac83611d063a1c1ee8940817701ec74887171cfa3a3c2f78e79045209ec05c80ff1d121a1c14a40b980f63a4438b8e7d090a3a3c0168e7500d2004c06f8277053a0a6414f8e791cf63a0411481d50172175c103925d0ef63b244268e770d0e3f4496e40b99cea01ec748829f1d0206b414c8e7b011a1c5c73e8e8f053a39e4114806504ee36c405c8e890d0e21343bd877724ba201c961846108ca0b7c7438e8d1ce20d843be407b9d1e00b4034800d00f6175c2ed85d91cf23a14a0d8e7b01723a242c884670cfa093473b804f03ae504401a80c906a20d641b080bb1d063a1c1e28948849b3a3c03d85d91d0a176c73c85d7049a03240f08214849b3a3c03d85d70bb23a1405c8e890cfa119c2c885db1cf2506c73d8285005a004c05d83c507ee3a0c24a89470fbe11f43bf92b71cfa08d413382b0817701fc9c8894a817303fc801407b9d1e0a5c05c8e8900fa4dac745807b1cf202ec73b82230e2102ee05c8e89052e3a142388e8f00fa3a0c1e5835307521eec911824d00f639e407f80690026369473e80bb1cf6279c46540bba57e0a34156407b80f60e7c12682971d0a11c474780b91d1201f474183cb06a60ea43de80ff00ce00b473a8013283639ec14280bb0e9a1c846d882b51cf902eea0d8e7b1d1e51bc9bf8e7d1cee08d41338aa480f70a5c74284711d1e02e4744807d1d060f2c1a983a9249e019c324802d1cea01a400680130bee01ec02781d7006a16d42f986710d9e39c490696e9241e06ac73e8e7b1d0236c4711407b8c920a5c2fb824d1d0a11c474780b91d1201f474183cb06a60ea492780ff00ce39d403480131cee554405d807b2dd25adc73e849f1b6219fc11a88af0e9a09fc3db40bb9d1e02e4744807d0176093407f802d0026146415ad2b7051e0ab624f82ba849b02e40f18e8881730a5c7428e8f168a39f444a80b91d160a5c7428e8f168a39f41e8867d0b2239d42018e83041a276c9278e8d0fb626a415a40b9855a0e7c14b8e851d1e0f4433e859108e2019c01689510fb61f8492783a9075a0d5c27b84fb1d0e3a34738824d08fe02e439042ad852e3a147478b451cfa03f41e8867d0b2211c4324802d002617dc95b82ad05fe3a0c2018e8b12a21f6c92783a9075a0d5c27b87b91d0d0bfe14b8e850c9217dc1568e8f005a004c5a28e7d01fa4adc1e8867d0b2239d410689db249e3a343ed847f056b250474342ad9d1e2d147224297852e120c23b859a852f3a3c0168069001a0a5c1568e7d045208d473c8e77009e075c01a835906ca5baa156c2971d1e00b400980fd256e279c73c42979d1e00b400982971cf20ab473e80fd256d0ab614b8e791bd639d41568e8d056a3a040d683011d12119c17f430181fe0fec04142ff9d1e19fc15186491d121a4445788ab20190ad6747867f054619240168e7505364b4c1098e890d221d34701846705690ab6747867f054600b405c86491cea01a40098473035e0ab4740829b01be084c07f8e031d121a4415ac8af20190ab623986eb109a19743e18776852f3a3c01680b91cea0a5c74681af056a3a0417f8e7d1b6219fc156884c85ff0a5c74682b51d021bac73a81af08e63a3c01680b900d2004c07e92bf1cf6232c42987550eb2164440087a91d12197c3178e8725a2387215ac4731d1e00b473a80131b7a39f41488e42852f39d414b81a91b5a39ca14bce8f005a02e414b8e7d1b6219fc14a82ad80ca3a3c0168069001a1dec3bb925d271a081c7728e87039e39dc1b0804f00690a5e747802d00d2004c07e92bf1c8639ec14888cb1d021d54400829705be01d4738429791961d443e280fd001a004c3a98e732406156c2b58e8708da372442542959b620ad2140c27b08c60f442ee8dd90fb6493c92e932884b712041498e4284a700344b4424d9cea06bc0d48d5d1d19086e0278080841b118c1e392fe8417118c6df89a283f73a1473c827b0b22117c6498e91090e3a348c188651bde5b6a0a0c1b903761c1208cd34d00f1041e00680131cea3acc060c16f1cfe0bcc78e40bf835a39d2003c27b001a004c383925d000e4fbc16b8146816f16b42e940b58ec2356203ac00d002605240a384f50a360b5c74686eb10821e8c2ad92031ce501260d79406802b040419e400d806201d4738863b1d0a02dc739800d08be11bc23484631d1a3a1c744856b086639d425181e31db5003673a8049002a3a44140800d1d1a04640838e790c76) (q (ReplayFast.packedGroup 6 0x3a0414c8e9101de175c4e68003078a4692077c0b51cf2391c1cf40bf81da39ec04a80b91d120024742806f000a004c05f80ef077a4f8406f83bb1d020a644e640ef80f6356403080051b6202d473c827b00123a1423e8e87044e120c74694070eee02e4744848522463a42076c0b91d1200dc0048e85000a02d473c827b00f635641138db100c2023442987b70bae1c1c05e8e8306b202fc4ea900d1d2102fe03d8d59000a02d473c822701723a2438380bd1d06002474283c507ea001a05ec03f07be376a05cc03700123a140378005016a39e413d807b1ab2089c6d88061002611dc05c8e8f005a037c14c8e7b011a02f43db88530e0e175c9bd91891d0502f605c80091d0a01bc23b80131d1e00b406f829f1d0206ec0d98e8d1aca39ca05cce8f01723a1c74880091d0a11dc01b8005016a39e413d807b1ab2089c6d88061002603b405e938d0eee1a1205ec0bf1d0102e6748803700123a1400280b51cf209ec03d8d59044e36c405c8e81017a5b7c45383c507f23a3c9f7892d0a3606ec74640bd816a004c0048e8500de490c00282a31d2202e41508e81006e39e403d8d591b6200342eb80bd078a52341d993ef029e15d43678d771c3e46e205ec0b500123a140028e9101723a0401b8e7904f601ec6ac82271b62469427a8eeb1ce2144428d8e8b1d1a06ec74783ed125902e60048e8508ee00dc03d8d59000a02d473c8227036900de03a80091d0a01bc03d8d59000a02d473c8227001a004c0a3814905ae145c288851b1d163a34232847308d63a247488e871d1e36ec1b0924307da0a6473d92c3246a1c0c6cb937b006e3a0cb039401231100260068013017202f400440b980f635640028db1016a39e413d82271bde02e4747400980ea4cbc03a806b01de11a42378e8700123a32077c005016a39e413d807b1ab2089c6d8818a801303bc744807b1ab2004c9218e41000a02d473c827b00f635641138db116ca3a4474782990bba39ec4658759246a1ef438183ab0012365a077c005016a39e413d807b1ab2089c6d883d308c637bc37e40059cfa001474740c19d020b7c75740bb807e0f7c4ae400580f6356400281e0816b01ec0838d58800b001401680130bb617747488e8505264b62002c00500d601d6738807b1d75001603d8d59000a08bc11d8e791cee483400ac0c11ce900160028e91005a01ec6ac8013017603bc73c85f70512005495f80df1cf602d4148808d11963a043aa925d1002046403a8e7127de06dc16f90a70bd1046603d8d5907ca0fb47418e8b28f6429ca018e8c81df02ec0028e91005a01ec6ac8013256e117c08c8e851232077c744847508f238547438e8d0282483473b876101dd050603d8d59011e0f640a087610df5077e03d8d5907b200b4006859101de39dc90681d70d9e3864741820d007e1ef43858dda8233117c147802d001a004c41a83b51d12046401b91a9041e077a08cc07b1ab20a3c0168013106a3a241f5867d0b22046205dc07b1ab202ec0f0c1071cf107568ff821481df01ec6ac803d27023a1c23a90551d1102ee0028e91005a01ec6ac80130512005495f80df1cf602d414888cb1d021d5491a88010e0602ec7428471017102ee03d8d591ef201ec6ac8079007e01d474193ef06b20fd41de4015851200b403d8d590026037422f801501723a1441a8e890cfa03bc0ea8e7b047a074473b40b987b21bf200ac07b01690016016807b1ab2004c00a82931d12037c2c8845f090a12047428e87254a1eec911800501764e0401e8e77283202e473c40bb80f63564117823b1cf2506473b4005802600b400a8e8900f635642408e87090a3a1495287bd0e161eec91184871d1a117c1f58591017239e42f6800520c6258a002c07b1ab20034002803f007a3a0c73b920d03ae386416b82fd1e7502e603d8d59001a004c10482d71d6639d203dc0bb0bae081c03d81e11cf901ee10380bb0bae02e4742807b1d223a3c0168069001a004c0fd8e8908f601f406f8e83053a0a6414f83cb06a639e473d8e8126d608a44658e8b0eb23f843de8e71265e0eaa0fdc2070176175c05c8e8500f63a44747802d00d2004c23183d10d0e07ec14e80df0902082c74387db06ae0952103c0bb0bae02e4742807b1d223a3c0168069001a032407e80ff1cfa3a2423183d1040e39e42f6824d046a08fc73b8e7f009e51dc0eb82e9006a45d470c835106ce3a0c1d48e87249e3842126c0bb00f63a441038e790bda179c74780fd1cfa03fc744868701723a141e884630bae39d4009824d1ce237643ed87df249e1dfc1d6884d09ea3c4c740424d840e39e474780fd1cfa03fc744868701723a141e8846301c202ec2eb80671cea01a400681ab1bb21f6c3ef87d7249e1dfc1d4820d075a213400883571d063a044038e8700a23af488b420781723a1474780ff1d1203f473e80cb019200b43b18280817702e47428e8f005a02ec73c82070192032c07e80ff0ec639f41408e88840f02e47428e8f017639e42ee807b1d2200b473a80690026081c0fd8e7d002a0a4c12d8e8901be3a1c23183d1090e0d5c74683a9232221420fdce79017201ec7488e8f005a01a40098229049a037c23d81fb1d110936747822901723a142ee807b1d2239d414c829f1cf63a0446591b31099081e05c8e851d1e02ec73c85dd00f63a440168069001a) (ReplayFast.packedGroup 6 0x1ee62378f40885710ac947479f8d521e7a3d8c55128851e06113878088d311a49ec47ad887e40fa01ec3eb00791ea6231912e8f4f00e45aa477d8daa1df23d1c4c11cd11e7e267955684b31af48ea406580ca09623c0c2a324a51dfe0ab962e8efb1acca32477b8da257c2338c67119d51da611f95ea8ecb16bca9d4763870e54fa3b0c2c72a511d6630c94c886c70d641b184f08eaf01648fb475588d610fc9a095b5236d1d4e02b835b08a20e6201ec03d0476376a375c2990c7a4e820ddc1bb0dd63c6224fc49f0cce0ec4a7542918d461aac14842e18d860b823a8c215283257ba3a7c2b920591d3636394ad1f92414414e94768e6f1dc413a472b88224c2c207472982f615ca0f4c20f03d11c9e162943e8e4b154c2764723890e19d238ec5ab2779034e604927d1816034c38e85530b311c765158bdd0262049c38e8bd11456034c5a480a3000641342cd471fa3c2140a38ed49901a749ac9f6857717d6034c29685530aae2f745e284bb0e3a303438f87e32946471c5fc836b119d1c7e35e87ef0a0204fc9838ba88e3b034c2ca871c81a74bd45f5871f178a272438e84a101a61b7c3658ba925ea30041d28679053a2aec308820322111c7e257871d8d16121c94c40d381a61a3238dc12b09c51c5e4fa860b14b11c4e09581a08e23170c7e586388e0b34e40c08a948c9b19346a586551aa11936326864f1a911bf66a78d570c963552157c21d055d178e2d386550bc50b2e08b82ca8df70e142e646858a7e33b233fc6470c820a6433b46718a8214e429f8c9086d313a41b440a180b602821b3c367131e3a62332c5450b0e4dc43d2859c8cbf4e2c9f3465d8b56548a31fc527021a148231dc05b09d25a3231cc2bf05a518c6a7f94848bdf07c4a7f88de853707c4302953105a90756185830d053607522f4d07f1ffa056470345c58aa61b922dac4190ff218c22c8d1ff229515d616288368a3b13249db451988c612421bac04506ea1ec405344f783e6202c3c2910d0b85125e03a86a92da508de1b5812129b9087e11b821e88fb2cec22fc6ef1679108e37984218de22cfa1dac15902ba35ba1d7c50d2df10eae35582c9058e55721d4c2bf26910e7e261842f1e4e13c201bc5ad00ea02dc46881d900aa00da1c7c3850ba90e0e30091348677063c0ca81c10ad90c0e181833b15fd0da602d94c307350d9e04c898f1fda09b48024345a6c20eea19ecbbb06e62ef219dd41706060db45764303a8ae505a180c8c1024e04945ed42ff82565242171c47508650b7e23593e8856b023c43d42b1822652fa0fdc31503f50ab62e6933f0b5e5312150c10f24050a7e765844321210a5e02993da852b014c0574291a6c20efa146caf70c3632c211bc8eb045a08da144d4630512350a10fc8eb046e08ac10f8dfe851316f4a3195d0850b00cc12f82650532410a0fdc1f103f60b52133c5bb00e9096e1b4843880f701ec36d4255a74e017499f425386e65aa2126c6652661082e1b985c0840f0e3c27841df8cc2233203dc1df0d661a6434a807b1a5a2fd4593861b03e20c8c43141fb9f96171203dc6b317ea07ec35986b918921ad469885ab164e26bc35b8d0d135a1ac410385f3076632a431280770de634e482888cf00f6082c71f41fb8d661ad469885ab0d6e578468641df8d662fd432481df0d6a34c43308d3503f6081c82881eb0d321a54166878910462e14319825118f1082e174820f2c163862104d133223a0cb483242078d6608120fdc6b317ea34b40fd820586462c9a0fdc6b3164e1a6430d81e183e221ca0efc6b325ad073e1d98fc8836f01dc71f41b5836a049c0948a2c836b29c40928bde8317062c534812517ad062e09381291449004e0098ef51dae099c777418395260494607414f963a0c845f74147894611720a0c419274a0b8a08cc06d0009039607289b6820f0afc0f98f8d04a251e40ce82d281df130477d40ed82563f5c27140c1870613ca05fc6a3276902e61288e2c816b0af4a7d407b80fa4b6c3494075885e191a01bc0ad019203ec8e48260802b1aac35183088027004c88c826b2185004e13682692171003607993548013075ca0c81f92ad2233a003c66f0cee12043234003800601d2002c1d71c31000e03d8d5903c201ec6ac915f0006001473a81011d12094c27a807b1ab205c474585110a1a3a147468463035e001c0b782871cfe43ac740400584a6001474285111d1601ec75c8d58800b01ec6ac8e7d000a39e412984f500123a342869086801309ec03d8d59044e11bc4328007800603840c5400580f635640068013002a051a001c00d002600247428003000a120c74681b91ce2052400180091d0a00142418e8d0372001c73840058006001480b8e70800b0014129400f86b20eea002c00f1d02000c01b80091d0a01bc03d8d59000a02d473c82270026001c73881b1037239cc7468093233a060a003c0b91d1200dc0048e85016a39e4002807b1ab2144474583e9000e1f6c4d1400f8006002474281b70376073a001c0b91d1200dc0048e8500de001405a8e7904f601ec6ac82271b62003400980ed1cf6000c741803f07be02f438d8703011e003c91a8e87040a11f416b93e10181000e0768e7b012a02e4744803700123a140378005016a39e413d807b1ab2089c6d8806100260d6405f87b7011e3a1c23e93e101be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399c9ea420b8d8e472a0fdc05f041607ec16d92f7138e1bc44e841fb89721c94090805f04160b6c8f5836b0ec615548fc869b03f61bc44e188b90bde240a0fdc8ad124226e447d860503f50b6e4af86f112c9082e2a4805f02ce253c25f8953286623da0b3c55505b501be4b086ed0aa201ba06bc60521b901be06b836b12c201bc03489dd095e102a06bc9850dda14b40b389cb12c2152c4cc91c50fd2203c2e0896f01ae082c4de40d792c2059c06b80d5003200944ee84af0d1619e40fb93a68b8301bc03485c1137a354c4ee45c18b46213c2e0420b8b46082c427c60511651bb64b0850185b627720b3c9dd12c201bc03680690bee059c4f4864905b6152c2a884af0a5a26644c2840b0d7a12ec1b591c50fc6213c3f785010dda15dc2cd45018d7a01b403583350dd23f54280813f12452d26036806b1fde2d161108ffa968322440b496308b7f472c2a9944a830f16fc83d8de90442420a085c10b0ab6061a478c58711e12cae29c899c85b701bc03495ce85b30b6c16c900085bb0b7487f4b23824213ca590c2331c192b762d185ff0b81041e40488130f2a1dd43c6810695772aec56e8d3f0c3a32d256ec6110c0a32ba55dcaf5165a180c5994a85a1c208ac71241098c82191c14c810894e70e34a244a718dbe1a8c2e84a6d824e1d12533c8b1042d2956afa84e70ead22c62d881d70b9d228e45888a3033e06647514a4d9dfa067c84449c18eea09ba178c2f12b9a516c656862516550bc64e08cbf05e22cea4e0d45928b6185c57a48c18dde286a44dc3cb113520de8ac9165078e45c23d0c71b0256200a399c6ef19451ace002821a8bdb02240478eb08acf159c23f962688e32a5c541857b14fd0eb623883ac8bcf1b44293904b0d5a0c12269c6b70d6502a62308441091e4a0405444cf8aa213ca19fd17709e10c16ab18ec283631bc46a141a7853a084a08ec1b3067e0cb43d087330311041637786f319c1024e35784d1099e00d2002c04f23320324a088005119e4b82025c041033e4112002c04f23320324a0880050b564b82002c40300965b9c0279199019201a40eb802d0126504436780052c021abc268807d009e4664ad6859c81270b24526404b880601f4082804b1f7e45c40b4909e8097013c97081b1053a51dc0eb914b0bce175c2f692db11820f141fb8403020a04741828463009e01a41bd8385034e025441b88bf2c02270404984d31e5a40cc8078fd9202203d43da870f14aa012c7504a55808206749f541a7834e013c0619198834f0dec0d8829d28ee075c8a585e725b623041fb8403020a0474182804f00d220dc45f8d67117e0dec8a585e70bae0a742318067078a40cc807900b2c022704049808f202203d413c8fd9249e1edc0d38ead145b121c2c941b1809e075c0d896e69183075c02788c1145a5ba410980dd03fa26de1ad89b6945b075c02781b1945a06c24dbc3852d5e10d2460c35b009e01a40eb9117012e0a74a3b9607136e0e149704305a2ca3ecc0b4909885eb119c95c41b1adc6085208ec1b1020a100c7b281572141024e1bd8093117e0474b0c41b1880604140a88a54820b100c08296e703620c1401480310226013c0eb806902b605748cc91470192406ca0882f511810c160279199009e075c03480c3149906c6b738069036220b408682fd060a030c00241b1adce075c03481b12dca406c94f941105ea0ba42d580c32bea00120d8c105080640e40b99014820b0fdc84c807d213e118c20190a1009e075c03492db2dce4664916908505ae030c06480e11d9650440448a4d020a0b24086810f02263fa4827917509f606c4852827f2481293645f81fc945b28b45264a5582ba3f0a526c04f25c128b6a3083f7119d230682885ab118128ae85290990bbe420a457c5ad115e19fa507d3e72cc6174a4f3c4b50d1d276e2748130939b0584840403b80f21e9c01d8002938301b401a8215042613449d649b78902452c4cb84d122e926be24096a6935b022c951404988c203cc0249232935306fc22b49a7a3f61b6a4d1cdf70621232e465919a85bb0b7480e499faa162b044c7c1ef03e22d3a4c6ca970de22a4a4c4cd230de2349a1d0c3a100051bf604682790f6d193632686fc81c703ac0718ec493030b544bfd277049125a6254869308b203e44b1c4591d6a1152350c12b09760dcc350495daa56520a2dac4bf030216d242cc6030b4621624a8c3450bf9252e263812c92933bec35493bc928f07040c94933acb249d2418c195023a00c436887c30326065c06d81c1278e06fc41883bc8b77581c01a85bb1265129e2d384a6925b120421949198b1e2602475c52d0b312346296859e919b1c6453a812517c5047e0a1811e9197586c82548c1abea1d5a457c66d26f10cc68f283309157033cb0386d1246e26221dac3b51d3d21ee0928127176521ce26084ea90cb1c64431cfd723e5214e5398127024a2f82425c54527a521267b28d7904823d4a420cf652d423fa241ec6ab03a9078615f81e0906f1aac164955c906b0aacb22936b08b920c62f88310905731c4526812b176911269b885870b2e128c2244287850e0a0c86d4449899211242b48522900750d416948018f9a23c23efc5870b351f36286856908911f2608b906e8f87046c0ca46b38d721acc62047bbab6e1b1462c45e38d76178a140c2290501) (ReplayFast.packedGroup 6 0x32c395440f890a103a4e3c215229654b2108c6cf0cd208442fa49c3933229ca4e0c6d12cf126e62e6932d0b9d2666086812d00b2264e016898b8baa173c1c9889c92c3086cb2285d4861b0e349d58efa86170c3418589559162587a465c49b0d2512b62d788ca893712b424d80de92771bbcb278fce8eb347a44b486491275074e0e9875885a30b4438cc7190dde1d6246ec60d1a812196a14847f08151d66597860f1a811c6637781d38c02186c59a41678eb2074c3ac81668be75acc32242d1933204c416844a5805a47a495986671005102e2618f268773199c1dc85f2876300b4401901901bd0b464b083b105a2129414642d192c20ec4016899d25121a4c34582b90cce037c2cd858b084a0b444b443b187622584257828c87630a344b093c10db2266429688650fbe25842cf81f913321b54016855908160ff41d8859b0b16200c34889550dde02744c988dd1315102e2cf86d5133215644dc840b245a1bbc4c9898b0e32000c4de861b11bb2b8c46e8ac0937b2a245c680a319a926e64b08999072a4f044b089990a5a26e436c8865937a186c3778993164e2b8c4328ac0937b24e437789931a5a31f44318bfe937300b42cd858b0b1226c6401869293332664146c6ef05192676330868a933320644b0406f8daa0c9c03746f78dee2282208c389082201342794005800a102a4c9cb150c3633d24c8d59d1719103e20794cd2331262e68a861b163d2616437859e851b0a343128619165d25e673084ec92ef1d5c27849758a82328a342c5390d0925be23b834492cb1bbc6a647258e4a167a4b0c8730c36184c22f48dd857e237248bc10f0329237619294fa8bcf050c2f348c58b0e231245cc91724e91e7e3cf928690e71bcc9424829841e59923fdc6ef15111a86086830c8997132c45c40a592a614a46138a5d18ce0b1466183370d7e32bc05286a1194e212c5b38ca1027e2f2418b92a12ae91a8616283370302499c3ce873f05b632842bd84bf23cd0b6e78f854510e604840d040a594ba0b1419b8c9505b6329c5e480a516ce237416987830f2a499c98c817b04960944b2f8cbb092e36a435042db858a1afc0c084bd24ce1e643ce88290ff6168c2d29393196a0b6c65d49118f2a4c62294c9110dde14a24afc54510e525762a285988a5325444af8c6914be2574296853919463c7c29488730242068439d8787293a2f2a4aeca5f19621ae44ae87851eae2f2a0d0c1a1002e068a4afcc97196214fc52f8c970d7225743c296cd1795257641f86db0c362bda294c17b0302597c65445238a52148c1db88a692b34f343324957add259424a9d3f92b7925463778c288cdb1bbc658466b8cd619b406f494f92ba556a490c251124124c6a0a8264924f5bcc19f4923857247ba394c4130e510e0e15e838282cf059c6554921883212fc0c08d030ac91fe63fc943a86cf0d9c0b083fe923b49d425f89178302557a488c31f064e2b12485c809103e560a481c4bf209123ee17b916720ee05847ed48f7857e55fa011c6c5062e008a47ac3212af923b655681f31539237646e8bc891c71aa4356895091bb07cc5b348d981f202c200cc01914a90cfe00c833e8bcf00642f340938032024a182c019060916ee00c85ba8eaf00643ab48ab803222aa1d5c01907550ac600c82b0917f00649d848b980325682126c019049922ce00c9242915b006470c48a580325aea450c0192c31227600c93ae91270064b40488d803224c224cc0190931222600c9606910700649d94875803222fa437c0192735213e00c919c908b006496a48038032476a3f8c019233d037e00c80de8e4b00648bc4035803200d237bc01922ed1bb682680b101f21a3a350cc8d194232d452e86c10b461a82177c2ef29b517fe9b685708bdf4f2cae445c19f963cd22a4c4bd0252200ca8a450183e604ac8f987e90fda203c3c682d305aa1a74a7c42db8826371a168c0ad0042468a12bc5b32cf907f6094831710c507ee47989c11025074e30d860115dd059e3078aec827b060405181a282670e4c4bb84f081af02cc45e805309e1035605988bd00aa02da062cc952b5632ba05ac01925d9029681e8c948087010c13581d3014a49fc12b406f965a0c9455b406d821a0522035cf01029101a615e82d08033006418994330ded017e1518025814609d200cc05f004a01bc3778965004a00644ee4023827e0af43f8401980d2009403786ef1656267435b805f018a008c00c8819131604bc4418a6d024e1fac42286db11b202b445c80030c36028ca4d897480d30094034854b0a0101a6afb8025804a21bc012805f06524fb4034894f2a06242c05a88e280d34fb401283290aae56cc035806911da23d444488dd04061702035c13d12f217044884069804a0ca49f695b30aae0064011813300d601a4094806d10ea245a036c06d1e2e3df2012c2db0ec615548fc816725ee152406a80c500d601a400c802503fa035c4c9891d114a26c447a85c103e204fc6cd822705762d2206bc2db0ec615548fc816703f6152406b88a1113a223445688890b4617fc36082bd2a0a43a43c1836b16460b3a06bc2db0ec615548fc816703f6152406b89210de2249a06bc2030b82264406b88ec8b8301b4035813f1ffe01b40358069027e4aec6ce42db80be154c8fc890b041625640fd889305b6255c06b88e285b7)) (q (ReplayFast.packedGroup 6 0x19944af4c0ba7ae22fc4504c098b4252d2600c1eb04e52fe605684ab0b3d2fae34d84e092b325644af453199ea14c468a4be1871a4f224d9c4c3136650a25eec1f12a012f6e16686990db52f460a58154978b049416a4bbb89b22ed61e68e3e9767049c0948a2095773f0c7358165214112b605182511ddd0bd62d584ac82cf059c55d40f581ea0bd23ddc6b70f75160e2328582839b03cc0e64883aca6220a5d4c3171ead1f260df81928bdb022c2f644c585f61f22157c4c52b3d09ee13d82ae856b019c15a4751851e1d42078c0f11c5500360d7800c8b0706bc2c141cd835e07325b2d705029928f60928a3c96ab44e489f83c72289219629f853918dd102e205843501b604dc432439d80b60e72579c47b096d139e35792a709ce59fa546c6ef0d091d162988d24886f054c81c40058b56558421b8005090217da36cc54b0e89131e0e781a72aa9128e1628f848823349418c8c56851b052cb6884c709d906162a889a5272e130c83084a506f210d205fc53f1865017e02f94970de61b64146805f0daa02fc44b8338817f017c36c828d0aa2128c2088a8d0fe616ac05f818493d31bbc54a46d98de6024c146805f0daa0cac19289e9026206d437786d71f2e152c36c47458992161ca7b46d99a020c6469244a3851a128c57986d9112e0a3233ad555039e0a7433a46d98de6017c04986d50dde1b6436b949519fe2e6462b8a9519c25b3409580a30f161cfc3f581a30e8a47cc0bd8d252cbe34e2579c6f315e6128c1464af395e6017c14686d5209a1bbc36b949513c62e646a28a9519c215440f980a3190e3b5412896411dd92bce02f828d09461b5437786d90dae525467f8b991a8a2a54670837303e60bfa546c6ef08be186c6a249d1857a199a4e5c2bd183119d623d867492cb0e1c2ea47678a2a17743a1c7431b461d9c820493b8d6a24ea02fc28d00be12bca7392612531254629f8cf4918301f42ea4473864a0c7c55541bb88e606ea3cfc0590069135e34d85c680bf0a3426b969b296e233c828836b071607ac0fb81d7039e024c02f921312a20c743cf86ef169d1e7e3cf86ef16ed1e7e46082bd0f3d25463778b5880bf0a344a88965063a1bbc36b805f14622f545f18bf1259e028c8e282a30e6e1fa202fd5130f121e2c3b887eb00be29d48e28a8080bf0bfc663805f259d259604986ef0db21b5c61a8a4305fe2eba0e7c6cd039d254637786d90dae282456082ff1629135e26b86ef1321135e0fc828d01261b544a886ef0db21b5c26b861b17fe07b419590cd0aa224e43a3c1311ed9135e0fc828d01261b545608b2f2aea07cc3c4880f065643342a880930daa0cac56081311eda29bc2d2874709ae2c524a8c0930dde2b5c30d8c4a92771adc35c8c3a92431bbc546479f8dae199e0959436851b24ec4e5828d27f1129620593ce851b024c4e5828d094a2594467905103d6254457989d10cce54cc1c98921063a07dc9c581d70f3e1bbc6348a5f16d232f45e58ca904a206048fa49e98dde315a4e5c9cb13d12d263828c8692cb16ac4b24b318b1e2572595d60d1c720f6489d49cb851a1894490d051094a233c2d5896501262bcc4e886672a862cac04989cb0dde2b045048ae316722c145938aa912422c7a595c4c327164a1a591cb05164e40245544af3919e59ac828802d0b561b3400c8f1e94e722c40fb4a6d8b3e4ac42cc4a558262000a252c4a527f212944f4c62508bd2776051812b00052746346920d13731a2c65c85f692430af449044a5851a233c82885ab241226e44b491e90952129422886670ef6419a4e5c6ef15ad270e0868df6880f466407f80cb080d04beafa812e932716ac7e483592a710e06260802d0ec2233c185c381061525961c685cc928b05ec7c6491984a23e344a28634893f0c9448c43b98daa33fa168d371299e2312049c09305a2127c4b28993077226763f983870aa247ac262892f0b3e12c494f49938126127c4b282d112ef16ac367802d2d3659ac2e69539041e0c2a4b2c2d1005a221c26085450f460ee427585ab0702228224fc093093e188430789650126127c310921705a241442d581eb0126127c19386d519fe17341b589198a7e55ba306c54b26e2418421a449f8126117e379845e8577036406382ba87730ee436a945d15e6183c65943b98c4a187c3068b30800b00142e8430b8b560e4c37b42118a96554a049c2d101264b14a7384af0e9e08449309289005a037c94c93a711b6482448c42118e9e4b3c01683ab0d9e414424f83b1068600241a6830881270b4410880930d161a4c15c830b0772498434982b9251259ac016929901be236c48cc4330ef7162c2cd472b803a0e4c3958992877359ac36788cf20a216ac33383b100ba0ee40fb88b12a710c2e1c689c30b9a233c185421185a2024c108893a8e5759ac01685cd0d521a8c4bb4211894212d4b35802d0d9e233c82885ab00ba084406f83b92a72083c37b43b98982151448c409385a20ee4049893a861716c44e385ad0d461aac1858311069658b43494093a0a24824467905100ba16ac367802d2a7226e4444820f23d24acc4b480930cc2199c92b951087730b4449d905124124144395869324ae2674467805d0da216ac1dc802d1372223483389688e5716ac10886d1077200b425484b506ba26e406f83b70ef50936081824c890b) (q (ReplayFast.packedGroup 6 0x178c9d386ef0dda2c546638a7516ee391c67c45e392765384253c5e30a7614b49d384a7017e1bbc2078c288e3704ac40b45e38bc6129c8288e1b0e360dac2ea4817921252cc36d471b8e3620fc36d86990d6a199c51f471b8f0a1f9438d84db13e2569c50645e3894e1bbc5d744a790be02fc25393a713de414451482030d72386c06989e90db6210c40b85e31461129e9d3885f0d7202fc70d89e90db620fc42187e5102e129c5098aaf155a0db4b634a13817e217caf79051042e1b5437686ef17aa2d3c60380a304060cac76e44a781a6414425785d5081e1a2c1b5854b0c9247145f484a7156527a6296853b081e491a42fc0bf1276386c29f885f0dde1ae436d883f0f0a5b343f28a5f14ca0db4715485f9c361ae436d883f0f0a5b343f285cf0baa539c1b5895b10be47143778a1326e22a02207d051095e1d3c94494e70cf212bc20740bf9276386c37989e918662eac520812b2bb602fc36d883f0f0a1f9471949e992760ee437992170de627a470d86b92d9a1e34423853f0db5391e10181ed01463b32509ca132a2627f239bc7370f1124ee4b2893b1c4f0c9c239493b9276236470d86d50656359663885d49277414449d4a9983da3b4a49dce1b0daa0cac49d88bd18e124ee36a832b1c82386c6b2895f2d3a174410b893b02423c6c35482911c4e13ac54c852d0db624cc41f9447158539162cc931b069d2a665568a99157227bc5598aaf01460e9477c4e43979612345ea4e41ac8a2494b4e4e39aa56102a719cf51059e52bc6194e2f86d61132715ca3125fa29d233fc6f30a8214e464f447b885e507433f83e108f6258a714c4e50a8a57ea70ec6ef0a7e3872712c6ef1c3d1bb605889a10dd9387e2a0853f192d38763798d009c271bbc67f853f1c25386e9d3805e846308c41384cc5998a028c5ba4e1992ae0bc270ac66129cd384e3798d010bde041218fc327063e2b5a701ccf919ea380c58a44b3a33212cc07e86929c23028c74b4331866e06041984e0f8cc236a46e396e9231617da705d6af2772097c06e89969c13095c8c58dc68e031c0436d4e039e6a2dda2f9d1810be537e6635841918ed37de40c89248c031804492452581b610d2059c0b3016200742924df3a09a167a6f7ca071606028c5534deba15a382410e8e289217242c4794de583023f4a6edc2030832437a6ebc3332726092c6e7c413264130366068c3f0d823132606c6c30d8a346a5f0cbe11819101e02684069b9341ec7fc81591bfd37160518cd08c0318048cc4dc381b6063a6dfc0a3022136f699f805e9b77265c99f4db789361a425ddd65b198505ce89f913917762d52062cda30189058e0b181729b63411c8294d5f8006357c0a98e949b5f14541ec93d09b4b0dac8f54d6781463ada292c0c7031d0ac601a82b1021a1492204c295052e032c2044285ad623d4c6eb81531fbd02d605a82850069279e243867e917f19842d9954e913726844f348379976323420c8ca6902b016c02981468b2f165c6b38d928e474ff452b868a8be7593434643db914e17cc01983da8cef4b748ca84b50d251806258859e875f4dcc1d794288bc312f467d41738e4642240ae901482c71c8c0b181731fd116e62d185e1102a170a216c5b9050b0a1421643e18192032c33b43db8b7222fa1e7ccb71986180465843c987b60f841e49157079e454a1edc837113645541e8915087930f6c1e491609b47368c6d28cf298db294463680a316bd36b63238a850c8136961b6837119a5368e1b7837119891c8e81c8723228d367e890912d04d23c0a2f9c3bd13aa229c06e85f2917f58243204409878610220bac17102ea4222216c42d0c8d1c8e0ad90a0845708ac37f45fd8e4617f2115d3d104561d0a2fec6cd117e17f221bcfc3086e39aa6cbc22d24090a3e147897a9aef16742c787f09ae3163c2c688029147228c9e84d6f8336010a463d11b04424402420d09f07a642622cbc84102ca55021f1ced907c6417446345138a26165a6a9cd531b6535a628785f89187213c34747798a2a4f441e68779000635a40cd8f3c8997230c26580349ad33d641e68f5a995f40d48128dae8cdb19b46574d67ad4236ca4abc6611b8e255c6d442578cc2095a637cc6f15a935962d885d29abb1bbc59748a3914608843a14d598026484a6a9d03707be40a2590cb211c0d35466668ce30af633426a1d265173532ce6598c289a6b34d487b81611ff934d60ba815f1ffd340e68185db0bba4502681d0f10bb243f2317c62f1c1217647094ceda20e440c1e3910e99d7117c210c42116752c8687883d321e9001e0038642960b2c145814a858532097a3e3c7c7243a37ec11390c08f8f439c59090b0825f016c097439b80b60e6a317c5db0f8d090e57b86ef15e908b637986ef1731026e1218cad045a026a121c24304562a1488a862f221532fe6fa8df9078e37ca659c6f11849026e04d8e0a995b3994712862f1cdd231e1f188c688f311e42cc400f8906003a655c891002e0442649d16922b618bc8924c818de2338a638cefd002e422260ccc1918e20fac1ee8e3298e338fc1ef913896572cac71f914507a644fa637c13f163931665818419164930ae03b8176960f2b2409f8b06984f450487e85dd229130668a28e3907ca44da582c6ef16093036972838d2952531402a80ad019603ec21d91ce8ccb) (ReplayFast.packedGroup 6 0x202c39c8797073e2fd40c082db06662fc412584bf1b5215d42d18c06873f248c1cf866106d6416460345498a921c0411684f70de620fcaed8e1d0db51c06a4b85498a9226f4377870101a629bc62986b91ea21e3442389c18db614b4af24701937a12a43778969119a1c044d38b77186a31cc6788e5303020dac8ef809908b9269e29f871a8e0350145f18bf50a7e12f438048d1943628c452884d303e6269a2a4c9bd0dde27044de84a90dde28c44e5883f0a921ae446886da8a9328cc51b8a0d14760afc0f9853f0a91272e3c284f712d63d4450649c192d22a42491c4a90ef62454491868f12c6109c4014969885e25a24dec5bd12f1266639f81a2820f041c4794991857e272a0ffcf2303fd25e60fc872492eb1694069455f8af6157a4b2c37309c125460f78272929f049429c86b7126522ae2d988a0914f5ba47a741d383a6385457b4725ac7e0e0a1b3d371114e0d9a1bcc55112be2cc43d193bf06f204b4014810d11561c92208c6ef0daa104467f48dd89da25e479b84ea879f1b541e7861911b924ee18a8bdc8f7713d43dd48f188fe253a306c4c90c1922be4cc813083770a2c0dd40f381e6372a421c0dd115d1a6637788cc8d2f14ec38d45ef8146092ca3c440f857a0afc5614383817e0e0c04988430dde17bc34b950b081e2dbc27b883f020a23c4409878d059a0b5434c81210db63c7c29c8cce91e323cc43b8cdd19b21b3c70a880090d7102c40c88e2881f02fc1c188430dde17bc34b950b012621ac27b883f0de6103c409878d24da0b540928a50881f024c47988770b92170c1b5836f0d2a257c36d852d09d61a9420793c111c714e4692440f9982103c4008cb690d7542c0498a1b045a21ac409878d178921ae47988770b922e545c8836f1c2a2da23e1c5450b3d1a5e05f838310861bbc2f780931582263c5a7885f102e3b5a2f7c0930d2e542c2f78cc7020a1f0c409878d02520b523e1c8f310ee172466e8cd906e2385464745ef8d2e542c04986d50bde13dc41f886b10261e3416686990db6387c3e186848bdf024c5bb83730bde1722435c5c910d60dcc58a486b923e23e438c837319fa380c70a83b88d2f024c5608be3169e2f541b9891f0bdf20443f5853f06e61a5c2f74843817e0e0c3778843012626f45c68bff165e07b476b885f917a413478d80b127921412421ca8917fe024c67a89510e3520066e382571c12212c8d243838706200405f86d500be16cc70c86ef1086184c30d8e151679210e4c8805f17fe2cbc62581ed0c42544c6a287890cc236a43b8824b2b361a32400c801017e1b5419586ef165e2b04a8590ce907b3f2c9c2471986e60dbc64b4383817e1c641c145858b0a0e9a1c1c0bf0dde20045978b3515ae2b04a858382900302fc37786d5065620044c790ce902f28c40518bd490032ffc5c68a89137a04940f68f6d1e363b3a3e6cba9144e54023e1d5bb1c251df629d8cfe8ddb07cc552467f895e489a0eac14303a902a607480a88a57054c7f1447988f2167a207c6ef1a4214d465e440b8a7225d21b3c6d111e21f34462426b8aa21c92100c6a9107902fe0db8965036e4e9c05f8e1d0a5a103a05fc1b712ca102c1a48367036e09ac2a5840b11b202fc82885cf0baa539caf7886b0d561a8c4ad836b0806271c18883092c860c4c2b9820084d7102c46c93a71c365934135440b836e4b3c1b3ce1b042907a625293cf134a0d6c20541b7836e02fc828834d0a5506de0db80bf274e1bb429681e92bc637cc33f80d9018e098c0418599038a0d9a33fc1b7017e4e9c37681e90cfe06dc05f93a70dda14b40f487c3094a29b20f4cf1f0f46257c2f1812d005207a2376ce25036f41440db4215ac7e129a0dbc1b7042a0d3446c8e1b0dde58cc6b2452b86920c8e2e78751002909ae098912921ae3c347e1826b12d5085610a85d4840304c410042158a5608549d381b72c9a236470d86d5292a08b422f832320b50856295954d036e02fc15b8215069200542e7452b869a06da100c6ef1c3620020f4c5ab061608040f445058b36167c2a295ac899738e49e441b7a0a206da168c59b0a0a167a0f4c2c703d1099626580350d5a0edc29542018d9e08048e8826504c6460449881e501ba3ccc7ea851711c506de37682d10efa386c72086f30dde58cc66081b716791bb6b1f82d10efa4e9c70d86ed1ac91df605f831305a24e9c70d85e30efa17542e788bd0d521a8c4988013102d136e26093bf12f2136a40bc6db107e1e143778a1b16be5a2c5a747c3a9ae54ca2f1cf1f0f4613042a284dbaa56270409642d18baa4e9c16888bd2a9a386c132801304590b4645e968f05a255349d3889b010a099436a85590bc50b46aa693a71c36226c042938705a21a344e391d7013a3562168d3a7017e0b44b4791c306d6386c37684db032a1bbcb1988170d6a1b6c41f87e50dfe38aa26dd3a7017e1bb4168968f0da20dac70d83132c8a136c17487c30dde200640b86b50db620fc3f2880089b71abc25c86ef102e1ad436d883f0f0a1f94b0884db16ee2f8c0f695fe902f0c0467c8817180d2006b0888a31c55178e779896b1f16363c7ba823324250b4636882d10b0e2002253c6d50de6525467f81b5102d11ce3788ac0817f02fc2398327017d08c61188272817f24ec25380bf0dde30d205fc93b017e4144af78217094e)))) (q (q (ReplayFast.packedGroup 6 0x1561898107002a02cc05a8131260e214c4de88d100aa047c46c809a823f551415d85ab01561754904938b24ae08f40c7845d08b6597c255866b087502ae2d5839106fe1dbc45083050692083c69e40558626041c00a80b3016a04c4983885311a25afc1a7834101560154001814f143e0c8451740ab8b565804367849905a2166c9d68761264a16343b782f901be11740558264816b16ac78f87a3098254ac45040b3802a1b3c083831320a2264c467938b0756589443a4055a9e222f42ea4015802a0154059854b095e1d3c6bb40b38626041c00a83790262015405986d1260e0d9c05a813110a62344189808302aa15a40588003029e279c190807727a228ba05ac2b9096a226c168859b0b5a0424a5d96c281671b4425495c72bca526416883670b1e163428681931006224c100811f106a0d3c3578341093658741638103015602d202ac313002a0de4098930710a626f408380550166152c098885311a237cc04dc09b000501561bc81312b8e0d9c418811f110617ec0a282ad0b9a015444e41458da222b408c91a7028a0c241db82d08137026c0a7ca0701462c0a08fc2c9023d00569838313020e00544298131029e089415c816f095e539c3a8859b109e57e43f8416f8ce215640418f6102de363a112d6bf259e0d3c2ac8341130a16620a7c9bd0842026e37889e8802b041c189822504d60ae41a1885f0692041c9838313061e00542c594292c86205200ac81911a2053c44a82b90686036c1e085050626230c344966b0ea20c8c2198015060e34f49c5823d2772590c099812d013608ac54748c38b36071440ac751060d14165038b3316062bd41d280a314190c3e0838313061d0d0e254838d08ba495c98492e484d72064b5f834f068209ac42f849b096a040c1a1859f124a29ac9e4449b81be1284461859a868712d4282426b869e0d04b5f838d0936205401b889a844b4c1c189810714260d041a1826b0692258421089550449284e1a782bb061f0d3c1918751271617ec187481f870e47aa083c107260e207a077c54501dd03565f98a2f169a2f4c5db80d32c1e3792059c98d06ce287c00180d50166193433795b914263d2a519cdc51705287e90280a31437320466f4a138302255a506cec502de35aa505c6f117fd23464688aa6937b2cfc1908c12903f207c59640078b5a001a4c9c6cf119e41444c9805d2d9124368f091f2920f0c845e948d186422d3240fc32117f9200614895d50b991dbe1bf839111111dae36788d0820f26f4b1f8107116e1ce619089008d370264b2b4663a9b21722211ce150e51095e0b386cf0e5108fe547812b19f508e667b812b151508c65ba812b1431041e4de963f0846041c55f82310c0a187411c823f169a30145e48e1501a6583c5db85a504de1dbc3b5880d103e4fd431b836b082620646e6917c8463041c11889bd2c7e2afc5a681ef0b7a07e45054231937a58fc0838a2f169a2afc211825701a6583c2d288f91012204c40f87750c6e08c42098099014624345e94257820e108c40c86630d9e371c12b8801234a1514af24663ac7e26f455f8b4d03de16f41898c0506f22fbc0fc869b13cd041e21189bd2c7e041c1908739162604a448385bd167e2a9c0f98ae10e2218e40b38b330f0612bca7392cf0b461aec331969f100612f43bd8b248e7316f439c8907966e2b8455382510b4a07cc50381250c721e243b8882329c61d6458147398e2220640b347118d9e36a48bf8906820f108c19081068d370f6c39c4107ac7e26f45068b1302522a9c0f98a070d36041c553469b95c218e4388878b0d36168c3f584e116660dc470a8af4941b26f4b1f8a07154e04940838aa703e62b8431c87110f12168c4078b33270a1b3c70a8dc704ae0dac4af91a4820f2cdc0838ae0941704c44298f76884726f4a4a8321137a58fc59d89bd084527a61908c0e93cf0c845e449cb83e207bc5a149c18de22c524dec6cb29e5057e4de8dd302be3f6a0a2c343028a0c1a4dec15b02de366a284c50926490d8ea95836292af32243788c848bff0b24b3b44278b12109c2ff494b8aa647e240ac34f2d7e0d0424c859b0a0a20521bcc3790bc517f61b88bcc876f0d0424c410783e6041a132c0b5006a09941db85fc8e331c64ac2449b8936037c85b896291ef2eec6a748d1a9fa0434b114815a496258a39cc3a521a91ca66e391a504ad19ae33586428e03233437881b4823f133408f46e381fe117236bc0d901b619e2320d2011296030230cc1670c2716cc4ab454993ce1902294c033298114060fc8382828f1bbc18f8146889310ac22444118c921a321d4cee10bbe3c1a0e9c2a32565051e4de81470c3216f40e987b10a51074e0a3861b0c32184c2de86ef14120ea436b81d318222e6469c85011a01074e0e9805e8753017c30989bd12d24f342088c10873f1ca49cc41fb943e0944505414783f6051c377839f16b223dc60e41fb937a051c37786d5169e52542548bb904a22b044c781fb2a32242a1cfc2bd1e7255fc554433399fe14fc25341478666152437186ef137a08b427b81f3073e1bcc41f8c870db60ea4296836b12be13ccaf3881517f2051a371d497066715244de83330dde5794296854509a6234436d883f09ee2d7c4a78b80873f07cc37143338a92034c4de86ef280a2ebc199883f13810cce5dc82c51462) (ReplayFast.packedGroup 6 0x1e4ca1f40ed86d6257ca2a409f8f0e544c5994075971e094460282bd09861694aec951f0f3220841cf84a280ab1a8463f8a8b00aa335c60282bf013e01d43c5873f0da606046978b8f014606940bd87890ee2203c00a89cf2cbe346ca7d8b3319ee07b440c84c32852217c1398275196a15cc2c5800304960a8c29b95a911e2270c6fb83b31a7e0934b57409f951604946024075971e31fc60282bf002a54f4599405598fe301415f817d1a7e027c54580152bb249b43c1879500aa092c8bf91f5065e05ec0c083351a5e10bcb6994230ae21a9435684d11345015604f8c7f002a01546978267092e01d4217817b0ad21aac351864524b60cd48a5831080ab31fc00a926d0f061fd404f8a8b0302496c02a86470826158c3748d4e80ab005463f8a8b24da1e2c39f8789101e05f469f85a10b86171c1b58c7f030204940d180992cae0ce201bca8b006e0dac1c2838d19ee01540764037951602dc01b81eb1a5e49b40c084bf0f0647d43fa817f8496373c2b2417d813e10b45c78b33151631fc00a89cf180a07b4b0b87830f2a05f4125941b23ea4c640bd81811a5e00dc21796d30ede508c2b886a509a20cd44d1417d966600545c78c052c2e1e0c3fa81ed0b5a273c9908075082634bc0c084210aca33dc25c84bf02664ef468d938b0b75027e5998c7f1a922e3c1288a8b180a0a641318015095611d40f696172cba352c15282a723ea1e243c185a50b5205ec0c0817d02fe1dc441187951a7e34bc1398635258a10ac48c8099013e0674209961b08b60ad42b9839113063e0a14ccd49171e353c63f801504a20a6493687830dce244214cc1ed1665098e33a8d4b04c60adc14c926e8da7068c0518b8e8d43352c33ac6f11a9d19ae3358a21024e2ef2335cbb3024a294a331ccef19a20db465346578256198a113c2270f8d18fe5818bd303da2db2303c31b062e2aca1aac35508860b7caca80a68bff13a4b31452f85ae04fc29745b5878a09acaea83bf14ae00c40a58cae8a5f0f14297826b2baa0efc52b80310296354a297d0312da25b8484c8fb302ca397216ec01f269d08f611e82dd07b20f446f142dda12a0fac6ef42d99e8a0b6416e45198cae107a248c67d092108c61188b4c8917181c282848b2bae2d32282cb2d09162e2a27dc38d267d13662bd8252893b254c52d8bc7260e309415e84d9093a2ea43c1878f287e126a26cccc1260e309419b8c64893b005418b8c2489374fb412944818b561b1ca9c947701ba0a741dd94ac84a7094c5df42458c160aa410182452a25094e5748b61194612041298c9b03da317493687830f1e0b8424e8c2085c30cdc170440b84a224f493a42538936328c64c840b0c922d845df81f309b2308415e814719421b1c2408ae92aea1e2441186f1193e198464e958f2ba60dac2098dcd2396322c1298c9089b3127465144ab855211d224dcca30936127637793071941126eaef8c210816328c82881eb0cc232744678b6118ba02e43cd877104de0a8c3778693194232e43a6440b8816126c651849d0de2327a24ec5b31b8e4694a55448189022ba224dcae919461bbc65093072bbe126c467905100ba29cc4dc449b993230846518bbf193a12045b095750f061e5405c8c5c8903005418a8c2088eb07b441d440b8e66328213dc40b12be387a11ec8411bd1087653a8b770146331a0c6c817169d046e08d868b12b612042e689970d26025c2cd858b1005046e04b848908ea54d42d6933f274e08741b5899706b6017425784b510f223249c384c3285222cc0bd811b037a2cc40c68599047a00d49b584e90aa636a4b5781d70da61a2465585970126281c5818aa704f62afa165d5670add076e0ed82ca847b26bc11e868c84f704944ca411b8d5e469c08d88a4843b025c2d6821d119221ba10ec475267e162c4cb41d183a209ec10e905e893314440a5446f96e6546c5ec4461939623b222ace3d0aba37020b0c15d02c237a221bc9d526ba1a2a191c32307960f946ef4433a642210c8e044218256060431c94a727250ede8d28a572baa11521dac1f326790ece2ca84d907690eae1d986cd0c7d0836222919304190dfe07386fc86f3118421f91b686cf0f1c28c42f98296053400e899a844f0be41138367043a37ac27d8d9c86cf37d427d8d9a844f42b411982271fd50d0eb1889b506861dfc0b48d98868726d47e28d7885f30be427d8fef168a3682193c6f1163d0c964b6809c8647422c1ec8ddc83bb2d040ee416d886e055c0b68db2861f052c2cb4309810603fc2cf43078d4a472a17ccdeb217d0a1656c8ae515d22bc44fa85b515d508a6142859703ba2244120822902a23672168cf5f1bc6054c7f242ad940627cc4fe89ed13ee40244f8426b87820efc065874a84cb0d8c1df422baa5604b444486a0844b00541a483072c861bfa100c38d0ba907560758d6e8327005416b9133223a3e6c9499064832306444c6416fa1e211bc87c4015802a4c1c0b783270e7105be4458325116d05161d280a31e09047e4f48b3a820f241c58140b38d5216bc05940b58d32214a059c6d11112075401a40ab8da217fa02accb50a5e33da00ad63f002a041c05980550137152ca5b83b3118a026c2578675093a36ec46d409b839e083c1d99599299a179c43a4055816600540838313016a015482888cf241201741cb80ab2565)) (q (ReplayFast.packedGroup 6 0x6bc07e8e0700f243d4232810101c2032c3288653041a43bc05e87db0ffe123c2c0843d0ab6265a05ec101018e493c1d687b909ea3ff40b28236807b41fc87e808900f243d408080f30cfa43ea008c08900ce01e487a810104fe1a0c079907e80170004878806721f2040403c90f501f2438c83f800b21e6023c00890fd04fe1a0c0794011a1e60d5c83f80f921c603dc703806700f243d487c846502020384324801121de22f421e848f00921f6413e87c521da59d412790568023119401f8379087e3a743ed87d900921da411987af0f8a09e41bb890b0f59003634390fa801741fc0d780f921c6019c03c90f508ca0404070800b0e061c2c38387b30fc21bf4008848f01ea436c1a8843d135e43f2005c0f921c601e487a8465020200340054011820201e487a80f921c603d487e846501c2125433d80f71c0e20cc2eb83e0801b41fc07b806700f243d4232810101c21f6c3eb924f007a00344d680110bd2415c1d384f52c8500f607c90e304fe09e487e90db0c7a51f407c90e304f2436c13f90fd01ee381c03c80bd21e9000603c90f521f21194000803d21e60d840f38edd01ee03e470390e304fe09e403190fd21b61f6c4d78707017b114437590ef11ce02f20f3d0f900f243d4232824d0e2a1f8403190e301fa41fc0f38e06849b43e4000803d21e60d84061824d1c0e03f4871907f04fe09e487e90db135e18f421e91b9204e513c8548f7b1c2e07643cf424da0fe079e05481651ef506e60b890f6815341fc03880c7037100f603c90f508ca031c05487db0fb21c1c3e2870f007a438c07c80fd1dba41fc7038441289e3dec0dcc1710bd243dc288806c807b040403c90f504fa09fc13c90ed21fa436c01e8edd0882409c85481d9049a43bc02e81b91c0e079c0d3907e849b4d042ad855d0f92415a0f3c0cb01860d641fb8035077a46bc2f295f483731e043d3403da1b601e487a80f71c0e43ec01e907d215102a6080807921ea038424784411dba03e400590e2800301e487a90f908ca04040008edd01ee03e4871800b1c0e018483f807921ea119407087d7135a05c42f490571de243da031c10100f2002c87a400180f243d487c846502020384065808900023ff403181b9100e1c843eb8805091e10f4222844121de43cc8c5855b0afe13d427c938921ed0006000907e8017376487d4001811201e487a90f908ca040406481e709ea09343d5800d00c200040058e0701fa438c13190f3088202a420f826d04d218b485493a121b5098e0308e0700f2196c8d2424d820201e487a80e101961f5c2478445088243bc8799389234a43dc1fb81711c0d079e87c81af011201e487a8465020203840f388072b1a1f5c2ad848f087a110412641e7820201e40308e070cb62534288859c820301e487a810121ee0f9c87d40fb9ef603ec8794101878a01e487a80cb0186040487d83eb07ba381c87780fd01ee01441ac938928f6438c76e907f077a13d4288850721f21a1c0d78ffd00c6098c13f90fd0bca22840f3426380f243d4232808901c2124cac6843d0882156c126d18b21e5079e13e921121d904061e2807921ea2c8487883c72c8a43ba07dc19b20ae043ca2f407981fe381c03080fb1dba00e4044907f0202438c06380c302e217a40b280ed21ee3dec036810d09ea144428690f102de43e40d7824d00f21c0c38387b301e20dfc99983a721da436c87783510a12079c02d8034849b03fc703907f02e243dc2f480c702ca3dec0368511021a17fc442407981c21e0403c42398bd2059428689c31ef508de0368f7a834f513c7bd40eda0fe381c2f4816524563dea06bc8b1034d02e636386cd0ab1027e4fc8125156101d621492e727710156154951303da1cda01bc055189a301415e80371a7e576405c8d490b4a01d411c809f05a6335c3c488230eb21a8203ac0b91a9200dc69f8b8f00aa313460282bd01ae1ec465a80ef1a3603b4697807518fd03be78f823712bd03b62d286c5097e561cac588210eb20a2206bc0371a7e02e46a485a52bb201546268c05057a2e3c5458cd70146035c697841908960dac1b780ed196a346c60684cf097e048498140d781ae02e601b8d3f2bb201546268c05057a31fc05c8cd7013e03bc697884b049903be5c78a8b180a01546268263017331fc01b8d3f2bb201546268c05057a2a2c05c82671a5e060414c82d301de1e2c25f873f05b6346a14cc1251515099e63f8c0500aa31349e6824c81df0b4c3c1878b0fea1cfc2b281a30342104c04c845a81731a8460280371a7e57645458055189a0af411c82d30f061e5463f89691a9e34bc0c09266813f10f467b823928aa0b4ca6c878b0b8e1fac5f54037817234bc5458055189a30145c78c7f0302099c04f8d4901de346c02a8c4d180a0c5c01b409f817234bc02a8c4d180a2a2c5c78c7f0302128c04f879881df02e46978c05151601546268125062e2ea43c587eb053203bc67b8c7f097a47cc45c852d1c990a665458055189a301405c8d2f171e098e66b80a323be060463f40b9980a2a2c5c78055189a02e4131965f279a05ec133d52f19ad098e63f8c0500aa3134126cd1b15160c5c5d487830f1e1c9c19b8d4e817330145458b8f00aa31346a48c7f17521e0c3ca80b91a9d035e5c78a8b19ae028c60284c301ae38e4092800282fb0b1405c83370f32) (q (ReplayFast.packedGroup 6 0x480c1808fc71f123e3c7b28f7f1e9206a40324041a3320f8407f80c7018648b427a885700820124195888d2406019c02f833280cf1934429804b1ece019a020c0151c4e0102035c76700cf2a4c3058a0680a300a401785e680831934025804100a205e42208f0905023b8a025ca2b00c645a47e3804b1e1d0126024800080c744448b985df22c1014688985dd22c50126b5c8c2680832c0c3058cde807f17542e7838b2dda030c44e403d81920a4c8b740398a2232e2013c84d01e21dda008c1f32b8900363458027090e243c94c4001800241fa005c131025a044c27540018002002c703800d1ffa054494f8f7a801b002c7038001001a3dec0b490f726864a5c00884050b3500460008082801b002c70380011059002e038816502e217a47bd90f7021a003487c800b0022144424c81492c861dac06d905726165b7c1e090ef21e60fe42ae875521e90046038817121ee003487c81651ef617a408680eb21e2004482b813109aa13a4a1490ef110a00fc1a9812d2a56014c76e819b06aa0dd422290f3087a0b8c87a401180e205947bd85e9021a06f40c7400b80e205c487b800d21f206bc0b28f7b0bd2043407580610d5a1a9c355800b1dba022401c804105ae0bec16390ed0bfe43bc024805121e205bc01e80110ad2415a008d0f9035e03ac0cd8010807b036413b806b0f6e13d49279332802305ec87690f900c200f412f90db050e0042028c10d0a220524b2180cd20ae066c1aa90f306c25b7c3ab85f521520bb402190da809304342ff90ef00e20f1444283df0a2243d4a9593148083002c76e807102e243dc00681651ef617a408696d1093213d40b78040807b00f482b90ed0072022487c806106aa4ccc879924f1c461edc86d828b2ae243f2020d0f100e246ec02090ef110a0d4c1d387bd0e16087c3d340418d561a9c274812e801701c40b2800b1ef50046196808b0af20cb40458189023a1cd42be400b80a646c42f440018186031c00086a720fe002c76e80f71c0e05940768f7b00a608aa005c01121f241fc03c90f508ca04040708051091e1f743a481cd00823dec83f8049018e066c005405180f243d4222805121dd010603c90f5002243e483f846502020384020819f008a43bc0289597014d0146024807921ea032c21e8441132e43ca024c01100021ab42b78001018e115a022c4452b2e4c5a008c04520fe000406380f71dba00440cd845720ad004602490ef00f243d407b8edd0002004483f8067262e1c3439880a9098a26a4ad68ffd0216415a024d07f0092381c02880f71dba018c87b806d080651ec00086ab0d4e040487d85f913ea1c5c52c860f093a340c52e8027134101b60cd819f20ae3dec274813480cf06b40d590ed098a3ff2031d07f0022000435586a7018e05740358ffc809301c4022c01100021aac35380c700d617a2008c06320fe0044878850b0a3643dc0ae8ffc8023004487780f71dba011403c90f5088a13d43d487b50f8a1c3c0244063802243bc03c90f51c0e018c87885e90a1a43dc6f3806d1db9018e285851b1a69004603c90f50022118c878947b0a36019c03180a981fa0d3a033c07921ea004423190f10a3651ec87b806700c734d4703401180c643dc5358e07002241fa031c06300ce381c0b8907e80cf14b400086a70d5a030c02880670a4e0d64444921080cf000435386ad05f6045c28d852080c741fc87680631c0e01440338a6b21ed019e0318e0701fa438c13e806d1dba022427a8001020201e487a80c7018605a40ae8f7b1ffa146c91590f11112019c1a8858480db03dc703907f00c700440dc400180f200042cf404981ee3b7483f944f1ef6038406380a700c6066c2ad800b8542415a000c00100f243d4070800b21e2012476e806d01fa438c83f80a921de111402290fb0d0e0d9c3ed87d9249e1f1438787a900c613d40fa40a994d601b6006800080c70384063944f014e11a407d4049800203dc00640118a1a05647fe400da0fe08e4703400b8002040403c90f528f6142c87790fb00163b7407b80f91c0e22a4871937b0d0e1c2405d881b21e65b7c2eb86270c52024c0a3400b8196000487d947b21de142c080807921ea0384222800b21c603f47038011009243f400696df21e6250433d918c8093119c248400da1de01e487a84450132000408080e126ce00344be90f2802341fc3ec870f0152069a006c45d0acd002e000807921ea026406590fb0a160404151868700160ff4081400b93920d1424e85eb0d21000687c800121e2002c76e907f0112019c03c90f508ca040407081af002203cc3db80491c0e03f400690e28023004403c90f508ca04040368e0701fa438c13c90db00c61f6c3ec924f0f8a1c3c05e90f306ae1104b5a82df083a13f482b855b032e3ff205ec07921ea032431e80bd204e4e8485440bd887a11144d7835b21dd01b60d7807921ea119408080e1019601243ed87ff091e125421e8441088a43cc87789970ab6147a024c07100f243d4063924f02e217a40b290f71ef6043403684f50f5200f62ff90ee8023019c03c90f508ca040407090fd0022438c07e907f1c0e00f487983570882123c02487db0fb202f43e28518807b43f400890e301fa381c83f8067020201e487a80c7007a03d442887db0fae02f43fe86590b0617a40b284f5046d03d600890e320fe) (ReplayFast.packedGroup 6 0x12bc2cd403d8446358a015ced71dc208846b9401388e2350c0518d50800f00f4a738013000e1a34015811b0d1500f60098075145a1b5c82880910d264b6c009803d090e28b40e080750dae0034ad680b10122014434981c520a20d3432f815480a31a4c82888cf00ba225c44a966b069a0eec028938b014e04b459586ff14b902460098a2d2b5a01d436b9051119e01741b581eb001a02c406c8487007a04642bb8489095e1654344807d25ea3914904899301aa03ac1899477072e49b4655878916062cdc62c932a807b003405f8013000e01d4ad6802b01b2036c0e081c7038a53c401e84af0b2a4b7404886d702261a32048c4af001a02fc904807500be16ac467899300ba51dc1cb95490d12395c65586ef15ee14d458f403d801a02fc03a80f700be4a64349859f0b56233c1a6947b00ba1bbc0fb81d710520b6418f8209183900aead692b10fe1004e003800d00ea004c08c805f1ae21634ab2802b0d1a587437792cf017e48241de858f1136037c14e964125ba4fb44a380b12532165401e906d019e02440668cb6819f337459c8a911b7e2e52066c34f0626169c0488bcb048659745b4409187c614ec081821d0bc632ac0918b2315ad00f66368c6902063c32009d3ed000e35c4967800d00ea55940158947113602c42c681190aee00dc06a92990d1a12242ca92df2c3a0d3c189810b0122169c01e8633104220943c387d300262b846fc8611224d004e93a926d024207ac31f93bf0baa004c71782308123336c6998b3719062a3c5c981810c22359a01ec5a7007a2b846358a4f1bf22d7430880a31e1500f61288b6d14322e0c0c08f98805716342c785ab0d9a00ac4378669007a1a32015c6cd119e16ac828858f001a1fc434980fd0422006c78f966b0031006e02e9206800f01d40069565019a4fb400d807529ce12bc0038211019d006e048801b005607dc0db89ab12e6276445b890111022a6446b40cd81a203342c941198232033406885930232006c01587cb27da006c015800d00ea04740fb80be823b273c4f5865513b104662088649056e539c08c8845023716540e2834d12c2039208cc6490d15044e15b807500be1a2c4228595069a07140b14101862a3142075cc8318d631d40a08c7680db0404904935c801b5794a4c84a9122a01d407593ed2b5e1a2c00696532512121c36e83bb0cf23f2482888cf00da0ba49c5811881d7044c1c795e5293241442548075023a581405680eb2612008423f92e5023610ea08ec113071e595c1c695e50952526403a842502371f7c2ac4113a93212a448a807502261164212847f0ef6045640192b2822712a492b86928217319c65d8b6717922bd42d3965c82034d748c483650ba503e635d86c11a4d033e06780d10cf101d608585ad020201d492b80f90ba60e44056407582160d34080949900ea49342d684a92cc2044c06f858f2cae0e3437d859f001a1562089c2b902174acc080410382063c1c1eb8d7282070f541f68d6a8203046c46d40fb806e2c741d28af481ef0764a4740f592f60a3cb3840f38dea2aac54d81f3159d03c64cf8b2f171a07b45ff40ed8916433a075c4592c0a258a070c0a3004a068c39f87728153214c52a40a7814e4fb400a8e272c7a00547138abf062e2b52053d63f014e02a418b831b157d030e1468e9e815358fc05380152c762b52053c015014e02a450e832113e102ee3788c408153005418985c5232e029c05e890f017604c437086b10d4a1b9429680a9174e2e845558611074a01dc7d9826b1b2502a600a832115962b445648ad712520e9425d87e30fda1fbc3a0889909fe140c2bb80a9159902f60938125173d02ee00a88f51589029e1899197062e0c6c55683130b8a1b8435886e50a5a243c05340b38de22fb2053c31b062e27bc55c8607014e2ac2054c15b0ade05ec38940a7897624a409f83a50e3d02563fb87991bad01e64af87a309824cd41be88ab0bc501b62d585cd27121d32009c62d2a3a02fc828806d00f2173c9ea85d50d52168435185b1138e004c4f78a2503f628a46ed8a1c80271b8453583130a5a02541a68012812b27c44fe89ed25de102c0fe89fb11c2027a03cca2f14322a0c1288419216a3ba40f68dee80db414405f862d2a3a00549838a2f14322a0c01b82510832169c774965d029d01ae35485cb09e1019e7a390b280cb233c828874d00ba4c4a028d3070d8e4bd42d5905100a21d3490485fb0a1e1202031c9cd1ba9014636f9051119e16ac1c583f514e617e2027d3732df20b2a025cab303de2d1a024c40f059d01067f88df102b241c201fc1651f35004e04e8591002600fc737823321b100fe12082351c01004e8988e3104764312003d29b000e0e3c05f8049007e00b40488095284e004c46b403f8082012c1c5840307ee001c94d832b00a200fa025c0070ba9010600385d508060e1c1c583f708020124003838f017e4e9c94d84f5078a173c828804b113a52e48258037021a0454b6a922d2dda0324065885300d619cc0208fba8097173c82888b10166085a024c0070baa0e2c2594007800e013c259404180d6018c02583a90882337c3258cda800f4e2c0279199018622742e6938b009e4664061889d0196031c06492db0d66073c94d83c507ee0e141c3837b10ea100c0ec966307c2001c4db8041006e017c9e983011f76))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2d885ab0b964734148935f0dc259fc8e1805700760524b2192210296036413082f30dae018428a806b0072000c6c48f711e7e3e747c180e3008500e6335830124f623343088655007101ae649927b00d50186030806b060249ec5158165195901ae0018d931eca3ddc7a48fa103aa3e22030c0610bba0c04001806b1af64f440438a0080c31d0c030830114b20f646be40618bb218bc7c083d90cd500ee01d801b0026473400686ab00a21a8c9af80570b5e59fc2d593ed0522172c2d886d50122001c03a859700c2000c90c806b1b2235d427e80af0bba01ca057cd171a0e10646644087844601ce4e38d7c80d716f433d83d911fa08ec11789c71ed10186048801327da16ac028829100c201aca288dde80d7059429540618b7a0034028809100261b5400d85cb239a16bcb3f86ab0d464d7c02b85970cf601840b2815307b2357c7ed823b11f9018600680510122004c2d885ab003647342d7967f0b2e01842ee85d900d605444e38dd480d736d48a58d9c80c3004c8e685ab060100ee00993ed00a21a8c370801b239a0034355935f00ae470c2d7967f0b560a442e585b100ea54dc36a8091000e16f433d80610076165a030c0571d8e4fb40a496432442052c2f682f30dae215c1808fb91b163e7c7de8061037500ee763867b00d600ec117823b138e42ba01dc07307b200ec40e862a80e7424c0ac902a80d737846c581511b5500e64fd8a0913fa157c4fb401b8026175446785cd0d461b849f6805100360d343468649239a01d4006825b0b421aa43918091260e0d1c09880f71d4a03d49c58195029608a42cb82851b5e0ab2013d43d25fa0db412940138026006e003859a8027006c006807501aa037c00981252a8d004e03a800d00a2006c06a8837096a009c01c872b015e001c4ae966b262a16640488073002635e44ed83228027009c06a803900a2001c4ae966b262a12d4006872b015e01cc2cc80130c7601aa009c075001a014400d80d5106e001c01c895d2b9612d4013872b015e59ac98a8091119e00dc1d28d6b0026396a039c075001a014400d8837000e16640488073115e18ec1f283d9064605648104073801a006c04880510b7a19ec00180a700e63d547ad834d07b2212447e40738206005c1f283d91f4500e603a800d0036035406f809100a2001c098885301d6033c01c85590686065c826813a8073001c028801b01aa01d4006813110a603ac06780df004e12d405384f5010e07240ac80b1194e198c03983d91f4e3f0479580391f6102c60588419191a01dc62c40b1997601dc59b407388d601840478cd11a662fcc653866319de15fc20b80730cce1ffc16082c2810f214c0988f63016202a46628a330aba47b404340cf819e26d40b881971ec6157479740eb8036214c0988075001a035406f808f0122001c6bc8d910392072c23580a70262214c6c184b5001a01d433d8347069a02c42f98d851b0202a46bf828304d2234c91e40d5801a01d4a9a801b0122001c06a80eb12ba04c44298d8a81d7003403a95350036014408588530ce203aa085c091001a01d4a9a80d51bc2009c25a801b00a259ac3959315015e39546b681030796005c72541039f0e297206ac027001a01d4a9a801b00a2001c06a909b020659ac4ae931521260f6465384d91985040e09888531eb9035603a800d000e014400d80272a6a029c0b2815902e203546538bc91986040c4ae8c9510c6319a081cbc914ba094c2bd84bf1172319a06ac3e507b20354075966b0b324c548a6863b1f5503ae09885591f6d03564ae81311f6e3eac2888f24804f003403a9535004e42740488e65000e45b425a801b01623c2c009816502e23eec8b585450261009e0488007004e39b403a800d0036037c06a8d9302620a5c6b985990a8a004a06acde9024206642cb81971ba1009e03a800d003602440038027024205942cb90a3032e037c827812523c5009e0138f6500360144003800d02620a5c2cc89db0a8a233c14f90910e4632341e69098804f01d4006801b01aa12d40288347069a037c030808f0cf602c42f980eb16da336c6688c8d18d609446cf841b00ee009c88c40eb80c2023c0758d33172632ec20a80a31b3e01dc0138ef481d737e420c84ad1705037e5478a830832298a06ac091001a01d4a9a801b014e01440038e3f2112450c0b28f9b014e54ac09882971dfa16642a2863b262a44e40b98443191901ae00b80028037003405f80d1003603546278051012201d402f800d017e029c003859700d6037c7128aba81bf02fca7881eb00be14b436d883f0f0a1a6406f406b80d616642e681db1c51035600d800d017e014403a809100be001c46780d512ba166431d938b061d037e377800305aa063206ac5ab019a233c00680bf00a2481a00dc051001a02fc06a85ab119e264c0669601025a006a06ac051001a02fc03a8091014e001c47580d101aa0d7405f94f100be07ac9c592090bf6065421b80df0da21abc2e580eb0ef219ac1d140eb80be248435a86db107e1e1437788cd05aa28c206fc5591575035600680bf012201d402f80d101ee53c40358f1f019a07dc9c581d7032a03543468349069a08940c940d59e3e01d402f86d70292165a068c0590565006e78f801a819f33bc29e8ca6819b58dc2e7409180a2001c33b85d500bb01f42cd4051800e) (ReplayFast.packedGroup 6 0x14c0b480690dca0c4c8fc80e9017604840228a7b17d230ec6648d0f1ea207c43c5873f0096185c68c874f16f64a7c05182f70349012e372831323f205a40228c3b17d202ec0908f510f12203c0638d0f03e254ac034805301d217241b5840711f5011605d8121018e05a4372831323f2012c022829b1871011602586e523f202ec06381690626018c94f927101fe1a4c022406384061b948fc80bb05ba085c0b48053018e03a403180c1211e3832025c1690dca014c8fc8313018e03a405d82dd042e2e84101804a8183439406f404b97ce012c06090bb216102ee8fc86e502d2014c06380e9017629ec5f48d0f024a07c40ab40bb8dca05a405d805323f20c4c06380e9068601c4060414f8c0a1d6a05dd1f90dca0c4c0b48053018e03a41a1807101760634092820314f251b450840bb8176055a074c2ef13a65b440a582f9005e085c4518a49144628e453d8a791502080c0f883372155031e36f86a30b9e01a43b18131015a014c0b491f92716052c00380b3029e03a409280c702a6182c66540e9947228440748a7c818f049400181530146182c5be40c197422fa45a3957b17cd02b6ad7806880a705a403491f9245a030402982170432007c06480ac81831b7c80986a30df6173c42a848529bd014e916816923f2014c41c946b031d014e916816900d205b4063806b0182014c32040c7a3f2052c0a6801d018e02b20b6d22d02da015c192416da45a05a403491f902da24bc018818f82960d0a0b6d52b081105a694d806882bb07c40f68b6a80d34a4403440bd817a28dc0948a1c82af3d347ba815d1e2904d61df95d509dd01a612981350c2247e403b8069031a080c0b69645010609ac17c81e301920864676816902ae3f720b6c12123f2063c10b802f029605b20c7ce0d02d237520c6cba1024a28e2034c253031a01a4372825300ee47e409a8ba104060c4c5a3946d17ce001c5f682a914ce0d34702406984a601dc09a86110dca0c4c8fc80691472080c15e931103da28420c6d64504d6078c1e4406984a601dc09a86110dca0c4c8fc818d16a607b403482d5000e1e24a8b8c38831b1b941298077026a18441898203057a2ea4988878303da1e3c372831316b60b845c0413584a601dc09a818904a6063403b813504ca513403b83e300b604b46648be914f63c6c5bd938b03da028c6b0418d8dca094c03b813504ca06241f18be914f60494189836b071a343c30e8e5316f50626b22892509e504d65f48a7b024a094c0988ce70a7a0c246c740bb83e204d2034c1ed05aa1e243ae82470492080c1548c3c808b01a405d8c3d008a344205dc0e9017501a65be8b5316f2182c0344179a98624bc2e7839c82a73f0c796815d1ec901a610182bd0d86168c0f888df1012204c3c7875f0f1a0b94123815300d105ce09f83a50a6e16d481796d11f5d05be5048b2f17523f2c56e416587c22bca0a7c14f1a3901a618a806882c710d4943415b855200920a7c6f11a31050660386f1180502ce0598bf082770d8c1dd413583da2de2097c00713c5048e37986ef10d62a3208ec4c327921d4c2b9411b85ce0caa031c0631fb9046609f8da68227408c3f4410b81a6017c4794103929202fa04fc09f024e04a44f741018aa60404003830711b9040606a86f1141103e6032955081ef2adc55c83290c060e942978aaa81eb04944f84005a96e0012075c38112ed03a618a82448027045c00940e78b6e20a2071c6b501f1037e03888c6809b01343004005a372001206acabd08fa037c090813112962b4c18b8f510f061e3c15e80d5163650fc59e833715bd037e06f930715a5037e50293ed157a2c6c16b8ba90f161fac4948b110aa60a3427996ef068503569f6847c819f090c55680d5019e2b9c2a682532b224c1c56240cf819e035657b8087048647e45628aad13ea2ea43c18789101e001c97a809115de168ca8284b9153a0ed41b595e509d60c0a067c553048502c630c82f080cb1204b29966b00c902be65980070123024400a8c2317820c54576409198be2f043368091260e308a048c0910f0649b457681ed16c5024665883370f1e0244393825281234fb433640878de21272023c1f30b4a0afc128926d23ea563c3c48783008e1dc4411879528f209bc31986372632039c0ce8443051611b40d9923a80eb0afc0f9926d0f121e0c411879510ba1b9cb2340738556020cb2286e280c30aa40f6897f2a7901661b7861d03e2388449d40518cc224ac472868c808b170449d404382e2356a01dc0e9008900e690584de80370b5431c8015183500365428e0a80170e1c3f9855100b2002a004c015166e04040694007801a4b3c25793c1007641442d588cf07ea001c35280090bf1001e003800d095e4b3c2cd85890ef659ec401400d800e006c9b8800d007215b402180510b2a12d4039857313a601840354073a5ba2302035c131068501860068051000e00e400d856d0b2a01d40f44051800e003401c801b0ada16242c5967b1361006ea5d801a80870034003803900ea4dc42b69287132600749c5803b2c5616540f4403b800e01d42cd8589253100e6261835c8037003403a955b29a6166a009c2eb0295001e01c800d00a2004c00385bf0036553406681f70b9d001e00d8051000e003431d85988073003403a801b2a6e004c9f686d5012201442d086ab0d46)) (q (ReplayFast.packedGroup 6 0xdc6d486610496566c347408d8c0a5352045c61303be383a026c0ab009a022c04680a1002a1bbc48288bb000e023c0f891f51285028600380a1009902ae02686ef0de62792047c08f009902860a3808f8dde2712044c6d5000e522a038c1ed25d501ae0f680d480d3001c06a40638fa61e72026c0630006154c0458089009a23a4436930723be244a026c0030a9a14b4026885b000614b42a6804d00d21fb43c69589260e2182034c00302521534a1e8870809b013439d87870fce01a409584dd0d3e029c1674069925223ba026c08b01120132031c87f00d2275c03589bf000e277c46a8063130e23fc0458089011a4ea439e877110461a04138406390fe235403489d700d626fc045808f0112023447f893f1f1a1e6c3b887d11046018c1398c090c6d01ae03489d711aa4e7c4138775116a0224046895080d323fc43f88d501160224046893f28fe1e6c3ce87710fa21cfca3c93a9137e261c0318c01016d018e1b5808f01120234a3c89bf29d20e344b8404d824e068a025c093002a1b6c5ed8695217901161ac9524808736c4168403d8e5a05da014c029025900ce166948a8063190c49686468053050c368802900625af41f987c3026100c62a58029806200cc1cd96f3014200740a186d12d7a136c0188029005e0ac426682c90be20c440e3834102861b4416496bd099a136c2f8831126ce0074040803d00520d2c6db804325220bc2021ce5702c2030201ec4cd059217c4055403382860b24368813113b60e3417a84e680571dbc2e58304804724e44b581ef013d005eadb87bb1a4d000e2cc80230b3e005c23c8043005612dc06486e5008a13d48fc828d031204ec1a6800325ea0864113938b253a16fa015c02b0046005c021804509ea001c46e84c3256100ae3728023002e062402284f523f20a34021800301b2036c2cf970502764bd4003834d03f208641134023808a13d48fc80df002e167c0f1806a802f02b40fc8023015a00cc2cf84b1008a13d48fc95b30086000c36f892f0d4a012c276802b052a005a015c2dd042d005e0c38017005600f46b0822f1d9900f611d803c809747e402284f501be010c1ce8342804702b401185990aee167c25891f90dca011427a80df2b66000c1898071009a49242df80690dea012c0318a26815b167c25880ad2dde492453840ad808a13d43b191f901be02b49c593e7068502b6021804509ea56cc36f86a30ec647e406f8179068500ce011859f096200848cc803306f61032019c59f09621b94010919923f256cc01982170046011427a80df000614a41a68226813b088cb6b40238b3e011427a91f90dca56cc0018023015a0fec05d8529069a027205dc59f008a13d465c8023241229c2011d5b3008a13d401193f7078502b610c80dd28d101a649b80bd060224e4101814e80c7447c8824049ab5e01ca021d5af08f216642cf81e323f2011427a80df00d6167c0f1804928e201148fc86e509ea037c0218003089e0d3425282270b26036497a8218809707c451386f5223e11ba024c59f008a13d497a8a56808707e49c5804509ea47e40a586e52b5e086c97a91f926fe000c1868131069a0772011c4832341000e0228049004614dc06787b10092011401180030a6e033c56086f110320352001d1f90dca011402480230a6e033c97b876309ea0c4c031804b051a07e43e68df30f06000c4ff8a01120627f2001c78b0e7e1e0c09f81250006010c0518b0100d22bfa021caa300d22a92001c003034a013402140698b46227ca938aa11c222bf2025c063009201140118537019e26941b592f70ec6206406a86f10095018e02486e5008a008c29b80cf25ee1d8c18991f915a203d4567881901e618c406a40238046012402284f523f201a405680bb1556049403192f50ec62b440678135294102ee8fc804509ea01240118069015a04fc7948fe70686067c91680c2815b559c276406980460124372804509ea47e409096d105ba54ac41780c701d204fc7fa8069019e4bd4056406985ba20bc27a96d1027e3fd4a9580c725ee02ec0348ab8817713d4b68813f05ba4bdc10b8fff2a56048405d85dd0bb640bc839903a81d347e437280450092008c27a96d105ba54ac41780c702420c4c5558a9b159e03cc16a8789101e03a497b8ad1076a18c41b580d5125e1d3c94f40e98dca47e4555812106260114024802309ea5b4416e952b105e031c07982d50f12203c56780cf2aee4bd456840c7824213d497a87631292033c1df8f1b018e2b1c54d814515a1031e27a813f02e65bd474f4023808a47e44f8813f09ea031cb688049004627f44d280e91072289c7fa40e98ec60e340804023818e04844f791f913e2011425f80230af62822063c5bf0093011427a91f9018e03a40248aab13de393488f4049808a47e437284f5018e03a4a3a87ed0f1a027c189804881d3027c0988b071e52037eb7c8598818f1b9404f8045062647e42998ac915623d4415e87830f1e50fc58a833715b503066d981711fd102ee81c96d11f8502b627a817301ee01a63768b2880c707e47948f75027e03ca029c83d2ae901169488053008a4f0412940458dca4a440228063162e47e4565805325ea2c641898ab313f604947a88789101e2164af28afa80c7001c029c04501aa01149488326809705bc59a4045a5ea031c0fc80c7015a) (q (ReplayFast.packedGroup 6 0x31f44398a89024a24cc02f808b079d013e0a3806f0142212c04b883f0f0a532c09081470142212c04b883f0f0a042c0278a3d066e0494544404f9096025c41f81470142013c052817b00fd025e0a3804d0a82134c03780970db502963c2879724e6042a03fc11d0dde3b04544404f898625e4103884b009e484403f834702a902860a394e4812f1b5402686250c3e024c02f80d50c26001c0b3409181ae229a047c60900990036018800d04ba470203dc36f011d01d6246804c80b30dc4026401f80b2024400f4059a60e016200fc0c91a6e31dc00f80071a55007e00f803717062fcc02c801503e649b43c4880f012d007e0648d3717062fcc02c8015003e31dc0038d2b0e2201d46994059819202bc05280591a6e051c6944059814a033c0578059012234ac0578a8319de04ac62382bd00f62e0c0f982d30cae1e241b88373101e013466888f310ee34cc0ef803680f701ec026861d164901ee5418cef02562e0c0f982d30f121e2c40787eb029e3344af280a10a9601ea0a7c37309ae259202cc091014a033c0578d2b015e311c5c181f301422c94a808789101e1dc402c808f9032013202cc1f30c3a016447c8cd11a6612a404740a5815e024405240cf815e02445f940af800614b4022804d0aa615340578a2517462f5c5f2818b125204fc05387ed156a1cbc61540af8192000c2a68553008a013429680af186e29dc6728d09057a029c003866706e23412057c0af0192000c022804d0a5a5644622800718862b34061c1f1018502be0018553008a01342968a691862062c053813f17521e2c584872d185502960038d3681231bbc00f40879ea203ca03cc0f50915013603c8003014e013404385530cd649d43c587eb014a153412982bf0f061e3c048930700f215341298553183e24a451a40918d7a0cdc8f8408780f2000c2a9866b014e1534129804d010e31845228c5b1252033c3f6909703d607c48288090814b02bc026cbcb00f2126c03c804d00762ef2026c4bb029e2e7435f80871786029403c804d17621bc4393849d0f22001c028857512ea02420a7d30700f1051609494ec828737f483c81591fed02962a18078811b0194828408780f24c1c03c80030a9a094c2a98087000e127437885bd0149021e04880790006021c5a1854d0aa6094c5de80cf1e6a20443f589291441021e04880790006029c0678461011a204c3c682d524da04a40438078815f01e4001854d0aa6094c64b8c69014e401a052cc972b6202ba043c55318b501e60528091010e051c052808700f20242052c00712a5021e66180871792001c52e80a5002a2d9c04881f31986319c93680750f1232ec4078771019e023c79a84a9006e32342f78da8826b401c63d40ed83f203b2096c5cd014e31c2019c6d50065049e0008b2a8217305c5d48a4a806700cca4b40ad898648249c580ad1b8626ca080d50124da305207ec5ff17a103de5d68203157d010e0218597047a0fac1e894511b1103d637780f08157264c07485ab009620fc3c2801501ea02ac0f582d502421fca07ac0e90b5602ac00a804b107e1e140f5926d10ca0054025883f0f0a07ac3f282cd0d3e54540f5926d05aa21ec52340e9800e525a025c04b0de6024c00a86ef01d21bbc379804b01ea14fc07b40f58126005437786f300961b6ca4b80f501ef3404014cf1f0f4600a44af40e9abba238c36d404b800e012c04986ef01d2151407881f9026223347bb40e9abca001c00a85008097005404980e90dde048c36d86b717022fc40f9804a81d3001c37780e91a2903d6094890881d31adc29c86da809b2f2c19b8bb0808f0134023407980f21bbc5e581f1019d01e600a86ef179601e464b8e1f00b620fc02540798dde259c5e580f5012600540748c690706297c4a7807904a503d62de81f881d3024c00a80e9107e1bbc5e5804b0246387c13d8f1f0f4600a2074c80b0f0a042c479926d18c5037e89c8bb5227d03763ca87f5030205fc9d140db83da58e206cc33d06de17f2065c1ed02b50326378801e818f14f4ab640c3814e246a060c2bd29b9025e0468b2480f72fcc6858c77200e33ba022c557000500ee2a98002803f00ec69d800317ea0114624803b1a76007c654854f0aaa564c6864045807634ec365801f29ea32a201dcbf500762e14102801f1952011427b86f3107e34e4add807b10321a12022c61b164d007e0228b27012e34ec31280c100f620fc3c2801f1a5a2fd40f8926d18f1007e04b801f1a75030604b8d3b164e005418e8c48812f029c04b80c117ea01140618cf102524fb468684bb20a207ac467836b0071030e1058096818334b4593804500062fd405381f11236154c6784097964e01dc5c280971a5a2c9c69880c1260e3122060c31b2af502ee0538248812f2c9c03b83c512c24fb45938d310c220f14686880120d5016e09494b0808b150429b8d3b27da343201dcd2d003f001c96b401986c2025c1f9844f0f4a007c02d80450eca00649d3401f889e59fa000c03b0106422407e912b019603241558efd0102086c4928d95003e00848678f9b077a175c0e8800102a2084c80a82fd0a2e17c201dc08301fe45141558efd227e118c49296451f3644e45aa8a4d007502de6998a8f19065a0c68f40ada4124e2c0b14033932200ca055d49f017d02865928015188e0c545f9408f9e6a) (ReplayFast.packedGroup 6 0x140698b93025e025c0f98c83001249b43c5873f0f061fd45478d550ab6060492d86e9016e158416d85e080130014004402b8c060132006c0051311002e261801e800b033c005800529c9002e3798089000b042c00281f9001600340f680a7019e1b54098893905aa3db43c6832b108e012a006c00b000a00ac08580a7019e2e1c50a8b730c1e269a005c0050016033c8ee400b800a07e439287b100b620fc3c280cf0216029c0f6961705aa049452540058de60014085803103da001c9d3804f00be002c006405f814e012c41f878524da57b2027c005000e4e9c085803103da1bcc053865f009e1e343c388470096264402f86ef29e22a5468089dd19c1017e00285ad0de600ac36a847b003e1bbc67f8c8716920252027d26d10560b52015c0cf0056022c027805f0009022e377802b009620fc3c280a7019e03c45ff926d18f9017e70a8872805700142d9924d00be02ac367809b0056022c434835d0d5d022e01580bf00be02ac002924d013602b416381f7009a024c05387a3011500ae002805f01561b3c92685b3274e4cfc066965300561dbc45588db041e039c6b4844f0a25017e048810b009a189400680ad00bd024600285b3015a4144b4d88cf0122028408586d52716283c19580c714d603f2063c0a7228e3e5c31081b481230014b4d80910bae033c37986ef018d02b600285b320a236a4066928c8143131c0eb81ce80bf029c0454005800a049c02f80a10239017e00281270dde001c02f810b014e1b54379822d13c6321ca4a84a701b614b409184490e0900c6003822c800b049c00386d5292a00c4025883f0f0a001409380bf03d61bbc05382d501d2048c0028127017e001c02f80ad042903a633288cc8063049c0038105000a049c05f81eb0dde001c02f810b014e482407480310246134c36d883f0eda1e14a808a4316b2032c62b40318c1a00c2074c0e9024d00163778127017e07ac00386d5000a012c41f86f3020a08b44f1876d152a028c1398251190d0016377801f024e02fca78800702161b5411686f3020a278c54a8c570832028c00293fb26fe080c76f9209087100160938007017e08b4a78801f0dde049c003805f014e1b54379810513c62a5462b8419014604ac3e794e906d60014026800d011500160028f0a8257042c36a87872a26522a093c0cf0ff6049c377804f009620fc3c280a7019e03c45e28bfe824f049c3d88978824f1bcc02f80cf025604b43778a89024e1bbc06795bb1a8904b6067915c8257048c02f80a7019e1bbc5448cf50e362ffa093c0cf009a2ffc0538696823b080439241138a3a007a085c0cf1aba001c22f4103a792007a07ac1270099037e36c801e819f1bbc0a3804b107e1e1400a85bd019e2d7c078926d169d033e0a380df01260054025883f09ee033c3b6880b0b7a03c428080d310ee17242548c0706d61174aa58da881bf051c025883f1016024c2de80f511e5033e067822c81af15b400f40cf828e024c00a804b107e13dca4b40c9a852007a063c0c70a62351445f8d40818f001c6a68d01039e1d12061c36d0099025e5fe8c7b1a8e2a1c04b8cf30256030c00f8181097a029c03786e91171030e6a381b1012e33cc63d8bfd057e030c68985870cfe029c02680c72932368a061c0a717fa025c09a8cf2812f2e2c5fe80a718f62a1c09292750f161cfc3c487710a0a07e404b8cd310be028c0128ecf034609cc151832d068e24d204bcb2d0f62013404b807700e635ea04bcbfd014e1ec40268121165a249403b850503f20b543c5872d012e007c261926912b204ec6898df50a6e37ec0bb8369027213f465f85950285025e2ad8a8718f6245c0c08db880ff00bc493406f825626ea02dc04b012d00e62a6805b0072001c6929591260e315a01cc55700b6154c0378039014e155c026852d018e030c15f8ae28073029c2a6852d1a2a04a425d80f1007101be026806f06da33840038cd480b7155c026854d00b60db403f8cce815f0aa40f6898080ff5644057405b814e14b402d81290d3e0af426f80390fd21efc03f930715ad01fe0f6807e815f4c1c617405b80b6029c2ab804d0aa62f8c58a862300ee01845bb405b814e155c026854d0a5a031c02d407f8aae0134296862300ee0fc42468b6e80b701345608bd517e2390c311807702265562021c1f305a900ce5f7812514fd0046008846e8063003403f86d5009a1df4006809703d601fc02786d5009a00c430f8dbd29160dac24f83b88063003403f963f00621bccaed86db107e016c1dc403180fe525a006c0970436025c068804f00fe025c05780c92cd610cc12a84130b5a49340f5963f009a3c7c8d2803106d600349e783af008615ac2cd84890b2e187c01987890fa21bbc2238ce080874f3ca148595008500362d6800c80630cfc9e481d90061032602f80af012e58fc02786d5065653c490480c90b9604b2064c04d1832257c98a80de815f025c02780a589f602860688be0812f013c05f8e1b00fe58fc36a809702064b9438e852d0242313c36d883f0f0a1bbc37994951ea2315a04bc04f1c3601fcb1f804d01171b543be84a680ff001c027406f8e320132027c04d028e0284037804f0a821bbc6258cf50d720af418c812900b6031c68a9439107e0db400f86db19aa4f3402f404f809a1504377814718961ae4027806f0142)))) (q (q (ReplayFast.packedGroup 6 0x29c03e94930b4618c403ec0d30086522a034c0d50c9e036a02ed495066e1bc41628d9719d6047ca8987830f1e50fa02bc02d0321010602082bb030e166c2cc936b06560d3c0df81c3019205aa020c1870b3616649b580a70002001c19581f900f201047b68569019204c2026c1a91609011e023950900b6017ca4582a901c1011e16a878b005a2662021c1f3217a010a01ac1050142247409a402f81fa02ac48e8088805b365c051816c804b067406184e280473e6c0118f912baa3e4c0d781b91b063e5407f80848047069c0d28f9514ae3e4a000c023008a000405a40238002027c0128007127206a405a80030a9a029c01181f9005a12a4039803f121e432c6f883b703664322016c939072a434c02c80d902de0494530402580021c0200cc1ed19d5000600c88190076006400080a7006a217c0038005005e01e40fc807b1d9e431c0b1964500ee37c2000c03b0032001c01a800502423c7c0238489094212bc019802f0276065c03d8001006e059c0ca90590f820132000c0190076001c09080250bee00b42ca832b26d601e40fc82f3028637240008ff2808f006440c803b0032001c0908f1f006601e40fc804702ce00dc132819521a9011e00c80250d1500d601d80190952048415787b1000e3c7c2cd931d006a006401fc4a9111d00d6053807300f207e48648df10366432a017d509024a042a016c4f30b3e166403e8ca50685006601d801902a100963308819005a0494012402d807600243248007000a017c078885d1042203402d81a911f1009601d94ef007603f40a38007000a00240538047012100663788095024a022a007c18f03520352000c00104160062000c00f00020e241c982f0800300941c3802d014e0cac000402d81d60062012c005001e009430b8cea804b00b400780d50f620474200800509120dac95680d303de041422680a30faa1dd401282a3048204449708d60805b0bc4007c4af005900060078000805b12a40038079000a06a490a8019160a12d425083b1166200b40b88612805b12241b5800927ea20443e9844d0229006600c8387095e00ec19c40198076006200ec08f0356035200cc03702ce023c0d58068801f17142a284e900fa055401a8037001e0074010814b0d9e00ba007c5c5005a1514274807d02aa00d401b8cb9001e00fc002818f09ca0064254839900fe0d7c0a58c0b05fa599200cc07d02aa590c00c807f2e0a052201fc007071a0c2c5b240358b8a023c01581ab00d20012017c54509d201f42e281552c8632e4272800f005e0e4c02b80050dfe06a408a402f8b2a00b401a81170d5e16ac0028ebf031e526400cc4530dfe0412007c02f01ce052a000c0a700fa00040078e3b035e44f465c80e50a362572007c0a700fa00040168199035a38d423b835919724c148d78f1f0f461304072851b021a0ac400c876101ae38dc9b984548003029c000807d1c7e003c0ba9146801f029c03e803f1c7d00060539145000238fc0cd81b3228e44fc2a2800f2ba900060538000801f01742ca800f01e9017602e80b91c7d00fe01f90888173422405c803f89d200fa05cc55901721b820dec18b1b5a063406b802f2df9055ea848007000a01ec0ab404d87de01320ddc3c7009906e61e8804c836f0f3402641b387a601320d8c3df009906be1ec804c835b0f54026407780ee01320d5c611009906a630e804c834f0f7402641a5879601320cfc3e50099067629e804c83370fa4026419987da01320cbc537009906561d2804c8327188c026418f8c2a013200fc56f003d06362b9801e831710bc00f41898862007a0c3c58b003d06162c3801e82bf132400f404182be01020c1c0a703c105fe053847482f3029c255417788ee4d6a0b9c0a72c2d05c612b82f080c3029c03040a5871a02942ea416f86de0132083cd7b045e3da204dc2bf057a026a080d509020e0402056c1f32a42010c1b587892cae1dc404c81d304e9025e0938e2d015900c601887b11609001600280968067001401940f7800a03da076c00501d9041e0028106823f001408f4017800a005a00dc005003502a600280a881f7001407d4037800a00da0b6c005143505a600288f682c700146f74161800a58a20adc00512ad056600295c082af00148be40c5800a03120a9c00518dd05460028182829f00143264147800a21f209cc00513c104d60028d22825f001461f412d800a31d2095c00517dd049e0028c2c82470014666411d800a337a08ac005140d042e0028a62820b001454940fd800a2862078c005176d03a60028bac81b7001459f40d3800a2e5a067c005173503360028d56818f001467140bf800a322205bc0051a4d02b60028c6a815700145ae40a1800a321204dc005183502560028c128127001462a4091800a293a045c005152d02260028b7e80bf00145a6405b800a2afa027c00515a9012e0028a7e8063001458940098012013c4f14009800a320c5c980d3025e025c0f98031003e012c0c2800924da1e243b88a8f19b6217c01294e3099638e4151812503fe0e82027c00501a62e4c097809703e6320c004926d0f12203c018801f009606140269577006e130c4ec84a9124649a43bd86691006232a025c00519062e4c069812f012e07cc018801f001249b43c587eb0f12203c4ec8cfb047e278c0a78cdb09521dec21381148063) (ReplayFast.packedGroup 6 0x114002400f800a0114007800b0036007402c95c2803b000400595c3000a000c29684e30de21fa4560898f2b7d006e004800b00022fb45ef80d500b250f43f4880f123e2d2a00ccd8303663e4a00bc47301a9005604e8106801b064c0d481b5000e24e2005c03b000900269f68005803e00340058001003a006400a8009014e008416b86cf0ec224c400280d30272522c05080d5002e05fc128881f06160a8c038807702060264417892507fd001600f88190012029c014800700f207e4002801f003637dcb2281028053001c03c805b005a485200dc009035201dc4798ded102605843c6801a8043007c0068015014e002400c800100520cac020814d0042001c0fc80791eda3fc4a958df702a6015c6f887b100ed008600f802901a6033409a80a102fa024a00ac01d0b66006400f800d00160004014802f002a1b3c357842301a604e4a4580a101aa01fc0de885f020a07b40fc8021008e0214767832d02363b42017c00d0002007401780071c2a36a46e380790162092c209818b00620244080809501e2017c07494ef02ae38b403194e88063001c002801f0f121e0c40787950b9201ec04b80c6805f006400f8029019a04d4050805d0125006633d9495003a006400485b3003e00340058001037a029c33d8d9719d60644035816c803318b433d8d9719d603440ad4017800a007c06a80a1030607c41788da52a4100360068017019e15ec02f801f000200a4053802e802f0064003800d097e000400e801f0052005c70a8dc70e5201e420986cf006202443c187f521a215940458181017d00c625f809501e253bc074857b0661005e00c8007000a003425f8001003e002403c8017012a03c4a77805b0af606048ec87f90fee542440687b1035223ca00bc007000a169400f8029005a005400b809b260500b600380050b4a007c0569521008601ec40c804c803300c40b6802d002a003425f8001292a0064675819102b60b5445c87890af61d7401980cc805b029ca4a802d003e0034000802919d607b404887890eba00cc066857b006900ce0f6801f0f620aa40c98032805b00c4a84810b023a049c675802d00a900c60538001087a525400c815b03220604023400d803e00a4044800d003e00a4096801f005204ac003800503e6000431c878b0e7e012c0c0813d0346068434d8122801b007c014800c8043034c08e80a30209007600e800700410076010801f005226740108037003e00a400e8031274e0804337814f21b2013c14895d50ba1013e01b801d003e00a40339169032a04ac0f68088806300dc00e8021003e00a490483bf0062019c03481950256013c09a406980023ecc49280771cb9013e00f802924120efc0108037003a00c4033800103d6013c0374067806e007400f802900d203ec064806680df00dc00f8029019e0224b62864f032a01d4033d16902ca4582027c0a705520b543c4875d006701dc05d4031814a007a010c07d000a00dc00f84d5004200cc302816700b648540278031014e55d43c4880f00f60ed2019c0a70042007c40c8037000a168c03c85c310261e340fc8037003e00a4391806721aa03dc0ca9501025d008600f81f900f200dc00285a300520054010808302ce0f6c86a81950256022401980428043007c00481f900f200a401b80e3000a01bc010808302ce02046ff807701b603ec32a85b880df07e403c806f0107206400f406f801200dc00f802902ce0efc86a80fb02d201dc32a8dff21b226840414057801602a200fc0572926007a02bc057003e19ec0ad406b83da56040654057803e1bc406780b5014e007c33d8ceb057e0b3c3c487710de233fca7d80b70322032c06395c700ee064c030401f803e015c03584af111d01ae00f8057007e007c00381f900f20004062839502623dba02bc05703f2001c00f4057803e001c03c80a700021d1a012c533121a096200fc02500ae522c67f8105014e0284069800124ea1e0c3ca9007026a01ac04f815f030a00244a2801e80d71e5425e818101ba023a02bccff00ae028409a948b023e401a02bd48b19fe028415f807d000a041402b80df030a016405581590a5a1e8202bc10519fe0284a4584bd0302015c05380cd0dd201ba02bc1052916000408f88b8804b522c0008cff023a034c02b869d014e53ec16781350f161cfc3f580a1004a039406c405781a6522c035948b00ae0afc0504057823a33fc02b80c301a6522c00080cd05a61e0c3c5873f01c204d406b80d881cb04f40c840e189761af437c40d98a9606142cc4057a916000467f80d905a61e2c3f584e30a5a37cc02b40d98d3e0af427080930fda005484b40d7814204f408240d1801205e4a4a40ab82be007c06b85690a45027e2d6818b02264c846d6854903ca027a038c07102e502a605580a88193035403a8b048173061c00f40a9831a556c00f409f82be1972014c8e10152001404f80b9035200a490a804f0162002402d82bd01dd02e647080290656029c05488e101d902a678f80d10152027c2ea84e905ea173a055c10f0676149409b40a980524d4c086898a813f2064470888700fa3c7c2a3802909820eaa048c0a705a9023e7c68008810b0afc16691f50f1205ec0c08771001609cc0c680a30316047203fc00b0ec21b3c2d981330212062437b405780ae02a203ec001000a00dc2d1833900f2)) (q (ReplayFast.packedGroup 5 0x600b80130012005400081f1002207b40618b8900320572000c005002a07e40058131002e000c000800d034e067c6bd936b1ee500060fc800b026200047bb4015800a003c0fc800b02620ca40018313001200740118a6b10ce00547bb80bd1272014c4b54015800a0084007800b0262005c194800d002a090493c8f6a8047002c09880171ede00348694021801604c400b8d7b001a37fa00ec005001e0ca41898009000614b4079801113a2289a00dc0010006003c9f6801700260ca418980090a5a002c6198ce900ee3d4409f803d0f15005e0028017001e004c06a83290012002c9f6801915f22b1cac88afa803300fc0074017800a002400b8129087a004c06a8007000614b400593ed008a0e5418180270fda1e34002800f001604c400980d5000e0ca4189800903f2021c7b740178016005c58780050016003c00980d5000e2c2c1948ac9087a002400080450606030454f4017800a002c007801301aa001c585843d065201445868045072a0c0c01581f90022434a009c005008a0004009800f06520c4c004800b002e064c03b8019015e2d4200cc0050002011403b81930006003c9f6801306260024296800b057a3d44030878b16e21cb4ab940178016004c4e040118012002c0084013800a000c00786f1001200e4022800127da002c098832906260124009840f29f62c7a009c19300ee364a007c005008a001448780050dc21b240058001014e04c40114009800a0114002800f0012002c000813100360ca40099645072a470c003814b002e01dc6c98d7503262fb409f8baa802f002c0078013072a001c00b4013800a006c194800b02620024000801315662ac4560801d1556009409f8f212c860534ab380b880270014001800b02620024000807700263ea46c38d9526d63e8c0dc8fa48027001403b800300360ca436e800b02620024000801f1b2606940d38d891b1a05dc4b7801301f2006200fcd9526d6007c7d981a71f59007e0d281bb1f7d006e002800b026200240018001014e006c7c8801d00ee360c6ca936b1f2606ec7ca401d801e002cb1a401b800a002c09880090002029cb228d83121e01dc55c95d5156606547c94019801e002400581a900ee2f3c5f38bd9174a030c08c400f800a011400780090032007c00d801d17f5007e002803f121d00760028019001e0024505930720a2594c240401b800a4c1c0464019801e0024005801b000204c400c401b802e0024059807702820014004800b000204c40ca8049076e362200cc00717ce2adc5fb8073076e01dc0ca8d88801f001400d800f0012002c09880a7000212a4039803f121e3e541db80188037) (q (ReplayFast.packedGroup 2 0x285c52081ed0289004600280170026003c19483130012000c296866705fe0af40f68b56801b006c002400b86d6002c0098001000e06d4098800d036206dc0cf8fb31f7e233c036400d800a000c0058013001e000400381b5001a04c419493ed003e00846c9920900ca06941df8d88801b0dac00081eb0ba9) (ReplayFast.packedGroup 0 0x28045000a005c009800f06520024001852d0002001c005800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34660 : (runProg 6 (evenMask 217) (s34660,get4 s34660 0) p34660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h96 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s34660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R Z7225 u116 116),(R u1 Z3 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4916 u78 78) u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1857,(R Z5408 u90 90),Z1857,Z1857⟩,⟨Z2668,Z6805,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4116 u78 78),(R Z7419 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5028 u78 78) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2887 64),Z6892,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4308 u90 90),Z7604,(R u71 Z370 71)⟩,⟨Z1385,(R Z5143 u84 84),Z1385,Z1385⟩,⟨Z2212,(R Z5787 u127 127),Z2212,Z2212⟩,⟨Z3337,Z7006,Z3337,Z3337⟩⟩,⟨⟨Z609,Z4572,Z609,Z609⟩,⟨Z1746,(R (R Z5284 u86 86) u127 127),Z1746,Z1746⟩,⟨(R Z2425 u48 48),Z6737,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3551,Z7106,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,Z7265,(R u65 Z23 65)⟩,⟨Z973,(R (R Z4940 u78 78) u90 90),Z973,Z973⟩,⟨Z1895,Z5445,Z1895,Z1895⟩,⟨Z2684,Z6825,Z2684,Z2684⟩⟩,⟨⟨Z265,(R Z4166 u84 84),(R (R Z7484 u80 80) u116 116),Z265⟩,⟨Z1177,(R (R Z5065 u84 84) u86 86),Z1177,Z1177⟩,⟨(R u112 Z2064 112),Z5678,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6915 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,Z4358,(R Z7658 u116 116),Z440⟩,⟨(R u12 Z1408 12),(R Z5167 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2236,(R Z5813 u127 127),Z2236,Z2236⟩,⟨Z3390,Z7045,Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4620 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R Z5318 u90 90),Z1765,Z1765⟩,⟨Z2507,Z6753,Z2507,Z2507⟩,⟨Z3608,(R Z7143 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7294 u80 80),(R u1 Z40 1)⟩,⟨Z989,(R Z4963 u78 78),Z989,Z989⟩,⟨Z1928,(R Z5480 u127 127),Z1928,Z1928⟩,⟨(R (R Z2766 u118 118) u125 125),Z6848,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4206 u86 86),Z7518,(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),(R Z5706 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z6937 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,(R Z4416 u93 93),Z7753,Z519⟩,⟨(R u96 Z1584 96),(R (R Z5193 u86 86) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u12 Z2262 12),(R Z5856 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3458,Z7062,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4688,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1816,(R Z5357 u90 90),Z1816,Z1816⟩,⟨(R (R Z2581 u54 54) u58 58),Z6769,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3658,Z7167,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4063 u78 78),Z7358,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u86 86),(R Z5002 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1981 7),(R Z5527 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨Z334,(R (R Z4260 u90 90) u93 93),(R Z7576 u116 116),Z334⟩,⟨Z1363,(R (R Z5113 u84 84) u93 93),Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5751 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6969 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4506,(R Z7825 u116 116),(R u12 Z555 12)⟩,⟨(R u65 Z1698 65),(R Z5249 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6717,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R Z7078 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),Z4724,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5380 u90 90),Z1832,Z1832⟩,⟨Z2634,(R Z6787 u80 80),Z2634,Z2634⟩,⟨Z3696,(R Z7192 u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7232,(R u1 Z7 1)⟩,⟨Z941,(R (R (R Z4920 u78 78) u84 84) u127 127),Z941,Z941⟩,⟨Z1866,(R Z5412 u90 90),Z1866,Z1866⟩,⟨Z2672,Z6811,Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4126 u84 84) u90 90),(R (R Z7451 u80 80) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5046 u78 78) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R (R Z5586 u93 93) u127 127),Z2030,Z2030⟩,⟨Z2914,Z6896,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),(R Z4316 u93 93),(R Z7616 u116 116),(R u1 Z392 1)⟩,⟨Z1389,(R Z5149 u84 84),Z1389,Z1389⟩,⟨Z2219,Z5793,Z2219,Z2219⟩,⟨Z3357,Z7021,Z3357,Z3357⟩⟩,⟨⟨Z623,Z4584,Z623,Z623⟩,⟨Z1753,(R Z5300 u86 86),Z1753,Z1753⟩,⟨(R u112 Z2429 112),Z6741,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3568,(R Z7116 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R Z7270 u116 116),(R u65 Z28 65)⟩,⟨Z977,(R (R Z4947 u78 78) u90 90),Z977,Z977⟩,⟨Z1900,(R Z5453 u127 127),Z1900,Z1900⟩,⟨Z2691,Z6832,Z2691,Z2691⟩⟩,⟨⟨Z270,(R Z4172 u84 84),Z7491,Z270⟩,⟨Z1195,(R (R (R Z5072 u84 84) u86 86) u127 127),Z1195,Z1195⟩,⟨(R u112 Z2070 112),(R Z5686 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2961 121),Z6922,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4368 u127 127),(R Z7683 u116 116),(R u12 Z456 12)⟩,⟨(R u96 Z1427 96),(R Z5178 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2240,Z5825,Z2240,Z2240⟩,⟨Z3428,Z7049,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4640,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5323 u90 90),Z1788,Z1788⟩,⟨(R u57 Z2525 57),Z6757,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,(R Z7150 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7299 u80 80),(R u1 Z45 1)⟩,⟨Z996,(R (R Z4970 u78 78) u93 93),Z996,Z996⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5487 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z6856,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4220 u86 86),Z7524,(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5092 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z5720,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),(R Z6942 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4472,(R Z7768 u116 116),(R Z541 u76 76)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5204 u86 86) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2271,Z5864,Z2271,Z2271⟩,⟨Z3472,(R Z7066 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z759 12),Z4699,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1820,(R Z5361 u90 90),Z1820,Z1820⟩,⟨(R (R Z2586 u54 54) u58 58),Z6773,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3666,(R Z7173 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u78 78),Z7380,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5013 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,(R Z6876 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),(R Z4275 u90 90),(R Z7586 u116 116),(R u7 Z338 7)⟩,⟨Z1369,(R Z5129 u84 84),Z1369,Z1369⟩,⟨Z2177,Z5758,Z2177,Z2177⟩,⟨(R u64 Z3221 64),Z6976,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4524,(R Z7832 u116 116),(R u12 Z559 12)⟩,⟨(R u65 Z1704 65),(R (R Z5257 u86 86) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2334,Z6722,Z2334,Z2334⟩,⟨Z3525,Z7082,Z3525,Z3525⟩⟩,⟨⟨Z859,(R Z4730 u127 127),Z859,Z859⟩,⟨Z1836,(R Z5385 u90 90),Z1836,Z1836⟩,⟨Z2655,(R (R Z6791 u80 80) u116 116),Z2655,Z2655⟩,⟨Z3712,(R (R Z7200 u80 80) u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7249,(R u1 Z14 1)⟩,⟨Z961,(R (R Z4928 u78 78) u86 86),Z961,Z961⟩,⟨(R Z1870 u116 116),(R (R Z5416 u90 90) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2676,(R Z6816 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4136 u84 84) u93 93),(R (R Z7466 u80 80) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5053 u78 78) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z5663,Z2053,Z2053⟩,⟨(R (R Z2929 u116 116) u128 128),Z6900,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R Z7625 u116 116),(R u65 Z421 65)⟩,⟨Z1393,(R Z5154 u84 84),Z1393,Z1393⟩,⟨Z2224,Z5804,Z2224,Z2224⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨(R Z647 u78 78),Z4598,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1757,(R (R Z5306 u86 86) u127 127),Z1757,Z1757⟩,⟨Z2440,Z6745,Z2440,Z2440⟩,⟨Z3574,Z7129,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7276 u116 116),(R u65 Z32 65)⟩,⟨Z981,(R (R (R Z4951 u78 78) u90 90) u127 127),Z981,Z981⟩,⟨Z1914,Z5465,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),Z6838,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4180 u84 84),Z7497,(R (R Z297 u78 78) u86 86)⟩,⟨Z1205,(R (R Z5078 u84 84) u90 90),Z1205,Z1205⟩,⟨(R u112 Z2074 112),(R Z5697 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4384 u93 93),(R Z7732 u116 116),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5184 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2245,(R Z5831 u127 127),Z2245,Z2245⟩,⟨Z3441,Z7054,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,(R (R Z5328 u90 90) u93 93),Z1797,Z1797⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7155,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7310,(R u65 Z65 65)⟩,⟨Z1032,(R (R (R Z4978 u78 78) u93 93) u127 127),Z1032,Z1032⟩,⟨Z1957,Z5504,Z1957,Z1957⟩,⟨Z2832,Z6860,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z326 71),(R Z4240 u86 86),Z7539,(R u71 Z326 71)⟩,⟨(R Z1312 u58 58),(R Z5097 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z6950,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4480,Z7799,(R u12 Z547 12)⟩,⟨Z1659,(R Z5212 u86 86),Z1659,Z1659⟩,⟨(R u112 Z2279 112),Z5869,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3500,(R Z7070 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4706 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z5369 u90 90),Z1824,Z1824⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6777 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3675,Z7179,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4087 u78 78),(R Z7401 u80 80),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5018 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5548 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),Z6884,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4280 u90 90),Z7590,(R u7 Z342 7)⟩,⟨Z1374,(R Z5134 u84 84),Z1374,Z1374⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5767 u127 127),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6983,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4547,(R Z7844 u116 116),(R u12 Z564 12)⟩,⟨Z1726,(R Z5268 u86 86),Z1726,Z1726⟩,⟨(R (R Z2345 u110 110) u125 125),Z6728,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3531,Z7088,Z3531,Z3531⟩⟩,⟨⟨Z879,(R (R Z4906 u78 78) u84 84),Z879,Z879⟩,⟨Z1844,(R (R Z5389 u90 90) u127 127),Z1844,Z1844⟩,⟨Z2659,Z6796,Z2659,Z2659⟩,⟨Z3718,Z7205,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7261,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z4935 u78 78) u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R Z5428 u93 93),Z1879,Z1879⟩,⟨Z2680,Z6820,Z2680,Z2680⟩⟩,⟨⟨Z247,(R Z4150 u84 84),(R (R Z7472 u80 80) u116 116),Z247⟩,⟨(R u71 Z1171 71),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2058 112),Z5674,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4336,(R Z7641 u116 116),(R u65 Z428 65)⟩,⟨Z1398,(R Z5160 u84 84),Z1398,Z1398⟩,⟨Z2232,Z5808,Z2232,Z2232⟩,⟨Z3384,Z7041,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4614,Z653,Z653⟩,⟨Z1761,(R (R Z5311 u86 86) u127 127),Z1761,Z1761⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z6749 u80 80),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3593,Z7134,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R Z7288 u116 116),(R u1 Z36 1)⟩,⟨Z985,(R Z4957 u78 78),Z985,Z985⟩,⟨Z1922,Z5475,Z1922,Z1922⟩,⟨Z2757,Z6843,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4186 u84 84) u127 127),(R Z7510 u116 116),(R u7 Z309 7)⟩,⟨(R u96 Z1228 96),(R (R Z5083 u84 84) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,Z5702,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z6932 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4404 u93 93),(R Z7746 u116 116),Z493⟩,⟨Z1568,(R (R Z5189 u84 84) u127 127),Z1568,Z1568⟩,⟨(R u12 Z2252 12),(R Z5836 u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3452,Z7058,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4682,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1808,Z1808⟩,⟨(R u121 Z2550 121),Z6765,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z7160,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4056 u78 78) u86 86),Z7329,(R u65 Z69 65)⟩,⟨Z1046,(R Z4997 u78 78),Z1046,Z1046⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5508 u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2843,Z6865,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4250 u86 86) u127 127),(R Z7566 u116 116),(R u71 Z330 71)⟩,⟨Z1346,(R (R Z5103 u84 84) u93 93),Z1346,Z1346⟩,⟨Z2151,(R Z5746 u127 127),Z2151,Z2151⟩,⟨(R u64 Z3089 64),Z6959,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4494,(R Z7813 u116 116),(R u12 Z551 12)⟩,⟨(R u65 Z1689 65),(R (R Z5221 u86 86) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2292 u76 76),Z6713,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3506,(R Z7074 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),Z4716,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R Z5376 u90 90),Z1828,Z1828⟩,⟨Z2619,(R Z6783 u80 80),Z2619,Z2619⟩,⟨Z3690,(R Z7186 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,(R Z4104 u78 78),(R Z7408 u80 80),Z164⟩,⟨(R u7 Z1132 7),(R Z5023 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),Z6888,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4296 u90 90),Z7594,(R u71 Z363 71)⟩,⟨Z1378,(R Z5138 u84 84),Z1378,Z1378⟩,⟨Z2196,(R Z5782 u127 127),Z2196,Z2196⟩,⟨Z3321,Z6994,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z572 12),Z4554,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1740,(R Z5279 u86 86),Z1740,Z1740⟩,⟨Z2412,(R Z6733 u80 80),Z2412,Z2412⟩,⟨Z3546,Z7096,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4911 u78 78) u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1849,(R Z5404 u90 90),Z1849,Z1849⟩,⟨(R Z2663 u116 116),Z6801,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,(R Z7213 u116 116),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7226,(R u1 Z4 1)⟩,⟨Z926,(R (R Z4917 u78 78) u84 84),Z926,Z926⟩,⟨Z1859,(R Z5409 u90 90),Z1859,Z1859⟩,⟨Z2669,Z6806,Z2669,Z2669⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4118 u78 78) u127 127),(R (R Z7421 u80 80) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5034 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5582 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z6893,Z2888,Z2888⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4310 u90 90) u127 127),Z7608,(R Z386 u80 80)⟩,⟨Z1386,(R Z5146 u84 84),Z1386,Z1386⟩,⟨Z2213,(R Z5788 u127 127),Z2213,Z2213⟩,⟨Z3351,(R Z7007 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4576,Z615,Z615⟩,⟨Z1749,(R Z5290 u86 86),Z1749,Z1749⟩,⟨(R Z2426 u48 48),Z6738,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3563,Z7111,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7267,(R u65 Z25 65)⟩,⟨Z974,(R (R Z4943 u78 78) u90 90),Z974,Z974⟩,⟨Z1897,Z5448,Z1897,Z1897⟩,⟨Z2685,Z6826,Z2685,Z2685⟩⟩,⟨⟨Z267,(R Z4168 u84 84),(R (R Z7486 u80 80) u116 116),Z267⟩,⟨Z1182,(R (R Z5067 u84 84) u86 86),Z1182,Z1182⟩,⟨(R u112 Z2067 112),(R Z5679 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z443 12),Z4362,Z7659,(R u12 Z443 12)⟩,⟨Z1409,(R Z5168 u84 84),Z1409,Z1409⟩,⟨Z2237,Z5814,Z2237,Z2237⟩,⟨Z3424,Z7046,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4628,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1770,(R Z5319 u90 90),Z1770,Z1770⟩,⟨(R u57 Z2509 57),Z6754,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7145,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7295 u80 80),(R u1 Z41 1)⟩,⟨Z990,(R (R Z4965 u78 78) u127 127),Z990,Z990⟩,⟨Z1931,Z5482,Z1931,Z1931⟩,⟨(R (R Z2767 u118 118) u125 125),Z6850,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4208 u86 86),(R Z7520 u116 116),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),(R (R Z5088 u84 84) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),(R Z5707 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z6938 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,(R (R Z4419 u93 93) u127 127),(R Z7757 u116 116),Z535⟩,⟨(R u96 Z1585 96),(R (R Z5196 u86 86) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2263 u48 48),Z5860,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3469,Z7063,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R Z4690 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1817,(R Z5358 u90 90),Z1817,Z1817⟩,⟨(R (R Z2582 u54 54) u58 58),Z6770,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3661,(R Z7168 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4064 u78 78),Z7359,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5010 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u7 Z1984 7),(R Z5528 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z6871,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z335 7),(R Z4266 u90 90),Z7578,(R u7 Z335 7)⟩,⟨Z1364,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1364,Z1364⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5752 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6970,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z556 12),Z4508,Z7826,(R u12 Z556 12)⟩,⟨(R u65 Z1700 65),(R Z5252 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6718,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,(R Z7079 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z4726 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R Z5381 u90 90) u127 127),Z1833,Z1833⟩,⟨Z2635,(R Z6788 u80 80),Z2635,Z2635⟩,⟨Z3707,(R Z7195 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R Z7236 u116 116),(R u1 Z11 1)⟩,⟨Z942,(R (R (R Z4921 u78 78) u86 86) u90 90),Z942,Z942⟩,⟨(R Z1867 u116 116),(R Z5413 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2673,Z6812,Z2673,Z2673⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4128 u84 84) u90 90),(R Z7461 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5049 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2031,Z5654,Z2031,Z2031⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6897,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4322,(R Z7621 u116 116),(R u1 Z398 1)⟩,⟨Z1390,(R Z5151 u84 84),Z1390,Z1390⟩,⟨Z2220,Z5794,Z2220,Z2220⟩,⟨Z3359,(R Z7025 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4586 u127 127),Z625,Z625⟩,⟨Z1754,(R Z5301 u86 86),Z1754,Z1754⟩,⟨(R u112 Z2431 112),Z6742,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3569,Z7124,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,Z7272,(R u65 Z29 65)⟩,⟨Z978,(R (R Z4948 u78 78) u90 90),Z978,Z978⟩,⟨Z1902,Z5455,Z1902,Z1902⟩,⟨Z2692,Z6833,Z2692,Z2692⟩⟩,⟨⟨Z286,(R Z4177 u84 84),Z7492,Z286⟩,⟨Z1198,(R (R Z5073 u84 84) u90 90),Z1198,Z1198⟩,⟨(R u112 Z2071 112),Z5693,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R Z4374 u93 93),(R Z7695 u116 116),Z459⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5180 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2241,Z5826,Z2241,Z2241⟩,⟨Z3430,Z7050,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,(R Z5324 u90 90),Z1789,Z1789⟩,⟨(R u121 Z2535 121),Z6758,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7152,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7300 u80 80),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z4973 u78 78) u93 93),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5498 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z6857,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R Z4234 u86 86),Z7526,(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5093 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2123 121),Z5722,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),(R (R Z6944 u80 80) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4474,(R Z7792 u116 116),(R Z543 u76 76)⟩,⟨(R u96 Z1637 96),(R (R Z5205 u86 86) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u112 Z2273 112),Z5866,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3473,Z7067,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z769 12),Z4702,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1821,(R (R Z5362 u90 90) u127 127),Z1821,Z1821⟩,⟨Z2596,Z6774,Z2596,Z2596⟩,⟨Z3668,Z7175,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4080 u78 78),Z7392,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5015 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5540 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z6879 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),(R Z4276 u90 90),Z7587,(R u7 Z339 7)⟩,⟨Z1370,(R Z5130 u84 84),Z1370,Z1370⟩,⟨(R (R Z2183 u110 110) u122 122),Z5759,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3231,Z6977,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z560 12),Z4532,(R Z7838 u116 116),(R u12 Z560 12)⟩,⟨Z1712,(R Z5262 u86 86),Z1712,Z1712⟩,⟨Z2336,Z6724,Z2336,Z2336⟩,⟨Z3527,Z7084,Z3527,Z3527⟩⟩,⟨⟨Z864,(R Z4732 u127 127),Z864,Z864⟩,⟨Z1837,(R Z5386 u90 90),Z1837,Z1837⟩,⟨Z2656,Z6793,Z2656,Z2656⟩,⟨Z3713,Z7202,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7253,(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z4929 u78 78) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R (R Z5417 u90 90) u127 127),Z1871,Z1871⟩,⟨Z2677,Z6817,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4142 u84 84),(R Z7468 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5054 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u48 48),Z5666,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6901,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,Z7626,(R u65 Z422 65)⟩,⟨Z1394,(R Z5155 u84 84),Z1394,Z1394⟩,⟨Z2226,Z5805,Z2226,Z2226⟩,⟨Z3378,(R Z7038 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4602,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1758,(R Z5308 u86 86),Z1758,Z1758⟩,⟨(R Z2453 u127 127),(R Z6746 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3575,Z7130,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7281 u116 116),(R u65 Z33 65)⟩,⟨Z982,(R (R Z4952 u78 78) u93 93),Z982,Z982⟩,⟨Z1919,Z5470,Z1919,Z1919⟩,⟨(R (R Z2741 u54 54) u61 61),Z6840,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4182 u84 84),(R Z7499 u116 116),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1206 u32 32),(R (R Z5079 u84 84) u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2075,Z5699,Z2075,Z2075⟩,⟨(R u57 Z3019 57),Z6928,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4388 u93 93),(R Z7739 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5185 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),Z5833,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3443,Z7055,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1799,(R (R Z5330 u90 90) u93 93),Z1799,Z1799⟩,⟨(R u121 Z2544 121),(R Z6762 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R Z7156 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3907 u86 86),(R Z7318 u116 116),(R u65 Z66 65)⟩,⟨Z1038,(R Z4992 u78 78),Z1038,Z1038⟩,⟨Z1963,(R Z5505 u127 127),Z1963,Z1963⟩,⟨Z2834,(R Z6861 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z327 71),(R Z4245 u86 86),(R Z7544 u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5099 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2131,Z5741,Z2131,Z2131⟩,⟨(R Z3069 u127 127),Z6953,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z548 12),Z4482,(R Z7801 u116 116),(R u12 Z548 12)⟩,⟨(R u1 Z1663 1),(R Z5213 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2280 112),(R Z5870 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3501,(R Z7071 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R Z4707 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R Z5371 u90 90),Z1825,Z1825⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6779 u80 80),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3677,Z7181,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4088 u78 78),(R Z7403 u80 80),(R u12 Z156 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5019 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z6885,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z343 7),(R Z4284 u90 90),Z7591,(R u7 Z343 7)⟩,⟨Z1375,(R Z5135 u84 84),Z1375,Z1375⟩,⟨(R (R Z2188 u110 110) u122 122),Z5777,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6988,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z565 12),Z4548,(R Z7848 u116 116),(R u12 Z565 12)⟩,⟨Z1729,(R Z5271 u86 86),Z1729,Z1729⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6729 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3533,Z7090,Z3533,Z3533⟩⟩,⟨⟨Z882,(R (R (R Z4907 u78 78) u84 84) u93 93),Z882,Z882⟩,⟨Z1845,(R Z5395 u90 90),Z1845,Z1845⟩,⟨(R Z2660 u116 116),Z6798,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3725,Z7207,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7262,(R u65 Z20 65)⟩,⟨Z969,(R (R (R Z4936 u78 78) u86 86) u127 127),Z969,Z969⟩,⟨Z1885,(R Z5429 u93 93),Z1885,Z1885⟩,⟨Z2681,Z6821,Z2681,Z2681⟩⟩,⟨⟨Z261,(R Z4152 u84 84),(R Z7476 u80 80),Z261⟩,⟨(R u71 Z1172 71),(R (R Z5058 u84 84) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z5675,Z2059,Z2059⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,Z7643,(R u65 Z430 65)⟩,⟨(R u12 Z1402 12),(R Z5162 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨Z654,Z4616,Z654,Z654⟩,⟨Z1762,(R (R Z5312 u86 86) u127 127),Z1762,Z1762⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z6750,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,⟨Z3594,(R Z7135 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,Z7289,(R u1 Z37 1)⟩,⟨Z986,(R Z4958 u78 78),Z986,Z986⟩,⟨Z1923,Z5476,Z1923,Z1923⟩,⟨Z2758,Z6844,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4187 u84 84) u127 127),Z7512,(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5084 u84 84) u90 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u57 Z2086 57),Z5703,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),(R Z6933 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4408 u93 93),Z7749,(R u12 Z496 12)⟩,⟨(R Z1574 u32 32),(R Z5190 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2256,(R Z5837 u127 127),Z2256,Z2256⟩,⟨Z3454,Z7059,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4684,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1813,(R Z5352 u90 90),Z1813,Z1813⟩,⟨(R u121 Z2551 121),Z6766,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,(R Z7161 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4059 u78 78) u90 90),Z7333,(R u65 Z70 65)⟩,⟨Z1049,(R Z4999 u78 78),Z1049,Z1049⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5522 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2848,Z6866,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4252 u86 86) u127 127),Z7568,(R u71 Z331 71)⟩,⟨Z1347,(R (R Z5105 u84 84) u93 93),Z1347,Z1347⟩,⟨(R (R Z2157 u46 46) u58 58),Z5748,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z6960,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z552 12),Z4495,(R Z7821 u116 116),(R u12 Z552 12)⟩,⟨(R u65 Z1692 65),(R (R Z5226 u86 86) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2295,Z6714,Z2295,Z2295⟩,⟨Z3509,(R Z7075 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),(R Z4720 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z5377 u90 90),Z1829,Z1829⟩,⟨Z2620,(R Z6784 u80 80),Z2620,Z2620⟩,⟨Z3691,(R Z7188 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4108 u78 78),(R (R Z7409 u80 80) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5024 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z5575 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,Z6889,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),(R Z4302 u90 90),(R Z7595 u116 116),(R u71 Z364 71)⟩,⟨Z1379,(R Z5139 u84 84),Z1379,Z1379⟩,⟨Z2198,Z5784,Z2198,Z2198⟩,⟨Z3322,Z6997,Z3322,Z3322⟩⟩,⟨⟨Z599,Z4556,Z599,Z599⟩,⟨Z1741,(R Z5280 u86 86),Z1741,Z1741⟩,⟨Z2413,Z6734,Z2413,Z2413⟩,⟨Z3547,Z7097,Z3547,Z3547⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4912 u78 78) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1851,(R Z5405 u90 90),Z1851,Z1851⟩,⟨(R Z2664 u116 116),Z6802,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3739,Z7216,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,Z7227,(R u1 Z5 1)⟩,⟨Z938,(R (R Z4918 u78 78) u84 84),Z938,Z938⟩,⟨Z1862,(R Z5410 u90 90),Z1862,Z1862⟩,⟨Z2670,Z6807,Z2670,Z2670⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4120 u78 78) u127 127),(R (R Z7442 u80 80) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5035 u78 78) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5584 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2895 64),Z6894,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z387,(R (R Z4311 u90 90) u127 127),Z7612,Z387⟩,⟨Z1387,(R (R Z5147 u84 84) u127 127),Z1387,Z1387⟩,⟨Z2216,Z5790,Z2216,Z2216⟩,⟨Z3352,Z7018,Z3352,Z3352⟩⟩,⟨⟨Z620,Z4582,Z620,Z620⟩,⟨Z1750,(R (R Z5291 u86 86) u127 127),Z1750,Z1750⟩,⟨Z2427,Z6739,Z2427,Z2427⟩,⟨Z3564,Z7112,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,Z7268,(R u65 Z26 65)⟩,⟨Z975,(R (R Z4944 u78 78) u90 90),Z975,Z975⟩,⟨Z1898,Z5451,Z1898,Z1898⟩,⟨Z2686,(R Z6827 u116 116),Z2686,Z2686⟩⟩,⟨⟨Z268,(R Z4170 u84 84),(R (R Z7488 u80 80) u116 116),Z268⟩,⟨Z1183,(R (R Z5068 u84 84) u86 86),Z1183,Z1183⟩,⟨Z2068,Z5684,Z2068,Z2068⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4364,(R Z7671 u116 116),(R u12 Z452 12)⟩,⟨(R u12 Z1410 12),(R Z5170 u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2238,(R Z5815 u127 127),Z2238,Z2238⟩,⟨Z3425,Z7047,Z3425,Z3425⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4631,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1773,(R Z5321 u90 90),Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z6755,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7147,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7297 u80 80),(R u1 Z42 1)⟩,⟨Z992,(R (R Z4967 u78 78) u93 93),Z992,Z992⟩,⟨Z1937,Z5485,Z1937,Z1937⟩,⟨(R (R Z2769 u118 118) u125 125),Z6851,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4216 u86 86),Z7521,(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5090 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z6939 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,(R (R Z4420 u93 93) u127 127),(R Z7761 u116 116),Z538⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5198 u86 86) u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u112 Z2269 112),(R Z5861 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3470,Z7064,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),(R Z4691 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z5359 u90 90),Z1818,Z1818⟩,⟨(R Z2584 u58 58),Z6771,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3663,(R Z7170 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4068 u78 78) u93 93),(R Z7360 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5011 u78 78) u127 127),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u7 Z1986 7),(R Z5529 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,(R Z6872 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z336 7),(R Z4268 u90 90),Z7581,(R u7 Z336 7)⟩,⟨Z1365,(R Z5127 u84 84),Z1365,Z1365⟩,⟨Z2164,Z5753,Z2164,Z2164⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6972,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4510 u127 127),(R Z7828 u116 116),(R u12 Z557 12)⟩,⟨(R u65 Z1701 65),(R Z5255 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6719,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,(R (R Z7080 u80 80) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R Z4727 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5382 u90 90),Z1834,Z1834⟩,⟨Z2651,(R Z6789 u80 80),Z2651,Z2651⟩,⟨Z3708,(R Z7197 u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7244,(R u1 Z12 1)⟩,⟨Z943,(R (R Z4922 u78 78) u86 86),Z943,Z943⟩,⟨(R Z1868 u116 116),(R (R Z5414 u90 90) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2674,Z6814,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4130 u84 84),(R Z7463 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5050 u78 78) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5661,Z2042,Z2042⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6898,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4324,Z7622,(R u65 Z415 65)⟩,⟨Z1391,(R Z5152 u84 84),Z1391,Z1391⟩,⟨Z2222,(R Z5795 u127 127),Z2222,Z2222⟩,⟨Z3372,(R Z7032 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z638,(R Z4588 u127 127),Z638,Z638⟩,⟨Z1755,(R (R Z5302 u86 86) u127 127),Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6743,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3570,Z7125,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7273,(R u65 Z30 65)⟩,⟨Z979,(R (R Z4949 u78 78) u90 90),Z979,Z979⟩,⟨Z1903,Z5462,Z1903,Z1903⟩,⟨Z2719,Z6835,Z2719,Z2719⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4178 u84 84),Z7494,(R (R Z294 u78 78) u86 86)⟩,⟨Z1201,(R (R Z5076 u84 84) u90 90),Z1201,Z1201⟩,⟨Z2072,Z5695,Z2072,Z2072⟩,⟨(R u121 Z2963 121),Z6924,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4376 u93 93),(R Z7703 u116 116),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1461,(R Z5181 u84 84),Z1461,Z1461⟩,⟨Z2242,(R Z5827 u127 127),Z2242,Z2242⟩,⟨Z3437,(R Z7051 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R Z4646 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R Z5325 u90 90),Z1790,Z1790⟩,⟨(R u121 Z2538 121),Z6759,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,Z7153,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7303 u80 80),(R u65 Z63 65)⟩,⟨Z1024,(R (R Z4976 u78 78) u93 93),Z1024,Z1024⟩,⟨(R (R Z1950 u46 46) u54 54),Z5501,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2827,Z6858,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z324 71),(R Z4235 u86 86),Z7527,(R u71 Z324 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5094 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6946,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4477,Z7797,(R Z544 u76 76)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5206 u86 86) u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u112 Z2274 112),(R Z5867 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3489,(R Z7068 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4703,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1822,(R Z5363 u90 90),Z1822,Z1822⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6775,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3670,Z7176,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u78 78),(R Z7393 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5016 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R Z5541 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z6881 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R Z4278 u90 90),Z7588,(R u7 Z340 7)⟩,⟨Z1372,(R Z5132 u84 84),Z1372,Z1372⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5760 u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z3237 u61 61),Z6978,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z561 12),Z4535,(R Z7840 u116 116),(R u12 Z561 12)⟩,⟨Z1723,(R Z5266 u86 86),Z1723,Z1723⟩,⟨(R (R Z2342 u110 110) u125 125),Z6725,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,Z7085,Z3528,Z3528⟩⟩,⟨⟨Z875,(R (R (R Z4904 u78 78) u84 84) u86 86),Z875,Z875⟩,⟨Z1838,(R Z5387 u90 90),Z1838,Z1838⟩,⟨Z2657,Z6794,Z2657,Z2657⟩,⟨Z3715,Z7203,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7255 u116 116),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z4931 u78 78) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R Z5420 u93 93),Z1873,Z1873⟩,⟨Z2678,Z6818,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4144 u84 84),(R Z7469 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5055 u78 78) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),Z5670,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2939 57),(R Z6902 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R Z7632 u116 116),(R u65 Z424 65)⟩,⟨Z1396,(R (R Z5156 u84 84) u127 127),Z1396,Z1396⟩,⟨Z2228,(R Z5806 u127 127),Z2228,Z2228⟩,⟨Z3380,Z7039,Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4603,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1759,(R (R Z5309 u86 86) u127 127),Z1759,Z1759⟩,⟨(R u112 Z2485 112),Z6747,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3589,Z7132,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,Z7283,(R u65 Z34 65)⟩,⟨Z983,(R Z4954 u78 78),Z983,Z983⟩,⟨Z1920,(R Z5472 u127 127),Z1920,Z1920⟩,⟨(R (R Z2743 u54 54) u61 61),Z6841,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4183 u84 84),Z7506,(R u7 Z304 7)⟩,⟨(R Z1207 u32 32),(R (R Z5080 u84 84) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 Z2076 112),Z5700,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3020 57),Z6929,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4392 u93 93),Z7740,(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,(R (R Z5186 u84 84) u127 127),Z1553,Z1553⟩,⟨Z2250,(R Z5834 u127 127),Z2250,Z2250⟩,⟨Z3446,Z7056,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),Z4676,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1803,(R (R Z5337 u90 90) u93 93),Z1803,Z1803⟩,⟨(R u121 Z2547 121),Z6763,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7158,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4052 u78 78) u84 84),Z7320,(R u65 Z67 65)⟩,⟨Z1041,(R Z4993 u78 78),Z1041,Z1041⟩,⟨(R (R Z1971 u110 110) u118 118),Z5506,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2836,Z6863,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),(R Z4247 u86 86),(R Z7550 u116 116),(R u71 Z328 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5100 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,(R Z5742 u127 127),Z2136,Z2136⟩,⟨Z3071,Z6955,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z549 12),Z4484,Z7808,(R u12 Z549 12)⟩,⟨(R u1 Z1666 1),(R Z5216 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2282,(R Z5871 u127 127),Z2282,Z2282⟩,⟨Z3503,(R Z7072 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z4712,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,(R (R Z5372 u90 90) u127 127),Z1826,Z1826⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6780 u80 80),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3679,Z7184,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4100 u78 78),(R Z7404 u80 80),(R u12 Z158 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5020 u78 78) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5557 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2875 u127 127),(R Z6886 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4294 u90 90),Z7592,(R u7 Z344 7)⟩,⟨Z1376,(R Z5136 u84 84),Z1376,Z1376⟩,⟨Z2189,(R Z5778 u127 127),Z2189,Z2189⟩,⟨Z3318,(R Z6990 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z566 12),(R Z4550 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1734,(R Z5275 u86 86),Z1734,Z1734⟩,⟨(R Z2347 u125 125),Z6731,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3534,Z7091,Z3534,Z3534⟩⟩,⟨⟨Z887,(R (R Z4909 u78 78) u84 84),Z887,Z887⟩,⟨Z1846,(R (R Z5396 u90 90) u127 127),Z1846,Z1846⟩,⟨(R Z2661 u116 116),Z6799,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,Z7211,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7263 u116 116),(R u65 Z21 65)⟩,⟨Z971,(R (R Z4937 u78 78) u90 90),Z971,Z971⟩,⟨Z1893,(R (R Z5430 u93 93) u127 127),Z1893,Z1893⟩,⟨Z2682,Z6822,Z2682,Z2682⟩⟩,⟨⟨Z262,(R Z4154 u84 84),(R (R Z7477 u80 80) u116 116),Z262⟩,⟨(R u71 Z1174 71),(R (R Z5061 u84 84) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2061 112),Z5676,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2946 57),Z6907,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R Z7650 u116 116),(R u65 Z431 65)⟩,⟨Z1403,(R Z5163 u84 84),Z1403,Z1403⟩,⟨Z2234,(R Z5810 u127 127),Z2234,Z2234⟩,⟨Z3386,Z7043,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4618 u127 127),Z657,Z657⟩,⟨Z1763,(R Z5315 u90 90),Z1763,Z1763⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6751,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3595,Z7138,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7290 u116 116),(R u1 Z38 1)⟩,⟨Z987,(R Z4960 u78 78),Z987,Z987⟩,⟨Z1924,Z5478,Z1924,Z1924⟩,⟨Z2761,Z6845,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R Z4196 u86 86),Z7513,(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R (R Z5085 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z5704 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z6934 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4412 u93 93),Z7750,(R u12 Z499 12)⟩,⟨(R Z1578 u32 32),(R (R Z5191 u84 84) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u12 Z2257 12),Z5854,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3455,Z7060,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),Z4686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z5353 u90 90),Z1814,Z1814⟩,⟨Z2560,Z6767,Z2560,Z2560⟩,⟨Z3651,Z7162,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4060 u78 78) u90 90),Z7334,(R u65 Z71 65)⟩,⟨Z1062,(R Z5000 u78 78),Z1062,Z1062⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5523 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2850,(R Z6867 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z332 71),(R Z4254 u90 90),Z7569,(R u71 Z332 71)⟩,⟨Z1349,(R (R Z5111 u84 84) u93 93),Z1349,Z1349⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5749 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3107,Z6961,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z553 12),Z4500,Z7822,(R u12 Z553 12)⟩,⟨(R u65 Z1694 65),(R (R Z5233 u86 86) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,⟨Z3512,(R Z7076 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z847 65),Z4722,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5378 u90 90),Z1830,Z1830⟩,⟨Z2623,(R Z6785 u80 80),Z2623,Z2623⟩,⟨Z3692,(R Z7189 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4113 u78 78),(R Z7412 u80 80),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R Z5026 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,Z6890,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z366 71),(R Z4304 u90 90),Z7596,(R u71 Z366 71)⟩,⟨Z1381,(R Z5140 u84 84),Z1381,Z1381⟩,⟨Z2207,(R Z5785 u127 127),Z2207,Z2207⟩,⟨Z3326,(R Z6999 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z602,Z4570,Z602,Z602⟩,⟨Z1743,(R Z5282 u86 86),Z1743,Z1743⟩,⟨Z2418,Z6735,Z2418,Z2418⟩,⟨Z3548,Z7103,Z3548,Z3548⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4913 u78 78) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,(R Z5406 u90 90),Z1853,Z1853⟩,⟨Z2665,Z6803,Z2665,Z2665⟩,⟨Z3750,Z7217,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7229,(R u1 Z6 1)⟩,⟨Z940,(R (R Z4919 u78 78) u84 84),Z940,Z940⟩,⟨(R Z1865 u116 116),(R (R Z5411 u90 90) u127 127),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2671,Z6808,Z2671,Z2671⟩⟩,⟨⟨Z194,(R (R Z4124 u84 84) u86 86),(R Z7449 u80 80),Z194⟩,⟨(R u7 Z1146 7),(R Z5045 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,Z6895,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4312 u90 90) u127 127),Z7614,(R u1 Z389 1)⟩,⟨Z1388,(R Z5148 u84 84),Z1388,Z1388⟩,⟨Z2217,Z5791,Z2217,Z2217⟩,⟨Z3353,(R Z7020 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4583,Z621,Z621⟩,⟨Z1752,(R Z5298 u86 86),Z1752,Z1752⟩,⟨(R u112 Z2428 112),Z6740,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3566,Z7113,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,Z7269,(R u65 Z27 65)⟩,⟨Z976,(R (R Z4946 u78 78) u90 90),Z976,Z976⟩,⟨Z1899,Z5452,Z1899,Z1899⟩,⟨Z2689,Z6829,Z2689,Z2689⟩⟩,⟨⟨Z269,(R Z4171 u84 84),Z7490,Z269⟩,⟨Z1194,(R (R Z5071 u84 84) u86 86),Z1194,Z1194⟩,⟨Z2069,Z5685,Z2069,Z2069⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4366 u127 127),(R Z7676 u116 116),(R u12 Z453 12)⟩,⟨(R u12 Z1414 12),(R (R Z5171 u84 84) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2239,(R Z5816 u127 127),Z2239,Z2239⟩,⟨Z3427,Z7048,Z3427,Z3427⟩⟩,⟨⟨Z705,Z4636,Z705,Z705⟩,⟨Z1787,(R Z5322 u90 90),Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z6756,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7149,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7298 u80 80),(R u1 Z44 1)⟩,⟨Z994,(R (R Z4969 u78 78) u93 93),Z994,Z994⟩,⟨(R (R Z1945 u46 46) u54 54),Z5486,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6853,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4218 u86 86),Z7523,(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5091 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z5716 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z6940 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4470,(R Z7764 u116 116),(R Z540 u76 76)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5199 u86 86) u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2270,(R Z5862 u127 127),Z2270,Z2270⟩,⟨Z3471,Z7065,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z4698,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z5360 u90 90),Z1819,Z1819⟩,⟨(R (R Z2585 u54 54) u58 58),Z6772,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,(R Z7172 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4074 u78 78),Z7367,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5012 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5530 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,Z6874,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z337 7),(R Z4272 u90 90),Z7584,(R u7 Z337 7)⟩,⟨Z1368,(R Z5128 u84 84),Z1368,Z1368⟩,⟨Z2171,Z5756,Z2171,Z2171⟩,⟨(R u64 Z3220 64),Z6973,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4512 u127 127),(R Z7830 u116 116),(R u12 Z558 12)⟩,⟨(R u65 Z1703 65),(R Z5256 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2332,Z6720,Z2332,Z2332⟩,⟨Z3524,(R Z7081 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R Z4728 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5384 u90 90),Z1835,Z1835⟩,⟨Z2652,(R Z6790 u80 80),Z2652,Z2652⟩,⟨Z3710,(R Z7198 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z7246 u116 116),(R u1 Z13 1)⟩,⟨Z958,(R (R Z4927 u78 78) u86 86),Z958,Z958⟩,⟨(R Z1869 u116 116),(R Z5415 u90 90),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2675,Z6815,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4132 u84 84),(R Z7465 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5052 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u48 48),(R Z5662 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6899 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,Z7623,(R u65 Z418 65)⟩,⟨Z1392,(R Z5153 u84 84),Z1392,Z1392⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨Z3373,(R Z7036 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4592,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1756,(R Z5305 u86 86),Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z6744,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3572,(R Z7126 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,Z7274,(R u65 Z31 65)⟩,⟨Z980,(R (R Z4950 u78 78) u90 90),Z980,Z980⟩,⟨Z1905,(R Z5463 u127 127),Z1905,Z1905⟩,⟨Z2735,(R Z6837 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u78 78),(R Z4179 u84 84),Z7495,(R Z295 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5077 u84 84) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2073 112),Z5696,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6925,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4380 u93 93),Z7717,(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5182 u84 84) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2244,Z5830,Z2244,Z2244⟩,⟨Z3439,(R Z7053 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),(R Z4648 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R (R Z5326 u90 90) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z6760,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7154,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R (R Z7305 u80 80) u116 116),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z4977 u78 78) u93 93),Z1025,Z1025⟩,⟨Z1951,(R Z5502 u127 127),Z1951,Z1951⟩,⟨Z2830,Z6859,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),(R Z4236 u86 86),(R Z7529 u116 116),(R u71 Z325 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5096 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z5724 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6949,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,Z4478,Z7798,Z545⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R (R Z5207 u86 86) u90 90) u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2276,(R Z5868 u127 127),Z2276,Z2276⟩,⟨Z3498,(R Z7069 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z811,Z4704,Z811,Z811⟩,⟨Z1823,(R Z5367 u90 90),Z1823,Z1823⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6776,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3674,Z7178,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u78 78),(R Z7398 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5017 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5542 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u127 127),(R Z6883 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4279 u90 90),Z7589,(R u7 Z341 7)⟩,⟨Z1373,(R Z5133 u84 84),Z1373,Z1373⟩,⟨(R Z2186 u122 122),Z5766,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6980 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z563 12),Z4546,(R Z7842 u116 116),(R u12 Z563 12)⟩,⟨Z1724,(R (R Z5267 u86 86) u127 127),Z1724,Z1724⟩,⟨(R (R Z2344 u110 110) u125 125),Z6727,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3530,Z7087,Z3530,Z3530⟩⟩,⟨⟨Z877,(R (R (R Z4905 u78 78) u84 84) u90 90),Z877,Z877⟩,⟨Z1839,(R Z5388 u90 90),Z1839,Z1839⟩,⟨Z2658,Z6795,Z2658,Z2658⟩,⟨Z3716,Z7204,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,Z7256,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z4934 u78 78) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1877,(R Z5425 u93 93),Z1877,Z1877⟩,⟨Z2679,Z6819,Z2679,Z2679⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R Z7470 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5056 u78 78) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R Z5671 u127 127),Z2057,Z2057⟩,⟨(R u57 Z2940 57),Z6903,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4334,Z7639,(R u65 Z427 65)⟩,⟨(R u12 Z1397 12),(R Z5159 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),Z4608,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1760,(R Z5310 u86 86),Z1760,Z1760⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6748,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨Z3591,Z7133,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3835,(R Z7285 u116 116),Z35⟩,⟨Z984,(R Z4956 u78 78),Z984,Z984⟩,⟨Z1921,Z5473,Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),Z6842,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4184 u84 84),Z7508,(R u7 Z306 7)⟩,⟨(R u96 Z1217 96),(R (R Z5082 u84 84) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2079,(R Z5701 u127 127),Z2079,Z2079⟩,⟨(R u57 Z3021 57),(R Z6930 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4403 u93 93),Z7743,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1566,(R Z5188 u84 84),Z1566,Z1566⟩,⟨(R u12 Z2251 12),Z5835,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3447,Z7057,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),Z4680,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R (R Z5338 u90 90) u93 93),Z1805,Z1805⟩,⟨(R u121 Z2548 121),(R Z6764 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7159,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4054 u78 78) u86 86),Z7322,(R u65 Z68 65)⟩,⟨Z1044,(R Z4994 u78 78),Z1044,Z1044⟩,⟨(R Z1973 u118 118),(R Z5507 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2838,Z6864,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z329 71),(R Z4248 u86 86),(R Z7562 u116 116),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5101 u84 84) u127 127),Z1341,Z1341⟩,⟨Z2145,Z5745,Z2145,Z2145⟩,⟨(R u64 Z3088 64),(R Z6957 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4490,(R Z7810 u116 116),(R u12 Z550 12)⟩,⟨(R u1 Z1672 1),(R Z5219 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2285 112),(R Z5872 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3505,(R Z7073 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4715,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5374 u90 90),Z1827,Z1827⟩,⟨Z2613,(R Z6782 u80 80),Z2613,Z2613⟩,⟨Z3689,Z7185,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4103 u78 78),(R Z7407 u80 80),(R u12 Z161 12)⟩,⟨Z1129,(R Z5021 u78 78),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5564 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2876 u127 127),Z6887,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4295 u90 90),Z7593,(R u71 Z361 71)⟩,⟨Z1377,(R (R Z5137 u84 84) u127 127),Z1377,Z1377⟩,⟨Z2194,Z5781,Z2194,Z2194⟩,⟨Z3319,Z6992,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z570 12),(R Z4552 u127 127),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1735,(R (R Z5276 u86 86) u127 127),Z1735,Z1735⟩,⟨Z2401,Z6732,Z2401,Z2401⟩,⟨Z3545,(R Z7093 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4910 u78 78) u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1848,(R Z5403 u90 90),Z1848,Z1848⟩,⟨(R Z2662 u116 116),Z6800,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,Z7212,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7264,(R u65 Z22 65)⟩,⟨Z972,(R (R (R Z4938 u78 78) u90 90) u93 93),Z972,Z972⟩,⟨Z1894,Z5444,Z1894,Z1894⟩,⟨Z2683,Z6823,Z2683,Z2683⟩⟩,⟨⟨Z264,(R Z4160 u84 84),(R (R Z7481 u80 80) u116 116),Z264⟩,⟨(R u71 Z1175 71),(R (R Z5063 u84 84) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,Z5677,Z2062,Z2062⟩,⟨(R u57 Z2947 57),Z6913,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4356,Z7654,Z436⟩,⟨(R u12 Z1404 12),(R (R Z5164 u84 84) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2235,Z5812,Z2235,Z2235⟩,⟨Z3388,Z7044,Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4619 u127 127),Z663,Z663⟩,⟨Z1764,(R Z5317 u90 90),Z1764,Z1764⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z6752,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,⟨Z3606,Z7139,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7293 u80 80),(R u1 Z39 1)⟩,⟨Z988,(R Z4961 u78 78),Z988,Z988⟩,⟨Z1925,Z5479,Z1925,Z1925⟩,⟨Z2764,(R Z6846 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4200 u86 86) u93 93),Z7515,(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5705,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R Z6936 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4415 u93 93),(R Z7752 u116 116),(R u12 Z503 12)⟩,⟨Z1579,(R (R Z5192 u84 84) u127 127),Z1579,Z1579⟩,⟨(R u12 Z2258 12),Z5855,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,Z7061,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z4687,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1815,(R Z5354 u90 90),Z1815,Z1815⟩,⟨Z2576,Z6768,Z2576,Z2576⟩,⟨Z3656,(R Z7165 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u78 78),Z7340,Z88⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5001 u78 78) u127 127),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1977,(R Z5526 u93 93),Z1977,Z1977⟩,⟨Z2851,Z6868,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z333 71),(R Z4256 u90 90),Z7572,(R u71 Z333 71)⟩,⟨Z1358,(R (R Z5112 u84 84) u93 93),Z1358,Z1358⟩,⟨(R Z2160 u58 58),Z5750,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6965,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z554 12),Z4502,Z7823,(R u12 Z554 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z5234 u86 86) u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6716 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3515,(R Z7077 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z849 65),Z4723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z5379 u90 90),Z1831,Z1831⟩,⟨Z2632,(R Z6786 u80 80),Z2632,Z2632⟩,⟨Z3694,(R Z7191 u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4115 u78 78),(R Z7413 u80 80),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5027 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z6891,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z367 71),(R Z4307 u90 90),(R Z7603 u116 116),(R u71 Z367 71)⟩,⟨Z1384,(R Z5142 u84 84),Z1384,Z1384⟩,⟨Z2210,Z5786,Z2210,Z2210⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩,⟨⟨Z605,Z4571,Z605,Z605⟩,⟨Z1744,(R Z5283 u86 86),Z1744,Z1744⟩,⟨(R Z2423 u48 48),Z6736,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3550,(R Z7105 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4915 u78 78) u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1855,(R (R Z5407 u90 90) u127 127),Z1855,Z1855⟩,⟨Z2667,(R Z6804 u116 116),Z2667,Z2667⟩,⟨Z3753,Z7223,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34660 ok34660)
