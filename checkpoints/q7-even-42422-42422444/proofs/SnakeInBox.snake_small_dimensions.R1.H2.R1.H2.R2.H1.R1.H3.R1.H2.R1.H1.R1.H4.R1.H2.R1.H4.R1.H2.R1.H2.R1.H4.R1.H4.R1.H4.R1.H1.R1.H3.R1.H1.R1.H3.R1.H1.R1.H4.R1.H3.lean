import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7231979461982978293816) (lf 57349)) (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1035944470984310868) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 738671705165398036) (lf 14832804045) (lf 14832804045))) (node (node (lf 79174032212100) (lf 3539301) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 819749698637578284) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 675614713043927048) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 972859988789952534) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 94567329153068) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 9150611981338590085174) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7449731147) (lf 7010555456314998652936) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 8191102050933888303130) (lf 16040911055) (lf 16040911055))) (node (node (lf 85231410240267290920763402) (lf 126453166358630) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 8855419045659984740416) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 6272586616372495335436) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 7969786163542802956324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335429) (lf 3178821) (lf 7305793463174249873470) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 102263037575208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571876035) (lf 1026940570264436826) (lf 125907571876035) (lf 125907571876035)) (node (lf 1004422578034032798) (lf 6789149498030877360148) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 6051225685288554807304) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 7010555464011580047382) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 900825487650652224) (lf 1220629) (lf 1220629)) (node (lf 12013838485) (lf 864793391492759610) (lf 12013838485) (lf 12013838485)) (node (lf 12396716465226405969936) (lf 7969849198544423469064) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 855775192826560544) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 1116978477548240924) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 8486421118188385828936) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061571222) (lf 76972793528332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 7453250308979743342630) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 972885278631592004) (lf 4630585349)) (node (lf 31339370061863) (lf 1035937872303685672) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 5460866824533992112136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859779) (lf 7305766418486741418004) (lf 1859779) (lf 1859779))) (node (node (lf 385035) (lf 1035913683047514123) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 7896044233139708969014) (lf 7449600047) (lf 7449600047)) (node (lf 120410416455883) (lf 882780298318970888) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 7453367393773962166294) (lf 16040878251) (lf 16040878251))) (node (node (lf 118209782210711) (lf 1035937874786959432) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091763) (lf 9150666026733141884986) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 972852292208951304) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 972881979022753824) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 864776898818342940) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 1035937873914544200) (lf 106115691405487) (lf 106115691405487)) (node (lf 136903762043093) (lf 7453313345080875483148) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 8781478932684030279718) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826474012186542088) (lf 117656200593448) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127007486173379) (lf 5534689829625983565832) (lf 127007486173379) (lf 127007486173379)) (node (lf 129757741613220) (lf 1071938082557263892) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1433759) (lf 119856096297000) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 9150485880549023481910) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 6272640657369000624136) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 792718200034033690) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214764553) (lf 1035947767908483083) (lf 2214764553) (lf 2214764553)) (node (lf 7010591510958326464662) (lf 918839885556187200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 7453151215494289850380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122584) (lf 130849266532384) (lf 16712122584) (lf 16712122584))) (node (node (lf 14966841503) (lf 954848891365916700) (lf 14966841503) (lf 14966841503)) (node (lf 4362477601) (lf 9150621000632472748108) (lf 4362477601) (lf 4362477601)) (node (lf 122610245066955) (lf 6124994653782087483412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 792726999885283370) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 8191210153817619808312) (lf 548869)) (node (lf 1351717) (lf 900819985864507432) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855419057754612645974) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 828743699054985236) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 109960827576452) (lf 3309929) (lf 109960827576452) (lf 109960827576452)) (node (lf 1351106279510458404) (lf 7379562415175108132908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729796874309) (lf 6493929528659879837704) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 6272631657866327261206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 1035927978309894198) (lf 3691405331) (lf 3691405331)) (node (lf 13893198023) (lf 7010591485112017682440) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 828747000811290650) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421711769747) (lf 131950724497520) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 8855464081656258527296) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415303) (lf 693631313797922828) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 7231979450987862016036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3162439) (lf 891817185193279550) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 963875879145439272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1080983765792981082) (lf 125907840344261) (lf 125907840344261)) (node (lf 1818844) (lf 7453250299084138692628) (lf 1818844) (lf 1818844))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118760746303684) (lf 7010456377123196321800) (lf 118760746303684) (lf 118760746303684)) (node (lf 57731139051561) (lf 7231952421693516349462) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14295408787) (lf 1035933474257109003) (lf 14295408787) (lf 14295408787)) (node (lf 101167016476820) (lf 9150503897146556252218) (lf 101167016476820) (lf 101167016476820)) (node (lf 6107619411) (lf 7453367386077380771848) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 909823886718533664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279039888305635348) (lf 7084369465202851627036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 9150539933640156676168) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777753) (lf 738667311682322444) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 7010555472807673069606) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 999910174259544138) (lf 4630683653)) (node (lf 57728185999399) (lf 954875276826345512) (lf 57728185999399) (lf 57728185999399)) (node (lf 56630687899719) (lf 6051162634893771505672) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603338648727339076) (lf 855765300040679444) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81605370723245044590002182) (lf 85770967695388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 9150422830154240180278) (lf 16040468655) (lf 16040468655)) (node (lf 14698537163) (lf 999873890375434248) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 891795194960723990) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 963870386419851398) (lf 109960223506504) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 7822320312737077985344) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 1071931485487693832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 909834881834975264) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 8043681221830785957916) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 8412670172889455689804) (lf 105015911309487) (lf 105015911309487)) (node (lf 14564368585) (lf 7231979437793722482700) (lf 14564368585) (lf 14564368585)) (node (lf 3490077) (lf 855775194034716710) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1080989262411497512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 6124985639985762959368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 6125012669280108625942) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 131948911853575) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 918834387998048310) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990904631520952460) (lf 7305658325498614562824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856897071) (lf 84667764310042) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972860937) (lf 1035953267949748324) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651826838) (lf 8486457142587358347328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 666609717644263436) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 7010510435711887654948) (lf 1941725) (lf 1941725))) (node (node (lf 1335331) (lf 981870489130188828) (lf 1335331) (lf 1335331)) (node (lf 12953567416) (lf 1117004866230616140) (lf 12953567416) (lf 12953567416)) (node (lf 999920078253867210) (lf 7305586274501646270484) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 855777394668585002) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 882806689014251576) (lf 548875)) (node (lf 125905692565667) (lf 981884780365135912) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 1026938371241181270) (lf 46734412161093) (lf 46734412161093)) (node (lf 105785658223678075989245982) (lf 909808493555613716) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 8855301941074556616748) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 7305586267904576503816) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 738672809240461334) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013707411) (lf 1116992772475125814) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 7379562422871689527354) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 828737103596027912) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 855768598575562778) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073885339) (lf 774704900767809564) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 9150620994035402981440) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 765688905285763084) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211529) (lf 855774096133701668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3293511) (lf 972881980096708670) (lf 1597579)) (node (lf 1035923583015338118) (lf 1080969471201902632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 1035953267077333092) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 7453277320681902964756) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 1026915281496997932) (lf 3288719399) (lf 3288719399)) (node (lf 118760746303624) (lf 693629114774667272) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500509225) (lf 828744801788035094) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408773) (lf 105562176995392) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930791) (lf 9150548933142830039098) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 882780300735184904) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 882806686598234144) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230805) (lf 7084387479601361141788) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823350956087) (lf 9150566955237920948296) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973401673) (lf 747674510937079820) (lf 5973401673) (lf 5973401673)) (node (lf 3227927) (lf 7010591501604692099110) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 1117004865827602472) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 6789032397843495747592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727093284) (lf 882786896194338836) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433745) (lf 102263909990440) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 7896071254737473241142) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 6789140484234552836104) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 909809593470238742) (lf 1974509) (lf 1974509))) (node (node (lf 3825393685) (lf 1117009264881107028) (lf 3825393685) (lf 3825393685)) (node (lf 135802102669463) (lf 8486403099391829803072) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 6051198665889813790732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 909835981346619424) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 9150485866255372320796) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327646) (lf 9150548943038434689100) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1117012018962530504) (lf 855760901994168332) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277089) (lf 7969876236634862157862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 1117019159478976552) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 7231790284410349322248) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 693636812966674454) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 136348502523944) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 954863185017077814) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062970472097415308) (lf 8781397851398063046664) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584177088541343790) (lf 6272631660065350516762) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 5973155873) (lf 1117018061242564708) (lf 5973155873) (lf 5973155873)) (node (lf 4362543159) (lf 8043744292016778559552) (lf 4362543159) (lf 4362543159)) (node (lf 52232641372183) (lf 6124994649384040972300) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 747687705076613156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422871587) (lf 9150620974244193681436) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 963886876946251860) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 6051225691885624573972) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 7305766433879904206896) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 909828285167910968) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1116992771199516712) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 1080981566769725526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 6272631656766815633428) (lf 14967038159) (lf 14967038159))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 900814491930394668) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 8191029983444245594120) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 7010510428015306260502) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161207443) (lf 981886982677020730) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8412580091001303466042) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 7231979435594699227144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507124990128) (lf 855774093314916384) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8043618172539944263818) (lf 918820090991149084) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 1116998269160849472) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068439) (lf 891789696731185164) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 972867686445547556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7969885260326791331908) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 954873077803057192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 9150666050922397696102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 7010591491709087449108) (lf 15369789603) (lf 15369789603))) (node (node (lf 7526974222789667537028) (lf 85771235426332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1116987274044571692) (lf 4228243499) (lf 4228243499)) (node (lf 99739700883462732043010058) (lf 765686706262507528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960203) (lf 7969849206241004863510) (lf 16040960203) (lf 16040960203))) (node (node (lf 5838921751) (lf 963880277192015879) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 9150611983537613340730) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569923) (lf 891787499989942280) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 101162049536032) (lf 2023543) (lf 2023543))) (node (node (lf 120956816408724) (lf 7896071240443822080028) (lf 120956816408724) (lf 120956816408724)) (node (lf 96111964126363120197550110) (lf 9150611991234194735176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120901717) (lf 7453277316283856453644) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 828753596270444582) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 1117009263874179112) (lf 57728186064937) (lf 57728186064937)) (node (lf 127007083520195) (lf 7453115184498247565320) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757741859012) (lf 7969885233938512265236) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1695883) (lf 109960491499560) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 8855301946572114755638) (lf 35737416622125) (lf 35737416622125)) (node (lf 1495239061920104516) (lf 7969732104954111623176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177957) (lf 999881587628425238) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959255) (lf 1035945571368353878) (lf 5972959255) (lf 5972959255)) (node (lf 105015642742935) (lf 7896125303430559924288) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 6789068428839538032652) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117028512710705334) (lf 111057654333472) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12819095707) (lf 9150503880653881835548) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 981896877409255500) (lf 1581121) (lf 1581121)) (node (lf 1558297154224275482) (lf 972854492306014220) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 972868785957175334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751602697) (lf 3375461) (lf 2751602697) (lf 2751602697)) (node (lf 12550791339) (lf 136347898544168) (lf 12550791339) (lf 12550791339)) (node (lf 40136939708425) (lf 7969660047360073564168) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 855766396733489174) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 1035922479140667403) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 9150566945342316298294) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376005711) (lf 7305676339897124077576) (lf 6376005711) (lf 6376005711)) (node (lf 16175194319) (lf 6789149501329412243482) (lf 16175194319) (lf 16175194319))) (node (node (lf 32437673631771) (lf 1117019160485757030) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639543) (lf 9150548936441364922432) (lf 8120639543) (lf 8120639543)) (node (lf 103367511405016791359471638) (lf 7969669056758351577100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040449) (lf 765702103586127908) (lf 1040449) (lf 1040449))) (node (node (lf 12013838499) (lf 864785690750451752) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 8855464092651374805076) (lf 6644359235) (lf 6644359235)) (node (lf 14832853149) (lf 7231817312605183361044) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 7305793455477668479024) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7305766438277950718008) (lf 90117)) (node (lf 12013887651) (lf 94566456066088) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 747678904554356756) (lf 14832803997) (lf 14832803997))) (node (node (lf 900799099506311300) (lf 3359079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 7084387488397454164012) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964745) (lf 6051207670890045292552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 999881586956828694) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 1026920779055136822) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 765696606027989018) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590831888008332066826) (lf 1117024658043895920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 9150566950839874437184) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881991) (lf 7010456379322219577356) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 792723701350400036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 3195205) (lf 882809985938522174) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 900825483422728232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289283) (lf 9150621008329054142554) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967087321) (lf 7010510426915794632724) (lf 14967087321) (lf 14967087321))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 954857687458938924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 110514274869385) (lf 6125012661583527231496) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227497) (lf 7969786155846221561878) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5704425491) (lf 900825483422728203) (lf 5704425491) (lf 5704425491)) (node (lf 12416491669) (lf 9150485882748046737466) (lf 12416491669) (lf 12416491669)) (node (lf 1728595) (lf 8191210127429340741640) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 91266444738592) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 7379472334386467536924) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 9150503904843137646664) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076770979996205891734) (lf 6125057699778824273932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 8191120071929467584550) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 972886377069412422) (lf 1409392645)) (node (lf 26940786663433) (lf 1080973869248479272) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167501956) (lf 5534653800828964536328) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859747) (lf 855765298430066708) (lf 1859747) (lf 1859747))) (node (node (lf 385055) (lf 1116978477548142599) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8412553067204515938358) (lf 11879702699) (lf 11879702699)) (node (lf 13893214411) (lf 891787497707929608) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 882787995705966614) (lf 16040681643) (lf 16040681643))) (node (node (lf 819742003734659206) (lf 1080973870792310856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1080966173606936634) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522516036) (lf 999873890375827464) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800663) (lf 999903577189629984) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 7527172387765978988572) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 9150666034429723279432) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564384969) (lf 828739302619283468) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 7231979452087373643814) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678565896) (lf 1117012562409111592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023044291) (lf 5682263782215928414216) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 972858890352525332) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 125353386082344) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 900819989488533558) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 6494001586253917896712) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 855768595756744730) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825475605) (lf 1117012563415990362) (lf 3825475605) (lf 3825475605)) (node (lf 9076653869361651925158) (lf 7896161332227578953792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573102740) (lf 666609716033650700) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712122552) (lf 6272640672762163413028) (lf 16712122552) (lf 16712122552))) (node (node (lf 999903581552459926) (lf 9150548916650155622428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238511067168) (lf 1035940072937799756) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 122610245066907) (lf 6493929535256949604372) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375401) (lf 7010591503803715354666) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 855785091249979448) (lf 548871)) (node (lf 55528088969251) (lf 918834384642424872) (lf 55528088969251) (lf 55528088969251)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 855765297221861396) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 7822284272944942678060) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120437257) (lf 6789077433839769534472) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 6493992586751244533782) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 1035927979182309430) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 9150666024534118629430) (lf 1499315) (lf 1499315)) (node (lf 14966972619) (lf 7231952413996934955016) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 7305766421785276301338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008792731) (lf 136347898544135) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 9150611986836148224064) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441649815) (lf 7969687071156861091852) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 7305766427282834440228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3211591) (lf 891817186803892286) (lf 1597575)) (node (lf 127005875298467) (lf 981890277923356712) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377215173) (lf 1117012562812010586) (lf 125908377215173) (lf 125908377215173)) (node (lf 1818840) (lf 765693305882492948) (lf 1818840) (lf 1818840))) (node (node (lf 81000834017453136398098442) (lf 3506553) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 981879285223211052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972888033719779464) (lf 7231817306008113594376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642313) (lf 7305739397988488773654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537312389) (lf 1035933476740448320) (lf 10537312389) (lf 10537312389)) (node (lf 11946721428) (lf 918836587021303866) (lf 11946721428) (lf 11946721428)) (node (lf 14430150867) (lf 882780299124572168) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 96762392346656) (lf 2023651) (lf 2023651))) (node (node (lf 1279038238836817932) (lf 7379517370382741323804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 954873080621727816) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 6494001588452941152268) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 118754235842640) (lf 4630814725)) (node (lf 57727112241161) (lf 1026932871938015272) (lf 57727112241161) (lf 57727112241161)) (node (lf 56630687948871) (lf 6124949611188743929864) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339044) (lf 8781505944386189901844) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1187979) (lf 85771236130844) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7379562420672666271798) (lf 11745452199) (lf 11745452199)) (node (lf 14698504387) (lf 74773770272776) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 7969885235038023893014) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7896026205551422750854) (lf 1117004866834595916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 7896107289032050409536) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531272257522401300) (lf 5534689831825006821388) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986667575) (lf 107757508788256) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 8412616103305648078876) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 8855392030659290234956) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711885013) (lf 7305766414088694906892) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 7969849215037097885734) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 1117018059967332392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8486466154191170060422) (lf 6493920521460625080328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 6789095455934860443670) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 131950455947304) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 7896161326730020814902) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1062962225558880396) (lf 7969741112153366380552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574767) (lf 972862187813208090) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5973155861) (lf 1080989263955099748) (lf 5973155861) (lf 5973155861)) (node (lf 9076653868811560468630) (lf 8855392024062220468288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 8781316788803793485836) (lf 48934106488855) (lf 48934106488855)) (node (lf 1933532) (lf 7305658340891777351716) (lf 1933532) (lf 1933532))) (node (node (lf 2617548835) (lf 8855464061865049227292) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 8412679184486756958292) (lf 12953567408) (lf 12953567408)) (node (lf 999920078253867162) (lf 675621313334919188) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309867) (lf 7010591507102250238000) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3162431) (lf 891813886658396216) (lf 286739)) (node (lf 15369281699) (lf 1026920777309929512) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 9150621006130030886998) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070935) (lf 81369229426708) (lf 14967070935) (lf 14967070935))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 7453160220494521352200) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 6272640665065582018582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 100064618856502) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 7527136375461634375738) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 7969822176946659196936) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 747687700647411744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008776339) (lf 819740897712603164) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371814629418) (lf 1035933475868033088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 118211661586583) (lf 792710503452639244) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 882795693897973796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342663) (lf 8781623061066245931070) (lf 1335443)) (node (lf 1035927981061849222) (lf 1116998268757737512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 9150666049822886068324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 792714903646765076) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 9150620983040286703660) (lf 4228259887) (lf 4228259887)) (node (lf 118760746287240) (lf 8191047997842755108872) (lf 118760746287240) (lf 118760746287240)) (node (lf 108807456308923179341512744) (lf 7231979443291280621590) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 954848892909928580) (lf 105562445430848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772698647) (lf 963872583295090746) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 7453376393276635529224) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 891813885987192864) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230797) (lf 9150422815860589019164) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956063) (lf 981894678385999944) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901719) (lf 7010528436916257636364) (lf 8120901719) (lf 8120901719)) (node (lf 3277079) (lf 7231952430489609371686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 112158642372648) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821735768226848774) (lf 7010393326728413020168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497681061) (lf 7969876226739257507860) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1695889) (lf 105562444922920) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8043645207327418089526) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 7010501413119470108680) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 909809595080851478) (lf 1941733) (lf 1941733))) (node (node (lf 5972877333) (lf 1117009265149542484) (lf 5972877333) (lf 5972877333)) (node (lf 105015642841255) (lf 8855337980866691924032) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237829) (lf 6124985642184786214924) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 108857020432416) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596055) (lf 900805695837372444) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 963882478899740748) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1794139) (lf 7305793435686459179020) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 882796793409601574) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 126452293746728) (lf 11611234467) (lf 11611234467)) (node (lf 44535120453701) (lf 7305577260705321746440) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 747680004065984534) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 136348770959400) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 8486466144289054965814) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 6494019600652427411464) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 7010501423015074758682) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5973155849) (lf 125353386295396) (lf 5973155849) (lf 5973155849)) (node (lf 66524816023607) (lf 8412679173491640680512) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 7231799293808627335180) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884494345342271550) (lf 8781397866791225835556) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6644097059) (lf 9150666010240467468316) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 8855419056655101018196) (lf 4765294659) (lf 4765294659)) (node (lf 1810651) (lf 6125012668180596998164) (lf 1810651) (lf 1810651)) (node (lf 3506477) (lf 855780691592855600) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 101162049732664) (lf 1106053)) (node (lf 1026915284114751620) (lf 100064014286888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1117010363788755030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 6493992585651732906004) (lf 14967038111) (lf 14967038111))) (node (node (lf 1663115) (lf 3424627) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 675614717875765256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 7305658333195195957270) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013756563) (lf 1026922978950807610) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8486367067296275890234) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 7305766411889671651336) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175186096) (lf 90166933094432) (lf 16175186096) (lf 16175186096))) (node (node (lf 8043618171440365453450) (lf 963856087935942684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 7822338331533634011208) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 909804095509102604) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 1071946878650482724) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3195211) (lf 891820485338775620) (lf 1089541)) (node (lf 31338833174565) (lf 963880277192015912) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 1080990362862747750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 7969822183543728963604) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 819740903416971292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7379535399074901999670) (lf 7449468971) (lf 7449468971)) (node (lf 12175202411205714526218) (lf 792708304429383688) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906660523) (lf 8191210135125922136086) (lf 15906660523) (lf 15906660523))) (node (node (lf 84023517546408279781031942) (lf 963880280480464968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 1026922978078392378) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 909801896888844296) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 882809985133166624) (lf 8523817079) (lf 8523817079))) (node (node (lf 120956816408716) (lf 8043645193033766928412) (lf 120956816408716) (lf 120956816408716)) (node (lf 96114251527134608588390430) (lf 1026930674659786824) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8120901705) (lf 792710507210866700) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 7969822193439333613606) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 116556688949288) (lf 57727649128457) (lf 57727649128457)) (node (lf 127007486189767) (lf 630578719991365640) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757741858980) (lf 891794097059708948) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1302663) (lf 112159246352424) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 9150449851752004452406) (lf 62125695688745) (lf 62125695688745)) (node (lf 1495237412451287052) (lf 8191093033839028895752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 738675003700281370) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825393673) (lf 1117010364392734806) (lf 3825393673) (lf 3825393673)) (node (lf 135802505322663) (lf 8412634137495366893632) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 7010429357724455305228) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 6979977248) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 918820094346887196) (lf 14966579355) (lf 14966579355)) (node (lf 35738356228145) (lf 8855464088253328293964) (lf 35738356228145) (lf 35738356228145)) (node (lf 1558295504352788506) (lf 5682272796012252938260) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 999890383721447462) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899282953) (lf 3391845) (lf 4899282953) (lf 4899282953)) (node (lf 12550758563) (lf 6863008545114027376684) (lf 12550758563) (lf 12550758563)) (node (lf 48933703852103) (lf 8191020976244990836744) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 882787994900365334) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 1116987274648551468) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880044) (lf 981884782781349942) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449747535) (lf 7453250292487068925960) (lf 7449747535) (lf 7449747535)) (node (lf 16175194287) (lf 7010510430214329516058) (lf 16175194287) (lf 16175194287))) (node (node (lf 32437539397651) (lf 1117019159478976523) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362543145) (lf 963875881829974080) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215052822) (lf 675616916899020812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 991345) (lf 6789194542823244169252) (lf 991345) (lf 991345))) (node (node (lf 15235063971) (lf 900814488306286632) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 1810645) (lf 7305604288900155785236) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 7969876242132420296752) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 855785089639366712) (lf 155653)) (node (lf 15235113123) (lf 837769590141796392) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 1080980467258097748) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 765693303332274196) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3408231) (lf 109960357789828) (lf 109960357789828)) (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 6124994647185017716744) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 82470351667222) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 96766755176584) (lf 900819990092513334) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 7969786148149640167432) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 7969822186842263846938) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 85232590957989897477251082) (lf 1117024658312331376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 981890280339488832) (lf 16711622839) (lf 16711622839)) (node (lf 135804653084887) (lf 7231817308207136849932) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 7010591500505180471332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3227973) (lf 7969876249829001691198) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 918839882200645672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 1035947769519194202) (lf 125907840311491) (lf 125907840311491)) (node (lf 14899970264) (lf 747678908983590932) (lf 14899970264) (lf 14899970264))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 8855401020266358947884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119310502125705) (lf 6272586614173472079880) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738633) (lf 792716004769005590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5704491029) (lf 981890281211904064) (lf 5704491029) (lf 5704491029)) (node (lf 12349489316) (lf 900822188511789114) (lf 12349489316) (lf 12349489316)) (node (lf 5839167571) (lf 855758702970912776) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 93463857414176) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 918844283602698312) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061472918) (lf 6272631652368769122316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 765703203097755686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 108858631127110) (lf 2483134469)) (node (lf 57727649128487) (lf 1117002666804314152) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 5682227753418909384712) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7969849205141493235732) (lf 1876069) (lf 1876069))) (node (node (lf 647199) (lf 1116978478555529244) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 8486340043499488362550) (lf 11879702695) (lf 11879702695)) (node (lf 13758980291) (lf 74772159660040) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 7969876227838769135638) (lf 15235375275) (lf 15235375275))) (node (node (lf 963857191810515078) (lf 1117002667811340360) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957911) (lf 1116994970625966138) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531272257522515988) (lf 74773770665992) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800631) (lf 104460584468512) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846487) (lf 7822320292945868685340) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 1080973870188331080) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711885015) (lf 8191183108030599725068) (lf 16711885015) (lf 16711885015)) (node (lf 3391773) (lf 7305766428382346068006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 119855223881768) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 666607513789169672) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 693636808134836246) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695919) (lf 125353654517800) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 8855355989767643299894) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886822541) (lf 6789149491433807593480) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 882790193923620890) (lf 1957999) (lf 1957999))) (node (node (lf 5972959253) (lf 1117012563684425818) (lf 5972959253) (lf 5972959253)) (node (lf 9076653869361651925142) (lf 8043735284817523802176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 7969660049559096819724) (lf 1761367) (lf 1761367)) (node (lf 136905708208312) (lf 6494001601647080685604) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4362346525) (lf 8855419025868775440412) (lf 4362346525) (lf 4362346525)) (node (lf 106115691389105) (lf 9150666036628746534988) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245001371) (lf 6789077440436839301140) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 828755796904312874) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 7453367412465659838520) (lf 155659)) (node (lf 55528357437477) (lf 954863182198259752) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 981902374967394390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913288357382577569822) (lf 882786895388737556) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 7896071249239915102252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57730333745221) (lf 7010438362724686807048) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 7010501420816051503126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 1080963975187660854) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1080963974583681078) (lf 1532083) (lf 1532083)) (node (lf 16040714443) (lf 7305739390291907379208) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7969849208440028119066) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102814874558611) (lf 136348502573176) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1026926276613275712) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 738667307118886924) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 855774094523088932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3227975) (lf 972881979022901310) (lf 1204363)) (node (lf 127005875364007) (lf 1026926274868150312) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 8855473108646722584676) (lf 117111478853765) (lf 117111478853765)) (node (lf 1802456) (lf 7010555462912068419604) (lf 1802456) (lf 1802456))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 8855464070661142249516) (lf 1433647) (lf 1433647)) (node (lf 110514207752328) (lf 7305604282303086018568) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642281) (lf 7969822184643240591382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670533) (lf 1116998269764829248) (lf 117108525670533) (lf 117108525670533)) (node (lf 12349374612) (lf 9150539925943575281722) (lf 12349374612) (lf 12349374612)) (node (lf 14698586323) (lf 7969876220142187741192) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 96764002959392) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305586188) (lf 9150404801462079504412) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 9150548940839411433544) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882133) (lf 6789149493632830849036) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 7969786164642314584102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3260753) (lf 999917871512141912) (lf 9463472261)) (node (lf 26940786647049) (lf 1035940071326973992) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 6272523563778688778248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134550210374361710628) (lf 7305793440084505690132) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187975) (lf 94567328481320) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 7527136373262611120182) (lf 12819226795) (lf 12819226795)) (node (lf 8043708269824413548682) (lf 6125057697579801018376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757540335786) (lf 891795196571336726) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214780949) (lf 112159246762060) (lf 2214780949) (lf 2214780949)) (node (lf 101717107859607) (lf 8043681241621995257920) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 5682263784414951669772) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 972885277557686304) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 8486403079600620503068) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 9150539935839179931724) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136903762026697) (lf 7453340366678639755276) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 125352782102568) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8486466157489772093574) (lf 6789068426640514777096) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 7010456384819777716246) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 131948911853579) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 8855392018564662329398) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464460) (lf 8191102041038283653128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291503) (lf 84669374922778) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825475593) (lf 1080989264223535204) (lf 3825475593) (lf 3825475593)) (node (lf 1515577) (lf 9150539929242110165056) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 5682272791614206427148) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523735135) (lf 7969741127546529169444) (lf 8523735135) (lf 8523735135))) (node (node (lf 2885984291) (lf 9150611967044938924060) (lf 2885984291) (lf 2885984291)) (node (lf 106115624272048) (lf 8855401042256591503444) (lf 106115624272048) (lf 106115624272048)) (node (lf 999920078253801626) (lf 7969669061156398088212) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391789) (lf 828759095439196208) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 891813888269008952) (lf 548883)) (node (lf 11611185285) (lf 1035927976698888232) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 1035945570495938646) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 972858889278324756) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 864785694911365164) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 675614716265152520) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 6494001593950499291158) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 7822284280641524072506) (lf 12282388643) (lf 12282388643)) (node (lf 44535523156041) (lf 8191183105831576469512) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175186156) (lf 765702099425329184) (lf 16175186156) (lf 16175186156))) (node (node (lf 6862900449933387776138) (lf 864776894657396764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 9150666030031676768320) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804653068487) (lf 855760899175350284) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 909817291662245924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3457353) (lf 999903577860980798) (lf 1597587)) (node (lf 1035927981531652230) (lf 105561572507688) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840311429) (lf 1080989263351119972) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876195) (lf 7969786154746709934100) (lf 1876195) (lf 1876195))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 1663051) (lf 738665108095631368) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 7305766419586253045782) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1237015) (lf 918844284475113544) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 981886981804605498) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 891787498379329544) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 972878680487821344) (lf 1728691) (lf 1728691))) (node (node (lf 121506572181645) (lf 837755301054070812) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148527) (lf 8486529204579442917448) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426865737) (lf 765688909446594572) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 7305739406784581795878) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1026937269984591912) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768159698950) (lf 7231754255613330292744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 882786897804951572) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 8412580088802280210486) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 82470352060438) (lf 1941709) (lf 1941709))) (node (node (lf 2214780937) (lf 116557293273172) (lf 2214780937) (lf 2214780937)) (node (lf 105015642841239) (lf 9150485886046581620800) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510599237781) (lf 6272559594774731063308) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 108858631045152) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858207) (lf 8412634117704157593628) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 8412697194487219961932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 7969885229540465754124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 7969885243834116915238) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 1117024657037197352) (lf 12550774955) (lf 12550774955)) (node (lf 48933166964805) (lf 7453151213295266594824) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 792716001010778134) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 9060728872) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 9150548930943806783542) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465227) (lf 7010528434717234380808) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538181550126) (lf 738675008263716890) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10330573028832359645192) (lf 125353654730852) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 3825655849) (lf 8486466149786613104704) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 7453160222693544607756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040505) (lf 6494019616045590200356) (lf 1040505) (lf 1040505))) (node (node (lf 11208532131) (lf 1080949680932519964) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 6272586620770541846548) (lf 14832853205) (lf 14832853205)) (node (lf 3522861) (lf 7969849220534656024624) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 972878681561825336) (lf 1138821)) (node (lf 30239724216359) (lf 864793387331960872) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8855464095949909688410) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099727) (lf 7010501419716539875348) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 918828890439909420) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527523827993837576) (lf 8781325793804024987656) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273269289) (lf 7969741119849947774998) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161240211) (lf 1116994971498381370) (lf 14161240211) (lf 14161240211)) (node (lf 12416606373) (lf 8855301948771138011194) (lf 12416606373) (lf 12416606373)) (node (lf 12396716465226540220432) (lf 7453340364479616499720) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175169712) (lf 792724797103849504) (lf 16175169712) (lf 16175169712))) (node (node (lf 8043618172539877081226) (lf 1026906483658653724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 7896125307828606435400) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571270) (lf 76971182915596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 6789167522324991524902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3260747) (lf 972885277557784644) (lf 872488965)) (node (lf 22542605918217) (lf 981894675969933352) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 1117019159881777254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 828743702276407316) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 900805696441352220) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7527109351664846848054) (lf 4228243495) (lf 4228243495)) (node (lf 12175256455500821782538) (lf 828737101985218568) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906463915) (lf 855766399552307222) (lf 15906463915) (lf 15906463915))) (node (node (lf 100615985488019) (lf 981894679258415176) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 9150620990736868098106) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8043744303020015894674) (lf 8191264170624869285896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 909831583300042784) (lf 8121147495) (lf 8121147495))) (node (node (lf 990878240020267148) (lf 8855301932278463594524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96114251522628260181950494) (lf 8855473093253559795784) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14564384981) (lf 7010591487311040937996) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 8191183122324250886182) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 1026938369496236072) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023060679) (lf 8190984947447971807240) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909249589412) (lf 909808493958610964) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433735) (lf 112159514787880) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 864791192469504054) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793849541) (lf 738665112659066888) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 747682203089240090) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972877321) (lf 1117010364661170262) (lf 5972877321) (lf 5972877321)) (node (lf 135802505322647) (lf 8855355995265201438784) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679573217428) (lf 7231790286609372577804) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872496543862660726840) (lf 130849266335776) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12819095703) (lf 7896161312436369653788) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 9150611993433217990732) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350171) (lf 675621310113693716) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 1071947978162110502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 7084369473998944649260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874311) (lf 666607518621007880) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 891795194289324054) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 1116987274916986924) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 8486529194683838267446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5302214727) (lf 8191120055436793167880) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 7305658335394219212826) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 50031738724379) (lf 1117019160754192486) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023593) (lf 8412697187890150195264) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610110882003) (lf 6051225687487578062860) (lf 122610110882003) (lf 122610110882003)) (node (lf 991297) (lf 7010555471708161441828) (lf 991297) (lf 991297))) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1026937271729553492) (lf 13624713411) (lf 13624713411)) (node (lf 1810637) (lf 693635711844433940) (lf 1810637) (lf 1810637)) (node (lf 3309873) (lf 7969885249331675054128) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 7969849224932702535736) (lf 286725)) (node (lf 8338730055520019054755) (lf 864791188308672552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 1117009264277127252) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 792714901499150356) (lf 1826911) (lf 1826911))) (node (node (lf 109960827576454) (lf 3228009) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055082509) (lf 837764097147093036) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852101) (lf 6272568599774962565128) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720617126) (lf 6125057705276382412822) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 981884783653765174) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9150620988537844842550) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 792708308187611144) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 8191183115727181119514) (lf 1974385) (lf 1974385))) (node (node (lf 85232590957989897410068490) (lf 131950456062064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 8486529200181396406336) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110881943) (lf 7305604284502109274124) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 828752498369429540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3342661) (lf 882809987549134910) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 954868679756480552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182403) (lf 9150666044325327929434) (lf 125908377182403) (lf 125908377182403)) (node (lf 14899970264) (lf 6494019607249497178132) (lf 14899970264) (lf 14899970264))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 9150548925446248644652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119310502109321) (lf 6789095448238279049224) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738601) (lf 7010591492808599076886) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10537312403) (lf 1026926277485690944) (lf 10537312403) (lf 10537312403)) (node (lf 12349489300) (lf 8412634134196832010298) (lf 12349489300) (lf 12349489300)) (node (lf 6107603027) (lf 7305793433487435923464) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 855780690384781344) (lf 811059) (lf 811059))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 7896161336625625464904) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798001593970114710) (lf 7010501415318493364236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 6789194543922755797030) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 972886378143219782) (lf 4630618117)) (node (lf 31338833174537) (lf 109959619084328) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 630578716770140168) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 8191210134026410508308) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 1116978478823964700) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 8855274924974350483510) (lf 12819243183) (lf 12819243183)) (node (lf 14698520779) (lf 972852292208558088) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248842) (lf 882787997316579350) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 963870385950048390) (lf 1117002668079775816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 7527172407557188288576) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544182333624451366932) (lf 972852293282758664) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 891820483057057824) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 7896107269240841109532) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 1117002667207360584) (lf 106115691372703) (lf 106115691372703)) (node (lf 136903762043081) (lf 828739304229896204) (lf 136903762043081) (lf 136903762043081)) (node (lf 3440925) (lf 7453340380972290916390) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 1035953265466703912) (lf 32438747504683) (lf 32438747504683)) (node (lf 7896134315035445444742) (lf 6051198663690790535176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 6051225692985136201750) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 9150503894947532996662) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1062970472097464516) (lf 7010510420318724866056) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574823) (lf 891797393312579610) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3825377289) (lf 119856096591962) (lf 3825377289) (lf 3825377289)) (node (lf 9076626847213796245654) (lf 8412670166292385923136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 8191020978444014092300) (lf 52232775721031) (lf 52232775721031)) (node (lf 16711876792) (lf 6789149506826970382372) (lf 16711876792) (lf 16711876792))) (node (node (lf 10625612834976808796176) (lf 9150566931048665137180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624272048) (lf 1080976069211586636) (lf 106115624272048) (lf 106115624272048)) (node (lf 120410684874907) (lf 7010438369321756573716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 7231979454286396899370) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 882806687403638840) (lf 286731)) (node (lf 11611185315) (lf 963870381587218472) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 9150611998930776129622) (lf 1613893) (lf 1613893)) (node (lf 12913288357382309134366) (lf 891794094777696276) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 221195) (lf 3260783) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 8043645201829859950636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933166948361) (lf 7231799291609604079624) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 7231862349700968775702) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 1116992772206690358) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1116992771602710582) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 7453313342881852227592) (lf 14966972615) (lf 14966972615)) (node (lf 7584161873) (lf 8191210137324945391642) (lf 7584161873) (lf 7584161873))) (node (node (lf 120407060603027) (lf 136348771008632) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 8855473088855513284672) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631495) (lf 747674506507845644) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 7969849213937586257956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3260743) (lf 104460584615998) (lf 1335435)) (node (lf 819750800901554310) (lf 1035933474257109032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571875973) (lf 9150621013826612281444) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 7231916391796985692180) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 972888033719779464) (lf 7453178234893030866952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129453998121) (lf 8191183113528157863958) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14295474325) (lf 1116998270033264704) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 954865384040333370) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 8191237149027105013768) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 855785088431357984) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 819740902544556060) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 963880279876485192) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973401685) (lf 7010510422517748121612) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 792724800862027814) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 1071975465952804952) (lf 10000343173)) (node (lf 57727649128485) (lf 1080976068271767592) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 7453367392674450538516) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302673) (lf 100064886702120) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 7822284278442500816950) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 8781541974282720559126) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1543675913) (lf 1035944469373550603) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669479) (lf 8412616123096857378880) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 666609712812425228) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 107759119400992) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 8855337961075482624028) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 954875279644983372) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16711885001) (lf 7969849200743446724620) (lf 16711885001) (lf 16711885001)) (node (lf 3211553) (lf 855775195645329446) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 1080990361923141672) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 7010429355525432049672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 8191048005539336503318) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473613) (lf 131950724382760) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 9150539923744552026166) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 747672311913824264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 6125057707475405668378) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5972959241) (lf 1117018060974129252) (lf 5972959241) (lf 5972959241)) (node (lf 35737953558569) (lf 954868682575216704) (lf 35737953558569) (lf 35737953558569)) (node (lf 65427317907527) (lf 6051207673089068548108) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523604031) (lf 8191102056431446442020) (lf 8523604031) (lf 8523604031))) (node (node (lf 2886000675) (lf 1026906485403975708) (lf 2886000675) (lf 2886000675)) (node (lf 12953518256) (lf 9150548947436481200212) (lf 12953518256) (lf 12953518256)) (node (lf 990912328639266970) (lf 675621314945531924) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440941) (lf 7231979457584931782704) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 8781541992974418231352) (lf 548899)) (node (lf 15369347237) (lf 1080963973643681832) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 9150666042126304673878) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 81370840039444) (lf 14967070879) (lf 14967070879))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 7969669054559328321544) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 6789149499130388987926) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013723795) (lf 900822189384204346) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7896071256936496496698) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 828737105206640648) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990128) (lf 792723697592205344) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8043492070650799079562) (lf 900805692213231644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 1080969472141819968) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609976533143) (lf 882782497342226444) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 90166933454884) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3490121) (lf 891820483728162884) (lf 1597603)) (node (lf 8486322024707295297670) (lf 918844280247222312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 1117018060370149476) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 792714905257377812) (lf 15369789635) (lf 15369789635))) (node (node (lf 6346382602072256233604) (lf 109960223064075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1080958477025542188) (lf 3154468903) (lf 3154468903)) (node (lf 50033081294923) (lf 747672307484590088) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960227) (lf 855766397941694486) (lf 16040960227) (lf 16040960227))) (node (node (lf 5838725143) (lf 954873081225707592) (lf 5838725143) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 8855464078357723643962) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 7969885227341442498568) (lf 14430134419) (lf 14430134419)) (node (lf 135255098540210) (lf 999900278654697504) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 86321998758028) (lf 7379562406379015110684) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823216705591) (lf 8855464086054305038408) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973385289) (lf 7010555458514021908492) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 7453313359374526644262) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 1080980466318344232) (lf 31339370061833) (lf 31339370061833)) (node (lf 118210990497987) (lf 7305541231908302716936) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307497435301) (lf 891794095449096212) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433739) (lf 109955994943499) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8486367065097252634678) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 7453223270889304653832) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 972859989864153110) (lf 1941677) (lf 1941677))) (node (node (lf 3825475607) (lf 981902375839809622) (lf 3825475607) (lf 3825475607)) (node (lf 100617327796375) (lf 900825487046672448) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 6493920523659648335884) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 111056043720736) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579287) (lf 8855355975473992138780) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 9150566957436944203852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1558297154224275530) (lf 891789699013197836) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 972868784883367974) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751537157) (lf 3514795) (lf 2751537157) (lf 2751537157)) (node (lf 11745452195) (lf 131949851967528) (lf 11745452195) (lf 11745452195)) (node (lf 57729259987013) (lf 666607517010395144) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 828744798566613014) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 963870384271835190) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436465223) (lf 7231889363602151653384) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 6272640667264605274138) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 1080990361923141643) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 8855401031261475225664) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151126) (lf 675616915288408076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040497) (lf 7010528450110397169700) (lf 1040497) (lf 1040497))) (node (node (lf 11476967587) (lf 1116978477951549468) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 981901275455766612) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 7010456383720266088468) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 855780693203468336) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1071957873766760504) (lf 1204357)) (node (lf 56628540153895) (lf 1116994970222805032) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853827) (lf 9150612001129799385178) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610245099679) (lf 6494001592850987663380) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 8855392013067104190508) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485861384) (lf 693629111553441800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642341) (lf 747680008495218710) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 102263910547514) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 9150449853951027707962) (lf 12416606357) (lf 12416606357)) (node (lf 12396716465226540187664) (lf 855758701360300040) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 828753594659684384) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 1035913683047612444) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 8412634141893413404744) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191327264458147414166) (lf 972854491231813644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 7010528451209908797478) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 107759119499332) (lf 2483101701)) (node (lf 57727112241189) (lf 1026930672914726952) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1117024657439916144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 7231979442191768993812) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 954848892238331932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 7822257256844736544822) (lf 7449468967) (lf 7449468967)) (node (lf 12175256455500754599946) (lf 855758700152094728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7305793441184017317910) (lf 16040878283) (lf 16040878283))) (node (node (lf 118209782145171) (lf 1035937874518523976) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 1035930177333149754) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 909801898499457032) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 104458973855776) (lf 8121147479) (lf 8121147479))) (node (node (lf 120956816359564) (lf 9150449837458353291292) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115691405495) (lf 9150620998433449492552) (lf 106115691405495) (lf 106115691405495)) (node (lf 119311441764553) (lf 7231952416195958210572) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293467) (lf 828753597881057318) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582308) (lf 1117010363385823272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118211393151171) (lf 630578721601978376) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062975421309026468) (lf 81370840432660) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695879) (lf 117656804573224) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 7527172402059630149686) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 8781388844198808289288) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 765696601867157530) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155863) (lf 117656804900950) (lf 5973155863) (lf 5973155863)) (node (lf 135801968320663) (lf 9150503900445091135552) (lf 135801968320663) (lf 135801968320663)) (node (lf 972894631594852500) (lf 7305577262904345001996) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775325369) (lf 118754235842592) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 35737953509409) (lf 1026932873683042380) (lf 35737953509409) (lf 35737953509409)) (node (lf 121510733373595) (lf 6051207677487115059220) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 7010555475006696325162) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499205) (lf 3506533) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 5682272789415183171592) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 82468741054486) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9731940489) (lf 94567060717612) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 8855464076158700388406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989323) (lf 6789194527430081380360) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 7453232287984164061210) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738740763) (lf 126452293746699) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705081) (lf 8486484164185122619456) (lf 8120705081) (lf 8120705081)) (node (lf 119311441748167) (lf 6125012663782550487052) (lf 119311441748167) (lf 119311441748167)) (node (lf 925761) (lf 7305703376888051138596) (lf 925761) (lf 925761))) (node (node (lf 12013854883) (lf 1026915279751708712) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 1810589) (lf 7969687075554907602964) (lf 1810589) (lf 1810589)) (node (lf 3326257) (lf 972874283515314224) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p34808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x664578018904722bc4114729913a1ca23c2c8990e5100663c280188f031e0400c51938722073415c83b8a2eb01a48ba514180e24502852c0992149133604d84cc817f025405f40bb812a02ea117c071045d08de0388236846701c4119423180e208c211ac071046909f604c827ca0c70264831446980e611a20a1c06f028505260378148829701bc0a5408780da021a05cc095017102de04a80b6817b025405e414780de051a0a2c06f0289020e0368082a0b3025c82c4197812e065a0cac0970329066e04b819a88d701cc235446d80e611b2233c07308cd46463a68760a113100c844507380a241ca829c07120a531d663a81a518b143de03790f6a31f190401c518d8daa1daa3f8c8970fe1462e368871ca2af171c874c74f0ec111be039846e903321cc40c47db857a01a40e691570fb643a240ac2bd039a0e4487483bd0fb71f6c44f88149083206c42051898f321ee645687b8a30f00d42205185894a19fa8c1c1f50435448623e91208fd31fa413647ab80da014404140c98f56032287cc04d00da43e28c0c0512135442e3bd8c28810300a401080809363442c05449a7934e0ec44d8408980a602228bfc70d0a3545f6414878ea2f71eec41551798aca18828bbc3f7097d443688680c8a2eb0adc8745173905620ee457883aa2e3026416180e68f4b019406487a5115a1e3c03e800722b145be3b88610a2db170c316516b80e20b140735169891614628b2c1cd011e45928b3c335120545960858335221d458e0698300a2c313d403283f708fe113a3d4c7a90191457e88580a48f531ea43c9807c8f5f1ebc064515d8ee20ef23c3c0650f0d456e3d280c8a2b343b41114a05875e28128abc391077145561ee82eaa21b443411348179122205a8a9c2c7227543f600c80c921fa1e123f5c8730fd5454603781df0b0e0512412c89f1049453e08690ee9067206c419514d8eea274a885d10b01911e9e3d380c8a1ff0e4406490ff030141b6064851f20da1e928a5c2c90e2944260fa9108a2931dd461a50dd821a01bc86e4269872209a286fc07121bd451e0488268901722c4405513d80da44f28a2c85110361e8a3d0c7eb10e61e828a1c10105360be2893c09502020a6c893478b8f1621428a0c2c5045d44fe06780db22211e363c6885aa1bf0b1486f48a5914e22923d6c7ad019121564588854a27b040c888513b83b20f5a89cc307076e0e5289bcaa90c122a9a3efc0ff0fbd44d62898628a1df01bc0ee90eea26709ac3f4c0c921fa1fa2898c89f0fb51e4e44f87928f0703243d28783225f1f340f3510f80ce0324887813a901322d4404512d81c60f5a889c7e922260ba23cdc8af0f3544ae87282e8a253192c879c72921e621e2893c057016d449645787e8a21b44343ed511980d24462891c1c303460324053910b8f4a22b43cc47df812a013405b47d790661e2e064878b0f5d1e263eb87df0f061e243c78831221520b63d480c88f0f03243d287a90f061e1c3c7882d2217442c03e51218192113c3d4911f913e20b288ec7df10e620c288dc50b0c4144660f78222a22f0fdc2b88454a22b0294173879b222722bc3fc5111809e02023d8c89f0f61443e3d8910d913e1ea23fec7890ff9442e004844ea2130b440388347045d1ef644887bca1eb43d43eb510785a20d9a882c8ad0fad1eee45787ba905322b44145103908e1462880c0c921ff1eec87ec8af0f4d066604b8198a1f7033c17c50f981fe020287bc10d02851ece3d988910fb943d6456878ea1e722d444c50f18f121f7a877c349028543b63ef80c90f121eb2875c4a70109067604b819ca1d307bc110419d822a0672873c2e721cb03243fb88ad0f49438e06780d107ad438603882d121bf07d411750dd83ba050a042c06d0109436e03882d103ea08c286ccab90eee2ad286bc09703394356287862087a3143c31243cf87a203841e750d381c60f4a868c1ff04021cda867c139043e3a723c6c78d115543360be81a8a1971d1c2248574a1930c2c19350c78ea20e1c3b250c5a11600e2861c0570435200645a8800a183149c2a250bf82720cea44dc89b0e5142f63e38857914e215a433c867116a1f0a85dc05b043542e62ec8395216f21ac43b8810a16b214c859c8b510cd42c62ff81baa15f15d4856c85310bf22d442f50ab85ee0bbc07350a98a521762853c1390aed4296166827ca14716ac850c5250a85427e00f8035087507e60fc81f7074d42762cb858f023d426e03681030101169620185a4a13342646a0847d1a6d426684a8d45090234d284bc7d7115a1fda409c8ad10254256249847b1a71424e03984690ea6119a848c82f211f22443d9508d861a0c9206fc0d901be00e2845c1f903f61cda844c0730a12119a843c0730ec21d343a7846ea10b1c5438e82c92107144c0735081822614f283fc5fd09d941f639587310b4141ee036808090db22b44365079821a04ca83bc5fd09e141d62e78766a0e701b40818082a0e31464837c82920db22b4423506b85921c122d2c09b0a1213322cfc5a50e5a167a834c5350a6e1cd419290678432084c01c50658c0a1daa831c1fd04f94186451887b916221ea82fc6e320bb17f43b5505b8e6a1cb40eb81d906c922ce45a88b2a0b304740cb50578e621cb4342867f05a608ba82ac52f0a6200e2829c1fd059608da828c4490935) (ReplayFast.packedGroup 6 0x4a7622b8038a44317fc2de852b24414a6e02f91bca5334a4c0738097074d4a5e26984d11ab93b3e6b2815d1a953a6e36786d509991c8e3a785c50ec10cfe7668ecf0cce3a6a19bc3370e460cfa8a3c5d509711e8614180a50f42451a94ac1cb02160602949c099059a039a3c8c11b21ad006600c8790a523017c01c41ed83da0a148a3528f8c7a4a363aa8736a5171414332844ea513039406982310042020a943c70d05d54a160eb811502954a0e2c192818a1e11b2930c50924c149fe0ec839d059a0f3293ec39d214949ee3a883850ec949e62de85c3087549de14f8303820202ea17dc30301a20bea93ac3bf06260e82937c605016a06fa932c2c707ad489e318864aa253220c43c497f90f6192a4bdc631225125de2fd876a92c317ec2ad494f8ea21d8a494c5330bd523e60878194918323e443588c112c218b2460c8f90f92023493788c1011e06ac93788c1244e25ec2e58125129d23e64bf87f324ca1ddc3bc8977125223e438e5273a17a06aa47cc08d01220b5c17988f8a4e317ec316526fa4da499693286d112ed49b62ff876aa4d71cc432c5269859a0f52933c52d0ab549963bb897ea4c71b443b55261880611a292fc6e10ed5497636c871c88871b5c3b542118c72084432d44398872008c221525b87fa10ea92cc7610e56196a92bc7330cbd49563098626a4a70c341d3525190aa21ec32487250a85493e2968560a49b085c195524b8eae169a924c75706c9491e398865b0cb2017c1ff843aa48b14ac2ae44318862197a921c275074d490642b880ca47f18d4363523d8bee131c2f4523b8c7200e291cc2cd07a548de4118848a46b18e431b8038a46714b42f448f9851623e2918c12f0655258604780930be617ec4b085db129d48be17983ea8f8720243e1522d84ea1b22915c6350cb548a613a83a0a44f1dd44bf522585ae1c72911c6dd0ed54886097855c8bb7149c2ed513b859a0e7489d521f80d220c488f90f1105a003c1114f0f8126140443b4ebb87f612842334e6f9cde072c75d4e6f9cde39b40e98f0e9cdf07440e681d51cdd3aee0e781cd1d7548763cd882aa4370fdc242917d889e45f403e509180ce15c444a90910275486602080f504b6124403e52178c761b1a7fec2b307ba1eb440c83b89ff717fc0df4ff99ff63ff42478ff89ff711e42418ffa9e93366c26b8f48a42b013405c461d8c3a14cc2f4521383ae04540ca52118dc613ba907c5e320b1483602f821b006e04bc220519f81a618ec8cf520b8e1219943775209858e470417e5207823648161868194a407075c0a152018a6617cc30985e8a3ff086c1878326a3fb03c402384d7015146ce36991b2a3f706540cc811d0bd109ae14081ed04d547e68d88704a31f190c8c751f78ce219dc39b51f58ba618828f9c6030ed547c620384050e6d43fe04882b921fd1fa604882b907221fa287ad0f5044547be88b843aa3db0b1c17c51eb8a4e175a88ed11d044947a61858324a3cf143c23751e589f221da8f1c02d028547863cb91df90a2147a8eec1df02850bfe16482fea3b71b5436651d9803e41ea8ebc01d20f5475631a8658a3370adc0f7809100d220b43d691310fd6466a17fd1c105fd474e18983a6a3a31b7415451cf8786039a8e6c1e12105472e09981110649472638291c78c761b328e2c3f30899470e37c80e6a3831b6c3b551bf80be10ea8ded117087d46ee1118017089d46e6289919ea36f0d741aa8736a36b0ac4333870b0ddd420e16a9082a36718d4366511da23a114a8d8c63b0d0946be36886cca35b135c05351ab8c0215728d4c0d1019e0f4a8d3c3fb0875469601b843ca347422c10d51a18ae204ea8cfc2d50e0946761fd846ea3370884136832f071a0f328ccc38d07ad465e300876aa32b1e4c03e51778a220fec234516f8cd245a61f9844ea2cb0b54889c51101cd09ae157911304d5456e16a83d4a2b30b54073515589ee22d2891c6d7054d0b9e174877f05cd445e20083ff0e6d4456150876aa223073c43b510d809e41ea4d8c2b1047203bc022828713610da61b48144a12b014483d43698eae0d8a1b0c3610e5e0da24d8c08d222922d604689b0916301a48ac48af80d24432456c0ed22451e260358788902b01a440a4269812209a2453c0f722d1227e27c851e913b0acc8aa489b812645da44cc50722dd225e15e9164912b13fc88b4893892a425203ec06500f906060478180844301a411040a9811a02a2135c09104d5060e0478182830f023c0c3445180d61142227c06b089d029604680a48977024c25d444d80d6113222ac06b08a9114e0358452830b023c0c2422580d20892114c0690451088e0348222844f01a4113413b80ce04ea25cc093097112f604984bc814f023405340ab811a02aa136c09104d912fe04984be912301bc888488d914e226a431c8a710c5201645388048fdb22c43f647c591621f12443c89f110d21de456915a8f0322b43c04839915a223240fc8ad10711fd640f87f48fcf207c3f347cb903e1f2a3dbc81f0f6d21ae43b886a90cb21dc432485b90ee216a422c877108920de43b88368f9321dc3e44843912e210a41ac897106921f644b887c8f0b22d43c24883916a220a40dc81b1129222e40d888a90eb206c43a485190362142413c81b104d21ce4398892911321cc4444871912221c23e8c8910fa1)) (q (ReplayFast.packedGroup 6 0x9347d54d05847208f468248eb91ea1ddc47553459902057c65e53419c124d049a2934798da055c630534580de01b40b19343829a322a9a0c06f1c1201b46408c6502a232f2704ce0902da05540b08de49c134d04704815b1bb94d060a781671ced4cfe11487b302754cf664a814d18ed3cde0aa8f36a67708e46835339866a3d1299bc15502c237aa99ac4851da9333e1228ccea66732dc1228cbaa663092c12d8f1ca65f0a4417c495d80e201b44ae532d9c6e31ac1258e1e9ef7090c11e8f7aa6571b8410b925706494ca6038806f06160d9a993c6330d094c9683d8021045d4c8e36186c50cfd4c8615888b08f131e24111531f8e621cd4103531d83ae4c6e2c58144a31303c40e781a50baa46b48c49304a63317e40df531787e611d4226531583d64c4e15f8222a32b465442552fb809a4bea875c05321d54c462888468a61f3cb41218f22a61b1c04985c63b0cfd4c26270930787fa1332982c109034a060a2f1c5e321ad1efe868822e8f430e4414187bf0302001400987a08f7f1efc3de87eb0f3e09a400380a4a60717540c3515d83aa0b048ae47a1855e1e82980c1cb021604ea97fc06703a61eb297ec40b0e6d23e615b82288c3b06bc47c44c18bee130430e52fb81fe020a97cc5c30c494bde0dd8ffb021e435a97ac06f028a00b407352f380e208c401780e6a48b028c92252f18eae1cda977c04f01094bb62ff8628a5d71da4974c1bb0372015405d52e78c661962972c84510fd496e32d865900be496a96fc7570b394b66188812906554b56210842f007149160d690bd0a91461e00f9186a3af016405f51c7813602648e350f599ca3ecc23c8fb49f4b21e43a4821f110619b27b1c09501321b8410b82a89e2b43d403e4f039fca371c1418fec9de3214c42f85769bb704946ed4eef81b2035c04d80990e561d344704e05824a24426d2c20d0ca136462e392d49aef36446bb84d11ae5364626984d51d85360e3a687629b0300bc1174cf58b8a4b52679c39301ae035465cc3d707d124062fe8cb88e531ca442d854291fb1b643b548e18d9a1b3c368870487270e2447e839311c21dd44804cb98db63c52470c77b117e23763ba8988919717242ad48bf812a026417992d887270e2447e83930eea247a45dc5fb0b7a4912452cfdf050e36ca407ce01034635421c9c38911fa478c04a8099012e4b6c7028d83072622e46c892df1dc2180447088dd02fa028c6c0439386da32e467983231b2222ec46583070e820e4c406880f114a20143f88339051217ec12288bf0b721d72679ccb901ae00bc11780991ec633cc7ba82451ef133ce04b80991de2035c017822f07ca369265cc0d7005e08bc04c8eef1dea32e467082551f4932e604a8099047a33cc6438c4d07ca33d465c8335034622ea77ac0cb23ad3bbe04c80971dee08fc7814d839c0a1da48f1838911fa035c017827f0196026c04a801d01324b941f282fd23661b2c10d86f71b060e447778ef39de6239434688e69de71a6c35389689ddf37441428f909b0709fc017801d0436035c1178095012e360c46789090d4e083477a4d839b060a147778ef29b0735b46bf83351b054b9606b80d51be933ce11e823919e53a2614282811b6d36967448da511754b5e6d382831ef93c5604d809509d938163b5827f01ae035406586d105fa37d61eb83ea9b2302646fa8d91034606947024d919bea025404c8d55034236426d2c095013236940d18f149d133ddc74483351ec543a62e090e89dc3026c04b85f51dc1376e6ed8d4b0346377285fc74b217d244629285af0a8923f68f1891d11fa4b6c463817d12ca17cc488495d9c0631941258e16922324748f188fd25b6231c0be89651222026c04b92d70bda17bc4ae86070a4614b44a992e38e9604e42d781250aee4b868568544a5bf00b400e8132a5b717fc04a809703753b8629685ee99431da40dd48fd8136007404c802f11fa09fc65091b30435328696d88fd11e6032c04a801d0132025c83d92df1afa3bcc7338ef119420a0c1f281551dc14b7e04d8099041a46cc4b852dba5be244247ec91111fa4b6c96fc3b7131d3bbe77783351ccd4b6e0658095003a026404b92db22454b7635188f2a5b70f94736907b1dc6055465451e381aa478a96cc6dd054d4b4e43e86489dbf08349134df5812a026404b8d811dbe069c6fa521b89fa486a465c8cb117537de04a80971b2b36546fb4dcf9c8a06946e74d95a5a6382c0d28d949017202c4014df79bee3b8a465c3b711954b5e04d80970a6617ba96ac74f0ec936260d381a11b1137de6fb81a71b054b4e0d081a31ab5367e0d28d9ea5a30b2c0fe8230a59f124412a8647147d4b3616292c694ab2954524841314714b2e10182050e6d4b2604882af0f594b1e0fa8230a2e713f41fb845522e612fa3c0c06903d61e02962c66b08a54b0e04984ff10ed4b0612d82411f7d4afe15e81d510594af61aa8142a577164c202846ea573015495b4dcd89a2135c6e652b782020a4c05d52b583b20e740ca44df8bfa137c3b552b38a2211b2958c2c305224abe0fb827c84af00d49479055026509061208d07048e3eba120c2590482095c67752ad8efa2e4a955c7750ef630ea94fc77b253d4aa638d92a2a54f1dec952c77517894a8e95092a30eee1de45ca52a3987e1dfc5cc52a18ef61dd494fc77d172d) (q (ReplayFast.packedGroup 6 0x4d229b3d37b26cd4c0e0e79302a58b141496251ad81e246b2971c52525c54f5e36d871c84d30ae4134489f81f6227a44ec0f911394f5627e889a9133075444c489580d62252465c5fb11954ede0ff93b6a73313d49cc53d383b64dfa9b5c04326d54c7608a931ca2b707848ad5203822a480a915c6d924554f4618683a0a47f1b4c91f45e383b6178a907c1db241d418e1659062a79f1da431453cd859e039a9e5c50f0b063aea9e4c39d07d54f1e2e48624a78b07d411747658ed2156c3968764a78716fc2ad53c18e5a1d8276fc6911dbd4efe1628234a77b1a4410693bb84c2489c9dcc87b0fc94ede1a18232a2fb07d41194225a2fa08929dac7330d094ece31a86d30cb53a6e74d86c8a5c31cd41b34f0d861a0e8a228c3f308a11e268be87889dd707ac11d822091f307bc47c4dcf8a4a373c2d692e09b9f16b429285789b3f373c7864d8b9b16367c77553b18bf615720b5c16b18c14e9635093a4a75f1d5c3aa846aa75b11fc7a353ab8eaa18cc33f5365a6ca1a4c3568a40a6cb291434b8bbea1334d9484c537982060c02449d3651a8a224c6a35365a6f24d929d4c7570b2e0d9a9d3d3a517721ab451f53a58d5e1aac53553a3882e105451b53a197fe105c5f050d58b1e43522f1c11d0bc5420e03680ff2105485607f9214a73f013c83c539d83ee086a9cdc63f00714e661fa84d109714e5e1d383d69eff0af419888ae8bcf04742f390d69ed73dac1218f7ea72b012c244864708354e4e08a90eea7230be436e8300a71f17fc911538d83ba0f529c5c27505494e261628230a70f0acc07e871120d94e1602c80b6a6af31e40ad8deca46f121c26b80f109ee0fcc91b9071262d48de24384d7008e03c42d78419246e146209bc3f309ee135c02391fd116a1e7409b911f08994cd6043808501a64c4e01184669cfb19ac98948ad80de01b44568e7d26ae325273ece7d115a01bc23f9334a70318042b053538a4e150a456d353115a4e040a7806d19894e0e2a9876aa70305344565353915a05349a9535983d64d629a9ce7d08fe4d4a9bfc5e5032d4df623c903ea6eb14f439b4d8b834e06846c552798e621a127a3d279091612448224e7d915a4dd40908e7d1e8d4dd645681611e8d4dce3cd80a49eff08f47bf536b834e03b405353638056006c2fd936a9987330c6485189809246227a3c06d00e601bc64888ad198705346614d43998233142398cc291bf122469a48ad915a237c7a38d4326bf181c3144f47804e006c2fd85ff02663d1a9aac47319294d2623e935e9e8f01b49a48c7691bf3d1c24888df00e601bc9aa5361850e02a293cd373206d3d1e03988ad11be01bc7a34e4d8db24b9a46fc48508f222b446f8479115a12140aa8f4e98e3055476348df80de3b1a456cc711a8611c4037802b00363934456843b0aae237c2428def02aa385a46fc06d08e200ac00d843b0aae01bc6308c7d0ae249e42e5895b0d62237a456cc7108e222b49b0454790aa151a9b0ce4d26c64d840368c76a6df20ec25d53639c9a01b423f8e5988fa31f23c5c78b0a393936039806d1c9a4d8c72b4e4d98e211c42ab936e98e34dd4238802b004e006c2fe85ff0bf610ec63881331cb131c6013801b026601cc0368c7118e6123c7264c71890611d46384e5980e601b463c8e5908f2394a9bad3751a854d9e9b39039093240ea9b3c48f26cd4dee23c8485090641029bac6070c4d4db60f788b09a87350c9b6937526f3120c242847f20954dd66a1936d00e64d9288cc2b722314db66a1807300da426469c807300da42646a3807300da426423d8d44a6d717f421d5369a6d634da9acc239264122b62ab88ac9a874db49ac847100da00ac00d937526f2350c23993691a5d4de69ac936d26ea4de4238862326f611cc9bf48ada6fa22b29bfc06d0ed634c49bec55726e14dee9ac936d26ea4de40368d4498b734ec26a8c5aa6f311c4036802b003611f423b93691a554dd69b6935908e201cc036802b003634d49ba848926d2349a9bbc77512254dd69b6806d00e634e29b6d36d08f2122c039806f1d9205547a9536da6da4d629b9c49720754dc6015801b087e1b7c21d53698aae4da29b7c02b00364da29b6c4710056009c00d936d0aae10fc21d81330dbe41929b6c07300de4db423f8f479e8e3afa9b6cec302aa3d2a9b5cd2d08ee351a9b4c43f08761b7c45653678922411a9b2d365092a125c8235365a08612648225359a6b201cc72b807300da4d8e63984971cb54d669ac847f26c3121472f535980da4d6463b41f183e607c43c2478d8f1a1d729afc4771a554cee319865a9e631cc439585a29dcf4cec67748ad804e006c83281328d0f023c45646838d0e1cac3414d999d5205547984d879b0e3b9c0d28d989b0f069c0d08d869e8f05547a34e7d80e601bc73e814f1c1d4d76015801b0db61b6421e535b87ee12e264fcc4718ca31040d18c62988f4d6c62381a5193d4d6e0d381a118894d66039806d18fa11f46394ef18e9614947788546a2fb005c003917ca6af01cc037806d193611f464853559d9a05547aa535380e601b4665847d19854d462248d38a69f1b6432c534d8c621922865c52521954d2e17983ee8bef17dc3b5534980e64d2423f848b1c994d26039806d18e611cc638534180de01b49a043878ea20e1c3b14fab8ea20e149944f6b9ed6) (ReplayFast.packedGroup 6 0x49c1934abb875e2aeaaa7cbc10d36291aa9cc3fb2a79413e50d8a21075a28d2502d539140a281a7bdd04f19a23dec7b3554d86ce552e08c8736aa9311f424b8d0caa8f15f42c2908aaa8b1d5c84c55438d9a1bec13e5541824e00e2a9fc38b064954f61878311007154c62139530aa530c54a9e551f81c611a22c6c58d0b021cda827d5292a3d413682790310ee24132a9ec317007154ee7fb8d2504863f3aa9cc3b1076e2872a9bc8ad11a954d61698230aa671b649365531825e54aaa97cb1f076e2b6aa96c32d06560c2c1c54189831206e2a95d2d906560c3c01c5529849a08e46725503825e0cb2a7fd50329fd549e68b8fed04863efaa92c7570a6e0c5c39b4ac1875e0ec45605521aa423ae2828c51720a1548e6848e3902c23cbaa90c14f1a41547e7d38f7b19fd547602e843b0616445aa8dd51b06e20dec50c551b95b60dd45195519962a0edc567551787620ebc5645515a9da22b4a89c77512910906120825d04b2092467141118222044c39b54bd8e7652f2a88c31706c5542ea858fa7049633fa908c6052421543e36b906496872c341d68b428fd307bc3f4550d81ce02bc97b550b848a096c67251cf8782473aa84c6d724d9541ea8485b72a0d54265f885b117552d2ea8485b7169554265b185b1169153fea7f8b6caa0716e4a814b4b8b5e2d2aa83c5af175d541628784b0aa0716cc5b154fba9f616dc2d78bacaa03300c2d78c16a9ff16bc5bc54fd8ea61a02a7dcbef0b622ea2761c77b16193afe7618c8f08fe3afa2cec5a323ba1672a7cc73b0e7e3062a7bc73b0e822c32a7ac5ff0c5953ce06880cf07a953c61fd846aa9df1a94353869f148553b64568944a9bb1824a6e54eb91461d72a74c45d095f170c25754e78eb64cc2a72c2c707a9525e2e19496a9c71d5434050a78c0e149485354e18d4e28c2a6fc5270a4a2dc2a6ec529214d536e20b940aa9b31cbc3b054d78ef22a62a6acbc50ef22d4aa69cbc70eee2f0aa68d4bf1855533e5498779157153365e394cb8ef22d52a64c5ff22d9531e1068a78a98b1d44a1154c38bfe53062e7862ca97f1ddc61354bd8e861d1457a54bb87120fa2a5cc83b109152de61294b58e9a508a431c52910c542d685a85d8a967034c31054b18ef252be3bf8c28a95b1ddc5c054a9882a52a2a55c41329531aa46d254a78a4e14a45f74921915a2482861c1f7218544ae388912aa94b1d4c39b939b8c7a4e6aa51d443007152860c883a2a93f108c2b0549d80be10f4a4dc0370435526616b8288a92f117425454958a6a18f4a1c54938a6a4a3aa48d1450a31523e40f879890c71d2c431548d87164232431c13910c61762a45c0c910e2182aa44c3890ec5470630291c0a90f1d44a42c3850ec5520e3fa88808af704e42bd548182723a92a3fc21f277919b610f866ca8fb1fb4144486390c615da889c073222551ee01b853c893f21fc41b849ea8f32a3c1068a2aa8ef47c42375475a7de1942a39c2d30f7d51c63a385250e5151be29a9066a8db14d439b546b84320caa934c3a724d20e8aa34c42f0cb9519e0fa8684a8cb18cca2f546388ba12c2a30c6330cb9517e22e9406a8bb1b6499d545b804200dc21d528d8c664a32a2cd4510741515e39d87410e7a2c22a2ac2c302020bf21d2c3a3074a0264a285453812e02641d2545186320c6c01c544f812e02540de544d81ca034c17e544b874251263608736a88f1a1434094458a22119a9f6c6df27d94ffe29493fe90d31f7c25645c18a561702431c86310d14fce3b487148b8317049f954438eaa18fc39b544180aa040405b543f8db6465aa1ec05d087950ee5b080a3152950e63a98736a7734ee412f54378dca0b5c38c54358bfe065c1d354338a4e302e2928c0a836706cc15454318e5e1d8aa17c05f087d494620b9250a85b17f4314542b81a6039417c41ad814606b2a14c5fd0c494dee081937aa84f2224418540fa81e21fa91dc691043e3dc221ac6610cb610d491d4937915a24da8a5d14b0e3950963aa8366a5cb1d4c22e859c89b7136c972864ea847173c3b0542186da1d8aa0fc057017d4bf620492fca83b4cec341871b2756437aa0dc1770bd5506605184daa82f17cc3b5541586260efc1d15413915a22f2a08c05701715036a0693e18efa4f82a07c85b0a9550364fb8779137d502e5af877917d1502620b90a0a80f1d4c33f54058952014c25854038d621a6453354018ea61a229ffc6090bad4ff607183d4a7f74fec3bc877517054fee5c2877d18554fe69fc87770eea300a9fccc050ef6301a998d3f90ef24cc29fccb6f0efa301a9fbc03321ad4fd629a8038a7e71d3c2ce53f18a924fbe42d887ea7db10a497353eb86ca4fa60eb8115032d4f9e319874d0cfd4f9630492e2a7c700e418d90998a6e1cda449d09911254f863ba89c0a49714dc09f924aa7bf143438c4b6ba7be2dbc3bb8b6aa7bf1de43bf8c04a7bb1de45f850a3882a428a4b9c07300da25244b993db885212b24c3c9870eee1dec4c64987930e1dd44c153318eea2db2987c77517194bde2ff92f68f430acc3d052c180ea4b0287fc1cd21fd1fa60e687e89b9f1cfc6e752d7a6624c3a744ce8925ad4a1e07e9286a57f01a495f53d989f2183a848c1d32121482e282920aa1070254841538b8dae4e2a9b0c04526c13dee1238f7aa6f70b149925349890a)))) (q (q (ReplayFast.packedGroup 6 0x70c0f387cf0fa61f343dd879b1032572c05380a50ba6133c13f96250f0634442698d0e8f070cbc0468349069a230c69d8d1f096e1e0a461c08d09a634cc68e84f70f07464c3c1887707761dd44614783855a0af413e8ce08a3b32b46538cb100d613dc1a4834d1952328c0e382bd0f05137e0b180ed013a0f6464a8c91268613dc63181c70386323463f83e5012e041464484df1926134c9b587a310a2146428e88ad0e1a473464e44df89be142c2f2930698c7010c07681e70f9e1eec3cd80a7099e134c649850b260e174c2f2930518fd266e2fd86288a2b07641ce91fa888f22ec2fd85cb218e189c9a38165192d099e0b0818181da439445d961507b217ec314862d0b92172c9e596271cb200f413381e70f9e1e6c05386290c5a4f2c04e8ffb007a099c07683d903ce1f3c3cd80a500f6060428a8e57088e266a133c1c3038a318cabb8de91bd5060613f84cf00ca18a431693cb01da02341ec81e70f9e1f343dd8877055a586cabb934722a2318ca0a8033020e060413e818304ce38a42e996249cb317ec87296150c5a17242e596270c524f2c72c5627813a3fec8a6d14d13a158962859306ac4705546f74c6182b23182b10c5d3032d587e96590a49cdb071c736561d87121d9ab0ac5fb0c5a17242e596150ed65874a6986dd0db62a5c0518ba2ac3b43942fd862d0c524f2c2ab85bd0346069c63195772c3639666398e5918ed586e0aa93371bd311fc6f456158bf61dac3ba81a7034643942fd862d0aae172431493cb0ef61b445e286d518c6076c0cf809d2c361b84b0a81952c27007cb09561b956e028c5f35619806a007c36a86d30879318e6fd8dfd08fe318a1cac3070729585e8b893d0ac2b076c04b86e10dc6585c21e802b006a5852b0bc1db012e006c00f9615832e1854ad98105239e0faa9a3c1df02913cde0b1934698d73cdc6448c6aa68f38249a350e58bf6014c31685c9010938ae15a90e5250d38a671584d31c51584e01a843cac2305340ab8d58ac1f135c9b59395104f209c3d1560d9c46387471f8e411c92191c334823f14cd582eb0586691f16191c810560b9ed2191c7e1560983fa0b2c1175607821a44fc0a15605a78a0144b01c0d120f55806ae98235023203840a155ff82060b141805577822a55daafec149028e033c00f8082abf71424201846eabf3460cafbc30b0706016c19355f5a43e113caf9c011002e22c2af8c2c922c641aaaf7c47b0a313abe3698eae8deb141c37a55ed821a051aaf5c2d3046957a60ee8148a2b31be48ac486189ea146a2a3c861081e151aa18d4310649579e092854a8c7b18f42318684abcb142c26655e38c761a029efd3df0df21b1aaf0c3832191577e1c191e8abbb017c6f650b7a16e1762aedc66b0cce4052aecc6d520c9575e36d86e305f545fe07e917eabab06bc0cb47a980ca1ea2ae9d0d10465233604c809505462332ae8c4d1272951de9db846f28ee00dc1a78232a62f13dc2b59316ab9f026416580e6ab9b13f41fb844cab9704240e18182a7a704549e951a183a646822a0c3f308ea150420c4f3782c205546f14eaf8c6a1b2207ac0f500f934567578f371a2957262928574ab8f1a3491355c5829e570e0a68ccaab8301c403795bf8e661cac1b35129a25219ba00cc01900f956f6038806f00da321474f8e7304aa058474383231bc156ee18383ad067156e636e82f30e2d56de39b854f06554ca63aa9328a45b1b5c916558788564b9a9b0c67b2a694a1e15a9286a4231b44ac340b5816a4842218c6df0861420e0f09082a4cf03bc9b049298be624a2108c6e104213ff62fa926684af00dc12b413780ce04da275c1c71ff913a6275876909d156d602890c4ab670bc417680e6ab6323f410d55af80ba427c09950bd83ca42f2ad6c44900f634da85ec527024a151485e90cc9c774d5c71d8d13029e3ab29b4c6c920c61a229b3d36726d156ae09f8366ab5313fc2ea935aab4f54a4aa255a586961cdaad1c72d0e5e047aad0c0ff0175567e31b84270cb11e8607787a0991305840a68c88ab3b1dd43be8932ab3719e439b55998a4e1522acbc1e107a556563aa8684aa6310dca985559aab22e62a36c75728d9564e7cc8d47047a3f62aa8c2192aa156461c0958f86f2281aac6c30b251d24a63098928a687382465e934318d9562e36c91d4ab13109c2978560ab0f1bdc36450998ea642629fbc09701320e9a7efd3f704f936ce7448fdf1b660a1c7bb4ded813637b2ac2c1e1074529ee1d883af14f5560e06580d705f1560634194fd211155fe358869914e54bc629992f0aafb0b0c16486c8aadf55bc915557b858609f2abcc053010955de0eb8144aaeb3fac6de82871f0943ee07090faaae71b6432d51ad808e46b2ab8c30d064d4d5e9ab816702a2325aab7c6d90c6a496caab556d83b2435aab5c05f0cb137b61fe803898f355ac70a8c7902aa37b2ab5d569192e05847405569829a053c6634e539e9a34b40b08e52aacf1024266556586ce0d8c0ee8144aac75554a37d54528dd52ce06794b2aac30b44118555f8a1e11a2aaecf5f1a8e556e0aa8ed6aab32d141d68b0eaaaf18d436c923f0d9a07dcaa1555586164bc2aa9cd211e82055475c436986d20d82a53c37d06e6286a605d4a718162fd2a90d5211c895546833953d2aa154be3aa95290e6d545ea8b952eaaa3) (ReplayFast.packedGroup 6 0x25f4173898482f305e40bd90fc86a722fc1a9491b834a363a48ac4fd07ee24d2481c9850eee263a480cd871911027eb23809e91cf025404c8db286a70d4c49748e18e5e4ed2445c88b0fc123666a886471ab922562f985ee907b20f44c0409f9dea027a1a9c779131d027e1a9809f112a521c4be48c799ce08fc6694895912a0d4c04f88c70cd22364347868b290e250246cc0d701aa00bc4b8897512360e1c1e98927075e08c4673489586a6026404b91d2907f333c6664353813e231c1a986691302035c06a8099012e07b4399939712ca20f63bc892a86a7035c017823701aa026404b8ce1194607b4399939719ce25941d482698722245448183b1123d07b606c80d701360264470409f81ae035404c8097013e07b43978755272d07b613491b1013e035c017835311b207b2134c63b013e035c017868506a61a1404f88d912021d8c4b888f30d52251a0f6c76311cd06162ab843e813f231c035809b012a022c04c809712b225a48f18c53112a39bc0f68c7f1886321c64c8c930baa140c1fb84bf057217541c8883f107a21043f587bd0f5e4c0c0c2809f002609a249ac06b01e2448248bd11f089d225662986111dc2225449a8099013633ec04a8c4d00620074a5a843f122e33da49ac6111dc2026c04a8031003a025c1c88c45195e52d421f8cab122f13a49a48934921320cc6c048958c223b8404d8031003a026404b94b50be610fc2f7873526920ea448b461181b20354391862083db1d344b48d8323c6314c33180950132025c3088c5d196633f41c882b9112a20ac89287bb03da4a5466d81a5064631ea44ac09b1a7a0fdc27e8031003a113c2388477121234ba308c74d0cc6026c018801d0132025c28185710c2232bc67d83910572225422a845307e611c469489099a1e10fa44ac097013632bc04c8cfb012a316441591250f7607b494a8cd7064631d2308c663012a025c44a882b0f7618444b68c450722042c9814611912a20bc438908f0ae2140c0e88099012e329408585d5260224241db861092db198c44a911f0a060744035808b012e0ae44b6882d01e232c2629c09b1a3a0254629874d00620074a5a8d0f087e4d2468c84e9126b135449a496d8ae217548b949698e9a5212477c8ef05f12596a298cf2928325044c248e791ce25c24acc97111ce23cc35489419202251a484c099012e32946438cfd112a45ec98148e7a5ba26122f6c5f30bd9236606b80d50132025c1a39396918f23644738097195a025462b802d003a247448492db12ca231c77081a5026631ca48ec0970132494a484c91d02fa4b6c46348e78e9a1d8c1c288e691df4e4415448e78e9a035c04c802f012e08bc342873311ce0e9c1c948e781ae00bc1178ce9012e32b404c8cf901aa00b41d38143079a324468d839122cd2366473894111de2424348868f12022362484c90b01ae00bc472823119d2087c1c2890891df2564348868b11dd25664b6869711c925064b8869111e52406018801d120212c48c984ac92173bbc3b148e792fa242c4b488e70d5212c44a0490b91ce25a406b80d5005a00bc3548231128233a48ab8249028a25646868c9102721d7ca42890a886b1b7c21a564b8dbe1962b0ac6332c29592614982c7074e076407356478132026c8d9564584ea4e2c1549643820202e2b20d08d2ae2016cb14563f85261f7aa41c28f2906193ab1ed18107dd49562e19254ac771dd45bd5639ac1253f2b1bc27524e943ce8798648ac6b0ac4111563390522082b18c777186d1bfe37f87168a8301242a04e2b81fa38aab17c75506d558b636b962b8c761b22b14c27504f6086a336c7490cd9589eaf593bf0e2d512e7df8eb1066a402a907c39f241e512ab0dc2d121c208bc0ff8324ac2b582434455cb8b064222addc2d10f7d569e0888038a34b00848d2435386a608baad0c055017d561616883470f7d51661878324a7871b8410b933aa60b1b8432d52cbab4e00e2908c1db2b0947ee29995669f5f087c18383389dcf3ebc7738cdc9f5f3ebc121823d1f053ebe7b8824d1f5d464e22085c9087927f64fe82e5153d43962c087bea15f00dc0178029004251627bdc5f50ed53b962f985ff032d3ab63b482a69cb30134ad04e29852a0bea70ac8bb0bf616f402e855a9c1b428429290ae85cf18ec90840ef850e03bc89887fb05cd37fe08781130bd537ee30185609bf314ac9e14df38dee485a6f5c1a7034235fa6f4d0030cd23ec258dcb9316360edc56b4d9785a208ba6c2c0eb00f936060e380fb0f5d34ee3a4821f2b7534ce1208f7a9a27104c3244d0f8b961d82654cca9034a06846cb4ca99b0a069c7724c899912357a631cc631aa532760118082992f35946ff81a31c2932566fc81a31c19322670781a31bf5318e6f981a31c051a4e3498c6314d629d43458a708d27322464a8a690d26299a64ac68d0d3e29ba644c69b0d4e1ab46164c6398c630cc34b8c2e98c71a443518c3891871aa461948199b02039a3e9c2431b611f3e19183ee8f071e0c3e7815902ae344a3e7c783191605c464b478382de05b40aa8eac869f08d4118834f21a11476018843c89bf1dd43bd89f4888f1b4c3b54181830217ec2ab862c84cf4b2c13e41818bf618b40c0816301da4394b0a809d1ff6010c1ec814d04ce111c45d808d13364f2c26f9577268e4544a0a80330a3a)) (q (ReplayFast.packedGroup 6 0x4f4a77ec1c7056621da77dc091057220b277bd11725210206227928b0cc619a46b58d53010254d277ac0fd08e6212c43087111ad13bce1ac8d529ddf077c0a24e1b88e635740298e1a99f719a46b449ff83ea354404081ff804200dc10081ff1dde07f46aa820901a6040c6ab82a3050233ec2518d690cba236412789fe99f700dc2338cfb0c553bbe2528a7d08ce034c0414ee7810208c2770c0f700f939ee73d844e9db703f4388851e9d030a0411c82e89cf7509c3594e6f87ee0fd46af8d5d09460222734c0690f5e22c44208017097d3976048936c9c4b09146b44e1b88e20212704c89d1a9d380607c81c91b3137e60128d689bef13dc6b14df181f2353a6c7cdf11aaa363c88c4df18a1e078403682cd25260e742f18d4f038a352c2cb819d24264a142ee835d1676099a6ccc70b0cce09141588d8d001e088c6c7c7e110361bba6c6c2b100d2362e3d68d8790e61bba643c6670006321a6c0c1c91a9d000e001800f1e2935fe04984f50f4934f66b4888789ee01ac23e8d3d110e4a1c12c8245049e35646a98d512212353c6ad81c71afe4a2c00893869aff0ad441888732415221e4438259048a093c6ac8d531aa244246a783dd1ab5221e38680fd08fa13dc443884b0a3d221e386866508fa221c3be86b49a7b11f438680fd09ee477c3ff448183ba05242c38d65090235a2697c2d51279347628286bf1ad533f69018bd59a9a2f260e18d4e911f35a411f91811aa11bce16084fb08ce11a42b285970cc6359c3b881d50de64f64438888e971b1c246b14b5b8cd60fcc2828454967702bc0df4b27964e34b423f903c964f11cc23c8d4096370c948648b1980b604ca4eac9d517aa2f245ad90bd164d2b1658d8b3f075a2c22561cb03171a0eb459d4a87950e2b541db8b18950f0ec41d78ac295072c6c1d883af158929f62c4857f0e6d29ee53d8a7d15060edc54a4a7b94f62a041d68a8699f7163c2ca90d0998f33ec6638f3502b63a0267dd34502ba05cc73b4cf9aa2e556267bc15d02d205bc6ee4ce380423386067907a99bf13743b54cd78b361cda668d529249116863ab85a0999f36640b6815b1cf5333694b8e50996b32d472e84d51ac532d626b84d11ac132ce6598f7505663dda659c2af05723df2658c0f7232a2182657c3f3251532b637b871499574e846174ca589ee11ec28f4ca3804611a264bc05f0881324e268886119134dbc424486189a22182643c2bf04961e9263fc2bb0de131ee37b95e298eb31d47c38fbf047a345a63acc75049608fc6684c759ece0954672425184a23dc412e8ccc84a309441298cee989f0e9c0ec83a08fa71f4c63a8c4f048a312a63ac24b04b636aa3e9cdbb0fa6317a639c2412a16549a62ed2d72666332a62bc23f0496337a629cc4d188b3114789824b1969313674293391e45311612a823f196d24f639986c1272d20f6996883d18fa090c71248f38236065241ec83d048a31a241fcee7127a23cc41f4b3384620daa4eecb3313ba16dc4e34b338b6216bc4e24abbaa0e1de45a5498187622aea4bacaf1165e0eb45b7495796662bdc1d68b7a927b3b9c1278255047e338a49ac6d12afa1bec38b42698da225dc49e876707121b443b5914b0e2a1bdc49e87670ec21cb41a7874f0ea21cbc49a89570df2181c8ad85f324da18840ed921112ea1de45e08ae3164a274c5d983ad02fa09a4788497596ae2b2c5a48b11136e2d341db830729be25b60be90b892cb38249a18f3718ca054464049358da21c5437b89571269256623f84731a61255e94192810b2a1d8249ac6d10e3a24d44a3c103010d24d636889351125250692d8438927b1b4449ac6230ed524be0108037087d24ae3689416924b14aca1c491f825e180ca2748dd8ef6237248cc5250b5a1512485c527024a1512483cd8b192d23be2e4862c804b591c477802501320b9c77948ef804a1dec4774903885649ac46548ef91ba0092473c42b1bf1234e04a809923a123462e493b0919f247467948b98db61c5241ec24b04b6387a40cc0d70196203e9c8876a82f70a141418e1a804b009406c803102f61c8c23394b508dd0d4e1a989028c231cbc399867e8bdb3cbc0aa8ea684d33c2c3348efa813f12147a34025813e05eca43802483db203c6f840eb9b1a3b6c0d28e00804b0094075891d11a103ae012891f121607b445c88cf11a6035c06a838d075a0f3407583231bed03ae06b891f01aa0e341e6802511a6233c1d680cb012a026407541ed919e234c06b80d50196025404c808b123a0c8c1e688d1075a03ae47788e71199022e2ff944e804b035406b891f07aa514c48f8025013600bc04b808b0c2203ac41e90572322188c2f740eb8c22026c04b8663112a1cc40f6408b8136025c2f6891f004a035406c80cb01ae2064125892b07aa026c04c809701163bdc7d08f9f0baa246449283ad120d022e48f802501aa036406580d71032092c49591e3012e0f5473780650136025404582691dfe3bf46bf8e691df613fc24280eb0ae20ae43eb95cc84d3478c48f80d701aa0f54125802501b2032c40c809b04d23f1c74c8fc50baa15c4242893d22ae255a495c0d701aa0f5404c80971f463f341348f00923f0e1c679802501aa036406580d7070e206404c809728a64e5c39988e103d923ce125825b04aa3d920bdc8f30132591c4b886910d46) (q (ReplayFast.packedGroup 6 0x30427a8d6109f2359c9b78d5f0282359425295ca8283358c06084f91ace077c96e8d4a8183358c643861f1a9e1e9462088131ab607746a580c11ac6321c9b78d5f0282354c0e080cf02b2359425287ab128e35449ac8d569027358c643861f0f4a31046a7936f1abe038c06788131a963cdc252858b26253cde0ef936d1acd204e0a08d531ac6321c15e936f1abe474c2b293251e6d03066b18c8726de357c0a08d5301c6024c04780c11ac2353420181d703b2076c6a58d5b1ace474c2b2856908ce12946b247a59a9e1e940478d4d03ae46c23d2cd63190e187c0a08d53038235a412588130f4943963bf889e990f03ec6a7461f8cc64dbc6af81411aa6321c6209345094635a46ae86671ad64ed49b78d5f1ac605046a98069038250e4afd856521ca032443b8871108e146426785a50ba6187c3058d66a1cb05048728d52a873358c6b08cb507ea4f4e6448518a68b4dbc6af80e3019e32742344c878cc64dbc6af81411aa607040719345190e11a493083fb1ac235740498041284e1ea29a2c1411026354a643d34526de357c0a08d53038212846b48d5d0496321c0208d6b0f524ed60488e7b812639ec6aa536f8282354c9b78d4b03ba356c15e8d631a9e03ec9e98c4108fe13dc9da8789284f092c6b453d3a7a64a12a03c47323894f4e6b184f726de352c0eb8d4d011e07040a08d5300d2353c07d81dd1ab60af4416911f03be359c07180e108e23e7c383916f1aca159c22992c50cc61c146b5536f9ac613dc0a08d5300d2070496e8d651a9e03ec9b785711ace07840ed8d5b1a9a0af4047882d223e0554620928522df11c42538d6922de35729b7cd631a9e03ec27b81411aa601a40e080cf02aa31049b78d5b03b2353404793b527a620b488f845308e2021a9e9d3b51ac6353c27b80fb02aa310496e8d650282354c15f82b7056235ac6aa8d5727a611c425384531aba447c42585190d8632d29e9cd4f02aa251c62053b5828233ec6a9536f9ac6353c27b80fb0282354c15e8cfb23a54b760ac8d4ea50b033c043512181e6353a409c2bd1026356a872c2b71dcf1b0c6aa4c8784960afc6434e9b8c761b0c3404e7b8d863582671c1df0e1d204e0ee870fa362353a1ddc7690e39094e15a92dc8283094c06780e10776353c4098c411dce05041a68d5920f600841188663019e41ec0298d5d010e11c402881711aca4c946b18d5f1ad213dc1f988d90e1e39ea409c3bb1a9e0384890934502da35ac6ac834d046a4a1433c90e487774f4c773936f1ad6094c0678d690776357c3328ce327690eee6b48ee71a9e4dbc6b58d4b00ce03844ff823101021d5433a8d570e1658446b582b51a9e03e419782530382038c1a383431ab647c439b83dd113a1fdc4098f0f077635843b88d670b1e3a6c2f084670d7a16942519076a7a74dbc6b5912118814dbe6a58253019e03849b78231045e4d843318d5f22ce4ed66b4907b0102021c02880531aae11c46ae88d907e6358c38884f71cf54dbe067802120f6353c8d88c40a64b038c06784a526274c4c0414ee7819e038499242539dce352c06780e126de310483d802100a208bc6a8834d04a635629b7cee71a96353c070816d1ab24dbc1a693c49dcf4ed47739166a76b033c070822f004207d483d936f18813b9e77380cf045604d46b480811aae093c84a8d509dcf033c0708ee6a6df354412a8d68a6db181c31553459aca05bc6a7533f8bf61582890cd691a9e05b40b78d591aca4d0c37280e1267e354c8908d4b069a08bc11a92850402162ca03534389f6358a99fc24b057e07046a780f3190e125c6b153398ae2114a999c0111aaa115433192d0a65b0a4417e52dd8e160baa8dac32f045d4596039802501ce4a4c15682d1058e35546a98d5703de459411187e1103646d207bc4f31ac6125c07b851ea5af03dc3d44e9b8bc23a6a94ad07b188145ce0fe8d550aca00dc0178029057635ac8b991cd1ace15c46af867b252314442375173855e45cc6ab414b83ba052a112c485049619a4112528b8a16359a040c103058a08c483d87551a96353c8e88d690076014402988d9250e0d1c6ad8d5d1ad2358c2448d4f01f6019c08180871b0e12946af84f707e60204415911f10463bec20d8d55264632d2943cd4b2c22353a942c22f0066051a941cee104aa09746a88d59069a437a935c4f7007e125c770879710a203dc387851e9e6b13d479a52138e1235a28f1d5d11ad1094e1298d68a3bf11c4248846907f635728b2c0250cd2199c6af91651ad503f633180fd1ac5361e79b8d4e81fb0b2c6aa8091058a355c1698d6b00ce0ab407e84fb0e1a362a379cd6b0e1a13ec07e8663055a03942b2845d0de6352c03381d123a6354c1658d551b0e4b228e9c1d100ce0cd4006882d221e44c40098228801b0034007933e8de7118c37951d1838a071c6a583591ab546c60aa8d4aa32b0d640a5917b822e552a8b9c10322cf3104890c1551a9d42e619783d929e541b60aa8fcd8286352a7e3c4851ad13e8e6b4871105ae03a423881051e8e12946a58d651f4605c46ac4fa386924e4cb0481491a9a354c04781c300d20ac47cf8fa18b2e359a7cfc4f920d93e1e6a78c411eeb05bc6b24f6583c21b0c44a86209e8f353c2528f3782b2359279ac3f509753c563338d689e17251c6ab4f0180da040c0734eff9ff6) (ReplayFast.packedGroup 6 0x3e1c0168027018212f407380e90662356c3c38d53022a3534061810709fa46646b38bc9011e22bcafa832f09014666034808f039e22bc064832f0f7a4662905c63b097e4a441fb8d5e9f0f00b425e87871aa639a644a8d6891370d749cb47e98eee183225ecb5b022a35345e484f30f0e354c03481151a9a023c06187ad0f5e21cc420859b1ad612f42848d5f1ac6482c6b444bd822a353404780c309e61e1c6a980690f5e21042cd8d611ad613cc04780c300d21ebc420882d223e1eb4439923f097a17546b3850f1abe358c33583f70dde113c28b84ba897b13cc01a801f097e12f41fb83f5099e357c6ae843d094612847c3459b89e61444289850d1abe359c3f48d6086631e1c6a98069022a353404780c3039a0cc45ad859b09e61444289850d0f5e357c6b38d6110821fa62ea889a8b370cc45ad81151a9a07343c38d53011e046408b80c3005a03042cd866323ee357c6b48895271a35543f486c31ace358428185d51cd14e3606181ef072244649b7c7d91eff44941364895818209141258d571e0231023f4c6c10d861cdc44a8f7e8b370cc45ad81151a9a1e1c6a98119022e00d49b6859b26de35822cdc0350662166c7e38d5f16b604546a6808f018607343c38d5300d2045c08c936d0f5e21041fb8069018212fc2e98f7f0e6e1b043f44f7f8b3218822cdc33116b604546a6808f018607343c38d5300d200d408b811926da1ebc4208f7f0f7a041c6b3938d1ac2175498183911aaa1b0439b84bf07ee357c2cd9290a71b35349b7c0690d861fa63f48d54a6db4db46b3850309fe357c6b08cd7a5221afc66b536d9f8e4b166fb8d5e9f8f165c9484f7f86622d6c08a8d4d039a1e1c6a98069011e046408b80c301923bac6b38d6309ee13d46af8d610b2e47dcafd4eeb89f2358a198c33116b7321c6b143319ad604546a681cd0f0e354c034808f018638a49ac80c9105a21c488f83310aca3bac6af8b5b258a357423895791f8e3102775c565022a35340e685971ace1dc49ec8d62866304546a6808f018607343c38d5300d24d643d688730662359c78a877101861bd2198c7871aa601a408a8d4d011e030c0e69359105a447c3d690f1006a479c6af866b26da35641988f7f04523bac7128247002e35446ab8c41089e11c4839536da68e1e1c6a9866b00d204546a6808f018607343d690f10232045c00f832f06a223e411488af0e6e35540f58e251aa2355c31a962925614d6608b81150a0e14142808d671abe358484e95fa9c53030471487530eaa0522714c119022e33f631d87368f0f046408b935906be1cdc31d928686b319d433e8736818f0adc6b585050cc6023c6b4848519fa1e1a061c2ad0066030c1178e291ad60d646af80c3018e041c060832f062e4db433186730e020adc6b49545023214ec6a586211ace46843da8833267211f46b1536d81860ab4943c033046138a606182ad00661b9416082bb056a356c6aa8d57250e08bc11892170da21b5c71483bf04f94a1e06182ad006608bc15d8d550d8a0b046ad86e506b2030c156803306b619fc1184359a6da4a1c1ac8d5aa50f0c5c061803505820ae46b58d550cf61b04aa2929086b34db40618359068e4a1a9b6c0c3055a4d66019822ea68b4c0c6b0532588fe386c6205091a122352a97fc231056f19ccacd40c39aa60adc6aa82bd1ab64c941ce8035005a009c00f945125fe0afc6b5803301821b040618d671eca14dc9f18599023d3d967b28f758a761882061cd53056e355415f8d6b0d86358415e8d5b264a0e746a6838d0562355c060802d055a4bfc7808c411a9e358c06380c3020e175498187c1108221d425f84bd0c160fdc94b85651abe3aec7ba53259aa60ac46ab80c1005a0ab497f82bd1ab6009c07382b71aaa00cc85282f124714bfe6a982b71aaa0ac46ab82bd1ab60afc6b582ad01824bfc1eb83d3062e353c1f286c12a9a0d74b088d4aa5ff0afc6b5850d1ac214446af83f70a26359c15b8d55057a356c0638107071a0e746a685d526061f0442084be9dcf0ab40609393069243bc6a68149020e15942c58d5f08fe3b9c6b095cd10561eec8ccd19926053b9e1a482ad1dce355c1f2938c9dcf0ad41578ee71ad539ee0608144991313ec6b08cb51cf60fd46444f9f83923e7a07bc667057e092c11187e110a203da6c5c03301823f3427d8c870cc6019c96e92ff1aa607f46aa8d6901220aec3848d8aa5ff4b7401780c125fe02440498d551ac20b0c28493139e02459a97fc2bf00ce13ec64381e9018220b4898822906660cd46ac8d5b058e187a96ec1c51a9d3bce03380691de6352a942c61321ad03d612180f4a427357c90986651ad1484e6af83f309ee11c4227911f1096484c44f51e39aba357c1f984f700d6026c2388c870182142c8f18d6b1a9e12b403681031e0245ac8b882c71aa635546ad866b038e245c77d51e38a1603041648f0109593cde76d8d689cf7321c6b08cb51bf313d428c4ce38a2203041648df91e01208e15880f9038a07ac11187d921e2208c6718d6709f24bfc72e8e7a99c714442c195cb2796119c6b08d5d07e2478a409c2d50f4b030430fc3e507a90eee1dd862c83bf030415682b51e02355a0a0c23f048a35448398d568183050462080c108e24a120a0c0c11ac6125c6b440c19ac6030427c8d670282338c62041419ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x468229bd3b51a9e12f46ab8b5b018e352c0e980f51abe15c40618107221e584419783351026356a25ec0c71a96074c07a8d5f00ce030c00f8df1097a31046a785371ad64ed43d78159106615ce6b2916f010914de6f880c71a96074c07a8d5f0ae2030c3358e25022912f66f880c71a96074c07a8d5f0ae2030c12183a999f6045690f95f308a9005e07a8d5f018e352c03380c3011e072c08a8d530752355c2cd8df10cc612f46b385710a061ebc419933908aa11c400b83f3116235741219579188112f61d4859b022a031c0bb95a301ea357c25e84fd1ac2347434244bd8ae6356c01683a91aae12f401380c11be21eb407380c71a96072c047817700ce030c0838035003e1e9c3dd87e3065e0f5c1c69451030e047c2e985368fc7023c08a8d53018e352c0e583a91aae37c42cd86630186389445745738752355c08a8d53018e352c19a857287530ea46b580c71a9600b406082c916b64c4c3d6c3a91ad6031c6a581cb011e03d46af8067018613cc28685130f5e35846b38d6310661eb22cdc3a91ad6031c6a581cb011e03d46af80670186355c6f887e30f5e20cc2cd850d0a2635846b38d630f5b0fdc2b893250899166e6ab80c71a9604546a9859b066a356c19784bd02ee00d400f8027005a03043d680c71a9603040bb95a3075235ac6ab84bd0b360cbc08a8d53066a356c44b8d671be2072c061808f00ce1f8c3d387bb020e03041eb86c3071a4d1244bc02d004e00d400f80331a5e0f5ca2893e31eca0e9a3f1c0c71a9604546a9859b066a356c1978d57097a0ea46b5817701ea357c01a801f004e00b406084fd1ac21b0c3d6c3d728a24e5a2cdc0f51abe37dc6ab85731ab637c41d48d6b018e352c0e5808f01ea357c0618107221e15c46b3918b237115ce25e8df1075235ac08a8d53018e352c0e5808f01ea357c03380c3004e00b406085730f4e225c49e883b0aca15c46aa8d670b36039c3618d6107ee12fc3d2c5d3296515ce07a92c4897b37c41d48d6b022a354c0638d4b01ea357c16a82cf1ab6355419a8df712790ea607a8d5f075212f46ab43a9875204546a980c71a960b1c6ad833516b615ca1d4cb5b01ea357c28281151aa619ac0638d4b0396023c03380c30f5a1ebc87888330ae60ea46ab8e251cfa005c09c84548753031c6a581151aa615cc1998d59066a356c1d487a48ae703d46af8505018e352c0e580c3011e019c3d788330f5a43c408a8d530cd622bc114c2291c4a005c0f58d57089e3544238807b20e631021d4c0f51abe141408a8d530cd6031c0bb95a31a96072c04780670186041c197831706ce047c1b6852316b61eb43d7910f115e43c441985731c4a08a400b81eb03e2113c3f18d6300f611f4131411580660ea408a8df12712355a08ac177075228740198b3f05960b441628d551ab6355c08a893c967f0ea49434a1d81ea357c0638027005a00cc06084f30a0a140c6b58d6705a608dc0738317023e14ec29bc537296524f60638d4b011e019c1c884eb1a9d0ea607a8d5f1bee031c07a8177127a0b4c5ad86731a96072c0478d5f00ce030c0838035003e009c01680330182032484783a923424c046b385650a26188429d952f045d24f6ad186110cfe1cc408f489b823604741ac47f98c3e355a07ac0c71a96007c07a8c410f673d1c0424787894a18aa07ac0c70e1d001e12180f5000e0882198c3311ad51bbe1258003115d12063d988f8875300cc8da435d8a1e14246b385d51ac105fe8878115865e08ca063c0c3020e00d408a811702323534047817f06ba031c6b582c905aa0b3c1698d571ab635546a98df1072201a471483a91abe3f1c6b38cd71ac24c0c27f9100875305fc0638d6b05a6354c1d482cf1aaa07bc061801f01a20b246ab83db19f6088a1edc24325290ea60bf80c71ad60b4c6a981151a9a0b546ad82cf1aaa0e440f780c326dd031e0bf80c71aae0b0c1628d551aa60f6c3ec83a90cc64464447942718810ea61ed87d902fe031c6ab82c51aa601a408a8d4d058635540f7835d011e030c9ac87a70752357c73e888f00f231021d4c17f018e355c1628d53022a35341638d5b058635541c881170752039401a846f213a359c6b487710cce2cfa1edc1151a9a05fc0638d57058e356c1618d5507220b146a981ef01863dfa063c17f01ca046408b8035006612046a980c71abe0d64237813f0465031e08a8d4d02fe12046a982d11ab60b2c6aa83911be21bbc62081170f0e0ea416b80c71ab20f6c1f68a1c818f04546a681170232030c019834d018e08ca3c3c25b1ad11bbe0bf80d123b112f669e8d6289034d0c1ae8df11b3235a21aec11517a90cc68b28d6882ff353c0bf8d6b268604546a681c30f0e354c0bf8d6b1e2a1e1c6a98069022a353404780c3005a009c06084bd01ce03a43d6887302fe35ac3778b8d1ad105fe7c3802d004e030425e80e701d20cc46ad87871aa601a408a8d4d011e046408b80c3006a2f246b0848106ba4db439b86c1127a3554197813f03de45d43ec9131224a20ec416826d02fe482a1aec4bd09021c1438380c1022a045c08c83311ab62f246b08f87005a009c07380e91a9a030c083835d11360f5c1ea838d07b242ac6ab82eb0ff21eec9818d670b323d92240c0c1022a045c08c83311ab62f246b0866323ee12046af4bc98d7e1b0c44d87368903) (ReplayFast.packedGroup 6 0x4b446aa82bb004a030404184710946357428f8c89109e14243fe916b1aae093c14082e88107020c9448ca28113358c0448d5f1ad2221c6ab8947018a35940448d5f1ad2221c6ab847d0e12321c6a784a71aba08dc909911f1ace212c8f18140818b031446080891abe35a423e8709190e14140358025194a212c428911f089e114c1fb85670ad635846b38d4b06b6142c0ef87ae818b02246af8d69110e355c081847d0e12321c28286e5004a0304341916b018a0ee46ae84a71aca3294425911f089e114c1fb8567251635821dcc0891abe1b9434180c51ad2009406088871aae040c8b5847d0e12321c6a782372426447c6b3884b0a1605064308d60818b35a44438f0a811335a406280d30a12358c6b083b91aae050422d907301123574274929728c223642448b9e82831b940628d691ac61c241dc8d57077a143c31584a502824a246a943bd8a1e0ef45378481a7e618a21dec5091ac2358c0698d6908b641cc04488d909d24a5ca308a4a877303142848d610126353c2878d670392358c6b48709190e13cc06986e505ae0ad438d83b914de23a422d878b01124a5a1dcc2d71ac6034c0728d69048a093c6a98d5103fa116c3d540c59ad20094036800d018a0ee46ab8245049e09646a98d511ab201440fa8039080a101c18e83590e6e08cc3ab9476877303146b480250182040c8b5888f1aa503166b48025018203146a983b91aae040c8b543b9818a354c4ff8d4f0772356c0e383dd1ac613ec6b4870b05ae1b946b1871b11da23a471543b99ad21c2c16b86e51a9e0b441178d630e3647441a38ef309f6356447683df1c5503166b4802503be353c0628d6703920ee46ad84811aae37c438583bd113912060628d670772356c3b88d69004a077c03680c1020645c46aa91190fc2206c37a43b98a0e35a40128d4f018238046ab82c71e0103166b4802503be353c1dc80c5038e070c6ad8d4d171a363a1dccd690772355c6f893431b310ef60348d69004a01b400687fb0fee44c47878223262a35840f48d510806014401c43b99ad200940ef806d0182040c8b88f011aaa0b1c88c8d5b0fba205c43883b9066a030c6a543b9a2321f7440b87d91076040c00680c1077212f440a8481077912f688c87d9224a07bc1d7826c8773003406087db077212066a6838d21ae174c2f28d610a0239bc25f40f59be2353c00682eb113a0f7c07a8d5a88ab0ac427b847d0cd23b6c425911f226246ea1edc50d05923c021d9c00d1cf50d6e6a781c90386359c77f8d4c84a70144042423789ee11cc8b4422989ee386c79b42279abe354c1588c8709e634f46b585131ace4c946c08cfb2be907f66ab87111be208c40fa81fd1aa23554127826a82ff478403e4115801a03046a7906d01fb05b46ac834d236103d68778d58800f0ac400680c10f2644c40038ecf065e050a063d1211881030e00680c1028a050c2b28597065e359c3b8915d113220541c685d321ae3532040c0c100e2573c6aa87950ffa1e3c41c8065004a039c8b582d305a2355c6b58d5b1be2096c38585011e1e094c1d98c7e802f0724961400d81ea357c6fb8d4f001a35ac9da8b5b0102354c07a8d5f018e352c03380c3003e07140aa882d1882056488f8572801b031c6a5801f001a355c6a7815521363102006c0f51abe02046a9866b16b600340638d4b0186389496e8114801b2d6c0638d4b25ba02046a980f51abe089c6ad800d058e0b3416a8d571aaa35ac04881ef0cd63894990400d8aca05fc0638d4b0102354c00683331ab20cbc1138d5b01ea357c0608cfb002e38943fc40178102354c00b8d4d018e352c03380c3006639744588d5503d60e7493e927f1aa24ac413f83d921ce355a006c0f51abe15940408d53001a03f46b3422781ea357c0638d4b0aca02046a9800d1ace0cd407ec0fd044e35ac9da851319f6030c0408d53005a39a4457422781fa02046a980f51abe031c6a58067018619ac0bf882d115e447c898822882ff00346b380171a9a009c01680c10126358428585e52966039a07ec00d1ace005c6a680c101ca03f40498d610bca188207ec0fd1aae03440408d53018e352c03380c3003e20b4898817f1ad60b3c6aa83db22e905fe07a8d5f018619ac712822681fb02046a980f51abe031c6a5806701860b241618d6b1aaa19ac04890ed11f10206040817f018e352c1688d5b03a203f20bfc00d1ace02041658d550122030c1628d571be2031c6a5806705a2356c0e887af108208dc0728107006603048bc817e846f005c6a680f51abe174c2f293d51ac102066b180c71a9608dc6b5808122cd08de00b8d4d023a046c01992fe810303d46af80c7006608bc6b48081110e355a006c033001a354c24082d1236a00346a9848105a2031c6a581d301ea357c2b880171a9a047408d80c3020e00cc8d087b510662d6c8878091012600446aa8d6108aa198c11b86c506b61cda240cd5b01ea357c08380c71a9612048d087b510661ec40068d5303a615c403380c316b6443c77d9332890300346a9832f018e352c0e98033046603f4117400d818e352c00683350902356a006c0f51abe14dc6b5866b018e352c0e985710186041c5ad800d221d120625e8d5701ea357c29b8d6b0cd612040638d4b01820cbc199861f1ab1120607a8d5f018e352c08382c3058e35546ad83350902)) (q (ReplayFast.packedGroup 6 0x1a0e7c04109163b820bfc03b0282357c00680c1028a165c7758d668283358c00280811aa60ac40418c41048637c423f84f719f61e2208ac5dd032d03f688f8236810303f41658d5505a635ac0028df1010631046b4825b0e1602041358d508103001407e82d31ad635a438580831882096c1688d5b00e200340fa80812bba357490c87950ffa3822040c1f5000a020c62080fd05960b4c15680e501ae01c40068d61010248646ae805f0072100436740fd9ac601c400282d7018235a401280e703fa020c6208d69092e0014388825b05ae03f46af867b08b61c6c52140fd8cc613cc0418c41092e00144438d6b0a1a35848b0911f10963b6a002cd57000a35a2063cd5b066a3f32062c041091632c2061c2c326590226161932e80fb11fc77040058106310407b8005004a030433386691ad6357c1649112800b0014037803b9a96020c8b3400581063104002824b04aa354c6a890df01fa353a002c0051ad600940418c41018201f401d8d530d060afc062917101ce355406382c7012244646ad87dd2262205c43880890186352c0e8833526861bba044c0831882124424c8d5d1aca4f2c9a192bf1acd00ee03e80051ad60094060916b0076357c3088d63010631042428025001a02246a890df03ea1d5477b8d5d046e010441987971dc100ee279800d08c2358c08a803b01be08ac6c54115810631046b184970e12321c0bf407d8106310403e80f7822a354a07ad0d1046102260418c4124d6358a03ec0051ad600940418c4101820afc062917101ce355406382c72232356c3ee9105102e21c43c7807d1abe1414044407d810631048ef8083188201f402080c31aba3b3c1fd84a108d1031615f8083188213cc5ad80891abe143c2848d631ace358438484971afe03dc0e781d503de35346ad8d55073a4ac40f58d50811312143c44005804a020c62080c10592358c0738c8709e614442868d5f1ac2458441890f1000a031490d803f1aa24b340448d52818b020c620824b04aa354c9668d50800b00946b18083188214346b085111abe45844198797106243c42898d6709e6125c64380891aa619e400292830e1d00160418c41001a0014020803f1aba354486f81f51dee0cbc1ab90908113020c620800d01820894197906d1a9d020e062866301ea020c0a08d568107358c07a80c50cc602246af80831ad635a4012806d018213dc23e871103be0b4c073850d0452358442583f7122d03d606286630112357c0418d6b1ad20094036800d01a2040c6ab8d6309ee11f407a8d530cf207fc12782591aa2356402893c503ea0d0c01c82b71dee0fc42048d5d089e358488f8ef483ff03140418d6b01ea354c33c86731ad2040c6ab8d630e2202246af847d09ee198c6a780c103fe352c76d884b109e447c3fe8453113a15948ca8d5a83ff03d46a98d690206355c6b187110112357c23e84f701d20314331806b1a9e01b400681c51db6212c4278847223e1ff4227823708a6227400883f71aba356c43b8d6100a645cc6f640f58112357c6b48d630206355c06980d1004a225422a40c58112357c6b4802501ea354c06280d101a6040c44a8d5708aa358a062c0891abe35a407a8d530cd2020c6b580251a9e01b406080c503be355c16483db1ac6039c6b084f708fa144c1fb8d67089e41bc44f41df9aa602246b4802500da030412281df01ce089c6b141df9ad209140448d5f0cd2020c6b58d4f059e0b546aa8d5b2232425c44e40c58112357c6b480f51aa619a40a080c51aad05060448d5f010635ac6b4802501820f6c6b18d61190e13dc23e83f7089e447c4258519252e014c83d40f5810635ac6a782d32bd64b44a9a92c723a235540108d5120f602440448d5f00d635a407481031aae358c1578281049e13dc8954089810635ac044814101ea35440ef8d5303fe54d20efcd69010635ac6718d570112358c38880f51aa2093c6a781df109e1ff444e8d5b109644c46f882b103d60bac85c822081eb05046b480831ad6338c6ab80891ac61c440688051258e354c158824503be213c3fe80f50f66352a0efc1411ad2020c6b58ce31aae358c3888df10a22353c0ef8469252211c47a3889f04473e846a541419ad2020c6b58ce31aae358c3888df1004a01b400686630cf6354c158824502821fec3ff913110a2088c0f481eb1aa2014401c81df87f6100c6ae8d61091221820a0c1411aaa020c6b58ce31aae35a433d8d53048a0ac433b86630112358c3888df1004a353c00680c1113a0bac07a8d5b07be352c7d18d5903be35444118d8683bf01b402881f700720c748f84141810635ac6718d571ad219ec6a982450562198c6b187111be2446489887fb1d0203d46a88d4b00a21eca044c0831ad6338c6ab85111ad200946a7806d0182039c15682d3059e0b546a98d551ab609140f780890cc6088c89887fb113a03163888d628113353c0418d6b05aa356c0e382cf1aaa02446718d571ad20b4c6a9824500d20ab46f88d630e2222743fd87f7226221dc8ba84f509f20cd46b08d671a96100c7e340839ad20094036800d0112198c33386651aa6357c6b18c8709f61c240628d5100a207d4963803901a20fc41fd8403010635746b08471192503166b480890cca357c3338d530cc6031406881ff046103166b480890cc619946af8d630e1213ec64386671aa6) (q (ReplayFast.packedGroup 6 0x244899418580ba06124bfc5a3021a167249ed609122f08d416883a091f309ec10348ed86ca0d9c16880f491d31a447e748d982723ae2460cf1f1d2e055467248b1870a47a2457d4d7151222761c494309133172c3b3484f8da61cd4297853120ce19842a8832a908318c41ae48398616558a413c10124111c4e369866089e313dc28d4251808e106441380a68477094411d42d58b0e55da0c6c84f10720b540f085ff037606fc08780970a2606341eb819107361884278876b0ea61c4c4208736831b213c41c85ff037606340df810f012e0efc2f184f10ed61d54389830b0e6d225e53a88958eea29da447c77b110f1ddc53c484f8bfe06ec0c681e105aa144c427838707ae1c8c0c88620909f01cc03885ff03c20b5428984f1109e0fbc41891f90ea61d54439c62103220f5a427c5ff03c20b54289951522da18840c8838307ad063616a81e10bfe06ec289915b07a60c4c0c881bf0c421d5c0c6806d00de01c40398367064647e48b68831107e54da0c6c5ff031a13c693191b8831b20e48ad851303c20b542ff81bb07a606443108757037e0634189809709e21c4c42787368e274e6c8cf804f0e260412427c5ff05aa07840dd83d30322144c31088418afa18b2278c2d503c217fc0dd83d30322456c2898621037e0e740c683130c761bdc366884109e201746f6822b040e0c8c3ab831305aa144c9d491f89083559cac684cc90734b6c8e648318e261daa411c587268d206e3998317062a4b549a745a18b424b7c09f929c902f01cca9c4815832a066c0ed85e8902734ac2698d288fef35dc76047e18fc21fdc52547ff86f60dd456547fda3e2119a3fdc021006604ca3fcc033006e516c21a843e8fef29543f08411147d1fae095812727351f8e02e91bc8fc34e8c52a47dda96a4bba343c4f70d0d1f6e1d683b716ad1f6615e823d25ad1f5e27f91468f7706ec02a81b8837b016c02b81bc8f67044c9fa47b18c3218aa3d6c30b2b1a528a3d5d235042e061a3d3c10f032d1e267ab84d51b391e0e02a80b88e1f0e1c5c2470ba3e211aa0e7c2170ed2073c92b832a8deb1d8c18e87368de754f439b46f195822b42377c6cd05521434984461f8c3e1a2c34a8a3e84a331d412482508c3f29043508a66848f1a3c34e8a68847731d41288247047633722eeccaf0a0a1f5a2cdc39d0bc515ce019801f0435159e91a865c8a6f1b5c13a82a889e750dc12f44c38db6417225ec4bd1fba3e6c11e8d48897b315c67882551ee510ce7b7824b19b50f7e3688df305ce169499143bd8dba0bcc38e43b98df6470a1d9c97f0fc90ea63a586a70b5a24641bb878c872354f4195438d8cba1ccc195435d882e19221adc73528d50cc6219938085d718cca3442e98dee22e2165d5f72bbd0afe095832a855b0c2c1929249042a04fc01c426d868608acaa28ef684d7402c7f283911e11096622e932684530c2c319956328b9089eaef908d235103060608dbb1b520a046da40f79c7603dc1138de502d2322a113c15d02a631b2112cd15044a3a0c0ad8cc8844b05b40ab8c9884471cb439a836483ff038411841fd964e122c69b41ef8c8251b20efc071000907563c18cc6839f109c21b85592a55061e370865e82ff1b5c13a86cc82d70854098832a82831ccc395836281ef4d5c0af817302d5031e08795d4818303047f082851f05030614382831ef1020e07d91e481030b1486f95e105f100ee382850d0d99004e26186d5242d003614882fa800f0c341954003800600ea002c1f51ded000e0418c4101ee020c62094271a9e358c1d98565010631040b78d650b16161c6af8d6709ee0724001816d057a35647738d5a8007000c07483a88007003406081411abe000c002850f1ace074c6a58145000605046af80050a1e359c0e980071a950016001800525ba352a002c0050765003e1fd8466800b003c6ad800302fe05046af80730106310400280811aa6090c06080071a96072c0e98d4d1ace025c8e68330800f358c0bf81411abe02046a98005010631042c58d65092a001c4258f36801f000c0a08d5f03a2075411140039ac605fc0a08d5f00e600140408d530562020c62082431be2003406081ef1aaa000c6ae80410916073c3d4878f0126003c8828d61044214241979293018d000e0f78d550132358c0bf81411abe01cc00280811aa60ac40418c41048637c403280c107f6004c41680931ac2142494980e71ab60b3c6b581870cc61bcc00184712111061e0408d531e2a2302009c1ef1aaa02646b181411abe01cc00280c103be004c234929301ce119c6ad82cf0de5004e0ef91311ac605fc0a08d5f000a02046a98df10a2214246b58d610e1a024c009846b0cc63632009c083188201940028df102fe02046a982b10282357c2848d6101261e9c3dd82430a1e359c96187f71ac614446b5870d05d60f6407281ef1aaa03042b281fd1ab60f5491c832f071a0e741108d4d00260d740c341fd800a02046a982b11be2020c620806502fe05046af85091ac2024c3d788750a1e359c2888d6b0ee2183a0f7cd6302fe05046af80050102354c15880831882090c6f88065018202440f78e5d259220b433187eb10e61e4c0e78d5d07f6077c98884691ad603943868e2b04da1bc41ec83af2336356a0efc083188200140408d530486358c3c981cf1aba05046af84710942) (ReplayFast.packedGroup 6 0x88ca054a49836e26646ed8a488dfb01b4028907b01960344963960503620d0c19187f70eaa033c00281f5230a1bf23fbc7311b091bf6254867508b200e4379811f21aa18aa1afc035023a1bca111cd770fee0d7c6ba41b184465814185960500a241ec06892c70eaa032c036836503624e6c08783268363014483d960501a24b1c3aa80cf019607d40368737064e047482a8e5d0f6604cc29c81b10dfa435ca598cf084475814028907b01a24b1c3aa80cb21f207d403682230ce60c2c15b9055064e0444858813286bf135c7684223ac0a014483d80d1258e1d54985960500a241ec06892c70eaa032c0fa806d0cea1164a948e5d064d072e3719076800b014403681cb004a581483d80d1258e1d5418580051dda5814185832703960094028907b01a24b1c77096050eaa01b418584a32302001406980cf21f2129c88482231dea0d7c3158ead1eea0ada756d3ab1d5a3bcc8c1435f83960094028907b01a24b1c77096050eaa01b4251918121f2129c1af93231d593bd60368051094e072c01281f520aa4ec2779d187053241fa776c63b02213b8ea59862a9d5b1d5430893ab0cfe0d9400291830e620c8c756855d054e1b8c8c3426d8ef23062111c755173e3cc413682229dc3581476790c89d0329d450082e3146519e65c494e11729072e77081cb094e19e416993c521923b3c6f78ed702ca3a126f6d373105519e602886792c1245f4757962d230519e60fa80511dc63b9a1afc3fd00a201b40fa8ded0136128ca9a82d30cf24f14a948e8108524c8c1af91829dcf580c1184ee19dc2072c2538e1702a63d7a770c4a703960534770435fa58e1d5402881f500da0c2c83d90f901960a9c88b82b70dc6415422041cb894e072c1af815702b20c8c80e435fac0a01b47738891021a0d5c1af80cb00093b9e19181cb094e3b9a775c10d227e0512773ced702e23ac20e5c4a31eaa3d6c27b84a71ebe01440fa806d2302581483d90f91e5a0cbc06580d101d23684963808d0eaa3b9c0838317021a043c0898e851dda0adc2b581cb1ec20ad48874ee786423bda771c4a30eaa4c2a770c1591cc53b3e1a696049b3318d46cc8a549d8315448404e6d82fe14349164e658dae190c13986c8839b07340e581c503a23b8a0e6ce650386073473c4e659cda3992741c275224533c667886289d031434a9a93070a760ada73ed60925a21d54991411f8a76047a73dcd571aff48748fe49b5811e444200bc4f501f6005c881439b83b20e6c47949a7934e35fc4da4e6f9cde2684346899e9cdf1a4435389f09b6b36d483e4e6980ce01a474f433386663af272ec06d009e569a71dc053088138ae32084cb0d9d38a64fb877713e538969718c169c37028c6bd4aeb95d616bc2dc8af495d72bac2d98aee82f705ec0014e15aa525692704c1dd07d243ea700c1b726320672048c091055e20b2276c5fd0e3a13b408084e69b03105ca07835c9a771cbc399868089cf13b49c284e69a271a3c3188d12901736044058d3a964b26045924df790160cea28ec01d0a3937ce28684cc9be31de43be8b0e9bcb1de43be898c9b7731bc0ae8de69b6b557c7984d998e06485a6c7c17d0a4e42dc1ca47c38f8644e26c6c073096224824dec9950d5a26f2668c0d72a5233424d3c9a71aff35fc6c689c099a31d5c8838cd09b1b0edc4d44d8789a6361a6c5c52b12c1361e27a88b49b0b047c9cd4d81875a0e526bfc3af075a26ba6b5ce1718ca096c7034d699c2e57147424d679c723cbc0a68ea685730af415c8f9c95870d041e74a87950e2b0a0a5c1170295205640a85ee9acb046c0cd45758a5218242ba4af78e821cec57b4d63a97a1d2c58742478d2a091a22ac24508a935862819338994b03ec6524819871220624acc47d12b134ee1b78d3a9abf13ec8bf4d5d8da24f7a3d0c1cd0f41338e1218ce29ab713f49ad4d5989a23cd2593c497164d355e27b940686b704c41ad4d55852651526a9c29721853546028918287b7026c1ed4d4f8c02527a6a6c03d1b0918f63a9863c9a9717d49194d498da6475269ec6d11be534d62958e14833b075c0ce42578062095a697c30b28dd34a603695b4826f11cc09b4d1d862e553268ac6d12a8513ae07c84ea99f71d0ca6e4cf18be650d2671c2d72581336e0a99568943b2874a7d4cd78bfa45b218ac315288533263529402998f0fec202856099631b1c366851127992cee02d90c489ff13fc26893992972229a0f7c06f013207dc086805b007242940ee839921ee07bc0a244e180b20ff4270843c964f00fc12a8ee08dfb0e7406780d12ada3f7c0878b3a822b076c08781b1022911ee39692e088eb1b6437e845b283907f60fe8b27090611ec23a8d2a83fb07f4658848f090e34d2658d037092a349a0fec1fd207132be39587330e15328e2fe86df0852139a620c2d1046916b6318868d0b5a3102337c6a90e961124318821f0cdd32663a48fae992708c496686390cb5322617b925c893f344c209849e988331048504c87896646742584c7f860e42fa336c6310cd931d6856857898db20044294c57882e5024620d2d310b12f562fe862c9793105c2928125248907f60fe9042974f265c34b89cc8bdb17b468440ef847203ba5cfc7530b452e361b4814296b7085ca964b3f8b722fc252ac6cd0d8e0b3c3824a1d8b7616cc2dc8ba693ff)))) (q (q (ReplayFast.packedGroup 6 0x13dc2264ccf8ba61332660c5d30305323e39a8560978717440978dfb26ba25da5dbc5b312bd2bde57b88f4973301bc0368cf7163f32040a98c6495ef1de445a4ad580e601b425849d7825e37ec4dec735064d0cce1998de5116925b6039806f00da25144ad89790b62112469b815b1d950cce4a78332927f009c00d926d02650cce83a88b501ba036c1ea807300e222b4482894907620ccc3b1874d127e0dc46f4495980de01b46678c8f1263055c660492d8bf64f1a490c5fb0c490cce038806f28960ccc7e748b5916a24c248ac24d19d522d645a892100da173c6c648c38bf623ba45ac775125920ce13d83a6873f1cdc1cf82668a5314a44b647b5a0d61b223d0c7a10f6a30bc3548bbe8f6b1a743488bb88f432914535868f14e117862f08d4526fa4112308c7330e5e1cd434294730c2119f602f91fe8ce70ef428045e1a75a256469c4523824a2462285c2330a0f18e40fa865a8a0b34fc7ac81551da507b679c8eb102aa345a075c0eb03d9069628281a50346384a282c00303423672075c0eb034e06846be45018a0253bc9d38bb70d6229a2280c5011786230c53a4501a74a4e9c3518a4489d313ec2838501209112a621f843b0dbe4cea229cd492c510d7e3e795e0800b0014129425789ae011c23983f3046e58cc20d41cd9afe08da08fc5e10a16559a028c0d5123a0f4a024cab705be2e5a002c05103ea0014024960520f6034496383212302047c8c180d3019644fc87c875500da18ec741853b1cba543412b41b18a0a114a08fc6d325cd01260fa80511dce0124af0960480932b540fa9181063a4424028806d0092514c9e883a32c120e1483d90f9019e4aa43aa8673056e14ec7fd90588093581400284e90952170c3aa8ad503ea001487c805120f6032c27480e901a6033c1c287a1063a01b43da835f0a761cdc08f8d49230601245bc8b990c122e0a08fc0510eaa2b540fa800509d20c743da87370a4601b483d80cb0a7643e41c284a90cfa3fec2d487a1023e2db458f8b83137e242c0be90b4823f01443aa8ad503ea0014274831d0f6a1cdc036907b019614ec06780d306be43e41c284a90cfa3fec2d480e90f4201246a88e4d0efe300c5a08c27217a27ca054c2df05ca2ad2024cad52212047c09a81cd000a4604024866308e209fc0d884512ace02a23dacad5070a460433992a88cfb2b540fa831d00a201b482a8cfc89d3129433e42a78e7e2bda0d8c6e3000a4604b0290f9054e1d5499184e881531ed400181b1106638bc7188047015120ce04683dd0566383c70b89151c2106c60db8d951c9206c4716871113ad1ed60db8135039a1ed44198d951ba236dc6e487111b9a275a419c0671066024c27a814d1b264e1c6d048339b360f746dc47b580ce010c0a680a90f6a3cf2054c4f509a614648a280a88f6b3ca47a88f49056645521afc53b06bd1e8600287a11a9235423d0d18108a24a8233ecad503ea001418e805100da12a49b0867d0cea116422d862d0ed217fc2fe92e70e2a48548c195ff054e41dc04c853b099a485a3c4c5c90bbb17ec2b144fda0aa158209dc3b7163901260028051230204ec0248e4d2306114636e871c8277014483d80e90196581419790f923022b540fa8005063a4424331811f08e201b42b2845d19e219cc9cd8ddd020e071409d87b51066053472884511cad0126028907b01d2034c06780cb15aa07d40029605070a1d5487c9181063a442408f806d1bb61294af08755026a019c0fa8ffb0bba19cc15b853b20b23c340e689bd1e96384c6ce8f3f1ea63cac7748049034a1e841598f250d86418c3c48f5704fe13f445a49bd829a38cc72f8e431bfa000c1ee81a3137a26fa2eec06708e237740e2814d1c66397c7288e431cae398400182b3011a17726eec0671eb63d2c6ce8f5d1e7e3d4c795808d056a07442ee4ddb895219d429d8d858c4218aa678d46d25950d7e1af90d6979730dc5aec77718652b560fa805100da0c9c185822f01ae0b4c30884592a792926169822e913714a45b247f78eea1bf63bd8be68a771cdc1abc53b0a7200e20e5c1cb1602284c1be8ad48397072c535836f1715072e1bb8373145906c60018e4309ae38fa08fc11f2c0a0d5c767805120f6034496380cb03ea01b4193810d1dd6524c01c411fac0a014483d80d1258e1d54a42805120f6034496380cb000a07d4036811f0dfa12a42e4800521f2014483d806d2c0a032c06892c703620d0c08f87f7044613a41c181cb14a21df451247f783ea1d543fb8409881256323fbc039023a33f20e5c11f2c0a06c41c1832306864424028907b01a24b1c06790f92302001411184e90eaa3fec0e593d111361fdc3bd8b5f13b20b940f28e7491371c6c9078d748fef2f2c5ae89d7024a07946ee41cb83964aa237ec459113600e20e5c2b7023a3fec0ca411fac0a06c41c1832306864424028907b01a24b1c06590f9230200140fa806d1e1a06dc37e867b056e12a482a85a9023e00e4a498539081252cc27482231aea29246a489d51aee1a8c3538be4823f0014028907b01a24b1c37e867b095216a406581f500da4604b0281b106860adc82a83230fee43e40db91091e1a0e0c08f9525296635248c181cb224633c473e822313aa29243538d779d8e3b546bd8e711bde3b648c48ed29aeb4f3c38e4cf19a92460c0e591231cfa) (ReplayFast.packedGroup 6 0x2eec2dc89d317561d047418855024a152c20b8e7c9d07228c3ae86a7148d39f62618ba49cef4994730c1e125d9397e0398e309caf1dd4728c77d16ad38ceb0495809c634a9ca694e2f8eea2b8a4c0c7010e06039a3edc981159626043ed8b109c2b1c049868509242d2c96571877515c1260659283ad13022b8a49fc93f242d2ed636e897691d723ac5da4e1180be2542707c379070228226f2c52b1b19370e1c08a229b830c746bf4dbf8ac2036c298852f042a083c01c4c5bac2635fa62cc2230832056c6e18c5909a613446df4c59a01a135c6e044198832316c26884d718b1370e6e1901909aa403a6eecb9d02722b7a6edd51f21ed373697d8ffa9b7307640dc4da18ff60caa6cec1970f4e15cc00344fd820202f200cc01909f914ee00c853a86af00641ab4cf1803233c259dc0191675366e00c8e1499a300646684cb1803232c2427c019109d073e00c81ce8acf00642b3481b8032206a114c01904510e4600c83908f5700643d547f980321fe2156c01905591ece00c87b29b2700649cd4d8d803252923f5c0190fd5168600c85a08de7006437947ad80321eb21dcc019077135fe00c8ef69aa30064b244d39803254ba697c019246932e600c9616991f0064ad94c55803245625e1c0191a5d2ede00c95509073006441c4b998032473a5adc0192a792bde00c953095ab0064a95498d803254a24c3c0192a19260e00c9450874b00641d24435803210d24bcc01925a925ce00c917092df0064949496d80324a624b1c0192399257e00c90aa92b7006484249598032419a4aac01920d1039e00c80e68073006401c4951803241524a6c01920ad252e1b88a08929355dc1b24945882e270a4a1c87f10b6238249fd0890d1124ee1a495e8926f4944a75480b82fa202a489c2f70e39243e25a8d3c921b242c0929272920b18ec9b448ffa7de244247ac17d121649041ca48f18d4e1a3452048eb8d3628fa471c03328f5236e0be80a30355136e25a84da91ab02fc8eb80570e25232639b88c58032463a45bc417169122ce30f8a42915b1b6c83b4347868e5822455c39d0331204e00c812b2a811dce11594e28ecb04340a2447ba2f6051220cc81318a90ed664d816d1d090cce0ad815719950c261f984188483085c155421d8dbe417206ec6d520b9036e647832a80e304bc91887351bf501be09792310e6a1572036c307043a0ed419c406391660caa015c5b9024a3602014c1330655009e1918c78803704946f0401980da01c400c801b00c6090447a877511e1006e015801906da41d401380db0035009e00d83790031006e3b2806306660bcc015801906da009c00d802900de230c9a081330bfe56c48f4406fa6ee243a031cd7f0057018c00c876500de00ac1bc94ec80570db4261802b11fa1d8c9b1872b269d00ae1ba88db0056006c21e88e308260c2206dc773003101be455876500320db419980dd01b601bc4878cb9211a55c423d86d9113224fa23dc333003600a49a5821a80df0ccc037801906da01c4ae0847b0eca009c00d8fab26525554af0896d178604cc2aa9262915700643ba838111e91d963b289871f5623123b9c37511e11d9600c837511d50c261b6895883e30b5c066c0a3051d018ea898019128a23541ba8fab1209006645680190ee61dd44a48019130e018c00c87730eea2edc4af873f115a0ccc06680270036230c4aa807302662324291812510b622ac3ae83bd11fe02dc47a80030d4e028c4b9894c80e717fc931406380c6170c56a4063aa2a00664868cf5121a41d43b28937115a24ec29288b7121a0ccc039807100de01b403185af1f56241409c874b1d2e3aac6459341024224fc48883e926e2214c73b83ab1d52200442f81f101e60fcc02090bf0aee0c2428181c90032087487e47659afe1d92486c38906652316486877712251d9645688c50666172c2fd83890ed64d743b248fb871241d2462c9430eee25223b9d4ed12c617243b9840f29da01cc03684ac8ee725444b185a90ee625e4a7685c312b6428442c887d1306252c462898d12dd2316a76877312f2258c4a885a90b86256c850885910fa260c4a587f10666261c36c925d077a0b5c47d93b304120a3c051926d1189260e039806d13064f6c4b749838c62260c324498d8c620d744c1c69111e1258e56a94ec91c316bc85048b38e6a4ec23b9d4ed00e601c4036868311c226343728ad50b8617242d4895b12a212b43a18525081e428442988b310be260c3b986070c12258c2f9862893071d0c038806f07561dbcb1785770272243a45ac12f1bf517d62fa924e866701b406680dd15ee22d417c8071066620fc191883d00de3174635814d1b260914ade496b98ba059463c495d9a1e172c39693b0917b311478d8ccb047a3c8a45ac96b0dba49b44b584c30dba25dc45a8af700e601bc036802b004e006c099895d173231e44c188ad117a049449b48b5916a07944b586dd00e601b40158027003625dc93684c30266504c56a89838b9e12b45ad844092d72bdc19980dd019a01c40368301107e34e46a8832312d620f46c689830d4e31746c9c06f00da05340b08c9a9b1b22b44a18d7f80e601b46bec5cf09611f4e62e81a70fa53546038806d15ee03740668301042e20fa69cc8b515ee0b94038806d01ba0334180883f066601bc1918c6b18b933060858cc09a6f)) (q (ReplayFast.packedGroup 6 0x764455406f8c0601ba6a8c3ff1d81109631b842482970d540a54179811e05e265ccb99197103be15880ee8ddf1bbc36447d9807e1f6258dc30b16352f0e04a8d50826f1cc45e140f181e204da3fcc0210ff13bf607c8efc81070724041460f8392183a15ec2bd23a542c636b9644a15713dcaf750a18392079a427d647109d073e7b181ce8f573d8c3d54bb7976e411284ec7750dfd425e14c876aa123404480a84732035423e02e91caa10b57b40a38311064d2bde48f8af6881b10343968684a0ff40ac6928479204d234639a831f11a141f688b844180ba1102465c41f119541663ba8b3e9b1b14ac45d8d3502523632028c0d700a1353e82c926891a3353c1984535806a118c29a4331861e3b641988b5a91370edc63f442d91362d8a1b9d4ff06e62baa20fc42d083e3b644a888d08ac7156c2b1852f1db141ce2ff8ffb021e06ea299c5c30a6541be12c8a4928c93f3609780711bf608647e6506d832249a2834c5c929e93b760f09264942f0de450b4deb98b20c0e14d8302929b00dc202894c942f0e0450b4c6384320baa299c5330c264b925f6c5b30b722fb2579cea702ba3422562d0c112323032541ca831589246e6318deb12363b721bec73d15e5072e108875b170e072c1b9837d0d1a2852833c733061e0c44831c979269d41762dc8bfc9eaf16e46004869abf621a25c3cf57170d00a601b80350046086c014505795d22cae5b083ad1655169e70483e903c2169a82ac0350a6b14d42ce50498e6a0c442ce5045864a0cb40958b5aa087204c195503990262d6c1934377a94e28d41bb8adca06f0c941938573163136861878da0a033519c4a6501387864f42806c7250c9d3f963be8fe18eea2b7212cc75304b12bce39f874115e53d760518f5c9fbf511c2338fdd81ca08ba7e6c21312a13f1e21b842700713ebe301812f2b1201bc2ae853112b13eae37191969a4f52cc31448df8eea2c3204fc09f2692237c6934fa3aa92344424290129ef3043c9344f7586fe563a7aec125000517de36f85f6902b17cc40a4f3d9b261a0278ac10d1ddd00662fd80189deb19547ba4c938e7e1cf43be8b74884b1094b254c77822204ca62cc05700b606fa62ac633264e0feca234bdf8eb64fe25dec9790cb908461088bdf177a1ab434d8ef497bf2f7c3698bdf18aa4cec10c82131f0e18cc3aa82110eb64a8c08895e098ab2ef435682110d624a925dec211112b1dec44a42418dc20902481c0e11037033c17e41418e561ccc39888ed021a051407081dd02811aae355875b26ca290c34d8bbc8d571ac4355869914dd185e62c8a36842308441de881b17be4f0c108c2110c2e206e3ba8f150d364ab2108cbdf0db2084438e914b0c2e0be40818101004a206c48193ed25ce1d54a2e8633085e108410989590a761984a59811125da1d6c3ba8c55266204949f04c5580061bfe3be943b27c119862e194628c2f2f7c36c82110e2a1c748a5802519120b2caf095df0706084c7c3810d0c2e324c1b083c718a9185eaf086d90596577c1098f87021a32243aa84750dfe0f1c79e452d8be6185a108cbdf1ef214b47b086d90bf61984012821112a2567c4c6928c8a5b2f7c36c914b0e3a00947bc959f0bf619844c68f7305f218a431685bd296614b43ba928d1eb9185e30b86288cc3007c21b8c770cc13bde4cb869b139931deacf80250cb21cc43958ef6988f2404242847d188e31da7bcc4c31ec22f7c72686331ef20fec37b93aa9f43188c0f14f9ba5a254d43644f87804a25e469786589e533dfc79446398df24c1a0a0c639046205027c1c4a3000a4c9a7bfd2910e293de636c934f237e196a7bac54d0e6d3dceaef95e102522562330c0250cc2196c21b8d2e9edf094cabc86609ecb256431b88389b6b18dc6da4f618eea3d76abf954e9eaf1a347ab4beb8b6616e45f54f598efa4c3a72cd1d71cb212ca7abc77517253d4e1c0837f14592e1e5c3869b14593d4601b802304353d2600f80ba91e323c47a44bdf97be332666487751e913d2e3ba8bc09e9329b434d8c3099931dd4478c68d0d4e29ca475ccc911e233244754f4786160e0caef95f906c53cfeaef82cb04353cf6185838306c93bce1a483668dff00944af86ff01cd17a639885e8995b0b9c37b8c7b2b72418a5efc3df1de52ac64f78ab101462f7a1efc6d1195904f63aa836306ca08b409e92f485d30ba41ef4f378a5a1cda79ac9511a710f2e1e483cb01cd3cc61938e7d16353caeabb8f0c9e5312c4a02907a9e4b1dd478ac77d14690d261858349028a043419344ed8db613b276cc1311db12526189894907453c3e77286289e171cc433a85a69b1734d46c54f098ed218b277fc7690e2d362e21e8d8a9def2cec2b04baf8b762eba59fc5b3167d3bd63ba8c3a9de73b3c776c6a70d3e2252773c10f03353b8618983bf27d6505276cc12900713b4e6c995949da317cc3164ecf8ef64522756c615099217a2754c22b2b2939f608683669cbf3474ab24bb9878e039a5d8c5351b192c8e0878132921f10640aa822290d738c42a58ae11cbe2f1c5dc8b231d0621aa446c8bb0b7a362c0908e7c90d727445d4886b12562ec2435c3070e8a05f42939139101a2044446886b0c62176c4878bbe8a97383c3ba854a9c5f16f46c5454b9c5e38c472f854b1d0717ec9314e7d835206040d5454b9756) (q (ReplayFast.packedGroup 6 0x5347aa49bd9d8e34c40a78e548f6b349c17e41f9a25e07e230bd415077e1586abb836083f300a474181f92bbe376440d41f983f2112e741802883f300a46da81f900be376446789bd1bb907e60148db5210a35247078dc7119e15cc7a880dd0bf615843b581311db2285c9ce88c50f6a112c30b8ffd013e21ac0fc90131b39185e2a79146889745bc6a485010d061ae404f844b0c2d383e44c80289b6b00a46da8dd91bba591c2138f729bbb0374a4e4db5805236d46a48dd91ea257e4779846b22b937660148dc78dae25da6dac30b2bc2431c3a885550a9e1cdc84584430c6a3cfa40dd08d103535c68208ce49a87383c6a18a448897350c2258ddd1d61350e707837515c132b686d92cd07cd324616382fc948344dc55c4a17a24e0fba498cd431262055c9aa8c90937b084c21388d6936316ec8aa49078ef6285a46bcb5b225915864de8560913b22747dd815d1d2d22760b9815b1d391f667438e93050a35c23dad089288a1b3a225d01b2022135c6e341c19daa3b1c26b8d7a805300a40e0825325de021caef800701a2033c17b8df4838300a497d83d904a644bc9779579266a021caef8da107120cac003871301a2033c08185d1143a21ac280822f240e3e640e08dd91ffe241c4d841c19faa3f442398fd680531ed49318f6d2bbe22749d985d1143a32b40e08eff0dee57ac95987a1107e36d41de802926ce45d20e0c7b51eda32b41c9889d143a17446d093b32bbe1b4417b914107ca1c541ef92b307721e8444981c11a8e398c7cc904720963f648188a3b11ae290422587d8995b227450e85d12766577c8478325211a0cb4397886b239632b49b3802308d53db681e8f6d07de1f3c1f585d1143a24ec63c503d8f6a498c17982f721fa0e0c1c48393063a17448b383b9207a224c8ca92110c5546564358d492ade1374aab51678da21c5287ec7b505de0bcc368916721fa17440ea50fda1fa1d8c95780dd0e5e1cac366925b206d463e9ce8fac8f6b1ed48c785d1143a4ecc2808f5f231e17443da8a1d276614046a395df1b6a57b4aad518f8f6a22728bfc895110f221c53a50419f6a11fc7dc47b58f6a43f42e88a1d20820c8c7958c78a0831ed487e85d1208143f618683892ae2016c09980dd021e56bc22983a6a07b45fc959403b80761b22795c93b1e55337e87e8a50947b291c9f28a3c859f0b3c13e47b58f6a40f41c18323231e084c10b8cdf2af642941f54cdf9a921b4c31a8cdea31f28742e885011b6b36d46a34cdfa366337c4a0503da07a41068b381d4a07b1ed42e84fad8d921b2c04d88c49f03027c43547b587121d8c6c183870e560e24a5d8f6d1036446495886d70f693db61c483ee9a0b410481e84971a5933668a08d9707d5245648a8d0519b2090c7c049159f5a24547b6518980ba31da014c31f00ba00a421f518580ba10fa1e8c89307a2119a8bfd4450cee47c212ec24b04ba3c7c8bdc1551d2d45e602d908b0e6e2cec31b821aa2eb291c3ba8a44a2e7087c5d043b586660ed2731cd471f32564c12691411ffd36d66da8e62a2e3526c21f516fa1be43841f34db5829e36d28b5c43f20be526a8b4c035004604ca55bc77b0eea2ada7fccff904863f4423c8fd495cb1dec5725167a10a0c2c83c5165a2b61a128aec09f1c613bce185875506c60f1c18587551de5456e8f880df0ff93b260888b1a8bc3290c3bb8a46813f027c2f04ebf82b63b2475f493192623afa764c48b08f23b228acc05d00be0cb28aac5b114bd189631288930a1e003a1c9c383123a0e4a80cc7310e5a40628a5ca5f1432452c09c8ecca297297c2248a7092430e0c9408caf12421d64adb4cc786461584663872d0e6211ac233944701ca4f128a3c75921150606665818118bd44ce97782532af2036a807c77717d1310e4f98c1714ea2ad45858be500f6028c09c8c429a17403c89984970912342a899cd1709164042898cc0f183e182461b43318aae108c1984ad587062b540038392a25f4bbc129832c9f473e8c68b901b08fe4052896ced9064d44ae3bb8b0ea24b04e452f512382722c02890cbef02722bba24fc517093d4466072912ca0f30c94193805b20f1444e33a8366a02f405c7e08669203d4446af692ef193542467d19090a01f406c6888491201d443e9958217211f423c196481b87de0fa493282c7103544261c48d82a20f0494882c68b220318c46c050fd8eea294a878d28f1b2634e2324c87b10aa19243928548a1db026404a82a8916f104c45b50e7ab12036c21b8ad49ec7085c7b1932b064a10842178b5a885b537c21647ab841e0e420e7c1cf1ec6085c3d5924d2b1210dc5ad4271863209c421ac3a7189e1e9a212c42512b210d286ac5e503b6446a868c789083e083c031418792f2061a198c331064d239e2fd88e696a72d4c3bb8b568cfb430c33e50c59dfa44ba861c9d7123e109c5db50bd884e2d6a85cd0e12c124f4285bc5f3244519f6a81812f0cfa275a85ac77b15fd42ae39790489e171dd45b04db59dae57b4afe8e631a8e05847af4189828e06240a447aba5b21eac0c3873302d50cc639a83309ac718cc6da48eb8e563c2a2a5c75b0a951e8647587a08e871cfc6b145758e8615d23fcc02f0ff1183e27c860ea14303ec8554fcd81f6428221ac42508692bde57b8faf923e3f32760c91f1f5d1dce31f87729157) (ReplayFast.packedGroup 6 0x383c64d443b817e22ec31a86d31a92496c84f843b240246cc87783fb1156462c27091750fa64532270c4e10d56311c4f8869d13411386282857b1416134c2708cde9417000cae28d7a93af45cc56f49bd887211e427087e092370f5c1918029117610e41c183eb21c20c741c983891236083c10a86d7231614042b3897f091e027c53e9261080e4c4423486cb08a644624bfc63b11a1246e1eb8323005222ec21c838307d6438418e8393071215cc7a8941f21de462c280891b1242159c04f858324c211a490080e3032e35dc4b7c57b08f257142458c7c8acf0df4953883d175204944e844e1907a31742b384e08fa71f4c41e49218ea618ec53e868492371ec4316862b020a1da42f9861b2bca258c4b786ca922b084c487c63311a1241634e89f091a342645d8803891534984988923e911f4c1c52a47b5996a333472745678ace053c0b08e73048639d22b3c5671c0e090c701456798d605541218de089c3053464d44958c7624921ebd3b301ba0e248c58501070600a41eb85bd1b421384195831108720fac66c90ef0929138601483d70b7a36841c4918b0a020e0c21c83eb19b2453c24ac83f090f1f8423c43d78712462c280838300520f5c195800710d622ec21c83eb090e159a1ebc38923160e0c2708da107ad123e2308487892a123c2438d44892b34c424a903e87af10e428083eb19b2453c41f87e107ae34c40ae8ec689c30c7c1c4918b07260e0c01492d91a6a38bc6f284e08c7b1cc4399872b0c6e358c1958ddb12fd189601a843e8af7351499b8f5a8acf10e439787352b0a394c48a87e08abb1d4c31e8d930de513868d2843d04660fec41f889306f911e67a78c711a610f5e7628d2d02aa3d321bed2a714890cc6168834e839f577c84683d680530064aec8019039e0e2401483ef0bfe0cb46f58ffa8053073c1c380190256073c1c483e907de0b1c2ff802906620c0c0dd81d90ed60a741eb81910f690cc61c483e907de4234936927722a632820e7c4790032073c96d85ff07de174409789d7037e4564936833124ed073e06e801908f217440978ffb0c060e4c1be8faf039e439c10c80bb0cae18a406780d31ef618821bec01908f21744097860303723fec1c98383005249b42ae805909c2464c8d2927707d636e41be911529390df62e8812f2462001c1be87911a9646e489d8e2a8abb04bc30180710bea36fc62c8d270175156e22584390a3a4694097806f1c2215720a0c633028114be1bc8381141511e6a7a801888c3341423084890916351a230cd410922412a225c6030c0a10e2206c12f08710f4694092ec8053498c2ff8019805200642fd913286fb18441fd855a8033112c00c42c38c4218a214ac6f71a7a38cc17341f9a87e10f20c0c6f71209036e8928a18803300640fc83891c61006600c80db0426060406e91a4840f1dd45364181805207e406d83830bf6331c04f40db8032036c01481f9006e008456a85570ab2189206dc019006e00a406d85fb07a1036e06e80db03f200640108029006e2b542a7830f03020d6404f41818052006418781f9004218fc01b8ad5137a081c0c0883f052a0b0c17e80d308ce027a0c0c1f9070600641c482730066051c01080bf111d00660fc8389070600640c0837d064611e4280886b254e3cac5708bad027237bc64d81611d090df601481f907260e241c192d9028e3f1c2064181805207e400c83930302017c19189512762060400c805f08f2118436b821a8303060400c837d29e2224a1bec02903f20e0c1be802302620cac39787331fbe18421bec181005207e41c992d9003200e41fd8892830300a40fc838325b2051c00c838908f21404207839306da16a42ab846106562344297802300b2156ca78818106f9156e399872f0c22511c7ee8eba8a5f0e4c19588d107064b640a3840f07120db440b86110466156c1bed14b0a5e0df43ae455b907e49dc0c0c07b030103ae075823d123514be4548835114621ec297934d0ef629ba297ca6714d2292c8288a5c88f3006401481f9084e10dc1c98ed915aa195c4a893b108c34e0c014401983f20e4c1c48383005211e496c814708c2103423c801901b707e401485fb01b60c7c1c48921013d11861c681310acd006601481f908f20e0c96c81470712518420680dd00311036280886b254e001c5228ae1175a04e47489111049a08f475291411d3d00660fc838908f200a41c9846107064b640a3836d0a5e16a400c85fb22820f943b580db02620c7c76c8d9324ee459439c86d728c214042068629088a4224303855b188644ac6268dd9121e29422adc75d1146228442f855b1bba15ec6eccdd90d7115ee3ba857a9c1f3b542458ec68af715ec5304ddd90f622543ba8a8129562ba235ccf911f9e08f4692455b8ab642d435c8dd980f636d664d833519dd1ae62bd8a5c8ab737443ba8ab08a5f00a42af855b0ed236d200cc1f908f200a41c984610bf61dac36b801888c31cd42978ed90655006623c8029003204c42fd80da803307e423c802925b20e4c00c8039017e364c18f8db50ed211841f5440d881a1ae43414461813e18a4082908908c247dc0f0896f0d9d223e44a888f188536d60148961137b00a42aa876a88f307e41c4802907260c8c00c82190706007c0a385fb198e140471889bd08f2285e63e95c3193511e623c8ecd1cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c1554029805201840e0845f07d20f1c1f795df24da0a740e7445f838200a4910806107d20fbc67a85ff25b649b473081cf20be123492f829d191e423422f84e0839f4b6c1f7849907d20b1ca7a82fd02024bb47fd90730afa16140e7832122f11236822820f042a40e2231c2d30d9d070603081c107dd0f5e2de8e2f222e362a0e0c1c100c200a41f483c70af61d5c18582cb2bc2577c58d8c7720f200b41b392cd0c6623ac2968619191d070603083ef08c60f5c246821921be00a403082f3119e15ec2618cf50bbe07041938915026656bc01a88a90b4e350c8ba8b251182087c7a58bbe8b4f424475f8930838301841798029119e25541f4872f0e660c34b0f9265223207042d345dfa0f238242c4c31102850f5e23182f3091a3d440148061119e15ec1f490370e6a1cbc186961f22320b9c1eb448d8052018423182f307d2130c177908d064a073c88c87350e5e1ccc2d3961f038307048d7446380c20fbc030802919ea118c2c482170a020854107905f05220a744bb84390bbe55c443584e1091a342c2c583b48bbf0c842ef802d0265177e03083e9005233d40998035021e0e9c270911912fe11a22c4c06107de177c03083270622162416382fd019e050c4b245df88c6018401483210af640dc10e95af1a91118e03083ef0bbe417c030802919ea15ec88780610a0210e423187e120223d3c0b68d308bbf018440d458980c20fa22bdc5bd24e115768e3897e8a5b0c2c81b44e9861631dc83c911289c310e47c04463864a08ec18791408807118c30843d785e6257c23485a6838347ec20181c12126587a1c9d159102d0706173926080c303740e083e500c20e4c01485ff24da12641eb8ffb03720a7c0808d5524ee0bf497680e127a2007c94243d780520e4c03085ff0c5a049c095831f25da23141eb449988764bb20e0c1c100c2123e369926c87af15f41bec5850e6d0bb655b90d88383018401482ed0382156a176c06107120e0c01482ed07ae17fc1f586291046160c2be85852b76123c280809f06fa26f4191883e891f01cc03043d78a5622d2176d4f500c1078e3c881b681872e9c4e7406180c246342fe8061818601840f182bd05da493410b873326090bb606181e3057a01842d483d707ca0e4c1c4802923ae0bb418e82190426195c32a890f0ed616342a9925b0be6121c24792b12365123e7868177091e126477b89d089333d8424c448f891e1384358890489c3267c34c89a0891f123c358869d15662f845ff8c2301462432247cf6114b228047ae8a50890f123c50b42eda766018215ec5572b5d078e6a480618052030c03081c18b7a10e2030c0c307ae0f941c483830052018418e90df03820a7414893d110d6027c2c491f11242074693093110d9507061eb838300c2437c18e802901863d440e0809f0b120744a26892108d1074663d931122cd07061eb838321be449c19183e5071221ac71893d11e1a480c1ef86d10f421c548ba86c3091e15ea030c02907ae0f94061838907061aac17982f10ce6070404f858b09c201843c1896e80c30e0c1c483d707ca1aac17982f10ce6070404f8061018600a42c584e105da15fc2c487bf12de027c930858b1cd213842c4827f063e47c498885bd090e1ae425e81d1058201ec66e8ccb1a8a317c6988d3f009603ec6c3406187060f5c35582ed0052030c1c483e505e60bc433981c1013e15fc2c487bf0b06162c1c98465191e078c0309643053e35543c1801f0ed64f44195819b1a76177c8e440618052027c2c5858307ca0e4c2328c8f08c60e24339838305da15fc2c487bf09c2157429685a5090e1ae40308663013e159418f91f7097a13a403d8cef1996351407d82bc838321ac1be92a7000e4f447868ba315c21e0cb0492030382314c35c81551b691aae01483d701860e243558e31013e160c44792610c521da4a268469080e2952447c3d709fa0e2401486ab1c62027c1c98463111e0186195806116b5223e1c1838907ae00a406186ab1c62027c2c4857f0fa60c7c49047d3858a1efa355c02907ae030c1c182ef0d56027c2c4857f0b061efc63d92610b7a18a46d093f3262219048f8830d1a29157696c855d02620182355c3d705ee02f41f28389070621ac9e88f0d2c12480c1ef92630f424fcc8ba86c30af61aac11e89d71f2a3e5c2688f928d573c8c31ec1551d3d15ee677841913ad030e1eb83e5072600a42bd86ab0c7a0c7419182190426195c32a890f0ed61f4c06188bb128246ca061d2b101863c34069888f0bbe29523e9c3d7072600a417b862b0c36256a31ec57b070600a4784865b267618f2355cd490af700a42bd83230fa60f5c2bd83e507120e0c014846110d64f4478682910ae614122bdc389070600a42bd80070d561f4e45d84388d571184435457b87260e242bd8439234a156476c83fb1126498c718457b87ae0f941c48383005211844358f0d021e1416316862b0c363b9224ccba317523d7454b443b8c3618644af40eb81d6327a1ebc43b043a0f5a247c48f1ad10f5e21d83d706460c741c98389070600a445d85fd0986417c282857317aa18a42c185852a8e35fc04f448f82c2588a246c893234e11862478461093212342498d2a8acf18d43698cb08a0b21ac85c856688770f5c1918029063a0e4c1c4838307d6438448d82190426085c487843a89c3) (ReplayFast.packedGroup 6 0x2a7c31e8aac86e70cac3ac819b09c214f40e542858ef229e20e5c3cf2b42051c09987fb0716013c11981cb19f2546c7c28fb11a123a9c11e80da83970a141bf838106e6072c512428584660e2c1e7842b1f0a3ec46de8d09047a27e4aba82852af63f8a29ec75903360cac68184e18262231479b442b950e25d42158775082e415a215ca8715061bc42d6897483370cacad08121033610aca9f8029064a051c1b688e3026645a4027805d210213840148da10eb21b4429e852d8a5a197a317cedf154514b636886c12af61c62270c7590d2612cc2d487370c5e14b46b186b909c114b634982a714ae1d744f588a310f62154296864a91c754fc389c8c30051197e6c384ac88571d6432f953f005210ac389453d8e6e14f447192fd0f2102d6093830b041e204c6bf8409016902a60548e809a0b0354682465f8da618d432f4d058132032c06b80d925e634123d6c3570f59233604c88cc9b27288c3bf8a428abb1b5c2ae4d05a0f6233601280951199340e31a91890e252336060883f119932fe05f80bd003e32fa4fcc9f90efa2802626c37f2b2118f6626863d1b6a349231ec23d0c7933a64d08a5101462802635cf6b19d208e46814b9598d6001a49fc63b127d02a60548b95015234126c5c20d1715361eafd92910d9535de20884491ba535b618683a7189e3672181c057060535a6834802895ef2bdc8618ec11f5e0c7477a4d238a4e348a512ca2f144e28945168f750e7a24da3a4c749043e1a448948ede992f110464b832a9a47105c8794d0585c22a4a4f2c9e517dd31f65fd89ed16024b8c6074c1d84fa4abc6d04bf9ac123a6a5f5caf51c0a26b25edc23322fa516259bcd2b12592bb63a38bfb14d627b46178c0f1602087c1838e0506ea3414429880106792b965988b2d0b5e348a556caad126e2b92556c77b15d929a60b58325041e235a3a3ca6915ea1d1c5834a698e921d2c60949eb97d61dec5ed8bf9183a2ab44f58b37014631f252bc77b149e2ea452b893714d110deb2384370e25359e55380a317a133761098d4a8a171b4c2854cab9fb23e64ac98239227a3ffa604c20d153f3c6c748815519b9279620b8bd08d732a6c35c94330a8a216443e8c091b4a3b7c655452d8ef614b44f2820d21822a7a604c9ed183e2ce46828c089ac7036c5288a011c3626823ecc139043e1f626a5cd2f20c5351e0518daa9a8b15cc8c74c0982fa39c25f9c12506b9006e10f8139003527966048bf30a4627926a1c1311bc935066c995b698fb05f4486465f98fa197a69fd4330a9134aea828c869a4f105c4704a17a9b64cc224cc49917c9070650b81c099770c340038cbb18d5348e59e8b29165a2ce44d99107168132a65508bcd0146277a64acca9192a000a68ad337267934168918c0e95372a6c5598aa1220a2aba666c52706b9331ea8084e0997f033c0ca4cbba48606bc29b4c6ba162015429b407d98d6381c65d814f1ce900fe01f807c996b109c76c4c9f82aa377a647c17b1c3131f688b9374988f1dd43be8c468ac315841d14c7187721b22629d5972491311e2dc8b6e8b2316443134c438a2629521b9c75b06e5300e3a0893697db07940d44bc79c5e4cc2563c6f70c76517a1d8ccbf029e39e21d7c3af07622b1a590cb21060e2b721aec41727e20d725e2d20324d207741d14115a42204549344bbf96722c0463f8c0e97632ec40b7815919192ec665f815d1cf12eb6397845d20911ed61d08c4f07a910663da8419029e088a5d4cbed2a012e8e2ab8ad4964b49848bb86c689173494813848b205d2c5e7248ebd029a3d12589ce3f1a32058479d4af3983604e45874ae1a5661c52248c49120fd05b65708c6f02da382a570c16702c632fa4e2cd7f065125164e28945139512462488d19090a4082248c49108ee346a0afc17102bd2b568b491849583359c560816302ae379a560ce0b02a239e255fc131121d057e0af8e78957b391c7a181611a4516f632185bc952f1dfc5ab4437886e42f2533ca67076e0ec45894a67957a0ebc56645bd918a16f404c8fac9497124424b90228383070479c81591d61285e0e0815f02e23a12505cfe71f120a146e4495781ca4ff2475c6670cca3f1245ac8eb116a4084244902891d740ac475902e8e0b374481784d7204d1ade06880d30e0916f646286c10d6e035c2de46f192ae1bc41db8ac1162d275e5c887791879205e40b877529952486692902f08fe40aa48dc91b12422fea4dec779186d267ea0687791526028c5af497592ea54641d783b1157d25be3bc8b4e92631b548ed82cf0d8d2486208841517b9246e20984151799208e2f9941a82e7208c0b98af2922b1b5483b41c19dae070480e490f92a2232a482c1591d4d23ae2399026916b11f423b902291531dfc3bc8bc4911f2c2c09c8c1690473ae4690815b200d05ce0af81731919206e93192a28bdb17b440d816d02ae323240dce7902b632fa40bce51178d1e463688d150d8d1ae64ef8b2d15422f345fa9121014605f46b646ab84fa00ea34cc5110a121b3a339cc1b180e4b8c4fb45df98062c2c71289f28b7b19047d680df0e09169e26291da8afb254463b452d97f2430460e44e197ca30cc61c91011805126620b8c0288bf23ac46843b5876a07b20e7c3c31e1907060ab8f5e805300a4897825325de021c1c1800701a2033c0818df480c3)) (q (ReplayFast.packedGroup 6 0x19421fcc90908990bae175875b005235a446785c925b2018c55f801902620c3c462827b11f231049e842eba7663324a2b93b305d61dd45368a5b07f2294a175c0290eea18bc59f94c90c5e1dd40148da104663d5c9d9905d0b5216e44f08bcf05d62bc2317d3b30eea515c31786b10d731dec61a46b18eba228c43d828d110e2f8a317c029119e1dd403993b328ae1d74451887b0c5e21543ad80191b42001c119812112321ac42e18caa8d63232c608467389fa462a32fd3b30eb60064186800722d2325a325c5f324a918f677183008c7304fc47645f599261d722f5c4491ba9177e2d98bae8a9718d436986cd0c723aba29ec0e521a514b67b58c6b19a9138607384e125da185429644dba4ea505496884da825b180c09681be8a5b55b47a492f689c317fc97444dba7d20d82255d5111dde0d8221bc77b11bd0dfe10f8c00860b040c15541f38b7201da0c0c029254505e6a15871880f30dfc1c08a3480ef1dec60240198eea1e4400c93b300f200a43ba8179030201dc0f98305153a2f3c10685c30b723e62182c0790eea05e403b81f300521dd4182833887f316e449b4339935e2bc4015c02b0b721c7c49b43058b8636843ba83050ea611745d6949720aa325a182c74104660a347ab82eb0b722782175c63105d600ac55142eb843e18c410680a30e924ef46d1844500ea475c255428d926e1d74830862e84871dd49fc85b9126907ce3ba8b03156227bc5fe874120ba1d7445181cb824a1f1442a81ab121605dc4948c20830300649d98079005216fc938417980521dd444a8a6d14a6286c3a08e8314b616e449b8ac711e101e63be87751eb23c94a068fe5213a4a8c5b08a9500ee1b44106857b16de105c6d2887910fe220444188450fea506414684b504ca1b2c69e86e50cda2e4a03bc8f10d621a9c356854b158e30d200cc0190e6a0c14397830f062214b403b8079039607cc0a3818106da0cb484795a102f2090c1ba8af5135a29fc5738aef1792083420b81571d1d090e4d08a5114b2280406d8417014635ca0c0c4370302051c3bb94bd09c2090c1758af507f22c2c29288530f0a18c466c8c7b160d0bae17589e317a22a9c52f89e5041a028c09284db10b2214c43e87f11002194414782450671136e2a48d3f0e4a136c40a42eb85d6214c7028d2713b10bae40090be8487277c5e68aa114b24484175820d0146200c7468d6f0fda365c3ef828f1d0e090c64144e197f6303c4f68bbf18da38120c0c777297a1dbc1db8c7d0bbe2bd45738aef15d6149420b87291c1a18c42228b070da2060221bcac916722cb45988a851652287c1068417028e197c09c91d71d1d0fe65f58aee83e714f44cf877903e6285c5c5419b8be617aa0bccb0106ea29aa03cc52d086e0064188830f0e66066c1e7838b2a36192c67c90670ba2287480340778a5a00641888305168a27dc5f48ab914f2028c03c817900ed07ce1e78cf91b4e475c7c44179828e1384ad08cbf23ae17d431e40798a5a27dc5f48ab9014629e45a28019060a10dc03bcc1b180e1494587874b131627dc57983750ce6049470285af10a62174400885f0f0a1edc3e5806d067a15e41fc8175035607cc281807700f205e221bc437003114b600c93b3039614b44478311028e1dd447182a7167e1ae435388cb144a56844ed48cb8eba228c42a88ca93b728943ef8486926b1dec60289370fed1ae635c889491c71dec1ef91488a5b14b4447c7750f230e041bc8a1a8a5b0c3c1198311028e1e4409082a70a5a1dd4478888e8f230a9c3c8877511e22cfc3ae88a310f6215431788cb926e276c7028bd2910f3b7c54e47918eea2ff46188a6d182227bc00d8b028a5b0a9c3498ecf27f21dd43fb8b3f126d072e00c81cb00521cd418788ca83974ecc00c8311061e1ccc39783a925461e44a9681cb17f20b9a1d4ce832545066e5de8028803300640cd83a9003e02fc01a80330656043449a80292766461c270888711c61ae405f84e1110e1d6463b86d10a5910ce2198255047e33b249ac32b2a360e2c1e7810d19f23a9c579801f017e267c6de43a98336006400f80bf06560484086953f00520c941b693b3230e0ea4471d13f221a44f40688df4911f1dd459f875d114621ec42a862f12562b12317cc0117fa18bc52d419ba5b200660cd832b11c624d4ad081470266017400c84e10d72221e3bb888718662ad44478499041a3a3a175cbef11362bba00cd45d05d60064325493591c60cac0cd95a10242051c099804f00ba54fc014832518c60db41d4c4ad088a1dd41d446b98c760b9c49a8c1c87530a9c59f89f9144a0ea457486b916050ea64f586a7075224dc5e949eb93d63042512c9e1179e2fc45788bfd1546028c09c86a71af527e652d8a1b14c227ae09c8dce8d731a9c49b464b879e0e2c17d86b889c327dc5f48ab915e6138432546b9815233e4a8d8fea8cbf2b244d98b3916622a145948a1f02720834325c0a31add18f65a289f718562bcc270817d1ccd16b637b82e71a7a58242d286828a7b13843bc8a331b162a4a270cc37298e2ae2215c6a70d3e29da1b9ceaf247e09f4072930683370cac3ac819b09c214f483e95a102420dcc01481470266013c215892b0d262b942598d63198e2bb42d48c09153510ae49582a71b4208cc192836d00521a4c25985a9112a20fc1f2877b2292) (q (ReplayFast.packedGroup 6 0x7fc1b382cc87af16342c843d3976a4a8a156c1ff0eae0c2c322836d055a40dc45d81290a5634d446442ad86161b5c15691e902d6108c1eb43678eae0c2caef8029195a170c1b394f524e241e21d4c37b16d907fe0ff85ff12120b36422881a83ff242c484830b108a11bc322836d07521b5c8f48215041e07fc3958f9b1232130c4bb90b720f245a421a836123520b3483d83d301c613348d792b118e60a1248cc84525450ea6484830b108a19141b683a9206d08ee027823a92170c2c1b68326850b0a1451949098c8a0db4aef95e12c7a0fa41df890712120e449768f5123ce00a406e920d095924261b6830b0c8a1ac63589036920f577c014963d0b922cda47cc37b16bd237e46f8a0091db0dec5c848df86f62a4a46bc1291a851e363aa878c91974d2cafc43b98da20ee234fca790d2230f226dc3bf09b61d54770456186261a7c93a83bf0eaa4b442b048c594ee1de451848278616209c86481ff041e47a245bca27082a288a413c30b110e209c19485731143559486d92c706ca03840a24887861647a4864812b024e460cab248458ea25082413c7fb03ff07fcab08e7d2ac907fe1b2836303fe1d920bdc00302f60a1c71347ed862e56aa3efc3c707d11f3e39887351cbd1eae8d5843d0abd1a2631d87010d1224fc28793ce8f232fa420b8c068a6f18c4a4144c78daa48f426385ac88df01e429b86450596577c9ce927506160db42378791206e0fbc1f485ff078e4bdc41383028f231c4c03c446fabbe0b2c10d81fb2bf23d441b6963d00520c2c2f992f11cbe1cb43aa8ed10b923ab423784ad01ba325a3c6d425021a55923b7d11b09cd14de29b836d00f24d2c46e4537a0be14dc1b691e921920c2c3228079005258f43b787570b8641f4a7a94e905591dbe8f4963d0052432402d830b0c8a1ac43aa869f20fa0e4427484ac8d6347a4656934b21920c2c36b950920f256fc1b083c500760a443e7453786da47a410790c900b6243c01480788847083c21188d6872317fc1f783e90a6e0e443b546a78dae102490b42ad8eae0c2c192820f219245a483c82ad21b60d9a34fc3bf1291169eb1686cd0e02559a277c13f18a6492a262c8b7168d108e30085a70846131414b84ee8d1b1cd467845b98b721e8233cc6d50bd349b41bb43d587aa484497645b98c760a521dcc3b90e2916b662186c68487223c1bb8645048616e493185f90c0a16b466445b99dda090e1bb807306ee03746b482428a6f17fca0b9115053a1f3c98c4027804e0752297c50f25d9148e398933e89e71eaca7e4437972628d476f8a94876740ac3358fce86ef03740ec43398bfa23ba146c81f22050766322828d03b21a7c34686a7149e0f7c52641d986720a340ec4339851a14bc14687f7077a0a343ba8ae90e82294c93183df0bf61ac42dc8bce851b0a3419c869f0cf10ce6146875b25460a343ad801904121b444bb877d0eea3c947f2933106ee105c328887911020f7c44187e7086e2e4a146c28d0d4e22543ba878c851b1dd43c88713051a0ef4121428d848600643ba83390e82082436883df051a3d5c3189227076621e444185b914b610de10f827589e619b203bc30d04ea490c03b8c4f006a065a19cc339086d10d6ab89641061a10d219cc88f0da225dc3ba833887af0c2c3ab88c307ad00ae495802b21621ccc011807680331dbc9d980191eb101e63ba807880331dd400c876f00f1132620b8548803300643b781d98efa3c2a015c5372162490c914938b0a46007c0ec81971dca39b430a84c90bd10066015876f0eb617ec79287df25461dd43be801904221b44911909d152a08346d288810fea4894147402b8eb60064108876f27c200ac99847df8826230c72b47858c7634e200cc77d00321dbc78540198efa1d6c3b787850d4e1dd43ef874112664a8c36883df172618c4a468019164242dc4bb8b851a462dba3efc76f1fc11eaeb04962c8cf31df433c478d87be23c233cc75b170e0f7c33c47858ede3c92166c6d101c20b34638476fabbe018c483876f00c60db49a5476f80c60db43ad88cf211a00623a4c6310e9119b6348866c8acf591c2b3474380421eaa394c30b21550d260ee83488bbf1b4c2ef46fd8aca1d0a2d3c6410b4d04f618b813c8ddf36740cc46b98dae1bba32fc0fb1f3d0d261a495e88bbf03946cc452382022f0a215c01d1a090e463b4829f037606fc087956c80ef05fc73684cc80c71dd403193b307220ef421580768723018c6e3806307220ef4aef82438eb61deca7b824287231dd49d986b9077a018a175cbfd20ba1e3448542a7806a049c1c84063abbe018a0f9c8c30bbd072e2d98c1880c70bac03183df1dda0bac03193b307be1dd403bcc350d5a29b2031d3b30eb600a446780771ad2018a03bc07727661dd452d8a6d14a6148c50d4077a7661d6c39493b30eea072c014865f0ede083403981f3114621ec6d28077082e1bf20f9c1f31f321d742e182a68cbf2c0c5fe905d0e821d74450885f2992304485392ec83974ecc3ba82eb0eb600a446780190cbe001cad081cb0ede08343c28ae9179e16e43a0949711951e167c9841713c2028c6d4476f95022a7455185238b72300a0e5cb0317fa27bc558905d0e821d7445188550396148c6084729805235a446780638b9200640318abf04f63b446b646cb88ba170c5cf462f882e) (ReplayFast.packedGroup 6 0xf340ca8475116a06944d3424789de1abc12386a9185911d63ed8d95139e2e9c58b40c3875207f41c384bd000e00a41c5875f0186164423a9601276e1c2c2be4591800e00a482f832b0622051c2be846d08d603940698023060202e4030457d879e12442438247150511d601484bd05f620fc277832b062210ce0a384868187001c01487db079e10ccb008235046603440708021006600dc0ca8743016e121c6ca80c2886700a400383cf0fb611d482f84430c4610cc2afc7e1162512f6014838b0ebe0c7c97787fb0e1608cc04f84bc8abb11e48c687e08a7722dc51644bd805211d482f8b950886188c6c984338fb60f3c41f95f1097a10cc454876d16ad140e6228f44886710cc81a447585f611d2277c2470c3e29ba1c3c0290716172c0fec1fd00520e2c26f84e104a600a41c393470c5513869e0855e860b43e4182808689bf00a4204838a89bb00a423084de83fb00a41c5832309ba07f226fc3cf0fb640c48128f8f259e348226ec7610e5600a482f862d0ed217cc26e82ab00aa3b8c05c44ddaafa18f20fec32300520e2c0fe84db92c21cb468741fd85f64bbc8b487fb08d608cc0fe8475907e364a1d4c3a90db249b4014838b0752352423a875f0b964ecc10c831d098647ba246c07b118e121a23ac02907160ea436c8d490ec24964397872b0426085c191876b0dfe11d4ab784dd126111d60148bc52af211be01483868813536419543a99a9200a41c583a90ebe1b4c9d98219063a3bd43b585fd23dd0af610e82bc87533524014838b27660c8c4ae86d30c6a08744a085ad0c550e4687c81be870f31e45a58cf713ba079458f4367940e04e4514407d80fa121c41e8c5d04b609140a68c848037106456f8a3713862e6c5d0801b17390ab67098cc5029e39fa0f8c0eb135627344e387d91345059e236846b01a632720a0c72d0f9d049e26f8e28816b3ed42818fbc807700ecb23803b016a0504093892682830dec4724127816a00ec4728387070225c201dc12700760db40a08633107247a20a0c0b502ce05042be4167824e00ec3ab95df059600a422e8167234657e493c4167824e00ec18595e111ae0db4a49848d0721049e1b68127007647a409ed0c900b604f20a0c36d00761d5c3b1413d842613bc41c40c18f420302093c12700761d5c05a836d0ec615f2093c03b06da0d9a01dc03b0eaa049c319830b027a5174726805f042614ec1b6928d1aa20c9a093c0b5024e521c2be413d824e0db401d87550ec64a8a093d5e100520b2caef803b06160db43c6822d024e232c66e8c8908ea2ee409e412780760db418595e10f1a08ac0148141024e059c4bc8d48828300ec1b6830b2bc21e34115875502ce0504156416786da00ec6c180b502ce0e042d34167816a0db401d8d83179500ee01d816703e254cc2c841f182ce0db401d87df07d20f141df91c126960db42044167875200ec0b385912a6607c20b3c36d0076059c1b6803b23d20c2c86481270052016c0f88cdd195a1f7c9ce836924ea0f14261840987de0bdc27041f18076123c1b691e90616432409388a10ea2102201dc1f1007601e21d4c381112907c623786cb0aba1ac410c820912160484422836d0c6e00ec2f586d919ba04a446f941703e2136ca7f41f198160a141d488f90a8a21641bd87f1137e07c492e45eb8076246226dc37b050900ee01d890b0d621574109836d0c6e1b6464483e9078e0efc852814118e100ee1b6855d0d621b4c31b8213282e0fa426d83c5214a00ea237c36d0aba18dc35886cb283e2114014876f0bd608440c086d908de1dd43be81790d4d11bea0f94f10eea1df423745eb8aba1ac41b68637108a242c365876f0052507c8b48a1d0ba2094c23586390bd51dbe2ae86b11216084c65a8d488dff1b644bb46cb843a157231cc37b0c722e44ad68b788bd729145388a5f19d226c42f546b186da47a2237c46f17251a9e5b78b9316f627045ab943b1aee2d820bcc46d256605e231ccdc316a918de10b91e88b4f29b43ba8a6a8abb15742c8c0b506da15842becf5314d60dec5c5456186161d4441390c9025222848f4455d86160db4358836d120d069664a890108e6069477481a51b1237f2298d2d12ac20e82277c7310c6e1d5c4c68639007113a609f84e919a208c2274c7570fd911be3be8e570dfe2dec2248dd688bf52cc3b74435a01e2f92211d3ed19461b7c214886920ed102605a8bca807718d401d43d7a15a43021a9ccaf29e21962194c1f51f3502d632280b5005e00741b6846f108a47a41a9821a83ff22b4a2093d6816b0c2c322836d03fe02d419491e9219204ac1eb820f0ab90f5e86487eb0256049c8f4830b1ea2460ca1285ff0eaa0f5c59d4329816a07fc1b68329059a0e468f482152192083c3d9830b20f21b2c014916919a250945918b1b0eaa13a422f84ef173e0e9c3119096865302d40ff830b0c8a0db481b82cd861636320b3d1e90ac20e4205ac1ff0eaa0c2c322836d0c76397c39b822d0456059c8f490c90bfe049c0958887102602d43d686d708121a9c2d3817f0e020a5c4c3905b0375059e0ff836d06161d5431d8e5f045608b4422846f0c8a0ab40b38ec92191059e31d873706da254479b853102d604c421a827d0652271417380050f1202a417d85011a0e059c71b42ad86161cdc165857d2bc107fe1b682ad0bfe)))) (q (q (ReplayFast.packedGroup 6 0x66c1c3c24f04b6334a168cf271d42055468042bd8e621fac06b87be8263575c3e9927702624bb208ec02905421fac08e88cc85431cdc4a6944683ff58243da82d127a104c62f18ca081874bbc191801b00520e2c061802f003a00b406b8133045e46442aa88191199030e191831f00520e2c00d874d02f207fc06192d902623502061cba30e9a030c8b48da125de027c23380e5045e1a220ffc323057a5182061c02907be030a0bcc0290716464400d4115822a18aa0b4c0e522c5054e01480c391522d4a00dc0290036030c04583230856047606b80cb2b06234c18040c3803600b40a3801d010a009424380290716006c00e808501860c8c08e8555103210aa08ec01b003a021493880c3805a051c012801d0266121a00dc01b00e6030a00dc029071605e42e58169063a00a41c581790ebe1c2c12980c30752130c21c809f0752030c0b4817900520e2c3af811d1e560c8c18e8029098607fc21c8253098645f40148153003507fe6a9941101a21ed20a9c15301ca034c28687b501121c6a0bcc16901860ea40bc943f054205a41918179005213841c5417982d20474795832304a611ba0a9c4c325fa24ac266411d82d20c8c18e80c3075200a41c581530ebe047402f911703f246f208ec5cb0e16094c01481790986094c8be80290fb60f3c0ff857324461b749f9871d224e0e1c6ca811d0dea1afc901801a870f251458941ff80520f3c26187db04a645f40a381ff283e066c589807d128a43ec0ca8d9483ff051c261825322fa083c10a86dd00721c7497e91270035054e0b480c30752054c0ff82aba87e0a865da949c83ff130c21c415382d20c8c2ee81690646094c01480c30752130c23087db079e054c9018149019e50440ff8d9513b9054e3ed83cf02a507fe8128d9f1289066624b847d1a3505a60618e8302d105e61e78491150625d43788a8708921054347903a82d3030c0ff819902d2030c1d48029098610e4931876902f2027a0ccc16901860aa406186dd0752417c21c8ae1013d05a606181690332001c19582a9271e00a41888147079e1f6c0619223216e054c6b282a085531b7487c808705ea0aaa150c3cf0dba1c747d082f5077106965658b11169226dc47a8b4c82a7054ca904199818605a49c7819902d2030c85b81a5132e28e45048a3d147506960cc9169018605a485b908100520e2c82f8da104664bbc18f86dd244620fc17a8783055206943af944927e506960b480c320be06641d4802b25de2b5401482a0833305a45da80c282d306941d480290716030c0b484390bfa09a43144169805206641e641539b7605a40a98c8c8333069406183a9033207c68e0840c833306941d48ba303322b520d2c0c300e600a40cd80c300520e2c0d2895d03fe0cac6d084c3276e19cc0f841ff928e462a0f8c311028e001c014883f21f655ec90381f0834b00a41c581a50ebe0ea4061831f00e622bc0148d0f03fe19cc0cd87fb046607fc01492ef107e0e1c3ed83cf2af6282c4a2850303ca13145a74387a1f649a449587a6834b53d40d242a1957613720d2c4df0052066c1d48029071657b497784db1b4208cc18f883f21f618b42f98ee30f4e47b493484328337288c3bc8a4681870ea4014838b01860694150805f06460cc47a89171043607ec0cd87610e5a1eaa198c31d041e0cc43af950f18b50cc6a87855a8543030c1d481a500520e2c150957929e20cc4225876b0896257421c84e5037d0cc618f812f070e1f8a150d57900520e2c150832b06224edc0a3833124de257421c433185f611d2150c44b2af200a4af6812f08721fe43b5950f0466575c23a41a581860ea4014838b0662094c18e81a508c21d7c385809e834b030c1d483310646069493685ff054206fa0d2c3a901860cc41918253005206921c8c96b10790cc601481e306620e44003832b0622051c1e8857c87235424198824703c601c4014838b063e57b4230875f0e160e44b048c41046642bc2488975150e105423c4391848e01c40f185ff00520bec41f855c8663078ca84833083c74bbc87c80870722001c19580cf0bf2078a198c02905f60cc41958311276e051c23ac83f08ea27ea198c02905f657b41c588af08ea20fc1199609188242bc11a80e101a20804af5926d06621d7cae986d50d9e179c9754281953e3fa41408ff688eb290c5048a231476187c1719480866300a41c595ed05f61d8439685e1107e58241988233215e10ce26e87db17610e1e3af889283371d7c2a686f481870ea40cd8247018655e41c384750866131e00f862488eb00a41e6c95d07150e1e5d194f103fb55e4449419b81860ea40148d93033610e40fe805f22d507f656a84392af200a43fc800704660f3c41f82fb06561cd43998311098e1ae40a38d651aaa11d20d2d17d05f615cc0a381a4833700a41c5895d0752030c5d180c30333156431640c3875200a41c581fd0ebe0e1c0618253063a1c2c04f831d04a60c8c014838b0ebe06647959203268e051c0a4893b02321f6c00f8573019e066c82f80b91b2a2af44e489d30c12271a0ccc25322fa00a41e6905f09de0f3c0d29127053a11d4a0b81990036038c97e84cc89df00a4129917d034a0a4425ec3a1058e1ed21e6c25322fa0bec0d2c07d1166121a061c1fd070e00a425e8007018657f487c8087266a021406880cf003e) (ReplayFast.packedGroup 6 0xfcc7f587110256212c88f8825089e4e543318de9258e3e120e6d0f9200e05940ac8e391d4e4bbc89f90f71dd622443ab80d101a6040c7f59005039a400c80584551f6200148f441cd88e211742cb92bb201603d423a416782ce073425880cf086611e480381651c724bbc6c88eea8867059c0e684b1200a43e424681032aea36f47c290eb200247f426b879d104a10cc97784a52016400c1f993948867059c560894f086513160a2931b0aca39ec80144b182ce43e40e68dbd091a3e14043907b00a6013c8008e3902ca401c25290052016400c1f9960e839b059c01d817102c6073483d804f158210cc72241cd8076059c06781cd08662b042e792ee891b059c83a825288eb3fac6de8fb120121c44046847488f307344829006839b00ec0ab817102c63ae487b8e4482cf059c0e694b504a511d603482b10cbd07361c28167039a11e487594610866123423184910c8e52d43918087010a4cd40688021116a08bc51f823f08e91246759814d1c7d12363ee816688f346440b341799f1e05e40ac834d1d1908c67e581651c4507360b3866321f237447c884791fee0a1c1188fcf074a073481584a5266a4bbc2c58b16874b40c41d28159069a3af20e6d0f91ba243ac81781cd204d11e60b38103296a021a118c1eb01de08e4b1a41e384a6078a0b3c2310ebe11e40b3448b846e106c345812a88f343e47fd942325dd11d6711814d1d3108c6a7a816782ce094c2e7862b24f60c8c2069157268d059e87c84750ebe43ac2e785c525de021c042816701a2033c010801f116a08c40a28b1700360dac399831311e619746ca89cb132e1a444e644758ec21c8c3a8811d081a443489f862d01a617cc6c2446f9f1e059470e44639c3a053474644539f1a3ddc7c58da71d1a3e246598e8901e105e60bc8f8e889740c40b28e48886704742e38087010a1066067801f02851036206814d02b23912206cde702ca3ae21d2d03102de05940ac8d251c92581c75e427d9e4e091479042258b16051a044d2630ed210341c381f70412026413e871d0e2a0f7c36086f9011216a42e1862323021064256840f00be4e746a58421044a257c144c193039d089616b830d04ca43ec11290810232353c225843305110896186809904ca1cdc3ac803b08a60e946cd834903da08441448a410449114e3ac93e90f4e112c3ac803b051208442fa947d11450a2660582890fde215c2a193308897533c219c211090d106625092910046114a044c6f9061a0f7c04c841908560224081862b0962163c2ca873688571be44af81cf03b618aa20cd181190d10368ab92630ed2173c38e961d1dc60222204c5c31efe12b21e6c15902ba332a1d4d42b1ab90e1e2ff88fd18b24e72198c1bd273909f60fb827d25621bec368871685a346cc2ef92ae8543083450c4281a68e4bb20d2c4d720e208da0cdc057222a086a0bcc15902ca05bc7468e1d2c0e334a098c779144504b627a84d1114d04ae23984f0823b051c0a4801f19c1030e88b8c9680e3038403840bd98f233dc05e8cdb02ca320205eccf718c23192045cbb12aa501c60678300803700a41c5801b0e9a030c05e807115ee18cc0958281081101c60618029071602f4045801b023a01c4045874d063a04b402f83310436460c0fd82a0825b37ec398812a80e348c403892d9061e18441fd803900b204b208ec0290716006c08e863b0255047606180290716006c3a6832b0e6a1ccc308813107f6511c08e8466826304c405e80290716006c061800703c60cac1888147158605e40cd81a5052a0af62458a4b1a3e122468c41a5849a2a1c4ba807b0d521054698419baa120bea0bcc0290656001c56185ff061e1cd43a691c102f2069441f87e103360a56502904e8337346475981551e7505e68a088311a7504c605e80290716006c061800703c60cac93687db158605e409895d7049a066a098c32b0c224224098424d852a3e447fb824d1a490a561c38d0104aa3df2098c029000e1f6c19587330e6a078c3a6950905f604c4b0484630f7d05e601480070fb60cac39a874d238205e43e981a58f7e0b4c38d41798bfe0cac0f18d3b106204c641f855e82570c743a686f5054240649e280e50ff902f605e831d00520e2c00d874d02561ff407293c50d1104ae00d802907161d3405e831d203233f205ec0bd00520e2c061895c823b03943df40bd8186006c05e93350c220caa05ec0290716006c06181790502047430881a50186001c08e831102f21cd400d8029071618448448815028e0c3c140813102560a540148007211216a406e82fb057a20fc11780d1017a121c20c86a913a90a56014838b02f2417c00d874d01860a04098811d088604ac00383110e6a184484488151aca051c3b48029000e0af48448e15242e119c33d8023052a590c41f42bd879e1f842438b13150e28143508a76852b001c01482950fc2106464a8998852b0f3c07589a709190a063a6838d18aa1fe411782d301ca3aec9f3413182f2030c00d81310239069621c93cb285904c601480070fb616a418887350c22422440a81a5115204ae3998294823b0cac061c0290716006c18f83232bda030c977812b025e1d3408e82bd0e6e2534254813105a2027a098c0290e9a04ac93692ef023a07fc09887db079e0a02168c52f0ff90a06b0492ef00525424457828105a2)) (q (ReplayFast.packedGroup 6 0x3e721e3c7651d2d0f0646081610b0e3c5471043bf8eca38821d2d36b1c410e3678f8ce51182058487b8e20869f141c524434585c208341ba821f06274ee476f42ef8e9a1d4c2e842d38b56432a097c603025e36fa147c28f13ad0ac653888ed051f0ac41de828e856f43e441f428f851e30bc1a18c2300520adc609828f185e239c5ff852715660bbc4f8821d17c2028c61e812505a605dc0d587c710ae15243bb840f2b1630e2169c029056e304c1478c2f05a60c342e18c3d1e1a073c31583c10c321ddc4b68c8918710b4e01482b718260a3c61788e717fe0b4c5838c3d0e8a29c417789f1167a0c1c1db8375024a0d0c61188f502fa0c4c89c81591bed0d0e3699416862705f43e190cc851f0bbc1478ab2856f30f417789f1056e30f401482d3160e24ac4618c2327ca2ffa17bd4c900510bbe2ff8c3d24c60ada16dc38326950b4e61e83830eee30e44be83e907de0f1c17b83b8851f27c414780dd17c10a3e538820d187a00a43bb8c3911862ffc0518125051e24ac611428f899e4e845ff959910b21fc414782d723150ade3bb8c38856330e43bb8c3c850f0e1c173425780525332128c30d097908de2f295e484630fd426a87d7291e029a110c54d087d05ee0bd8c8e83d7420c0c641e98e12146a0e6cd49273906b693a827b06264fdc0e68531070606b4b2041cd8c761d54b1b831327ee0efc1c18f470e6e25544a441ad8c6a0e0caef88390c2d05e6757923f0b4a58520b8c029115200ec3ff8a2282cf00a4a6a4163842e4eca091c385003503f61db8c9881f31d34a43801b0ec503c64d68a7f035a2b9a077c6d90e2a143435f934f282e4c1a076c029071502a6a9d80a904b6092c7d440a99a020914673406985a60d3c15b83430c21012e077804b01f2058c07690f9015203f48138dd100d24bbc8178705024607347c881791f9e0a1c93384a5069a1e8c8158ebd10a203c416d812a824703b4191806981de03f481390f91ba2011c04680a90096058c076844b162e39241a681a7205e1c147e791ad00d20ac40e687990106094c81a84a505aa40ac3438f1081fb02a4077804b01f2058c07690f9049e091407e8167000a3f0c1188e231b5e069c12984a51f8a048c38884d7235a451409541679ed20d3423140fd809602a4122824f01de03e416b816301da43e497781230e220c8c6d38f8902e23da426b84a5069a3e2c229812b25a2212c33180fc82473e340028fc88153012c16b83eb02ce012c0778163024643e43828f2505ae43e452883eb115a417c054412385ae08441f583e1146503be02582d702c603b40b390eb01de1034128844b069a1c441088231048a07a2077c05320f6032cabc84a321d6012c0b180ed02ce03bc816902f205205641088eb7069a04347e482450cd23b4c53840efa1d6012c16b816301da059c09180ef0e2208440f4824f048a05c20f4c3bb14e903be875804b02c60cbc07690f91f2237440bc81eb047203bc1588220839b08e40e64179874a3f3a0b8c1791ed1048e19180ec8097058c19780ed0096048c0299579094641ec23880cb02060bbc7fa8ff31fee3fc41a28351069a059427b91171f5238b4334810d1dd600e42b281e9223a08fc1918f7c8247012c0b180ed02ce048c89e9181081a0d34118846f02e208da128d02d02ca390a0b8c171089508de81281651c7d05c6108823f0c8e35245354123809643e46db8fef05de3fd40b28e2d1dd63fcc91b8ff10b2e18aa025d0f921d6048c23884a5009646040028ff31b6e3fbc7fb8ff11f5203ec27b86690349012e09184a521d603b40b190f900963e447c68da71efa3e2c7c4913d09ae118c70e936b069a1e747b4911f0cd208da091d0eb21f2251c9778087010a3fcc6db8fef1c5a033c00f84d7029a4dac750879d028a4c6c88f85651aae3fc2025d0eb01da058c0b384a5009640bc81190291fe60844323913d1c86053475b834d1f9208fc3348a6b28c229c2025c4a508e243ac076816321f203ec025838d024644f46db8fef1fe2011432384d707e6095c20d86630cd220947d4879d069a4b440b891fc8247059ca96404ba04e40ac7fb8dd10e0a012c1f9913d011a392458b81a726d60d3412887991f9e048c3c0438d82c60e0c076416381da059c1c5816307d50bbe7fa81591d4107361228f9082e33a24452845282c744f4081907b003e058c20691dd0c55058e0768167227a0e2c8c0832b0e5e1cd4081907b00a6001c9bd802921f212941c686112c1a05340e68693245e0bbc133816314163e246e48fc30922069c11f8e011321058e0768167071600a489e937b2302001c19584a50c22040c83d8053071a58340a681cd21f2058c0b8960b1f163ad46e58fc51c02069c11f899c839b3af42e1811c82e30fcc0b186691ed236bcb078fc882c7058c12186471b4e118c0d38e0113e1058e6188775185d03b60b380ed007605c40b1841907da040c83d804f039a391220cc03b189a546a0e6c1cd094a43ac87c8ac11c7e000c7218e41240604746ca8565235a48746ab41cda5de021c0428419158103b687c8dbd01da073487590052002011c26b8433158238e49b5879d0f46447c412885108aa021c0428253019e040c00f95750989115623884a52016400c1f9848a8867401487c8dbd21d6400426b92ef009e11c4252907b2016400c068810309ee) (q (ReplayFast.packedGroup 6 0x36b4046856500120e647dc80cf019605940ac8e211d2e165c87b8fb5131a01ac1f883f880b303fc6728f1f002f0274225401199ca05bc78f40099e3e002467280170895002600883991f7203a406780ff1b5a3c7c0048fb309ae01640cf81a70346388477c83f50f4e3edc2e984f5051a4e6202cc0ff1b5a3ee40048fb309ae040c7d3839901d246b43d1885100b21482004c0091f6a040c7d3801107323ee406983fb0946557c233858f1f7e47dc388819c801303fc6d6808d1e3e040c7d380171f7600447dc80e9019602bc7d980530012133c2698fb707fa047cb1282370ba63be40d181c30192060c083810b11923a5c2cc8eee819313dc03587c10f7a1ee442880c90f9a329416e81e680133ee427b8f1f01fe36b400b8fbb00220e6406790a11096212488f883b0f364dac71080b1001211342b2856b078d02c607f8dad1e3e4dac71080e9019e029c058819f0346174c062c7a71df102be78f80ff1b5a0e647dc80e909ae011c850884b1092447c412879b262e0c242a080a71d2e14fc710819f273d005e0088fb901d2005c7da80af1b5a03140818fa71e3e04b47d984d7008e3efc388812b1096212488f883b0f36355c05885650f49067638d8166825b43ac062c03f002102c607480cf26d6029c6ad840c815f004407f803e813b161c8bd406787560f7477e83ed124500fe78f83c119c9005e00883991f724f2c2c18fb31f7e005c6d680ff020233946398fa724321c443ca80c511123edcafd86630d661ad432382110cf21dd40ec8f6714ee02bc143401781a600447df93cb1f66160c1cc8fb901d2135c00b8fa702063394033809d1f8200fcafd8fb710c21c1c835409d89f607a201fcfb31f72135c04e8011073203a48fb803f1bf23eda033cf1f10921e6c21983a4807f245408f401780223ee404e80d31f7e160c1cc82d70e22005c2528104802f4a043fe81670cee1c6a008cfbd03a63ed40088dad1e3e02340358fb909f20e6407481c9002e197c416803f19ca040c02c8fa6802f005c7dc84f90732024c67281031f4e0acc1578fb11f3a019c4258849223e20ec3618fb707ee134cae687d7097215c477c85d31d2e0e740ce409383923ee427c839901d2034c01f884b10de146428f84cf09a6135c7db8fb3260e174c3f4403f80ea0e647dc80cf0196447c0b788c102c20e347dd8e21021a1d942b287570b0234dc1f88b3b23d1005e7dc84f9073203a400b8fb707ee134c9e940179f82005c7d3810319ca3c7c03583991f72033c01f80b1113e212c423809310da1bb430788c102c215941df40b1802e3e9c78f81c9020633947dc84f9073203a406986e90dd606947d98093109621bc28c860d099e174c98340938732033c88f81b11ac2159474b8161077d00fe78f8fc1011a3ee41cc865f0e123efa00bc08d00d63ee41cc82b50e1a197c78f401183a63ed40358fbd07323ee40808fa71e3e00447db8093002e3f0415a870d0cbd005e7db8f1f02023e9c07f8ce500d63ee47de84f9073203a40968fb3007e133c05884e30a32005c42482b3055e20ec7d88f9d2b52145477c412d825a212441d8d58807f3edc0498f1f02023e9c0358fb9073200fc7ce82af0cbe01663888fbe807f01647db81011f4e03fc67283991f72032c20d803f052e07dc8eb939d070e3efc63987111486108481c403f99ca34cc01f8f6688373ee427c839901d21e3c3cb882910a2458428f86630e0e1ada0f7c6c31f8100460808fa71f7213e41cc841b1e3e03fc0358fb909f20e64074884b108e447c0f78083136a00444608ef9089a0f862b2957683df04041f041d39f7a074c0f78fb708a6339408183e19f4e0ad415783e11f81114e78f843302c23882225c16f1f7510ce78f8075019e112a0f7cfb909f2033c219884b10921e4c41d879b03de3e9c08081031b5a3c7c67284d326d63884225c16f11823eec2c5876483df0e647dc82b3056a0abc7d88fc11f3a07bc6d684d324ce3d9c0fb84551f66017c2258ce508a60e9478f4455a73246b42e985d5033e22ac77c445381a6032c1fd84a3007211a484986710221112e6718d4c83df3e747dc80ff19ca3c7c7df8b2702c223047b38e21052e07ba219c3991f7203a428c84d31b5a040420d8fa683a73ee47de84f90732002c6d680ff02023e9c20d8ce500ca3c7c7dc84f901d2211c4da816f11823be498e8fba80cf0e6420d8fb880173ee47de84f9073203a4069808d00163a5c03381d310ee1ebc42388750a32133c26b84d31f663edc2d285d30c1615942b48ebb1f75002e0058f1e88373b6c7df400b811a3ee47de84f908361594219881f0106002c2258fb709a612ea225c06519ca1e1c844443387323ee407480d3108e146426b84d31f663edc75d90891f76128c0b78ce488373ef40e4808d1f7213e41cc80e9083621dca4588470ba6146426784d30865106e1cc806519ca1e1c49c858b0c550e667dc83991f76124c7df440d9c420fd47db439988e23ee406980cb081a3efc24b848919ca3ecc08180ff00a60fec75d93cb1f4e36b478f84690aca162c2bf8fbd0e22072474b806708960acc15a82af1f623f047ce867123ee0e6469c841a88973ee427c808d01d21e2ca4584cf09a6174c219c5a51f6d106e15990e31f6110362388fb91ae23ed423995791f650fd60cf81a31df2043c9bf43e18d86) (ReplayFast.packedGroup 6 0x678f8001001233940058e97029a4434710400b9f7e002c0048ce5002a00447dc4015801233940008fbb02ca2244710401181f655dc2b281d7263a43ac16a8fb51f663ef405a84771aae447c4258edb113e14647d3870909a23f041ed8fb6801700246728001001638840b28fbb23b243ac7d98ef91c4204240d081c3011e45447de801108e212947dc8fbf1f6a02d407d806b00a636b40268015028a07747d8938721fe3e9c7ce963f256e1814314401588e206842b28d57105e447c3e8884b21ca3f32008c001010d002e0048ce500022242004c07502c205bc4608e211f76043401f8fbd0012002c2c58225028a55dc3c680e31df24674afd8fb31f6e175427f8fb88017002403a816f1f7600fc7de81611c4223047da80b50022002c00a90790a7e155c7d990f5008207747d88ef9011e072408680f300ca3c341928209002e449c70492b11b5a09fc15c81a322bd005e1f98041011e0724079806500ea3e9c1598efd105a1ea4410911f2a161074226844f0aca15b42b7814712f60cbc1c784ea802b077407080b51f7a07240798065064a067c7d88ef9011e17fc1f481bb22863e9c1ee90c48017004403a816f1f7600fc05a80091f7a07240b08e21118204340798065071a05143ab85650b02163400a8dad012a015469780951f6a0c948458d5323460a6c6bf8f9d1f4e3ecc87a800b0121005608681450b1a16043ab8ef91f7a03cc01e81a31df20c9400a80251f7d00568458b3b1afe102c7d982311f6d004603a816f1f7600fc05a80091f7a07240b08e211182043407980650002025c0eb92032aee2e342b280151b5a0234008819f27d2065495a85d307963e74a45860b057621c47e0884d0a1a3ee46b88fb709a6146200ac0970c3a06bc06383cb09821e0a008d5770b02480c0868075007a15943ab80971f6a0c94845805b1eca35fc8d18fb321ea09fc6f691c480130c2c004400ba23e4712004c00b1b5a01d40b78fbb007e3ef40e481611c42230408680f3071a437490195ed044a035477c85651f6a02d40d18d711df23ef40048fb300ba2d6c1f883fd089a3edc41585d5107612fa004cef91f6200f40468fbd00ca08c48e280091f6d002e399872f00ea05bc7dd803f1f7a07240b08e211182043407980650002015400581dd03ae3be418595ed044a004405c832118ee0c3421885570b7e170487a886a802302d47da8565011e3ec402a80950002067c0da8011040600e41f88d71089a447c41682b305823e9c7e092b905260fa417f40119f6a3e7487f8efb002a447c6b8844c8013447c77d882d1f3a0b040f74001819e00240008dad01fe002e185838c800300447de8f1f1f7213e41cc80e9011a005c28c8849108e21343cd87d100163f340538001008a00f40418f6719ca46047d382d90155002e0218e211e3e002c067819f0346031200bcfb909ae005c7d940439f7200447de8f1f09f20e640748043034e014c7d980172922029a00bc00b1f72034c26784d3260e3eda005c5d30016005c77c80471b5a068c78f40478022002439a85d3002e17c477c800b01963c7c0d08e2100aa132c5ad40178012002c0cf811b019e4812005cf1f002e36b47dc80111f7a13e4004839901d2033c0058fb1008e3a5c0298fb3029a38844608159020e3eea029c4d7292246b2005c0111f7a3ee400b8dad0012033c0058fcd07ba3e9c0818ce5118205bc08b81451f76162c0498fb4801700447de81c91f72023427c839901d21f343ea886d10a2183428c877109a63f047db86c30572002c43b806b1f69005e7dc80111f7a13e400480e9019e03fc0808ce51f4e3c7c03281c9002e011c7d883dd05663f343e6886d136a182c1f08ef8808f045c95e401781fe2302008c04700a63c7c00480cf01fe36b405780171f663ee407f8dad00a600240088f1f013a46b43cc87b900b2052c1cd94b31d2e330477c405982063e9c029800900223c7c399872f019e3ec41f683dd137211ec2558e97027226a2029c0171f6600240088f1f013a0e647dc80e9033e011c08180ff1f4e36b426b91ad0f3e1e8c3e888511abe3f040f58fb107ba079a00bc00900223c7c04e83991f7203a40298ce5020603fc7d38dad011a01647dd93cb094e3ed403584f7016203240838e21036e010c00b80a50f32019c43b8fb1056a06347e04107894e4bba064cf1f00a6339407f8dad00b23eec05884a727960024399872f07323efc3428997174e273434d816704d22742058c009019e067c057c1a3240e3be204ec1c7038a3ec40a58e9680b33c7c00880090e661cbc067815908f63a5a029c075008f004400487330e5e033c23d88c0802f0024399872f0e6a034413f8283015d004600b8f1f00223ed42c185971f76056474b401180223ecc07f8dad008e3ee426b85651aae20ac41d879b0161005e0088fb31f72339400b8fb51182161c7dd923700b236b200bc5830b2e2272008cfb9002213dc7da93cb0b2e02741b080171f620fec00483990196040c02984a307da260c3ed40af873e3e7204ecfb9002213dc7da859727963eec0578017913a3392008c0111f7643ac672809d1e3d004600b8011015f16a4004872f0e6a032c02980af0b460fec4c1898d21c502be004872f0e6a0d5408b85970b39005e78f8fb1002e339402980af21d63eea057c01719ca040c7d382b300b2))))) (q (q (q (ReplayFast.packedGroup 6 0x91a095c02d054d047e31f8ea8823700bc3a140138e02004a08bc6a1093d043610c8cdc821718ec2de4109918a041e44b806b871201aa07dc385296a03ce391801a81e3291c014813081df0e14874801a81d716e428040e9977600a44b740e184a60aa2064d62719dd031e21092e68093012453b40c585c20b8c51a40b9940628044fd85bb209902d616595df06160e0caf088d712a207d40a040b1900221e2057cd6713c502ae1678372814f428c9f78d12814b55ac32d409d847e312a049cda91b6208f462f4057843a015a048c0eb01262402026c9a1009a14b202bd25d01de18d436c80572c8e34f4366923f0df24ecc32c92b1259a0c0c1489181070e017c8ce809d12be498c18685f30bf602243109247213e47bc7878f0d24d246dc01d9487069607b47d18211051e291412e8090813b4ecc36c86350cb2017c3668291256255f4b2380cf05f2073c014819319b901de1e183ea80af015c915821701de555a02bc63500ee015cab94077ac8e1b64014871524ba170c2154057ac8e18d441c86d924da1dac2f980770bf619642a5808900ae3c34a7991ed0e39015e01486d90ed617cc936863500ee17ec32c909f032e43ec38e405580aa015c0034093851e297c2248a44812332f46538c511a1a068c026408f97320e82046c0a3019a06ac3e487f280cb04946664059abda062200bc0170e46106401d836d0052170c02c8327065a0c44394963d08ae233c07b8b5b0286085470483ee80b3005c39184190052170c02c836d011a58f4190806503a9023639184190052170c01d836d064a42343978733061e1ca4679845707263974259406580760db4086907923ba24b200bc03b06da0194842801701070cb4b1e8964802f0164046808f013a00ec052837515ea02445778e0510a6217c00b85a900ca020c1b687fb0126056c0ab80a7015658f41998249196d02ae11d91ca814f00ec1b691411b2e0f9a049c03b15de149402c86fd161e0db42bb85790c0e18242228af90c2217cc04940a5802e16a4048808d00b20274041808f00760db450c8a5f01b629e452c874b0a4a381497188530c0e182442f8a630af217cc2228611064e024e1928dff1631005e048808d00b200ec04e808f002e286452f8a7914b24b8c303860914c617cc313401780ca0db401d908500520274046837501264d2c7b1801716021a8c0e0409380b20234047809d00760dd457a809115de381442e87cb024a2bac032836d210a00a45ea808f007629fc72c8ae701e2028c0ab8d788107020c048c5fb00ca23bc01440838122055c0a8808d00b201940148093011e00ec04e8a1905622bd45878aef1c0a216442e887d0f9602941de8082814b29fc76f80f108462c0204ec03b111d024601d888f011a024c01d806500b200a41b6908511862bac5ed808f14320ac43a38af5161e2bbc29281251c0a214c42f85790aee0244303860915f217cc6ff813300b608ea049c08d00ca00ec1b6837905621d1c0148bdb118602341ba837900b229e4032836d007642140148a5f01b6023c52c8525024a38142d792e310a6181c304885f14c615e42f98445012237fc0999159009e12b2048cdef0cd23782047c08f06f20dd44d0408f807626b41c08992811b01941b6806ba0ea00a2032c05900760db420c90750ece22643b1874d0b521cb439c806506e20dd44ca8a29145e289c1b380911c0a11242928c7480cb00ec035808d00f60dec5688acf13522b7456b80651c0a112442c8853106a217c24e95c90aea10443038ad3247a2b32046ca0f132628545068a1b140e3814224812510a6217442f87cb2b9215d45f6860710462842035c03b0ffe2822032ca070d3a2b5a02cc06500d6016420c406b80ca17fc01d836d07d20fbc96d82c725da078407381010376019e17b81e110e50196069836d00d641d4043806b06da01941f480e50bfe1dac0699391011a00ec035836d0ec61d3403283e901ca1cbc03387b520a641d43918c7301220f4404f408d807601ac1b6876300ca0fa4072872f00ce1ed42ff876b064a456414c86572739019e035836d0ec61d3403283e900761c8c83a80e5011a023c11a8c73052a024403394f10579024601d894b1445023e1b69075225d02362ff862900d60db403283e901c6034c07280d92722256c180406b80760db420c83e907de4bb476e841925da186428785ff06da0fbc89a83e929ea034c01d806b0b921dac18683252c3658f414e8683095a48243ac86570185020e3bb801680d7034c1b694f525da143c30c85d123e601cc0b883ef29ea00f4043829f013e155c7fd406580760db483a802912ad01661b6803b00b201941e78e7707dd019602c85ff06da1d8c39787230ed64fdc03283c307de4bb45cc86210202064465040658bfe00ec1ea80e120da0b0a02cc5ff06da1d8c397872300b252841d1818b05850166391803b05020db4391907511321d9c2d4876305de11b402c806480cf24840cc9029090a347a032c36d07d200ec97689650bda181c09086f1150625d43ed852505a6151c04f405986da41d4977836d20ea3732029c21f000101364f1844913a1011e1b68767083101160fc942e8087094c18240418bfa17fc00c403f9a721efa01ec3ef19220fa200bcb0b06ea29d200ac0012bb6405a008ca5b06fe2bc2005c27d1e8900265ba869116e5) (ReplayFast.packedGroup 6 0x4c1fd93af061600a4060800f29e251140b5853d06b218cca889613070a22e495140c18b1600c405c813f01820fec234863306161cc41ac9579275e00a406f927b0c661cc406a818d025a3b64a96412dab06233206fd27b061600a48c2929b2a5903061fd93af061600a406c80df1afe017493d952c817300c4abc801307f64ebc1858029004200bc019813b0c7e080469781fb040a557c235926108d245dc8de91a52462039406980e30a7a035430084e7270a0be41b4836b0db60e142c5812d018220fc05c416b801e038c0a2413b805e0fec185813b08d2119c24a819c827700bc06980e30a12159c65886d52349004e009864302d609ec34c4013923a0fec9d780290276007cb0c81d1164a549479a800f0026469a0e8d619003e0fec31d863503a2131cb1492d8833b00cc010945b084a10fa0b5c021123a0fec185846908ce0c54115852b0b26509421f8385045206020b2cfab087904ee48e830b007235fc07ac05d116254b2018c0f5006e00d41858031080a008c878840719e211b40698087250247c43a884611336174207ac19d02760c2c07a80d308d2119c2bf858323ee00a41c28481254503d607a802900a205941e58511079204ec1c2802903021c6c9f9880e82cb067401480f50a7a119c234830b0c7629f207ac0f5266a118407a846701c604ec1c293af0ba2059423d87650a45059609d838501ea174423380d9266a11aca2293af061600a41b58359045625442a7816b06b650ac38d8501090d03d69d7830b033a162c2bf836b02ca11a407280f4833b04ec1c2802908c2061e12992ef2a590596185858b14fa19d4b1741419e4a0a1209dd3af0276021c069846908ce0504129822682830c2c92481e706c504ee01d8d0a81df04ec5cb40e18ef22c32065c77700dd03263bc806e814f032c06b830080df0384615948714ca03245d9896715f60dd40f48b8502ca2aac0538c2500de087c39a872f0e660c44187830d02b6574c59a83cf063a0eb40c388e91841029e07080fb185501be0b28aab15f629941ba81e9170a01bcb04917d277e0a9436e94ae80df299457d8c25043e0dd40f48b8500de2cd41e783ad0efe30a47e7869103d501be0b28aab14ca2bec1ba8c25043e056c0f48b8501c230ac0648bb312ce2f140ce8c21014e2fdc0778183028201bc138419d82ca2aac5328afb184a087c0708c2b01922ecc9269157042e0674606913d0272321474f82551d0d059657d8a6506ea07a45c280e1185607bc07d8c25043e05940f5c057184105ae0b58950822f083c1158273263d03863ad877b27f607ac6148c2104860e0caef82cb01c24d2c55540e184fe3d449ce821b03f61b4406e810a81930324615847100521df45c240c981f6299403d80c908e200a40f740c983e62aac08b8a65184a1a74238948715f6087c07080c883e707dc6108a65184a1a741068edf11021f9c0f98afb0076098c16f870e83e70dd4a3f4117984a07dc6108631022e07e4555411783e61b743718c29022e2f620fcc769184a07dc6108a650d3a07cc76f887f106e07e461486db17b2104c24e8449181a171431641f99dbe22043f3820d05c2005c13141f794ca01ec23886d31ede1c8c5328c250d3a11c4606835326a107ce2dd85b118561c8c60640a794ca07e40f981f7041a2aac5d9905f17b21c8c60680f9014e30920fcc1f3040607e420b8bd90b9e2f52101c1f314ca1a44a5b41f9a96207cc8ab8c0d0a4a080c2a1885910fa07e49a68c24840707cc8ab85af181907e63a682e883ef0f649fd8a65296214fc32281f91766105435481f713d22ecc03d91c108723e4c1298d3083f352c40fc840f082e2f6436d93d70b9e521c57d919109663094b139181247507e68ab8c0d0b9e464461286310d22250c32641f794ca105435481f728ea16a420a95e683ef1aa48c8927b184a2bec318821f06de193444087e700f609820f9c3d927f507bea588b8483d3299419781ef185644240f4821f184907be1978243184207ae02b910a83d30e24884815a83cf164c1ac41d98da23b7c14782e70dee0994a4c8718817f0c2c1c1875711963cc202ac055017d075e016803514d215ca0eac30d03fd06a60d48867215105be1e28bb882533454156410b8d9237cc36640d5917614acaaa86410c860c2c24a816b0dae04a476c810b01be032c06a80d721da22fc02892f306462e349244097aaba0f340b74095804a025404c809704d63c0c47b41d3885e10844c6845d0c66047c46841cf8ea614d20e3d4bd0dfa306a04ecb990745024e049809d1892092c6d1409d84aa02720e2cc69047e319a0e1d3470c4d05be64d816f1d09070634893ba836b414c9db891680ef240c03b41b3882e51d4264412f8ef22dd2037c06f025e247c107841e83631dd40f99058835f17ec2fe8c9681e70e14a1180f2834f06fc87c8486834b5824151405386ea014a0d1c21f02b506761208217056d03be2e680ee8333087c0b24197832e066478e824f1e45066611f82391e59065e78b8f13048a3c6a0c9c3852846171400d418d80be468a0c4c769036504be48f812e830717ec20f856282e301d4a3f41658d220b7c106831282b72f6c00041578a4e25ea0a8c723024503ee07d8d8282971dfc0844147870a158209ec13d0c6620e20a0c5c921a1023e9fb808e82630ffc110412d88e2)) (q (ReplayFast.packedGroup 6 0x31403780bf0122035c00b8029001e017c062807b019226ec0208ad3082a16dc09295e710b2217443e87b7295205d4547813920be1b5c5b884390b8a010c69640918b960242062c0b900de015ca5f80c500ae23ec06040d78052035603787791455031602b8029018301bc06494ac817f1de45be40b98eea01ba04fd62b0c7658e204cc057282e49b46b64097ac1258aa04ad0f91ff502063bc804080cb038c06983b880bf017c0408cf50052019407c80948103054402f406580ca015c0a9406580ca17f404b406581d203c434880170052003c318808101322e945ab8ae31152066454c90b700de49b45da89d300ca2eaa04cc0e901e21a4400b8029001e18c404087770ef2059c5a38acb043e026491388791102220c3f38274813303c40148081041a2a2485b8b4d176a49b40208065136d025e040876a812b2f043bc8b5081231d843b3874f02450206040809100522a5a048c77701031b440b3405f80be03a412b800f0486395a02fc0571c61017618c883280a329e41068c36809b1de452d4049982a04bc035828f0eea3052022c8eb076501065b5804916da011402682090082110a026c04916da01345678027114621ec02b8b6707be571c5b4404d80922db402286dd00ae2d9c19785e88093015c5b383df16d2289c34880450dba1c8c5b190b7028e2dbc5b28acf2c4e182410f81391fb64d1c74f404580ae539c5b68a8b16ce0f7c5b48a2716de005c348820d1dbe21e4440880111061f9c0228b49001e2b3c10f80fd0cde1d249de825f162a2d8c222848305ae0c3426181ff0b8a10e47fc4045802e015ca738b6d15162d9c1ef8b6922ae53142e78acf0c5605c4695403f8ef23012017c057001e00941c192a0804f00bc108803b007e1df43ba8026807f00bc01f8c471186003a01fc21100761dd4017877d2b3a1d7439e8b93059a1df4108803b0eea00bc3ae873d172600fc3ab8057001e0c2c016403fa54200be017877b042200ec3ba803f008a00bc3ab88dd0706577c16580290616532409e91a30a5640da022c02f07060fa446e83ef05e205bc3bd82110076012430c80450c550126a7c81b10eb900fea7c81cb0eb900be16d802f007e01162e1800e807f00bc02b875729ea2f5400c82cb017e00c629591a2805f0b6c01d821100ae06c43ae87392bbe0c2c1c195f90ae65592013c02716f500b626180c3292d009e39f85b30eb900966a48421004e0094217898d0eaa18cc016811f27663e0c94686571f0e04640888964805b1d549d98f830842009c012842f131a4a340e98633094200b40ef8e5e804f009c01786330eaa116433d8d1d2c8e25649d9402f8c661d5434093ab0ee608b422c86330d024fb43699647247e029401f83570b4900b608c811101ed009e9d9803b0c6656540028d17045a047c3aa86d32c8e352405280c7007e25e408c81111d62053c71e40138092031454a82e51405003e0078029290e205a007c0270026003c04f4027804e0e140148186804f003c009803b2122094c8f440138026003c01480450eaa009c016834d264d00b6319875506164a34864830b222e18dc01d855123122edc48e80512b060252013c0450eaa55e4007830b0076047c0139117009a0094192802f138a075c94d402780ba01144b4800f023e1d54009830b069a5654200802d0062009a016c045001e004c1a69595080200b40c287310eaa0c2c0c6832a80bb01144b48180809b405468b8483203a06141934045808a521c0c04045808a015c0f89579001e015c5d18892808b015c009830b21920d4488b8045285e0caa022c01321920d341a89487001e0c2c45d91172aee01349188603037a0112026d579112655dcabc9117005215342a98737244600c402e80192c26475c1478145012243ec026405d89da1afc45c403180be0112017d1171db21f8a013d11700524f0ca9687e3287a3b6437190ec8027009c185802d0026155c1954013805a009c009830b06560e142e8875706161f8c10e951c805b003c0fe402780260e1401480270eae1d5401692a3005e0aac2e8402f8f4255e404b402d8cae004c1919579017a004c1c280270eae4e0c2e84027861600bc32a8737005e00a402e80512af2004c0168385006204dc2e88a1d004d0176016802f0cae1954185832906d500c6109865500be0c2c213803106d64b1c06b89510de500c6109830b00a2254439b402f80be55e4007802f234604c4449402f86164a6c02f911702c900b602f830b005a46f4016800f005e017c08f821a805f00b4017830b041e3eac62d402f80be00bc28e8fab043500b6185802d109e4a32016c655001e5654116867f0cae00b404c809b01b2015c8e4402d8caa003c00983852af220e42e888928027003c01d95791f45003e06080b900620fec9d7830b0052003c00980511afe00e402e832a802700c41fd802906164ebc00980b9018200b406f8469001e0dac1b28675070a24940408dc12c8e4a6a040c3fb08d200a4254805d2a5900b600783fb275e0c2c014915b00be03d2007c3fb00264ebc1858029005a007c06a800f29e25114069853d06d60d9433a838502223cd421f84a92786020495440d580260fec9d7830b0052035406fc0e50a7a119459940d587f65494016830b08d218cc6c684c6818300c41fd93af06160304aa5816b0b265552060c7310062) (q (ReplayFast.packedGroup 6 0x66347805e80031dec00c8001004e1dd40398c348033123c000c02f0002007403186d30c6a058c06e801904264a840d683830d560f141f4402f805e018e00e806305b6009c03181631eb101e601a810d1ea1018e36880dd0032007403c802700ae3d4449589770112042c398872b23460b2c7ac401d8eea0072021c0e5011d00ee16f8ad8803b00749d982130086058cb23807900ae018c4878ec3003a058c46a80010a164ecc01d875b0ef61fdc55b93f9255627d4051812500a60c8c001401d8002515c013801d0dae1dd44f788f1004e005ca0b897705d6008a04cc6d1013224ac4618088803b000403c875b01820e2c06e88cf003200742b98f51064600bc36892631256230c04481af01f21cc43958d29081218ac8ee80bc8183037403c801d118640da00ec0191ea201e4399830f003a00bc07c892b011102ae31d84f2805f009c7674001804e238c3698079018e4b9c0b193b327da0d0c05596470086084c5ad802f012e25fc01c80c10076005c3ad810f091e235414480d702920004b1e81ed0eea092c35687f7156e27d40518c5081af01e49f686d30c76031c1a1810b25ce058c9d980ab2c8e010c10980390eb600ec0608b5b005e043c144848f11aa25fcac383231e5604b409780d7023d04be24788d521d6047a096c75b091e4ecc104816305ae0f9478681770ef61dd43fb8ab727f227d4092808c823f047c93e83ea823f591cad18179020a2602087c0972c8e1b4c063821305f60e2c5ad8039064e31cc087913f24d1030637b80c082370e0c01240b7a0de07d412c40338066007c01a84e880c701e402186df0bfa17dc2149077016e18a40678cd708bd00ee013803b040d010e10c93b28077015c44a40278086009c01d806281eb4a3c3c24027804e371c02140278086009c031d50906ed009e08d8027114621ec10880f50086018c31782092a120062031c06301ea1fda08dcbdf00c7018c3ad93310422009c451887b02360824031862f0efa03d4785411b808603d49c7801880c703d4031804305e60d7a08cc533004503d682f8043808603d412186450223577c1658f5104364e74083c1fb01f31b4406e892b0215010e0218ab6816b0e0c976892d1635010e07a8243004e228c42a887b0c8a1dd43bd89892bbe5784165810704123d440908edf187603743c28be7016a010c60240f7abbe0e0c18583e72bf215cc1b08903171903d6950807306ee009c451887b0efa4a841ef8775086d007603c85c90672060c00e891f04360062074c32f14ce2caa06fcc01043e296a060c6d30e29013e208805e8063030407a802314d6005c4de8b8b0052013c59c8c3701d227b40be85c300622c043a283b7060e0e544068811100a1f2407e833b111a0a3c09a8bfb08ba167c3038d8e80631d5c18595e10706577c1658ee71e0a58f4653803102ba41e473540c181ea005c0278b39137a2e2c607913101822c04af083830596037c07489ec81bf0484011819f02fa3b9c78381a929663c5483d8e6b02aa329a060c04f16720c1c61b83b701ea44c46078023002e31fc403852910ca27b40608cfa81270cbc00b81a3051d013e04989bd17160bdc06f804e812726f45c58c37181e06b4580877701ea30cc89892630da225dc2ff8bfb25c627b201bc0370235013e5e584c313da2f2c5578bdd00aa028c0278003024a3a0c5fd404f955e27b45ee80a300aa03d46b68bcb14d60c3407c9169206e0c8c08c804f01ee024c69e92d081ef35b4266811101c603da08cc30d0da240dc19180551ada2c8c78683470126426c38e4111899a1b146ae83e5075103e67418bca81ef1bbc78640f5986e24ac5ae40e98bfe58c49318c3281bf30dc3bc8b8b0eee0ef461940d58efe002600b800901aa130c5bb400996b203d406a8b7701d22dcca4380fb14522b440248009043e03dc546820d01be1f94442825f0cda1b44a1b40f781aa2ddc07a948715a228a407d8049043e03a45b98631001242dc0ad81232986230c4dc8041085a2fca06fc87b1dbe037c0244079801e01e207ad63b16f1037e1ef80de81e352d402440e980ae037e5bb80d58eee2dea047c279011d032e18582cb2bbe0e0c8c1942481931cc434640319b8e00c2055c6d30c6a02aa03cc77500f200a402b929e80f31df4064837700521d6c03c838b2a1219f203cc02900f2017c0648029008216d406586a50cf224dc78540cb8e761d0456e40c980523d6204bc6d3069e025a062c04b1e5d01be00b901504963432011c06f0192008c0658073170101be014806f2986008a05cc69500bd02ae08580ab04ee4aba037c0b900dd03062d494f480df008c2ff806f0eee498c613401b801e006a05fc51700bd024620a805e8087105c80684c8804703140218091004602fc1c4961d0b9a40dc3979488817f010c04894b5018a01bc05f80c10046024402180d5002e03245698b7f151e51e410f87490382111403a8d7c8183521c04840238122010c2e7961d0046030206bcee320f5008e06b80910086455c36e85cf08a218ac17a8d2b1e52008c84d40d7812252d402140918172298c04882d701ae2aa4170918b184d035e05c806f297e02e406483bd1705024605c80c9170602441de94d0812302e44f380c5183e010c0378aa90eee309c531820d01ba230c1ef8bd717ea0a3c05184170a6d010e01493fb0052) (ReplayFast.packedGroup 6 0x7b43498031244e22043fa87e710f2200400b803d0dca01fc09d801500e603e4335800101fa03640de810f00ea0b5c0da883d06463dc200ac0292bbe0b2cafc838304364e746a280150c861b3c3b4916d2bf501fe00b80310dce04f409b82e1037a033410f80c7025a35a4aef95e10706077c906901080e704fc07c87490211018e467843b0775010e1918d6e805f024c093401d835a07043b5802f0da600a403f88cf0086007404684c3024d00be01481c111dd007601888cf008602340178063003a070401e935f00e5023618681c10ed606440dd83a71aa61af413d904303ae008a039c5af02723bc420b816b00e607aa021c1ad03824634931876b0da600a4467807700864f4413d81830d7a067c06b807f1e560154018808d0412001c8b484410146083417640a399be036c111408d807a06b40e0918d24c60c34467802900860e8c9e8817704f6060c03f80ad0c0e02ec1f582d7011a07aa03fc1c10179010e01e81ad038246343b586d300520c3402188cf033e035c02a83e50c52230c30381f903e2039c082807f01da000c05181ef25c602ba076cb2302660e9c08986bd0045035e1868029038223bc81b40bd83e24be205dc10b028a4b8c06040ad838218a2051c10b0146061204cc0570061024e17680a303d5020e3bb812c80cf3ccc0aa8eaa807b020c01488fb0e26019c09095e107d600f40a9800727a20a4404c93f8807b020c01488fb0e2600f403380ad0b8606642d48093024257840a7811f003a18a40e086091e8606844314083805223ec3898067024202b42e180930692020c1f28d7527f102b63158093805223ec3898067024200f4af0814f004e06bc05685fd0c46024c1f593f900ae0ef421d8031028a13f40f78199268e083409c80bd230235ba049c713005223ec03380ad0c4604849fc81e101260eea056c02911f61c4c033926327f1024eaf0926507ca55c2033c093005223ec01e81212bc204940b880c7005e05943a2806701ae0c1c3bb816700ae00c410683df24c607b473781570381019e09080070052024c04c802911f600f40334093805223ec01e83bd00cf0494093403d8bfe18a40908ffb007a04041f580d301a217fc0dc8067024217fc0dc8ffb007a04041f583ef01fe53d416a8129015a034c0ed92db035a0d2c1a085e31192024c8fa85c30b06084201ec12129ea17fc0dc95091ff607d416a90f912ca00f42cd913b073a0d2cb0f403d824217fc0dc807329ea1c4c7fd81f500d600f42e190d525b6258ca8485ff091e5764367864301761ccc0cd82be807b4b6c2ff803d01da174430c816e83eb52ec38980732a120fac17e81210bfe06e40ed944d24da0b241628ffb1aaa53d41f492db197207f42e191f503ea088439586ce844304840dc81db07d651348fa81f50bc6355436787330656194c845819a83fb0b540ed80ed0ba216140f8836b062e07f201ec3ef0ed6040414f803c8423121c10882191985085634994230ea2085450a8b050d462bf210ac2150d2e1a4457f421582121a2c509420581720814084409d842a406a032c91300ca02720aec47102b9017e24d805e843311f402f421588fe017a108c49700bd081e242805e80f701ec02f42058d3a017a101c6a900bd08062db805e83ff112402f41fd8ba6435a011c5ef004507ee265802283f3185401141f58bca008a0f8c613004506460c8802283af14e401141c18be6008a064c0c90b4102d605a802881b3005c0e0406581b201920c9c75f0325060e2e4818281fb005c07e406d802e01b20e2c017193106f600b825e808703440214097812e142a095c01f025506c634b8344831f555c1684153823e053c1db810c81d722f424380eb02c20534641823f190903ae0e28255193d00ae95180eb0da2505c01540eb831e017c2078415178d00ae0158e83266100ae29f80230da200ac0c78645001e0504075865110f221fc859885b26a616a40d881ed2c4e2f5421c8fd3043e054a0d8c0230dee34f431d82e7096a58248f594010c0e50a42d2402b831e017c3228209254607c40eb83d32a12130c0de84390056003c07581b1079e409a0c7d2a311864cc40c785c30c96008c0a081f903e9054e6f8815283f31b4493681f7824a50320fad3310a4e2f5499881d103660f7c34881ec83e73b7c0f6418fa546063c0eb81f1841a05020c7c2090dba43b436e85c30c56114430d82f512b5024e0c78022800300040494031800200c2028c00100a1076600081d883df000465441c78002071a057c001015d07b6000828e83d7000421a41e980020a820f3c0010d3d077e000879083af0004a6741d3800212620e8c0012815072e0008af2837b000448d40db8002036a0d8c00119f106be0008952835300044c241a38002263a0cec001131506660008bee831b000460b418780022bd20c2c00115cd06060008bd082f300045f24171800226820b5c00113b1059e00089f282cb00044d2415d80021ad20a9c00115b5053e0008aee828f000453c414580022a8209fc001156904f60008ab88277000461f413780022fa2098c001168904be0008c1a825b0004587411f8002301a087c001168104360008b2c8217000453f40f980022c2a06bc0011365031e00089f681830004553408f8002297a044c0011431018e00089e2805f00044d640278002296200ec00113bd)))) (q (q (ReplayFast.packedGroup 6 0x4bc0e589110b5e2164429885d0fe220043db817504aa092c066833d018e0c1c0118130804b046c01440158006047c00a812f0b5e149401281cb038e051c000801d027a0b8404d8707007a244442c88530fe2217c2bb860725da18a405680c70bfa024c486828b02ee05f4132925302610056012802b0006026c0008707002a037409b8147025a07b410f801d027a0b8404b848f11aa0234063944d1a8d00ae04d801d0006047c01e80250052009c015803100a206cc06e8136804b026c1c195df005200740008707005a51340178025042606b4835957b1d5d00be00e80010e0e00b4a26809b2bc20484aef82090006047c014803101ba023401581b3026d00b604d83830006051c00b8001003a04f41708fec804f02dc9d9401d80021c1c8bf80dd013600a4000801d2bbe57841658209042e083c09080310d46009c00181a3026e06cc39285270a4a360409785a903e2032200ec01d004f000c08f401d8002037438381eb0002007410b80310d46082404d802900021c1c01e807303661ddc015401d8002020c0008777003a037408f813701364f0c01881df033a0004351802904fe00f4a848649004e031c401802b036613241ae820b10a6217439390b310121f2c65d86d7026201fc03690cd02fa176c2ec81ab072e12dc0e480a113fd00ae2938525023204ba013c71f0e420d7200ec0010e0e01cc04d40038eee0006001809b003a0ef400080290b86532402b9037061600ba000c01d0006026c01e8027005602641ef80010072018c047402b803a000c01380570062026c01e83bd0056042c044818703d2244442c887d0fe20762015c09b003a0ef402b8110804f026c0148057077a06bc013814f2bbe57841658079273a041c85d4027804e0f7c0004003813600a400e83bd06da0e0c019811f028a009c0a78057007a00c4106802b033204e4016810d00463cac261805503de010c001402d80ae00c444d880307be21ec0f9402b80ae00c40a7809b077a051408f802d005604340f68edf016203f2019c01d00660f7c02b8031013600f41c183bd03da01d40858089030e23fc76f4075877a00e40f68057006200f403a808f01823b7c43f885b01320374acc8417030101d601e809900c716bc1eb8cfa8073015c01881ed0c6204bc0f385af18ae130c09b4033813600a41c185c3005f018c315402b8b86015ca4b8bd5039e38ec330401d81ba4fe404d803d00560074488818c803b026c01c809d005a043c00e81ed027e042401e8179027600bc07c80fd1006123c3e2816711b601d2017c09b005e00a2015c01d03da026c01c809d021200a409d8853100200ac016810f01fa03e4017d5e107060b2ca648033026500ae42e87cb10a6217c859801d013600e404e8017027605e40c68ba900ea00ac9ff8cfb096a03e424786350da623542d68383005e371203ac1c1088d007604d8039013a005c014813b0146214c03a88010232063400e810f1136027a051d3f9013600a40518633007a06a42a48545081e51845d48839016d01d604d802900724fe4051809d02f204ec429885d2166217c3e5802b0bae12d49d98075031e06345d481ad19f603e204ed3c300e500e601c809b002a00c401e813b02f24fe401480a3002e13244298801013a04640c6801d021e226c07c80f70692032a04ec031007204fc084820d03a605e49fc809b007a005401480a30992216443e864f0e3e21743e5885310be04ec0158075031a2ea467d857701f204d40654075827e00f401694c9021e236c0b3402b827e00f4303860925da06340b3802b11b6043a01cc09b002a05e401e803127f200a409d950902ce028c2648853216601d4057818d08ba1d4c0d486d7013a02ac01c87030e0247e2057c60927fe176425a863b02fa05fc08740a38a4a149c08c818c813b0b2c04e409f823603e204ec30b01ea045c4bf409ba546015c018926307be026a04cc1c124c5017e0ff80b900bd01de03b82070432344203bc09d1a2d01968c0832a80bb16245e2402d804600ae032805d005600a402b8753061a15ec016405d80ca4a8c014845d00ee007401e8127061a52543a9891d0af6037431d81ad00aa024c84c80032c4201748378e5d018612ba032c065254600a42e187b101190196032802b80560262032c6d100ca1c64014891d0b8610ec3154065861a00a4368891d0df2462c4af80650512170c282405180a204f204dc5ff03da070404f809b0282149c318869103ee0d7204fc5fd03a1026e2fd93308047123c0114039ac121d4c31d809f0d9a1c0c38091fb0f7d008e93686d5004617fc9319509061a00e40c5809b05ee0054976863b23ea4354289944d27921b3a04dc5ff103500e62ff876b25da0e9c35d805d27ee008ca8492110bfe06e43dd92e90c5a034c8fa87b306f9008e2ff95090322028c02e802327ee0e9c19890428047064402e85ff01461cd418d802301361eec01c40a383ae07ec011408d802a087400a86350da629543b585fb0382333c0398015091e235401e9169005e000a03fc1c10ed501ce0b1801581ba07ac00a8dc700621a4c00a807300eb0704221407383da18c401e8ccd27f100568bf803103da01cc00a820d027e1b9c09e4073802e1a4c01881ed00e601d404181ed03620bb203ac631027e03e47d28ede80e7577c07b83830ae6407c8dc80b4802b) (ReplayFast.packedGroup 6 0x1cc04390cf00e9005e01880150036021c02d806100f20424019804100d601cc0048075002e02e410f85af206657ac7e5403380360184019803b875e2d0a019c031003601840378079006600ec06080bd1c5900ee00d808700c201bc03c80330182391471680b1018d00ce0438f09016d00c62fd80470c59007e05c8072803b1da4019401b803602d200bc0170dce1b94010916700e5005e3738779003a00c40598057007215ec020801b001e0cbc00f8003002e028405782010da200f401d9065012201fc0928e44802f15ec020832f0cc6087c00b808900f6080469680c919d5005e2bd8017008100c6007832f003e000c0848205017200c200ec779065e1b9c33186e50196042410f801d00f202e403381c5100621ec022850b046601dc7328edf00d9011633186e51f9e0114348807700a657ec91f401d82120cbc186804f0146087c33186e5003a1a44332807700a648fc00495fb02720cfa00ece9f02720072065c6e522cd03264978232818f015c2d7820100a62a9200bc07b002d007600a80088037006c00e40918122007205ac0b5003902ce059801c818b3cac00e40c3a76e0072042c08500390306191801c817f0084308840308b200e205ec041016227f2002ce171ad6381c00282451c0502ee3bb801281630b7c058405d83ba017403c4055815a01bc4b9818900a902c61718108814b01c4058402f81c201ca008c011005e2782041c0bb014a2ba200dc0830035024618f87e28113025c048809c804f12940444025804e009202ec02700b902ee01380e8800303ec00040b9804e03ba053c027014d02de92c8000816b03cc0004013804e004a059c193000102c601394e4815f009c29d40ad804e05a2038c02700e102ae0138250814b009c53340a3804e2f12050c0271409027e01389a6813b009c543409b804e2a0a04cc02726f1025e01389748127009ca79408f804e2daa046d423000102268438000810f173c00040858ebe0002041c74f0001020601389a88013009c0044041804e010203fc027132901e601383ce80ef009c5c44075804e2e3a039c02715b101be01382fa80db009c548406b804e2e5a034c0271725019e0138b1c80c35314000405f8002455c695405ba96a000202ad50f037e1dac059927680a7455c000405180021c8c078404f804e00840ea400d804e0032026c1090eee0062024c02701a9011e2e580008087464400040398036007200cc01d0032296c2bd85fb003600cea6080008033000401c8021006629b400c8a530a7e105c021803d0b5e011a021c001006629b401c80190042296c5298417007a52d453986311436010c510830728e2011e8ab8a608087009c0008043006629b401c80190042296c5298417007a52d4539863114360c3449e8bc50186325c3a783fb14c204e462b8ecb0cd23a72021c001004e008450d8039003200cc52d8a6d14a6105c01d830d178a3b1409c872314c100ee01383cf007500f60138003003e080421c803b852a409200cc0010072294c2d485c50b9e172c5308a5b009e238442c887d106a210c00c8a6d00ae1b4c31a8109017e136402f84b514e61b1c3a692e718aa360c92380a5234e01a200cc027146a006453983df029500ce0138033146900e600085fd29820004013803914b6008400e85fd0402048c001801f0b8a0a5482f876b0db6575c0098ff48073000400e857b0672048a018c07b1a49005e1008d20802300bc52d8027000200840178af1002e00c42b28041003a006ca5a81e50272004401c8337100a20743bf83e3180a0b5c16f8451154500e60138001003a006ca5a801112ea07547958e72806b0004370801d0036085c2e792588067015c0a54031804e0104026802700824f740138001003a0e1402085c500621de4013800100822bc48ab9191000630044058b2e806300042e281c103e2189a017c027010100b60258c8c80330064420402b8cce08fc98a888b02b900a6724825b18dd007e0148003079d00760009075003a009c0108003001e0a5400b807b003e2a1c1018d16803f000400e8021004e000c14a807b002e003c00f8057042e03ec17d8a7b22fa2a0c67f805305c200ea00ec01d004f01ac000401d8002008400e83cf20ea000a012c0010006173c1868021022a18b200ec01d0043521c000401d800233d400e8ac1023a05b4a91401dabda00742e7800f0bd9007600e817302be031200fd431000100760239006801f44bc00092fb001e00a400183cf0036094c0f192ef010a021c4a3857b0e9e008400f80d1019e08bc0ca832b0e6a0184133801d1b2a36cc4c880238096002a00ec975134e29ec092817a802b1c8c000400380021c8c000801d00060c340078029178a005409183b501f6005c0ad802319163434334804902722852011c20700cd0076000801d0e9e048cab892ef0002005c007801d0e9e048c3a6815b002a01dc037401d8002007401180f32ae1008e00083230ec500760008151211900560008151000233d4000830d064a55c402d8029001e075448e80150e9a11b423594f101ca038c01a87b524d2073414c8ee50ed500568f8870b0ffa51140718f791e79000e9778253000d0006000800325450006741800080071c4c000c09b000200740148003027a047c0a382e1002e005434b86a303da00c49f68137007a00940968027038e)) (q (ReplayFast.packedGroup 5 0x27c0908021002a00042ff809b00b21a5c0d34019801e001400a80b50016021400c8d2102c23d0200cc00b00963d0200bc02100b9004e0108079012600aa007c04d0efe003a008c0a30025003e0108011002e007c0078021000a04840378037228201c403c926f0032008c1818e01076205340b0802c80470084075812b0285006603890f90206460402a81b6801f008400f8079001e008c054400f804200140908019065609340618611001e02fc22d802680330084000917c802f000c00281210022013c010830d0146001c0068013810e02541c8400d804200340554011800a014c092877913e9002e01880410b5e0022002c0050eee009400c80110026002c002802100060c3402780a3002a021c01a8c1118622c0c34b8016804b0014008800b00260054010830d0146013c001808720be012401880190d46005c5848af115d216bc8824017806204e476b8e9f0b5e037a008c00b00b6000a005c01b000a004c0058015002216bc024401180625424008400b8026417c00a8035010e00040108079000a002c72290312bda085446c8050801700c404b809b013a441404140058212004c010801700520c3402780a300160eac1d0826f006602640128007000a0f7401f8e1f066a00ba019c029061a002c1d583a1009e042401c8032801700a4010804f0212002c01980ab007300340128006806720f4060883e8017013c18680210016024c886802ba12a001a005c0130742012c1378099001500a60108109002601e400f802b005243e40258e0b018206940cb402b8036008400f8079015a01c405380331e024dec89e9181059239247118e4b00563872019c0710036008400f8079002a021c0a4808a802f0054018802100e601ac0208039001204e403185af0066021c0e08079003e070c75c401380c200ec01980170ef2004a00bc06f002e008401d8003010e0054023403b8042018403c801f0075005e010801500c201bc00b80390002021c10a8057002a01140044061802e006c010806f002a021c02d80bb008e085402880578272014c2d78e352bda3a8a029c031011d014600a80510d161a5c52e40479c6e3ffcaf68ea502b23cb200bc01b006201bc00b8053008e010400485af00ae00640098001010e01a434b8ffe80af1ddc00b40478efe005a01fce951bc63a94060823f1d1500ee084806f0052012c70580c11e323c9c1278f448053093406080291c59007e01d801e802f008400b803301c2005c00a8039006200cc00a808700de042402780c5008a04e401e85af007d011600a826c807b3b5c75182451d3900ce01880150082002401080390002013c06281090b5e) (q (ReplayFast.packedGroup 2 0x192001c01b010e006c021805f0c550006002812100420004052804d004201e40278017002601f2000c00f000a014c092802102420004001830d009e001c051800d0022020403f8015010e0024005813900790046026800502420004003830d001a000c0278021002100060268019000a008400f8053024a) (ReplayFast.packedGroup 0 0x400d801d011a1c743978003227a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34808 : (runProg 6 (evenMask 217) (s34808,get4 s34808 0) p34808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h94 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7733,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5782 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),(R Z7068 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3783,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,(R Z5221 u127 127),Z1077,Z1077⟩,⟨Z1826,(R Z6749 u80 80),Z1826,Z1826⟩,⟨(R Z2661 u116 116),(R Z7198 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4252 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),Z5497,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u7 Z1993 7),Z6830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),Z7329,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z620,(R Z4708 u127 127),Z620,Z620⟩,⟨(R u12 Z1414 12),Z5629,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2219,Z6920,Z2219,Z2219⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3632,Z7769,(R u65 Z22 65)⟩,⟨Z938,(R (R Z5114 u84 84) u127 127),Z938,Z938⟩,⟨Z1741,(R Z5827 u127 127),Z1741,Z1741⟩,⟨(R Z2453 u127 127),Z7097,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨Z1846,Z6765,Z1846,Z1846⟩,⟨Z2678,Z7239,Z2678,Z2678⟩⟩,⟨⟨Z440,Z4422,Z440,Z440⟩,⟨(R u90 Z1322 90),(R Z5520 u127 127),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2056 u48 48),Z6852,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2940 57),(R Z7414 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,(R Z4919 u84 84),Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z5658,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2238,(R (R Z6944 u80 80) u116 116),Z2238,Z2238⟩,⟨Z3378,Z7572,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7813 u116 116),(R u1 Z39 1)⟩,⟨Z975,(R Z5133 u84 84),Z975,Z975⟩,⟨Z1763,Z6713,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7138,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4103,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5422,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1899,(R Z6785 u80 80),Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z7266,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z538,Z4496,Z538,Z538⟩,⟨Z1368,Z5584,Z1368,Z1368⟩,⟨Z2151,(R Z6874 u104 104),Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z7457 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,(R Z4990 u127 127),Z705,Z705⟩,⟨Z1581,(R Z5701 u127 127),Z1581,Z1581⟩,⟨Z2271,Z6995,Z2271,Z2271⟩,⟨Z3449,Z7596,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨Z994,(R (R Z5164 u84 84) u127 127),Z994,Z994⟩,⟨Z1803,Z6731,Z1803,Z1803⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7166 u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4160 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,Z5452,Z1195,Z1195⟩,⟨Z1957,Z6806,Z1957,Z1957⟩,⟨(R u126 Z2816 126),(R Z7296 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4631,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1388,(R Z5607 u127 127),Z1388,Z1388⟩,⟨(R Z2187 u122 122),Z6895,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7488 u80 80) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5020 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1626 64),Z5745,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2332,Z7040,Z2332,Z2332⟩,⟨Z3506,(R Z7641 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7738,(R u1 Z7 1)⟩,⟨Z864,(R Z5090 u84 84),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,(R Z7072 u80 80),Z2413,Z2413⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3799,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5235,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1830,Z6753,Z1830,Z1830⟩,⟨Z2665,Z7203,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z4348,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5502 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2016 71),Z6839,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2884,(R Z7360 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z626,(R Z4728 u127 127),Z626,Z626⟩,⟨(R u90 Z1433 90),Z5640,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2223,(R Z6927 u104 104),Z2223,Z2223⟩,⟨Z3326,Z7531,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7777 u104 104),(R u65 Z26 65)⟩,⟨Z943,(R Z5118 u84 84),Z943,Z943⟩,⟨Z1750,(R Z5836 u127 127),Z1750,Z1750⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z7112,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6770,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2682,Z7249,Z2682,Z2682⟩⟩,⟨⟨(R u90 Z476 90),Z4451,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5540,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u57 Z2095 57),Z6857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7438 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4953,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5670,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2242,(R Z6957 u116 116),Z2242,Z2242⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7834 u104 104),(R u1 Z44 1)⟩,⟨Z979,(R Z5138 u84 84),Z979,Z979⟩,⟨Z1773,Z6717,Z1773,Z1773⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7143 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4118 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5429,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u117 Z1911 117),(R Z6790 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7273 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4510 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1373,Z5588,Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6883 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7462 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4994,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z5711,Z1590,Z1590⟩,⟨(R u112 Z2279 112),Z7001,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3456,(R Z7600 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5180 u84 84),Z1044,Z1044⟩,⟨Z1814,Z6735,Z1814,Z1814⟩,⟨Z2623,Z7175,Z2623,Z2623⟩⟩,⟨⟨Z334,(R Z4177 u84 84),Z334,Z334⟩,⟨Z1205,(R Z5463 u127 127),Z1205,Z1205⟩,⟨(R Z1972 u104 104),Z6811,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2832,(R (R Z7302 u80 80) u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u12 Z561 12),Z4676,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1392,Z5612,Z1392,Z1392⟩,⟨Z2196,(R Z6899 u116 116),Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7492,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z811,(R Z5035 u127 127),Z811,Z811⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5752 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2342 u125 125),Z7046,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,(R Z7658 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R Z7746 u116 116),(R u1 Z14 1)⟩,⟨Z897,(R Z5094 u84 84),Z897,Z897⟩,⟨Z1723,(R Z5806 u127 127),Z1723,Z1723⟩,⟨Z2427,(R Z7076 u80 80),Z2427,Z2427⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5244,Z1103,Z1103⟩,⟨Z1834,Z6757,Z1834,Z1834⟩,⟨Z2670,(R Z7213 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z421 65),Z4364,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5509,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2022 71),(R Z6843 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2897,(R Z7368 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z635,(R Z4904 u84 84),Z635,Z635⟩,⟨Z1461,Z5645,Z1461,Z1461⟩,⟨Z2228,(R Z6934 u80 80),Z2228,Z2228⟩,⟨Z3352,(R Z7537 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7792 u116 116),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5124 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1755,(R Z5856 u127 127),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7122,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5302 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6774 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2686,(R Z7255 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u90 Z486 90),(R Z4466 u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1346,Z5557,Z1346,Z1346⟩,⟨(R u121 Z2119 121),(R Z6861 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z7445 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z685,Z4966,Z685,Z685⟩,⟨Z1560,Z5685,Z1560,Z1560⟩,⟨(R u12 Z2251 12),(R Z6969 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3425,Z7588,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,(R Z5146 u84 84),Z984,Z984⟩,⟨Z1789,Z6721,Z1789,Z1789⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7147 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4136 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5434,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,Z6796,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7278 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u12 Z549 12),Z4582,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1377,Z5593,Z1377,Z1377⟩,⟨Z2171,Z6887,Z2171,Z2171⟩,⟨(R u121 Z3048 121),(R Z7468 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),Z5000,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u127 127),Z5723,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2292 u76 76),(R Z7007 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3472,Z7608,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5185 u84 84),Z1054,Z1054⟩,⟨Z1818,Z6740,Z1818,Z1818⟩,⟨Z2651,(R Z7186 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5472 u127 127),Z1222,Z1222⟩,⟨(R Z1976 u104 104),Z6817,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2849 u53 53),Z7308,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u12 Z565 12),Z4688,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1400 12),Z5617,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2207,Z6904,Z2207,Z2207⟩,⟨Z3231,(R Z7499 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z825 1),Z5049,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R Z5760 u127 127),Z1659,Z1659⟩,⟨(R Z2347 u125 125),Z7054,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,Z7698,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R Z7754 u104 104),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R Z5100 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1734,(R Z5815 u127 127),Z1734,Z1734⟩,⟨(R u112 Z2432 112),Z7083,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5257 u127 127),Z1109,Z1109⟩,⟨Z1838,Z6761,Z1838,Z1838⟩,⟨Z2674,Z7218,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z428 65),Z4392,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5515,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2052 u48 48),Z6848,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7402 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z649,(R Z4910 u84 84),Z649,Z649⟩,⟨Z1484,(R Z5652 u127 127),Z1484,Z1484⟩,⟨Z2234,(R Z6939 u80 80),Z2234,Z2234⟩,⟨Z3372,(R Z7562 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7799,(R u65 Z34 65)⟩,⟨Z971,(R Z5128 u84 84),Z971,Z971⟩,⟨Z1759,Z5866,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z7128,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z295,(R Z4052 u84 84),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5312 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1893,(R Z6781 u80 80),Z1893,Z1893⟩,⟨(R u117 Z2748 117),Z7261,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u12 Z503 12),Z4477,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1363,Z5575,Z1363,Z1363⟩,⟨(R u121 Z2126 121),(R Z6867 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R (R Z7451 u80 80) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4982,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1574,Z5696,Z1574,Z1574⟩,⟨(R u12 Z2258 12),Z6986,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3441,(R Z7592 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R Z5155 u84 84),Z988,Z988⟩,⟨Z1794,Z6725,Z1794,Z1794⟩,⟨(R (R Z2607 u116 116) u122 122),Z7154,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4144 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,Z5440,Z1184,Z1184⟩,⟨(R (R Z1945 u46 46) u54 54),Z6802,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R Z7290 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4604,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1384,Z5599,Z1384,Z1384⟩,⟨Z2180,Z6891,Z2180,Z2180⟩,⟨(R Z3069 u127 127),(R (R Z7477 u80 80) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z745 71),Z5010,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R Z5731 u127 127),Z1606,Z1606⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7032 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R Z7628 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3775,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u117 Z1064 117),(R (R Z5192 u84 84) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1822,Z6744,Z1822,Z1822⟩,⟨Z2657,(R Z7193 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4235,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),Z5486,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1986 7),Z6822,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2854 117),Z7322,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z602,Z4702,Z602,Z602⟩,⟨(R u12 Z1404 12),Z5623,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2213,Z6913,Z2213,Z2213⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7510 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5060 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),Z5776,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2384 126),Z7060,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z7705,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7734,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5072 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),(R Z7069 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3784,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,Z5222,Z1079,Z1079⟩,⟨Z1827,Z6750,Z1827,Z1827⟩,⟨(R Z2662 u116 116),(R Z7199 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4316,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u84 84),(R Z5498 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u7 Z1995 7),Z6832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2864 117),(R Z7341 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,⟨(R u90 Z1421 90),Z5630,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2220,Z6923,Z2220,Z2220⟩,⟨Z3318,(R Z7520 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7771 u104 104),(R u65 Z23 65)⟩,⟨Z940,(R Z5115 u84 84),Z940,Z940⟩,⟨Z1743,Z5830,Z1743,Z1743⟩,⟨(R u112 Z2481 112),Z7098,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5276 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1848,Z6766,Z1848,Z1848⟩,⟨Z2679,Z7244,Z2679,Z2679⟩⟩,⟨⟨(R u12 Z444 12),Z4423,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u90 Z1328 90),Z5530,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2083,Z6853,Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R (R Z7421 u80 80) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,Z4925,Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),Z5661,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2239,Z6946,Z2239,Z2239⟩,⟨Z3380,Z7575,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z7823 u104 104),(R u1 Z40 1)⟩,⟨Z976,(R Z5135 u84 84),Z976,Z976⟩,⟨Z1764,Z6714,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7140 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4113,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5425,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1900 117),(R Z6786 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),(R Z7267 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4502,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1369,(R Z5585 u127 127),Z1369,Z1369⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6875 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7458 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4991,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,Z5705,Z1582,Z1582⟩,⟨(R u112 Z2273 112),(R Z6996 u104 104),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3451,Z7597,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z996,(R Z5170 u84 84),Z996,Z996⟩,⟨Z1805,Z6732,Z1805,Z1805⟩,⟨Z2613,(R Z7168 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),(R Z4166 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R Z5453 u127 127),Z1197,Z1197⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R Z7298 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z558 12),Z4642,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1389,Z5608,Z1389,Z1389⟩,⟨(R Z2188 u122 122),(R Z6896 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7489,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z754 u80 80),Z5027,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1627 u30 30),(R Z5746 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2334,Z7042,Z2334,Z2334⟩,⟨Z3508,Z7643,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R Z7739 u116 116),(R u1 Z11 1)⟩,⟨Z868,(R Z5091 u84 84),Z868,Z868⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2423 u48 48),(R Z7073 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),Z5237,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1831,Z6754,Z1831,Z1831⟩,⟨Z2667,Z7204,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),Z4352,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5506,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2018 71),Z6840,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z7363,Z2885,Z2885⟩⟩,⟨⟨Z628,(R Z4729 u127 127),Z628,Z628⟩,⟨(R (R Z1445 u76 76) u84 84),Z5641,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2224,Z6928,Z2224,Z2224⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7780 u116 116),(R u65 Z27 65)⟩,⟨Z958,(R Z5119 u84 84),Z958,Z958⟩,⟨Z1752,(R Z5837 u127 127),Z1752,Z1752⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z7113 u104 104),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z271,Z3863,Z271,Z271⟩,⟨(R Z1128 u94 94),(R Z5291 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1866 u104 104),Z6771,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2683,Z7250,Z2683,Z2683⟩⟩,⟨⟨(R u90 Z483 90),Z4452,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5541 u127 127),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R Z6858 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),(R (R Z7439 u80 80) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4954,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5671 u127 127),Z1553,Z1553⟩,⟨Z2244,Z6960,Z2244,Z2244⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7844 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z980,(R Z5142 u84 84),Z980,Z980⟩,⟨Z1782,Z6718,Z1782,Z1782⟩,⟨(R (R Z2582 u54 54) u58 58),Z7144,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4120 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5431,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u117 Z1914 117),(R (R Z6791 u80 80) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7274,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z545,Z4546,Z545,Z545⟩,⟨Z1374,Z5589,Z1374,Z1374⟩,⟨(R (R Z2162 u46 46) u58 58),Z6884,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z7463 u80 80) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4996,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z5714,Z1591,Z1591⟩,⟨(R u112 Z2280 112),Z7002,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5181 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1815,Z6737,Z1815,Z1815⟩,⟨Z2632,Z7178,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),(R Z4178 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1207,Z5464,Z1207,Z1207⟩,⟨(R Z1973 u104 104),Z6814,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2834,(R Z7303 u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u12 Z562 12),Z4682,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1393,Z5614,Z1393,Z1393⟩,⟨Z2198,Z6900,Z2198,Z2198⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7494,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5044,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5755,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2344 u125 125),(R Z7048 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3524,Z7688,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R Z7749 u104 104),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R Z5096 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1724,Z5809,Z1724,Z1724⟩,⟨(R u112 Z2428 112),(R (R Z7077 u80 80) u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨Z1835,Z6758,Z1835,Z1835⟩,⟨Z2671,Z7215,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z422 65),(R Z4366 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5510,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z6844,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,(R Z7398 u80 80),Z2908,Z2908⟩⟩,⟨⟨Z637,(R Z4906 u84 84),Z637,Z637⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5646 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2230,(R Z6935 u80 80),Z2230,Z2230⟩,⟨Z3353,(R Z7544 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7793,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5125 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1756,Z5860,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z7123 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R u7 Z1137 7),Z5305,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6776,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2689,Z7257,Z2689,Z2689⟩⟩,⟨⟨(R Z488 u76 76),(R Z4468 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1349,(R Z5558 u127 127),Z1349,Z1349⟩,⟨(R u121 Z2121 121),Z6863,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),(R Z7446 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z687,Z4977,Z687,Z687⟩,⟨Z1563,(R Z5686 u127 127),Z1563,Z1563⟩,⟨(R u12 Z2252 12),Z6973,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3427,Z7589,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R (R Z5147 u84 84) u127 127),Z985,Z985⟩,⟨Z1790,Z6722,Z1790,Z1790⟩,⟨Z2593,Z7148,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z322 71),(R Z4140 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5435,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,Z6797,Z1928,Z1928⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7281 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4584,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1378,Z5595,Z1378,Z1378⟩,⟨Z2173,Z6888,Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R (R Z7469 u80 80) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5001 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u127 127),(R Z5724 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2295,Z7009,Z2295,Z2295⟩,⟨Z3473,(R Z7610 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5186 u84 84) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1819,Z6741,Z1819,Z1819⟩,⟨Z2652,(R Z7189 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z5476,Z1223,Z1223⟩,⟨Z1977,Z6818,Z1977,Z1977⟩,⟨Z2850,Z7311,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z566 12),(R Z4690 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1401,Z5619,Z1401,Z1401⟩,⟨Z2209,Z6909,Z2209,Z2209⟩,⟨(R Z3237 u61 61),Z7500,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z827 1),Z5054,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),Z5765,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7055,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3533,(R Z7700 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R (R Z7761 u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5101 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1735,(R Z5816 u127 127),Z1735,Z1735⟩,⟨(R u112 Z2434 112),Z7084,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z1839,(R Z6762 u116 116),Z1839,Z1839⟩,⟨Z2675,Z7220,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z430 65),Z4400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5516,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z6849,Z2053,Z2053⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7409 u80 80) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z650,(R Z4912 u84 84),Z650,Z650⟩,⟨Z1485,Z5653,Z1485,Z1485⟩,⟨Z2235,(R Z6940 u80 80),Z2235,Z2235⟩,⟨Z3373,(R Z7566 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7801 u116 116),Z35⟩,⟨Z972,(R Z5129 u84 84),Z972,Z972⟩,⟨Z1760,(R Z5867 u127 127),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7133,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨(R u7 Z1145 7),Z5419,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1894 u53 53),(R Z6782 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2752 117),Z7262,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z519,Z4478,Z519,Z519⟩,⟨Z1364,(R Z5576 u127 127),Z1364,Z1364⟩,⟨(R u121 Z2128 121),(R Z6869 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R Z7453 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4983,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1578,(R Z5697 u127 127),Z1578,Z1578⟩,⟨(R u12 Z2262 12),(R Z6990 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3443,Z7593,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R (R Z5156 u84 84) u127 127),Z989,Z989⟩,⟨Z1797,(R Z6726 u104 104),Z1797,Z1797⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7156 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4146 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,Z5441,Z1189,Z1189⟩,⟨(R (R Z1949 u46 46) u54 54),Z6803,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R Z7293 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z554 12),Z4614,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1385,Z5602,Z1385,Z1385⟩,⟨(R Z2183 u122 122),Z6892,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3071,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z746 71),(R Z5011 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1611,Z5740,Z1611,Z1611⟩,⟨(R (R Z2320 u46 46) u61 61),Z7037,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7630 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3776,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u117 Z1067 117),Z5208,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1823,Z6745,Z1823,Z1823⟩,⟨Z2658,(R Z7194 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z4246,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1230 u84 84),(R Z5487 u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u7 Z1987 7),Z6823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2855 117),Z7323,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z605,Z4703,Z605,Z605⟩,⟨(R u12 Z1411 12),(R Z5624 u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2214,(R Z6915 u116 116),Z2214,Z2214⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7512,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5061 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7061,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3547,Z7708,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7736 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5088 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5787 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),(R Z7070 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3786,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨Z1828,Z6751,Z1828,Z1828⟩,⟨(R Z2663 u116 116),(R (R Z7200 u80 80) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4322,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z6835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),Z7358,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z623,Z4724,Z623,Z623⟩,⟨(R u90 Z1424 90),(R Z5631 u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2221,Z6924,Z2221,Z2221⟩,⟨Z3319,Z7522,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,Z7772,(R u65 Z24 65)⟩,⟨Z941,(R Z5116 u84 84),Z941,Z941⟩,⟨Z1744,(R Z5831 u127 127),Z1744,Z1744⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z7105 u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R Z1124 u94 94),Z5282,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1853,Z6767,Z1853,Z1853⟩,⟨Z2680,(R Z7246 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u12 Z453 12),Z4440,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5531 u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R Z6854 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),(R (R Z7429 u80 80) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5662 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2240,Z6947,Z2240,Z2240⟩,⟨Z3382,(R Z7576 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R (R Z7825 u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z977,(R Z5136 u84 84),Z977,Z977⟩,⟨Z1765,Z6715,Z1765,Z1765⟩,⟨Z2560,Z7141,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5426,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1903 117),(R (R Z6788 u80 80) u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),Z7268,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z541 u76 76),Z4506,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1370,(R Z5586 u127 127),Z1370,Z1370⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6876 u104 104) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R (R Z7459 u80 80) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4992,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5706 u127 127),Z1584,Z1584⟩,⟨(R u112 Z2274 112),Z6998,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3452,Z7598,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5171 u84 84) u127 127),Z1023,Z1023⟩,⟨Z1808,(R Z6733 u80 80),Z1808,Z1808⟩,⟨Z2619,(R Z7173 u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z332 71),(R Z4168 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,Z5461,Z1200,Z1200⟩,⟨Z1969,Z6808,Z1969,Z1969⟩,⟨Z2825,(R Z7299 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z559 12),Z4644,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1390,Z5609,Z1390,Z1390⟩,⟨Z2189,Z6897,Z2189,Z2189⟩,⟨(R (R Z3120 u122 122) u128 128),Z7490,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z770 12),Z5033,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1637,Z5750,Z1637,Z1637⟩,⟨Z2336,Z7043,Z2336,Z2336⟩,⟨Z3509,(R Z7650 u116 116),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7742,(R u1 Z12 1)⟩,⟨Z877,(R Z5092 u84 84),Z877,Z877⟩,⟨Z1706,(R Z5795 u127 127),Z1706,Z1706⟩,⟨(R Z2425 u48 48),(R Z7074 u80 80),(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5238,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1832,Z6755,Z1832,Z1832⟩,⟨Z2668,Z7206,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),Z4358,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5507 u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2019 71),Z6841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7366,Z2888,Z2888⟩⟩,⟨⟨Z631,(R Z4730 u127 127),Z631,Z631⟩,⟨Z1447,(R Z5642 u127 127),Z1447,Z1447⟩,⟨Z2225,(R Z6932 u80 80),Z2225,Z2225⟩,⟨Z3337,(R Z7534 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7787 u104 104),(R u65 Z28 65)⟩,⟨Z961,(R Z5121 u84 84),Z961,Z961⟩,⟨Z1753,Z5854,Z1753,Z1753⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z7119,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1129,Z5300,Z1129,Z1129⟩,⟨(R (R Z1867 u104 104) u116 116),Z6772,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2684,Z7253,Z2684,Z2684⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5549,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z6859,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R (R Z7442 u80 80) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4964,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,Z5678,Z1554,Z1554⟩,⟨Z2245,Z6961,Z2245,Z2245⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R Z7849 u116 116),(R u65 Z62 65)⟩,⟨Z982,(R Z5143 u84 84),Z982,Z982⟩,⟨Z1787,Z6719,Z1787,Z1787⟩,⟨(R Z2584 u58 58),Z7145,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4124 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5432,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1919,Z6793,Z1919,Z1919⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7276 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4550 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1375,Z5590,Z1375,Z1375⟩,⟨Z2164,Z6885,Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R Z7464 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4997,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,Z5715,Z1600,Z1600⟩,⟨Z2282,Z7003,Z2282,Z2282⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5182 u84 84) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1816,Z6738,Z1816,Z1816⟩,⟨Z2635,Z7179,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),(R Z4179 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z5470,Z1210,Z1210⟩,⟨(R Z1974 u104 104),Z6815,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,(R (R Z7305 u80 80) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z563 12),Z4684,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1394,Z5615,Z1394,Z1394⟩,⟨Z2200,Z6901,Z2200,Z2200⟩,⟨(R u64 Z3219 64),Z7497,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z817 1),Z5045,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5758,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2345 u125 125),Z7049,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3528,(R Z7695 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R Z7752 u116 116),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R Z5097 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1726,(R Z5810 u127 127),Z1726,Z1726⟩,⟨(R u112 Z2429 112),(R Z7078 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z5246 u127 127),Z1106,Z1106⟩,⟨Z1836,(R Z6759 u104 104),Z1836,Z1836⟩,⟨Z2672,Z7216,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5511,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2031,Z6845,Z2031,Z2031⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7399 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z646,(R Z4908 u84 84),Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),Z5650,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2232,(R Z6937 u80 80),Z2232,Z2232⟩,⟨Z3357,(R Z7555 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7794 u116 116),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5126 u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1757,(R Z5861 u127 127),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7124,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1871,(R Z6779 u80 80),Z1871,Z1871⟩,⟨Z2691,Z7258,Z2691,Z2691⟩⟩,⟨⟨Z493,Z4472,Z493,Z493⟩,⟨Z1358,(R Z5565 u127 127),Z1358,Z1358⟩,⟨(R u121 Z2123 121),(R Z6864 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),(R Z7449 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z696,(R Z4978 u127 127),Z696,Z696⟩,⟨Z1564,Z5693,Z1564,Z1564⟩,⟨Z2256,(R Z6980 u116 116),Z2256,Z2256⟩,⟨Z3430,Z7590,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z5151 u84 84),Z986,Z986⟩,⟨Z1791,Z6723,Z1791,Z1791⟩,⟨Z2596,(R Z7150 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5437,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,Z6799,Z1931,Z1931⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7285 u104 104) u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4586 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1379,Z5596,Z1379,Z1379⟩,⟨Z2175,Z6889,Z2175,Z2175⟩,⟨(R u121 Z3059 121),(R (R Z7472 u80 80) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z725 7),Z5006,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),Z5726,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2310,Z7018,Z2310,Z2310⟩,⟨Z3475,Z7614,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨(R u117 Z1058 117),(R Z5190 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1820,Z6742,Z1820,Z1820⟩,⟨Z2655,(R Z7191 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4186 u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5479,Z1224,Z1224⟩,⟨(R u7 Z1981 7),Z6820,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u53 53),(R Z7318 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4692 u127 127),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1402 12),Z5620,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2210,Z6911,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7501,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5055 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z7056,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3534,Z7701,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7764 u116 116),(R u65 Z20 65)⟩,⟨Z922,(R Z5102 u84 84),Z922,Z922⟩,⟨Z1736,Z5825,Z1736,Z1736⟩,⟨Z2438,Z7086,Z2438,Z2438⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨Z1115,(R Z5267 u127 127),Z1115,Z1115⟩,⟨Z1842,Z6763,Z1842,Z1842⟩,⟨Z2676,Z7223,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1316 90),Z5518,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2054 u48 48),Z6850,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7412 u80 80),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z651,(R Z4915 u84 84),Z651,Z651⟩,⟨Z1487,Z5654,Z1487,Z1487⟩,⟨Z2236,(R (R Z6941 u80 80) u104 104),Z2236,Z2236⟩,⟨Z3375,Z7568,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7808 u104 104),(R u1 Z36 1)⟩,⟨Z973,(R Z5130 u84 84),Z973,Z973⟩,⟨Z1761,(R Z5868 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R Z7135 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,Z4074,Z297,Z297⟩,⟨(R u7 Z1146 7),Z5420,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1895 u53 53),(R Z6783 u80 80),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2755 117),(R Z7263 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z531,Z4484,Z531,Z531⟩,⟨Z1365,Z5579,Z1365,Z1365⟩,⟨Z2131,Z6871,Z2131,Z2131⟩,⟨(R u57 Z3020 57),(R Z7455 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4988,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1579,Z5699,Z1579,Z1579⟩,⟨(R u112 Z2269 112),Z6992,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3446,Z7594,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R Z5159 u84 84),Z990,Z990⟩,⟨Z1799,Z6728,Z1799,Z1799⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7158 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4148 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R Z5442 u127 127),Z1191,Z1191⟩,⟨Z1955,(R Z6804 u116 116),Z1955,Z1955⟩,⟨(R u126 Z2813 126),(R Z7294 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4616,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1386,Z5605,Z1386,Z1386⟩,⟨(R Z2185 u122 122),Z6893,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3095 u58 58),(R (R Z7482 u80 80) u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z748 71),Z5012,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5741,Z1614,Z1614⟩,⟨Z2325,(R Z7038 u80 80),Z2325,Z2325⟩,⟨Z3503,(R Z7632 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,⟨Z1070,Z5209,Z1070,Z1070⟩,⟨Z1824,(R Z6746 u116 116),Z1824,Z1824⟩,⟨Z2659,(R Z7195 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z4248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),Z5494,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1990 7),Z6826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z7325,Z2857,Z2857⟩⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨Z1412,Z5626,Z1412,Z1412⟩,⟨Z2216,Z6918,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7513,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5778 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7063 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3550,Z7714,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7737,(R u1 Z6 1)⟩,⟨Z859,(R Z5089 u84 84),Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5788 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,(R Z7071 u80 80),Z2401,Z2401⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3795,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,(R Z5234 u127 127),Z1088,Z1088⟩,⟨Z1829,Z6752,Z1829,Z1829⟩,⟨(R Z2664 u116 116),Z7202,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,Z4340,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5501,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),(R Z6837 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7359,Z2878,Z2878⟩⟩,⟨⟨Z625,(R Z4726 u127 127),Z625,Z625⟩,⟨Z1427,Z5638,Z1427,Z1427⟩,⟨Z2222,Z6925,Z2222,Z2222⟩,⟨Z3322,(R Z7529 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7774 u116 116),(R u65 Z25 65)⟩,⟨Z942,(R Z5117 u84 84),Z942,Z942⟩,⟨Z1746,Z5835,Z1746,Z1746⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7107,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R Z1126 u94 94),Z5283,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1859,Z6769,Z1859,Z1859⟩,⟨Z2681,Z7248,Z2681,Z2681⟩⟩,⟨⟨(R u90 Z472 90),Z4448,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5536,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z6856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),(R Z7435 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),Z5663,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2241,Z6950,Z2241,Z2241⟩,⟨Z3384,Z7578,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z7828 u116 116),(R u1 Z42 1)⟩,⟨Z978,(R (R Z5137 u84 84) u127 127),Z978,Z978⟩,⟨Z1770,(R Z6716 u80 80),Z1770,Z1770⟩,⟨Z2576,Z7142,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5428,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1905 117),(R Z6789 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7270 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z543 u76 76),Z4508,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1372,Z5587,Z1372,Z1372⟩,⟨(R Z2160 u58 58),(R Z6879 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3032 57),(R Z7461 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4993,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,(R Z5707 u127 127),Z1585,Z1585⟩,⟨Z2276,(R Z6999 u116 116),Z2276,Z2276⟩,⟨Z3454,Z7599,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R Z5178 u84 84),Z1025,Z1025⟩,⟨Z1813,Z6734,Z1813,Z1813⟩,⟨Z2620,Z7174,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,Z5462,Z1203,Z1203⟩,⟨(R Z1971 u104 104),Z6809,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2830,(R Z7300 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u12 Z560 12),(R Z4648 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1391,Z5611,Z1391,Z1391⟩,⟨Z2194,Z6898,Z2194,Z2194⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7491,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z782 u48 48),Z5034,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5751 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2339,Z7044,Z2339,Z2339⟩,⟨Z3515,Z7652,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R Z7743 u104 104),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R Z5093 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,⟨(R Z2426 u48 48),(R Z7075 u80 80),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5239,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1833,Z6756,Z1833,Z1833⟩,⟨Z2669,Z7207,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),Z4362,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5508 u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2021 71),Z6842,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2895 64),Z7367,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z632,(R Z4732 u127 127),Z632,Z632⟩,⟨Z1459,Z5644,Z1459,Z1459⟩,⟨Z2226,(R Z6933 u80 80),Z2226,Z2226⟩,⟨Z3351,Z7535,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7789 u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z5122 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1754,Z5855,Z1754,Z1754⟩,⟨Z2507,Z7120,Z2507,Z2507⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1868 u116 116),Z6773,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2685,Z7254,Z2685,Z2685⟩⟩,⟨⟨(R u90 Z485 90),Z4464,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1341,(R Z5550 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6860,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R Z7444 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,(R Z4965 u127 127),Z683,Z683⟩,⟨Z1557,(R Z5679 u127 127),Z1557,Z1557⟩,⟨(R u12 Z2246 12),Z6962,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3390,(R Z7586 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R Z7851 u116 116),(R u65 Z63 65)⟩,⟨Z983,(R Z5145 u84 84),Z983,Z983⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),Z7146,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4132 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5433,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1924,Z6795,Z1924,Z1924⟩,⟨(R (R u117 Z2771 117) u125 125),Z7277,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z548 12),Z4571,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1376,Z5592,Z1376,Z1376⟩,⟨Z2166,(R Z6886 u80 80),Z2166,Z2166⟩,⟨(R u121 Z3047 121),(R (R Z7466 u80 80) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4999,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u127 127),(R Z5716 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u112 Z2285 112),Z7005,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3470,(R Z7603 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z5184 u84 84),Z1051,Z1051⟩,⟨Z1817,Z6739,Z1817,Z1817⟩,⟨Z2637,Z7185,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z337 7),(R Z4180 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,Z5471,Z1217,Z1217⟩,⟨Z1975,(R Z6816 u116 116),Z1975,Z1975⟩,⟨(R Z2848 u53 53),Z7307,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u12 Z564 12),Z4686,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1399,(R Z5616 u127 127),Z1399,Z1399⟩,⟨Z2206,Z6903,Z2206,Z2206⟩,⟨(R u64 Z3221 64),Z7498,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5046 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5759,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2346 u125 125),(R Z7051 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3530,Z7697,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7753,(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R Z5099 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1729,Z5814,Z1729,Z1729⟩,⟨(R u112 Z2431 112),(R (R Z7080 u80 80) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z1837,Z6760,Z1837,Z1837⟩,⟨Z2673,Z7217,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z427 65),Z4376,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5512,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2042,(R Z6846 u116 116),Z2042,Z2042⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7400 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z647,(R Z4909 u84 84),Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5651 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2233,(R Z6938 u80 80),Z2233,Z2233⟩,⟨Z3359,(R (R Z7559 u104 104) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,(R Z7798 u104 104),(R u65 Z33 65)⟩,⟨Z969,(R Z5127 u84 84),Z969,Z969⟩,⟨Z1758,(R Z5862 u127 127),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z7126 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z294,Z3927,Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5311 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1873,(R Z6780 u80 80),Z1873,Z1873⟩,⟨(R u117 Z2746 117),(R Z7260 u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u12 Z500 12),Z4474,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1362,Z5574,Z1362,Z1362⟩,⟨(R u121 Z2125 121),Z6865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7450 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4979,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1566,Z5695,Z1566,Z1566⟩,⟨(R u12 Z2257 12),Z6983,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3439,Z7591,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z987,(R Z5154 u84 84),Z987,Z987⟩,⟨Z1793,Z6724,Z1793,Z1793⟩,⟨Z2605,(R Z7153 u104 104),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z325 71),(R Z4143 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5438,Z1182,Z1182⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7288 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u12 Z552 12),Z4592,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1381,(R Z5597 u127 127),Z1381,Z1381⟩,⟨Z2177,Z6890,Z2177,Z2177⟩,⟨(R u121 Z3060 121),(R (R Z7474 u80 80) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z742 71),Z5009,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1605 u127 127),Z5730,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7020 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,(R Z7623 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3763,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u117 Z1062 117),(R (R Z5191 u84 84) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1821,(R Z6743 u104 104),Z1821,Z1821⟩,⟨Z2656,(R Z7192 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5480 u127 127),Z1228,Z1228⟩,⟨(R u7 Z1984 7),Z6821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2852 117),Z7320,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z599,Z4699,Z599,Z599⟩,⟨Z1403,Z5622,Z1403,Z1403⟩,⟨Z2212,(R Z6912 u104 104),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7503,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5056 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5767 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z7059,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7703 u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7768 u116 116),(R u65 Z21 65)⟩,⟨Z926,(R Z5113 u84 84),Z926,Z926⟩,⟨Z1740,Z5826,Z1740,Z1740⟩,⟨Z2440,Z7096,Z2440,Z2440⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨Z1118,Z5274,Z1118,Z1118⟩,⟨Z1844,(R Z6764 u80 80),Z1844,Z1844⟩,⟨Z2677,(R Z7225 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z436,(R Z4420 u127 127),Z436,Z436⟩,⟨(R u90 Z1317 90),Z5519,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2055 u48 48),(R Z6851 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2939 57),(R Z7413 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,(R Z4916 u84 84),Z652,Z652⟩,⟨Z1490,Z5657,Z1490,Z1490⟩,⟨Z2237,(R Z6942 u80 80),Z2237,Z2237⟩,⟨Z3376,Z7569,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R (R Z7810 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z974,(R Z5132 u84 84),Z974,Z974⟩,⟨Z1762,(R Z5872 u127 127),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z7137,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,Z4084,Z298,Z298⟩,⟨(R u7 Z1148 7),Z5421,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1897 u53 53),(R Z6784 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z7265,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z535,Z4494,Z535,Z535⟩,⟨Z1366,(R Z5580 u127 127),Z1366,Z1366⟩,⟨Z2136,(R Z6872 u116 116),Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R (R Z7456 u80 80) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4989,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1580,Z5700,Z1580,Z1580⟩,⟨Z2270,Z6993,Z2270,Z2270⟩,⟨Z3447,(R Z7595 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R Z5163 u84 84),Z992,Z992⟩,⟨Z1802,(R Z6729 u116 116),Z1802,Z1802⟩,⟨(R Z2611 u122 122),(R (R Z7165 u104 104) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4154 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,Z5443,Z1193,Z1193⟩,⟨Z1956,Z6805,Z1956,Z1956⟩,⟨(R u126 Z2815 126),(R Z7295 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4618 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1387,Z5606,Z1387,Z1387⟩,⟨(R Z2186 u122 122),Z6894,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3107,(R (R Z7484 u80 80) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1623,(R Z5742 u127 127),Z1623,Z1623⟩,⟨Z2330,Z7039,Z2330,Z2330⟩,⟨Z3505,Z7634,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z180,Z3782,Z180,Z180⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨Z1825,Z6748,Z1825,Z1825⟩,⟨(R Z2660 u116 116),(R (R Z7197 u80 80) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4250 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,Z5496,Z1232,Z1232⟩,⟨(R u7 Z1992 7),Z6829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,Z7326,Z2858,Z2858⟩⟩,⟨⟨Z615,(R Z4707 u127 127),Z615,Z615⟩,⟨(R u12 Z1413 12),Z5627,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2217,Z6919,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7515,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5067 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7064,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3551,(R Z7728 u116 116),Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34808 ok34808)
