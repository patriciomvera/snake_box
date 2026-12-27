import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s39880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 8559982887014198624278) (lf 57349)) (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9150548947436481200212) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1103509464403476536) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3490139) (lf 8191102056431446442020) (lf 1138699)) (node (lf 32438747504683) (lf 9150539918246993887276) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 125352782200932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 7969669054559328321544) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 8560172052492199690288) (lf 1543675923)) (node (lf 12819226791) (lf 1053941276368257076) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1130485979774369812) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 7453313342881852227592) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 112158642372619) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 981886980865081402) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 134704670638112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204357) (lf 3440955) (lf 8191246163922941165590) (lf 1204357)) (node (lf 125906229436579) (lf 8043618171436002656284) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1117009264277127252) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1130531062973005892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 8560181053094384680996) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 1026915281496997932) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 1130485978969063432) (lf 13758980293) (lf 13758980293)) (node (lf 131407411765419) (lf 765686706262507528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182836931262867980292) (lf 837769590141796359) (lf 8781541992974418231352) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 918834387058524214) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1130525562193559572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043618172539944263818) (lf 1035947770123173978) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 112158642372680) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1130525563267301412) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 7453340366678639755276) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 7453232287984164061210) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8634058096983858167836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 117656200806486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1130531064717836382) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 3449251) (lf 7453313359374526644262) (lf 385041)) (node (lf 97318390292645) (lf 837768495193604148) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 7453223270889304653832) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256632915856606773254) (lf 1053944576446644282) (lf 8560262136579375169606) (lf 10256632915856606773254)) (node (lf 1387139475112755220) (lf 981884782781349942) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076770979996205891734) (lf 1130514567211335702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543862660726840) (lf 6272559594774731063308) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 123152819290184) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195735) (lf 1130525563401519142) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 7969687075554907602964) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 909818389160312864) (lf 13221666949)) (node (lf 3825524745) (lf 810742499382820908) (lf 3825524745) (lf 3825524745)) (node (lf 57729259970569) (lf 1117012562812010586) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841))) (node (node (lf 1433759) (lf 963856091224653852) (lf 8560289140584953397286) (lf 1433759)) (node (lf 3288719399) (lf 963869283820683316) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1103472078054785036) (lf 14430150867) (lf 14430150867)) (node (lf 16040902830) (lf 6789167505832317108232) (lf 16040902830) (lf 16040902830))) (node (node (lf 14563860617) (lf 136348502523976) (lf 14563860617) (lf 14563860617)) (node (lf 93696104703966975552176150) (lf 981886979388538938) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900407449987498056) (lf 1130525562596212762) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1941725) (lf 7305604284502109274124) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 128652189614186) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 9150539935839179931724) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1130507971886301232) (lf 1859683) (lf 1859683)) (node (lf 3293473) (lf 7305793440084505690132) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 7231862349700968775702) (lf 548869)) (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1130512370872401982) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3318163) (lf 6789194542823244169252) (lf 614411)) (node (lf 58827831861283) (lf 9150548925446248644652) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 1117019159479058534) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080093924) (lf 6125012661583527231496) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403094675) (lf 94566456066059) (lf 8560262124484747264048) (lf 10403094675)) (node (lf 1450033) (lf 98964503134260) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 8781478916191355863048) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 1053958868151468043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1008908579568877626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 1130494776941264932) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 8191102043237306908684) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3162431) (lf 828746997589868570) (lf 1335431)) (node (lf 125906229436549) (lf 963856087936204828) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 981902374027870294) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3539307) (lf 8560289139485441769508) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 94566456623148) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793849541) (lf 1103472077786349576) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234301610) (lf 882780298318970888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925139) (lf 1008906381418037302) (lf 8781695115361749106744) (lf 12147925139)) (node (lf 12148170899) (lf 954863184077553718) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1130488178931875862) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 8781541966586139164680) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 119854284357643) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 116555749425224) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 1130496976098770982) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 7453376395475658784780) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 7010591495007622332442) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008892086894460956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661100425350) (lf 1008926170815397978) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3219847) (lf 8781478932684030279718) (lf 385055)) (node (lf 130303739125925) (lf 1116991671688036404) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101173905) (lf 1103500665089097736) (lf 15101173905) (lf 15101173905)) (node (lf 69826572574799) (lf 6272640657369000624136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84023517546408279781031942) (lf 102263910547514) (lf 8781695132953935151192) (lf 84023517546408279781031942)) (node (lf 1098979476296319140) (lf 1008906380545622070) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348821) (lf 1130534358420930582) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933528) (lf 7231790286609372577804) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375612447) (lf 1117018061242564708) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1117018059967332424) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 1130500274902138922) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244315) (lf 828743699054985236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3539285) (lf 1044931877552914464) (lf 188423)) (node (lf 3288637449) (lf 7896044227642150830124) (lf 3288637449) (lf 3288637449)) (node (lf 12101532535098123517960) (lf 1026943868799320160) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454243913) (lf 7305577260705321746440) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 1008892084880637963) (lf 7305739408983605051434) (lf 2214731789)) (node (lf 4228243499) (lf 8634058110177997701172) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1130500272888872972) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7969759126551875895304) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 954875280248963148) (lf 14564139157) (lf 14564139157)) (node (lf 101717107957911) (lf 8043699252721969889338) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 137999715434528) (lf 14564384981) (lf 14564384981)) (node (lf 8523735103) (lf 792710503452639244) (lf 8523735103) (lf 8523735103))) (node (node (lf 1297089471455674396) (lf 9060728944) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1556664) (lf 1008918474234003532) (lf 1556664) (lf 1556664)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 6789149499130388987926) (lf 286731)) (node (lf 1351717) (lf 7896026204447548293148) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1008922873220038740) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 1130531062570352702) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1663115) (lf 3391845) (lf 8560081973902582349860) (lf 1663115)) (node (lf 90068884532266470469812234) (lf 9150566939844758159404) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 128651317084266) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 7010456377123196321800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 963869282075574283) (lf 7305793459875714990136) (lf 12013723795)) (node (lf 7583703057) (lf 8633913996089433210934) (lf 7583703057) (lf 7583703057)) (node (lf 9003002017000365523092) (lf 1130504671472320532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 7969849198544423469064) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 116556688949259) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825655861) (lf 1035930177333149754) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 1130504672546062372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 8560054939110678544396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3350935) (lf 6125057707475405668378) (lf 1597579)) (node (lf 1026919682161262724) (lf 85770363273244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 1008923971792142422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 3482023) (lf 6789194543922755797030) (lf 112711552835717)) (node (lf 26941055131685) (lf 8043600170231632674868) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 1130496974085505032) (lf 15906480325) (lf 15906480325)) (node (lf 15906726093) (lf 999873890375434248) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147990677) (lf 1116992772206690358) (lf 7969885257028256448574) (lf 12147990677)) (node (lf 12550824099) (lf 963870383332311094) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1130494776001740822) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 8781623031379431981064) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 119856096591962) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629418) (lf 1008923970718318664) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 8191264172823892541452) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 882795691481792544) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1035913684658733084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 8634112174264247173210) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 6124949611188743929864) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3441023) (lf 8560172046994641551398) (lf 1187979)) (node (lf 130303739076749) (lf 7896161325630509187124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1835152) (lf 1103509461182251016) (lf 1835152) (lf 1835152)) (node (lf 69826438324271) (lf 7231871349203642138632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 116557292929096) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 1035927977370370102) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 8191020978444014092300) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070564040734) (lf 1117019159478976584) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1130512369530224682) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 1071938082556870676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3178841) (lf 972885277557686304) (lf 1237127)) (node (lf 7046733833) (lf 963864884029227052) (lf 7046733833) (lf 7046733833)) (node (lf 50032947060803) (lf 1053965466563592288) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454227529) (lf 5682272789415183171592) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 1116978478555529244) (lf 7305739412282139934768) (lf 3288604689)) (node (lf 7449600047) (lf 8634085131775761973300) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1130511268005314572) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7305703361494888349704) (lf 811059) (lf 811059))) (node (node (lf 118759605059732) (lf 1008918473160097803) (lf 118759605059732) (lf 118759605059732)) (node (lf 101717107859607) (lf 8634031091878768312378) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 134702522892320) (lf 136904298930389) (lf 136904298930389)) (node (lf 1040505) (lf 972854491231813644) (lf 1040505) (lf 1040505))) (node (node (lf 1335331) (lf 136348502573176) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1026932873683042380) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130531061630828592) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 8560262109091584475156) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 7969786155846221561878) (lf 548899)) (node (lf 6778429477) (lf 819740901605031964) (lf 6778429477) (lf 6778429477)) (node (lf 46734412128261) (lf 9150639019429028773972) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307766132901) (lf 1103500669115629636) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 42334217707533) (lf 3539301) (lf 7305793448880598712356) (lf 42334217707533)) (node (lf 102815948431523) (lf 9150593961442522431532) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524098199620) (lf 1130480481410842632) (lf 182524098199620) (lf 182524098199620)) (node (lf 131407546245291) (lf 8559982879317617229832) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7748434236364146507923) (lf 98963563118603) (lf 7453376419664914595896) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 1008906378532159542) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 1130512368053829652) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 7453367386077380771848) (lf 2007269) (lf 2007269))) (node (node (lf 120409073901723) (lf 1117010364392734806) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 102263038017594) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 1103490771363348516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 7010591487311040937996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 6494001596149522546714) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 8043744272225569259548) (lf 3691307043) (lf 3691307043)) (node (lf 1630279) (lf 1035945570495938646) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 1130534361910591562) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 8560081975002093977638) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 9150404814656219037748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 1130504670667014152) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 6493992579054663139336) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295670933) (lf 963872580610506763) (lf 8191327254005001420868) (lf 14295670933)) (node (lf 1387139475112869924) (lf 8486484158687564480566) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068439) (lf 1130507970141470742) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 5682263784414951669772) (lf 16577781975) (lf 16577781975))) (node (node (lf 120956816408724) (lf 123152819290123) (lf 120956816408724) (lf 120956816408724)) (node (lf 105015911276699) (lf 1008926169741606984) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1130512369261789222) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 8191029990041315360788) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 792724797103849504) (lf 10000375941)) (node (lf 7046750245) (lf 85770363600924) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964745) (lf 9150639022727563657306) (lf 48933166964745) (lf 48933166964745)) (node (lf 8781695141208057757862) (lf 7305541231908302716936) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 116557292929035) (lf 8781559997477323096102) (lf 1302667)) (node (lf 1062944631225090188) (lf 954862085505450036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 1130484879725854732) (lf 5704933395) (lf 5704933395)) (node (lf 110621361574202983892762670) (lf 8191102041038283653128) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10134659209) (lf 125353386082376) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 1053942376819408950) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1130511268944838682) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056429) (lf 6051225687487578062860) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 128650377510923) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 136347495825480) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 1103509463463952426) (lf 15101321437) (lf 15101321437)) (node (lf 3178785) (lf 6789149498030877360148) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4899020805) (lf 3359067) (lf 6789149506826970382372) (lf 4899020805)) (node (lf 7046897673) (lf 9150503889449974857772) (lf 7046897673) (lf 7046897673)) (node (lf 58829979607107) (lf 1035953266137808996) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047258185) (lf 6789077433839769534472) (lf 7047258185) (lf 7047258185))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 7969849220534656024624) (lf 11879456905)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1103500665357533196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056437) (lf 8781442887394336833544) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 1053954470104891403) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841239) (lf 963872582355566650) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570708) (lf 138001863180320) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 991329) (lf 6272640659568023879692) (lf 991329) (lf 991329))) (node (node (lf 3422871587) (lf 6862963500321660567580) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 112158642667596) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 1130512370469748792) (lf 15772442819) (lf 15772442819)) (node (lf 3326251) (lf 6051225692985136201750) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3506477) (lf 855766396733489174) (lf 90117)) (node (lf 15235063971) (lf 8633850931400998748188) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 963886876946251860) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 1130531062167699512) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 106507) (lf 3539291) (lf 8560036937906308562980) (lf 106507)) (node (lf 58827026571307) (lf 954857687458938924) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 1117018060370149476) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 8191029983444245594120) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812111379) (lf 1053936877918584843) (lf 7969885249331675054128) (lf 1812111379)) (node (lf 16040452263) (lf 9150639001836842729524) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1130488178797658132) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 7969822176946659196936) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 963886877550231636) (lf 50031738740763) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 981886981804605498) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 138003608223776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3219847) (lf 7305658327697637818380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335429) (lf 3473723) (lf 8560181045397803286550) (lf 1335429)) (node (lf 99517413499013) (lf 8633913981795782049820) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 8265123247394833252438) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 1130534361507938372) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 8560199067492894195748) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1035922480751755308) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832738507) (lf 1130488177992351752) (lf 14832738507) (lf 14832738507)) (node (lf 129207851638955) (lf 792708304429383688) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981046450943836164) (lf 837769595577647158) (lf 8560262128882793775160) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 1103509461987557396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 1035947770391609434) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 963886874261880904) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1103509463061299236) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8191210129628363997196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 8781397861293667696666) (lf 4630585349)) (node (lf 127005338427555) (lf 981870489130188828) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1117010363788755030) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 1130534363252768862) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 3473785) (lf 7969822193439333613606) (lf 647185)) (node (lf 97318390292621) (lf 954862082686779444) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929871) (lf 7969732104954111623176) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256777031044682629126) (lf 1053944576715079738) (lf 8781695123058330501190) (lf 10256777031044682629126)) (node (lf 101716973740197) (lf 8634085132875273601078) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1130525562327777302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 6493920523659648335884) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846491) (lf 1053967664244621323) (lf 2214846491) (lf 2214846491)) (node (lf 1126004372998013082) (lf 1117015860944044104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195679) (lf 1103509463195516966) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 8191048004439824875540) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 1044926379994693664) (lf 13221798021)) (node (lf 7046897703) (lf 8633895976193365557292) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745161) (lf 8486529217773582450784) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 666607513789169672) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 783713206245867654) (lf 963856087935844363) (lf 8781695105466144456742) (lf 783713206245867654)) (node (lf 4228259887) (lf 9150548929844295155764) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1130493675819008012) (lf 14698586323) (lf 14698586323)) (node (lf 131407344877742) (lf 7010528434717234380808) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14564139159) (lf 136348770959432) (lf 14564139159) (lf 14564139159)) (node (lf 93696104730988573316399126) (lf 1035930175722291258) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987481672) (lf 1130531060154433562) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 137455329968348) (lf 7453178237092054122508) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 999903581552459926) (lf 136348502524016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 860289795624386718) (lf 954875279644983372) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 1103489672657010736) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 7969876226739257507860) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 7305649325995941199894) (lf 155655)) (node (lf 12013887651) (lf 9150395794262824747036) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 981901275455766612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727093284) (lf 1130514569895690302) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155211) (lf 3342687) (lf 7231916400593078714404) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 963864886713696300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981896882577490058) (lf 126452293828710) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16644907238) (lf 6272586614173472079880) (lf 16644907238) (lf 16644907238))) (node (node (lf 12013707411) (lf 94567329153068) (lf 8781623053369664536624) (lf 12013707411)) (node (lf 3288719405) (lf 1116991672091082804) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 1130496974890811412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 116555749425163) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651826838) (lf 1026922977138868282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1130496975964553252) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 8560036924712169029644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3244351) (lf 855768595756744730) (lf 1597575)) (node (lf 810742502000967812) (lf 981870486714122268) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377182341) (lf 9150566962934502342742) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1130525565549002822) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 3285391) (lf 8781695104366632828964) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 1116987274044571692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 1130493675550572552) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224435015574619766954) (lf 891787497707929608) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14295408787) (lf 1026920779927552054) (lf 7305793463174249873470) (lf 14295408787)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 137998775877654) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 7969903241739952013320) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 1117012563684425818) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039993) (lf 1117009263874179144) (lf 2039993) (lf 2039993)) (node (lf 14832804045) (lf 1130500274633703462) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 7969885229540465754124) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 8560262112390119358490) (lf 2483200005)) (node (lf 1035923583015338118) (lf 9150611967044938924060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457193447558) (lf 1008926171754922074) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143526567) (lf 5682227753418909384712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3416479) (lf 7305793449980110340134) (lf 647199)) (node (lf 97318390243469) (lf 98964502806580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1835212) (lf 1130522262853320712) (lf 1835212) (lf 1835212)) (node (lf 69826438324327) (lf 6494001586253917896712) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12282159251) (lf 112159246352456) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319124) (lf 1026920778115612726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603593) (lf 137999044313114) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521933496) (lf 7305577262904345001996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080595991) (lf 125352782102539) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 125352782102600) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269373598) (lf 1130504672948715562) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 855765297221861396) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3359063) (lf 855785088431357984) (lf 319495)) (node (lf 7046832165) (lf 8633913990591875072044) (lf 7046832165) (lf 7046832165)) (node (lf 1663051) (lf 1035951068054077536) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 7969660047360073564168) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473613) (lf 1026906483658555403) (lf 7453313361573549899818) (lf 3288473613)) (node (lf 7449468971) (lf 981883682330198068) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1103483073171226636) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 6789194527430081380360) (lf 974931) (lf 974931))) (node (node (lf 14564139145) (lf 954875276826345483) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091751) (lf 8633995063081749282874) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 137999849668640) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523604031) (lf 828739301008474124) (lf 8523604031) (lf 8523604031))) (node (node (lf 10625756950164884652048) (lf 8456634379) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1556656) (lf 1008918475173527628) (lf 1556656) (lf 1556656)) (node (lf 15504023779) (lf 1130522265537675312) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 8560181044298291658772) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 7305658333195195957270) (lf 548875)) (node (lf 6778298403) (lf 8043600157037493141532) (lf 6778298403) (lf 6778298403)) (node (lf 55530505183301) (lf 1026937270790029396) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681061) (lf 1130534361105285182) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3424613) (lf 8781442902787499622436) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 981879285223211052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173196812426) (lf 1117021358905032810) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1630363545429098570) (lf 7305604282303086018568) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 1008905281906409524) (lf 7969876246530466807864) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 837769593765707830) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834291348) (lf 1130507970007253012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1728691) (lf 8191210127429340741640) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 981902375571374166) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 9150639005135377612858) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1130507971080994852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7969786150348663422988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7305649328194964455450) (lf 1335443)) (node (lf 8412526040113556504708) (lf 9150503880653881835548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 9150593984532266614870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 1130522267282505802) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552966797) (lf 3359091) (lf 7305703377987562766374) (lf 112711552966797)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1103478674856214536) (lf 13758931085) (lf 13758931085)) (node (lf 15906726061) (lf 1044909887320227848) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 7969885260326791331908) (lf 14295474325)) (node (lf 12550824083) (lf 9150548930943806783542) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1130496975025029142) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8560289124092278980616) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279038238836817932) (lf 1026943867054456843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 117655261069384) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1103489671985922086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 8560199054298754662412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 891802890870751264) (lf 10000343173)) (node (lf 3288653861) (lf 9150638988642703196188) (lf 3288653861) (lf 3288653861)) (node (lf 57729259987013) (lf 1035947768579670106) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 6493884492663606050824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 85771235328007) (lf 7453376409769309945894) (lf 1187975)) (node (lf 792728653582860428) (lf 8265096207105371308084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 69826438291535) (lf 7305658325498614562824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14429905047) (lf 117656804573256) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930775) (lf 1035927978309894198) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882121) (lf 1130500273828397082) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056427) (lf 8559955859918876213260) (lf 2056427) (lf 2056427))) (node (node (lf 6375596055) (lf 126452897923174) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 126452293746760) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 1130514568553513002) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473693) (lf 7231862348601457147924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3227993) (lf 1044942872669356064) (lf 1368199)) (node (lf 3825606665) (lf 94565516771372) (lf 3825606665) (lf 3825606665)) (node (lf 58829040083011) (lf 1117015860944175200) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584161893) (lf 6051207670890045292552) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731940489) (lf 1116978478823964700) (lf 7969822198936891752496) (lf 9731940489)) (node (lf 11879702699) (lf 1008905280094470196) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 1103490769752735756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 7453277314084833198088) (lf 679987) (lf 679987))) (node (node (lf 118759605059720) (lf 1026932874287022156) (lf 118759605059720) (lf 118759605059720)) (node (lf 135802102669479) (lf 954865383100809274) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 138001057775648) (lf 15101272277) (lf 15101272277)) (node (lf 1040497) (lf 7231862344203410636812) (lf 1040497) (lf 1040497))) (node (node (lf 2617548835) (lf 136347898544139) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9150639015030982262860) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1130534360165761072) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 8560289130689348747284) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7231952421693516349462) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1053958869493825620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 1130522266879852612) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42333143932933) (lf 3408231) (lf 7969876235535350530084) (lf 42333143932933)) (node (lf 129204227498147) (lf 1008900882987483180) (lf 129204227498147) (lf 129204227498147)) (node (lf 182524098199564) (lf 1103463281693196296) (lf 182524098199564) (lf 182524098199564)) (node (lf 130307900137643) (lf 8781343808202534502408) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1220629) (lf 1116991672963498036) (lf 7969885253729721565240) (lf 1220629)) (node (lf 1466419) (lf 100063074910262) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 7969876220142187741192) (lf 2007253) (lf 2007253))) (node (node (lf 120409073868947) (lf 1117010364661170262) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 1116994970625966138) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 1130512369127571492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 7305739392490930634764) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3211591) (lf 6789149501329412243482) (lf 1089541)) (node (lf 3691372583) (lf 9150548916650155622428) (lf 3691372583) (lf 3691372583)) (node (lf 47834058006599) (lf 9150639020528540401750) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 1103509466550960216) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7010591501604692099110) (lf 7527046286980976582794)) (node (lf 1351106279510458380) (lf 819754096684089396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854107422429315212) (lf 1130507969201946632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 6789140484234552836104) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 981886982677020730) (lf 8560262135479863541828) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 8634058111277509328950) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804116066455) (lf 1103489670912180246) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 666609712812425228) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956816408716) (lf 1117015860944044043) (lf 120956816408716) (lf 120956816408716)) (node (lf 105015911211163) (lf 1053962166686400584) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1130514568285077542) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 6051225691885624573972) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 828753594659684384) (lf 11074117765)) (node (lf 3825606695) (lf 1116978477951549468) (lf 3825606695) (lf 3825606695)) (node (lf 57729259986953) (lf 1053962168028708954) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 7453115184498247565320) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 837755301926486044) (lf 8191327237512327004198) (lf 1433739)) (node (lf 1062946280693858444) (lf 8043744285419708792884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1130485979237498892) (lf 6107619411) (lf 6107619411)) (node (lf 16040935654) (lf 8560036922513145774088) (lf 16040935654) (lf 16040935654))) (node (node (lf 12416376981) (lf 126453166161992) (lf 12416376981) (lf 12416376981)) (node (lf 65425170161703) (lf 1116992771199991862) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1103490770692259866) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056413) (lf 6125012663782550487052) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 1117021358502264843) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 8456634440) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 1130531061228175402) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 7305658332095684329492) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4899086345) (lf 3391835) (lf 7231871364596804927524) (lf 4899086345)) (node (lf 10920940896786848202788) (lf 918828890439909420) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 99739700883462732043010058) (lf 1035953267077333092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098345) (lf 7231799291609604079624) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187977) (lf 918828887084204043) (lf 7305793455477668479024) (lf 1187977)) (node (lf 11745452199) (lf 1026919679543509044) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1130525561656688652) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007267) (lf 7010591485112017682440) (lf 2007267) (lf 2007267))) (node (node (lf 50029859676187) (lf 112157702848523) (lf 50029859676187) (lf 50029859676187)) (node (lf 100617327796375) (lf 963872583295090746) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 134703462531104) (lf 1794139) (lf 1794139)) (node (lf 925793) (lf 6494001588452941152268) (lf 925793) (lf 925793))) (node (node (lf 6644097059) (lf 774704902646890524) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1117004866230616140) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1130514569493037112) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 7010456384819777716246) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 882787994900365334) (lf 155653)) (node (lf 11476983971) (lf 774704905331245084) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8634058127770183745620) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 1130534360702631992) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 221195) (lf 3211615) (lf 7969759141945038684196) (lf 221195)) (node (lf 58827831877675) (lf 8043744281021662281772) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 1053968764158951526) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355080093924) (lf 8559964864919107715080) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812127763) (lf 94565516541963) (lf 8560181059691454447664) (lf 1812127763)) (node (lf 16040583343) (lf 1053941277307781172) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 137998641659924) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 8191183105831576469512) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707987) (lf 963886874261880843) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 8634085135074296856634) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 134705744511008) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597573) (lf 3506491) (lf 8560262110191096102934) (lf 1597573)) (node (lf 125906229502117) (lf 837755300114546716) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 8486484176279750525014) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1130514570432561222) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 3457387) (lf 8191327236412815376420) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 9150638997438796218412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906480331) (lf 134699301470216) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234498250) (lf 828737101985218568) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10182981059645083369476) (lf 954863185621057590) (lf 8781623057767711047736) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 918834387998048310) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1130531059751780372) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539877081226) (lf 1053962166686400523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515701) (lf 1008922871206674504) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 1130531060825522212) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 7305703371390492999706) (lf 1409392645)) (node (lf 127005875298467) (lf 8634085118581622439964) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 8486511200076538052698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 1103512766159634536) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253963) (lf 3539321) (lf 8191183122324250886182) (lf 253963)) (node (lf 130304007577771) (lf 1008905279020531764) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 8560027915313891016712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777044238822162438) (lf 102262098051083) (lf 8560262138778398425162) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 1008906379606097974) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1103509462121775126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 6789068428839538032652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846487) (lf 125351842578443) (lf 2214846487) (lf 2214846487)) (node (lf 1126002723126591642) (lf 123153758814280) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025162911) (lf 1130531060959739942) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 8781343814799604269076) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3473749) (lf 882802288551657504) (lf 1105927)) (node (lf 7046750217) (lf 819749698637578284) (lf 7046750217) (lf 7046750217)) (node (lf 12101532535098123534404) (lf 1026943867859796064) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731273498697) (lf 6124985639985762959368) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 963856091493089308) (lf 7969786166841337839658) (lf 1187857)) (node (lf 7449485359) (lf 963869284760207412) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1130494775330652172) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 7305676339897124077576) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416360585) (lf 9060728904) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091763) (lf 102262098165818) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509781) (lf 1130534358689366042) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800671) (lf 7969687071156861091852) (lf 8523800671) (lf 8523800671))) (node (node (lf 1297054836638056464) (lf 136347495825419) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819308721) (lf 9150548943038434689100) (lf 12819308721) (lf 12819308721)) (node (lf 7181475939) (lf 1130511270421233712) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 8191237155624174780436) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 7969732112650693017622) (lf 548871)) (node (lf 15235113123) (lf 810733703289798684) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1008922872280514644) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 1130522266477199422) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1269899) (lf 3514795) (lf 7305703376888051138596) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 8486484153190006341676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 1117019159881777254) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16644907236) (lf 6493947543058389352456) (lf 16644907236) (lf 16644907236))) (node (node (lf 14161191059) (lf 98960878764043) (lf 8560289146082511536176) (lf 14161191059)) (node (lf 3288702993) (lf 8043618185729653817398) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406036) (lf 1130500273425743892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056371) (lf 7305766411889671651336) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 8634112156672061128762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1130500274499485732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 7453250294686092181516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3277119) (lf 891797393312579610) (lf 1204363)) (node (lf 1026919682631049378) (lf 1008892084880998428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276964839618) (lf 981902374967394390) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 1103509465343000646) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293049477) (lf 3309935) (lf 6789167522324991524902) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 819754093060210740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 1103473177297993736) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444022773874507946) (lf 909801896485847048) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117108525670547) (lf 1035927979182309430) (lf 7969876249829001691198) (lf 117108525670547)) (node (lf 12282388643) (lf 8265105215404137693238) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1103472078725873686) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 8191327221019652587528) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 119855828156506) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 116556688949320) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1103483074916057126) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 8560181039900245147660) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 747687700647411744) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1026906485403975708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126458200121478) (lf 1026940569324912730) (lf 126458200121478) (lf 126458200121478)) (node (lf 127008828350631) (lf 630578716770140168) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3359103) (lf 7969876236634862157862) (lf 647215)) (node (lf 130304007577765) (lf 9150503893848021368884) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034056848) (lf 1103503963624030216) (lf 15034056848) (lf 15034056848)) (node (lf 61030076833871) (lf 6789149491433807593480) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14429642899) (lf 112155286896651) (lf 14429642899) (lf 14429642899)) (node (lf 1098977826827436180) (lf 1026920779055136822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 1130493676758532122) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 7453151215494289850380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112411) (lf 1053968765970890854) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 1053968763756265544) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269340830) (lf 1130507971483648042) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293467) (lf 972858889278324756) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3424599) (lf 891813885987192864) (lf 581639)) (node (lf 3825508361) (lf 837764097147093036) (lf 3825508361) (lf 3825508361)) (node (lf 50033081294923) (lf 1053965465624068192) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032807) (lf 8191020976244990836744) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731785) (lf 1053928084040663068) (lf 7453340383171314171946) (lf 2214731785)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1130504670935449612) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7010555456314998652936) (lf 974899) (lf 974899))) (node (node (lf 101165137297544) (lf 963882476215304203) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015777091735) (lf 918836586081779770) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 138000118136864) (lf 15101272279) (lf 15101272279)) (node (lf 69826438225983) (lf 855760899175350284) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297089471455674384) (lf 9329164400) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12752191664) (lf 1026932872743518284) (lf 12752191664) (lf 12752191664)) (node (lf 15772459235) (lf 1130525564072607792) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 8191264177221939052564) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 7453250300183650320406) (lf 286739)) (node (lf 3557138469) (lf 8486322014807327686684) (lf 3557138469) (lf 3557138469)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1103490773510832196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 24740152582149) (lf 3457381) (lf 7231952429390097743908) (lf 24740152582149)) (node (lf 96218878664867) (lf 8412724198492798189612) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 136347898544240) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 7453178234893030866952) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013756563) (lf 1026919677798285323) (lf 8191237175415384080440) (lf 12013756563)) (node (lf 11879702701) (lf 837769594705231926) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 8781505937789120135176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407060603027) (lf 1008923973335646294) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639543) (lf 1053944575842664506) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 1103489671851704356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 8191147079233580695564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3178821) (lf 7969732114849716273178) (lf 1597587)) (node (lf 1026919682631049348) (lf 918820094346887196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 1008923972731666518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 1130525565817438282) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 7969786164642314584102) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8633895980591412068404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1130500272620437512) (lf 14832738445) (lf 14832738445)) (node (lf 15906676941) (lf 6125057697579801018376) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147925125) (lf 102259413696523) (lf 8191246189211708604484) (lf 12147925125)) (node (lf 1482805) (lf 963870384271835190) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1130500273559961622) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 8781695088973470040072) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 1026943869671735392) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 1117010363385823304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1130511269750145062) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 8560262104693537964044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 1044925280483049504) (lf 11074084997)) (node (lf 3825524773) (lf 1053928083168247836) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 1035947769519194202) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 6789032397843495747592) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 85770966892555) (lf 7969885243834116915238) (lf 1302673)) (node (lf 1062946280693907620) (lf 954862084565925940) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 7453232278088559411208) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615985488019) (lf 123154362794056) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 1053942375879884854) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 1130504671874973722) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 8781316788803793485836) (lf 2056411) (lf 2056411))) (node (node (lf 6375858207) (lf 126452293746699) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 128650377510984) (lf 12819325111) (lf 12819325111)) (node (lf 6510338081) (lf 1130522265135022122) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 8191093040436098662420) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3277145) (lf 972886377069330464) (lf 1630343)) (node (lf 7046897713) (lf 1116987273641525292) (lf 7046897713) (lf 7046897713)) (node (lf 58829979623499) (lf 123153758945376) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 6124994647185017716744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 85770362912779) (lf 8560118009296671146032) (lf 11879456909)) (node (lf 11879702695) (lf 9150593965840568942644) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 7969786148149640167432) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118759605043336) (lf 1026932871938015243) (lf 118759605043336) (lf 118759605043336)) (node (lf 135802102669463) (lf 954865384040333370) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 138001460477984) (lf 16711885013) (lf 16711885013)) (node (lf 1040481) (lf 7969732107153134878732) (lf 1040481) (lf 1040481))) (node (node (lf 2885984291) (lf 136348771008632) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1053954471447314508) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130507972423172152) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 8781695095570539806740) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7305739397988488773654) (lf 1106053)) (node (lf 99517413499043) (lf 819740902544556060) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 1117009263874408532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 1130525565414785092) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 3457383) (lf 8560172045895129923620) (lf 42334217805837)) (node (lf 129205167038635) (lf 1026915280557473836) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 1130484879457419272) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 738665108095631368) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801187861) (lf 98964502642699) (lf 8191246182614638837816) (lf 46732801187861)) (node (lf 3691421747) (lf 1116992771199664182) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1103500665894404116) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007221) (lf 8191237149027105013768) (lf 2007221) (lf 2007221))) (node (node (lf 6862900449933387776138) (lf 117657073336406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136901614297269) (lf 112157702848584) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 1130514568150859812) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 7453313345080875483148) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3227975) (lf 7231871359099246788634) (lf 872488965)) (node (lf 6912663591) (lf 8265123215508996046876) (lf 6912663591) (lf 6912663591)) (node (lf 56630687899719) (lf 1053959969005453398) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1130534362850115672) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7231952430489609371686) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 8633913994989921583156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 1026922976333217803) (lf 8781560015069509140550) (lf 7822230220957683957892)) (node (lf 11363446580124630417428) (lf 981884781841825846) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8191327264458147414166) (lf 1130511268676403222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 6051198665889813790732) (lf 16577650871) (lf 16577650871))) (node (node (lf 990878240020267148) (lf 1117015862219309152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102816351084699) (lf 119854284357704) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 1130522264866586662) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 6789095454835348815892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 882796790993436704) (lf 13221601413)) (node (lf 3288653833) (lf 8633886968994110799916) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745221) (lf 1117012562409291866) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 7969624018563054534664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 85766739034123) (lf 8560262118987189125158) (lf 1302663)) (node (lf 1433647) (lf 8265105214304626065460) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1130488178260787212) (lf 6107586627) (lf 6107586627)) (node (lf 131407344877742) (lf 8781397851398063046664) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14563860629) (lf 128649974579211) (lf 14563860629) (lf 14563860629)) (node (lf 93696104730989123407855654) (lf 100064014762038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 1130512368456482842) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007277) (lf 6789095450437302304780) (lf 2007277) (lf 2007277))) (node (node (lf 12819095703) (lf 1117021359777448042) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 136347898544200) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 1130534359763107882) (lf 15101305049) (lf 15101305049)) (node (lf 3244321) (lf 8191102047635353419796) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 7305658340891777351716) (lf 9740205138888510980100)) (node (lf 10920940896786848186376) (lf 7896161321232462676012) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99740291179273090748661770) (lf 1053967664647323748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161865) (lf 7305586267904576503816) (lf 7584161865) (lf 7584161865))) (node (node (lf 1450129) (lf 981879286095626284) (lf 7969876242132420296752) (lf 1450129)) (node (lf 12819226795) (lf 1035926877858742324) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1103509461450686476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007251) (lf 7231952413996934955016) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397651) (lf 1117004865827602443) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 8486484160886587736122) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 138001997414432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 7895981168451274506268) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130522266074546232) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 7305604289999667413014) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 891795194289324054) (lf 286725)) (node (lf 12013854883) (lf 774704906270769180) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 981901274516242516) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1130511271360757822) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 352267) (lf 3277151) (lf 8560054952304818077732) (lf 352267)) (node (lf 58827831894059) (lf 963864885774172204) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 9150639029324633423974) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638249700) (lf 6051225685288554807304) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 8191327243009885143088) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1116991671688364084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 1130493676355878932) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 8560117987306438590472) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 1026937272333533268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1008908578629353530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 138004682096672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 7969741114352389636108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3522875) (lf 738675003700281370) (lf 1204359)) (node (lf 125905692565637) (lf 837755301054070812) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 8634058128869695373398) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 1103500669249847366) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293082253) (lf 3506539) (lf 8560262117887677497380) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 1116987273641852972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 137997836353544) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234498218) (lf 855758700152094728) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10537312403) (lf 1008906378532012043) (lf 8560289150480558047288) (lf 10537312403)) (node (lf 12148170915) (lf 8265096208204882935862) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1130534358286712852) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 8560181037701221892104) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 1053962168901124186) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1026937269984591944) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1130534359360454692) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 8560172032700990390284) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 7969786158045244817434) (lf 2483134469)) (node (lf 127005875364007) (lf 9150593952646429409308) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 8634085152666482901082) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1130534363923857512) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385031) (lf 3187075) (lf 8560118003799113007142) (lf 385031)) (node (lf 95119232770189) (lf 98963563282484) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8781388844198808289288) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777044239291965446) (lf 1116994971498381370) (lf 8781695125257353756746) (lf 10256777044239291965446)) (node (lf 101716973625493) (lf 9150593966940080570422) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1130531059885998102) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7010429357724455305228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128799) (lf 125353654616164) (lf 4228128799) (lf 4228128799)) (node (lf 9224227823600260169882) (lf 125351842578504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269373654) (lf 1130534359494672422) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195163) (lf 738671705165398036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3490133) (lf 891809487940616224) (lf 73735)) (node (lf 3825606693) (lf 7822257251347178405932) (lf 3825606693) (lf 3825606693)) (node (lf 12101532526851584983048) (lf 9150612004428334268512) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274597) (lf 7231790284410349322248) (lf 7047274597) (lf 7047274597))) (node (node (lf 1140957193) (lf 981870490002604060) (lf 8560081977201117233194) (lf 1140957193)) (node (lf 3154468903) (lf 8265123228703135580212) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1130496974353940492) (lf 14295916691) (lf 14295916691)) (node (lf 7584210993) (lf 7453250292487068925960) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563844233) (lf 8456306699) (lf 14563844233) (lf 14563844233)) (node (lf 101717107957927) (lf 102263037689914) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 134701180551200) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523735135) (lf 738667307118886924) (lf 8523735135) (lf 8523735135))) (node (node (lf 10625756950164884652048) (lf 136348770959472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12752191664) (lf 9150566957436944203852) (lf 12752191664) (lf 12752191664)) (node (lf 6778806307) (lf 1130512369932877872) (lf 6778806307) (lf 6778806307)) (node (lf 3260711) (lf 7969885233938512265236) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8560027923010472411158) (lf 155659)) (node (lf 8338730055520019054755) (lf 6863008536317934354460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734143692867) (lf 9150593983432754987092) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425509) (lf 1130525565012131902) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1400971) (lf 3375461) (lf 7969786163542802956324) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 8634058105779951190060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173263995018) (lf 1117021358502314090) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1925227) (lf 6789095448238279049224) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 954862082686615563) (lf 8781695110963702595632) (lf 10403111059)) (node (lf 7583703085) (lf 8486340043499488362550) (lf 7583703085) (lf 7583703085)) (node (lf 9002984002601856041108) (lf 1103483073708097556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859795) (lf 7453340364479616499720) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1117009265149542484) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 1035930176393625658) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 1103483074781839396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7969759128750899150860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3309887) (lf 972862187813208090) (lf 1335435)) (node (lf 1026915284114751620) (lf 1116978477548503068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 8486511197877514797142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 1130531063107223622) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479093893) (lf 3342703) (lf 7453250308979743342630) (lf 112710479093893)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 1130494775062216712) (lf 14832738501) (lf 14832738501)) (node (lf 15906726117) (lf 972852292208558088) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312389) (lf 1053942377691824182) (lf 8191237178713918963774) (lf 10537312389)) (node (lf 12282388627) (lf 8634040096878999814198) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 1130493676490096662) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 8560262102494514708488) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 119855223881739) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 981902372551442504) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130504672680280102) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7969903243938975268876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 792723697592205344) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8634112140179386712092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575395639430) (lf 1026940570264436826) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 6051162634893771505672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 8191237165519779430438) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 918833288486420532) (lf 130304007577741) (lf 130304007577741)) (node (lf 1671312) (lf 1130525561388253192) (lf 1671312) (lf 1671312)) (node (lf 69826438324303) (lf 7010510420318724866056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282224791) (lf 116553870278663) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296204436) (lf 8634112154473037873206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348809) (lf 1130494776270176282) (lf 53332287348809) (lf 53332287348809)) (node (lf 9187586568371679461560) (lf 7969660049559096819724) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375596059) (lf 126451354222603) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070832476190) (lf 126451354222664) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610177982622) (lf 1130511270018580522) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375389) (lf 999880487445200916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3473751) (lf 891817184522125344) (lf 1122439)) (node (lf 7046897701) (lf 954857684640268332) (lf 7046897701) (lf 7046897701)) (node (lf 58829174317131) (lf 9150639026026098540640) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274569) (lf 8559955857719852957704) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288473609) (lf 85769423388683) (lf 8560262121186212380714) (lf 3288473609)) (node (lf 7449468967) (lf 981883683269722164) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1130507969470382092) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7231916385199915925512) (lf 811091) (lf 811091))) (node (node (lf 118757323341960) (lf 981896874993221643) (lf 118757323341960) (lf 118757323341960)) (node (lf 135802505339063) (lf 918836587021303866) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885015) (lf 138000520839200) (lf 16711885015) (lf 16711885015)) (node (lf 14093884494345342271550) (lf 891789696731185164) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1297089471455658000) (lf 136347898544135) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1507504) (lf 9150611993433217990732) (lf 1507504) (lf 1507504)) (node (lf 15369789635) (lf 1103509463866605616) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 8191327227616722354196) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 7305703369191469744150) (lf 548883)) (node (lf 6778363941) (lf 8633895967397272535068) (lf 6778363941) (lf 6778363941)) (node (lf 55531042086981) (lf 1026937271729553492) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1130512371275055172) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42333143965709) (lf 3506533) (lf 8560118002699601379364) (lf 42333143965709)) (node (lf 129204361732267) (lf 1008900882047959084) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1103458883646619656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 7969687068957837836296) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161240211) (lf 1026919680415924276) (lf 8781532985775163473976) (lf 14161240211)) (node (lf 11879686289) (lf 954863182198407222) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1103490770289606676) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 7305793433487435923464) (lf 2040053) (lf 2040053))) (node (node (lf 120409073885339) (lf 1008923970718318603) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639541) (lf 1116994970223247418) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029609626) (lf 1130511269615927332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 8560081960708442816524) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3195205) (lf 6272640667264605274138) (lf 1597603)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 1026938371241181270) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118569510) (lf 1103509465611436106) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7526974222789667537028) (lf 3506547) (lf 8191147093527231856678) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 819754095744565300) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1103483072902791176) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 6272631650169745866760) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 954865381221548043) (lf 8560181070686570725444) (lf 14295408773)) (node (lf 31339638464533) (lf 8265123229802647207990) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1130504671606538262) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321998758028) (lf 1053965465221333003) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276715) (lf 117656200593480) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 1103490771497566246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 7231799298206673846292) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 765703198936973344) (lf 13221568645)) (node (lf 2617548809) (lf 1116978477548830748) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745223) (lf 1053962167089184858) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394278) (lf 7231754255613330292744) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 112159246352395) (lf 8560181054193896308774) (lf 1433745)) (node (lf 1062946280693907596) (lf 9150539922645040398388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (node (lf 110621361578709332299202606) (lf 7969741112153366380552) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7896026205551422750854) (lf 123151745351691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680295) (lf 9150639002936354357302) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 7231799293808627335180) (lf 2056379) (lf 2056379))) (node (node (lf 10671579287) (lf 126453166358630) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 128651317035080) (lf 12819325103) (lf 12819325103)) (node (lf 6510288929) (lf 1130525563669954602) (lf 6510288929) (lf 6510288929)) (node (lf 3522845) (lf 8560027921910960783380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3342681) (lf 6494001601647080685604) (lf 1122313)) (node (lf 7046832137) (lf 94566456295468) (lf 7046832137) (lf 7046832137)) (node (lf 58829979639883) (lf 1117015861346893920) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 6493929528659879837704) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187981) (lf 85771236130844) (lf 8781478938181588418608) (lf 1187981)) (node (lf 12819243183) (lf 1008905281033994292) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130514566540247052) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 8560081958509419560968) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1035940073810214988) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 8634040099078023069754) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 134703328296992) (lf 16711950553) (lf 16711950553)) (node (lf 991345) (lf 8560027917512914272268) (lf 991345) (lf 991345))) (node (node (lf 2886000675) (lf 6641602571436743295004) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1117004865827897420) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103490772705525816) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 693636808134836246) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8191237156723686408214) (lf 1138821)) (node (lf 125905692565667) (lf 837755297430192156) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 116556689178708) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229124) (lf 1103509465208782916) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 7969885242734605287460) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 9150611975841031946284) (lf 102816082649251) (lf 102816082649251)) (node (lf 182524098150412) (lf 1103464381204840456) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411962027) (lf 747672307484590088) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801122309) (lf 98965375664180) (lf 8560181064089500958776) (lf 46732801122309)) (node (lf 3959857203) (lf 100064014434358) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 1130522263658627092) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 8043492070650799079562) (lf 1008926169741606923) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515703) (lf 1117004865827602504) (lf 1515703) (lf 1515703)) (node (lf 14832853205) (lf 1103500666968145956) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8781478918390379118604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 7305658335394219212826) (lf 1409359877)) (node (lf 30239724199971) (lf 8486484144393913319452) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 1117010363386036310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1103509466953613406) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 3408249) (lf 7305739406784581795878) (lf 253969)) (node (lf 1351106279510409228) (lf 837768494254080052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1130511267736879112) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 7305649318299359805448) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 8191327255104513048646) (lf 1237015)) (node (lf 1387137825643986964) (lf 9150566945342316298294) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571222) (lf 1130512368188047382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 120956816359564) (lf 123153758814219) (lf 120956816359564) (lf 120956816359564)) (node (lf 1126004372998078634) (lf 119855223881800) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105785658228184424395685918) (lf 1103503965637296166) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 891803990382395424) (lf 11074183301)) (node (lf 7046832167) (lf 9150395803058917769260) (lf 7046832167) (lf 7046832167)) (node (lf 48933166948361) (lf 119855224062042) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 8190984947447971807240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 954848891969896476) (lf 8781623047872106397734) (lf 1433735)) (node (lf 3288719403) (lf 8634040095779488186420) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 137998104789004) (lf 6107586579) (lf 6107586579)) (node (lf 16040935598) (lf 6494019600652427411464) (lf 16040935598) (lf 16040935598))) (node (node (lf 12416376969) (lf 7516782603) (lf 12416376969) (lf 12416376969)) (node (lf 93696104730989123407855638) (lf 1116992771602710582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498068) (lf 1130514567479771162) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2007261) (lf 7010456379322219577356) (lf 2007261) (lf 2007261))) (node (node (lf 14966579351) (lf 128651317035019) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 954875278705459276) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958095064) (lf 1130504673351368752) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277089) (lf 7969822183543728963604) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79174032212100) (lf 3473755) (lf 7969741127546529169444) (lf 79174032212100)) (node (lf 1400875) (lf 954857686519414828) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1117018059967430756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032777) (lf 7453160220494521352200) (lf 8121032777) (lf 8121032777))) (node (node (lf 1204243) (lf 1026915279751708683) (lf 8191237171017337569328) (lf 1204243)) (node (lf 16040452267) (lf 1035926878798266420) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1130534357749841932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007219) (lf 7305739390291907379208) (lf 2007219) (lf 2007219))) (node (node (lf 50029725442067) (lf 1117004867103031372) (lf 50029725442067) (lf 50029725442067)) (node (lf 135802505322663) (lf 8634058113476532584506) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 138002265882656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 7010510422517748121612) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 8412679184486756958292) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264581) (lf 1130525564609478712) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440941) (lf 7969687076654419230742) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p39880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf4917523385021d643ab875301a2035c18b80f705ae48c616d922f83fe0ab2913c8c7107123f60c480cf11b71f1c427c8c90f5100360c487c70f961e0c3c587a9109e033c006847a850323f49068ddd010e361c90088db01aa03640f081dd03b2390c6a48d6523e647dc082828101d203b467f8cd500a202e424a84a7096638e4711857d07ea062423d92218f9622ac4274281820a01a404387570eaa1d4c8fc80cf05020a0c5ca818716fe1f142da877f242f1f640f351f9820a01a490b48db9b0e47e446d922107dd236e8fc921b244e0df46e38e0511b60fbc07c826119a9236e9068ddd11fa236c8fc921b244e0df46e392131c0a096c07182f71be5236e3ad87570ea6022c04681bb11da0a1446d522d83ca48ae06791fb0fb148a60ac81b8a44f47e490d83511b0e48049098d4900d20fbc8e981410f721dfc3ec922103ca039407480ed19fe489666a922380a201fa910c1a7243e35948fb81ab01ea33fa90fc7570eaa487604681a0a3ef47dc0d5808b19fd486e3ab921587c60bdc1f752138e1a1c040388073071247ba8fcd1f907ca37ca8fcd20d1bba23f41588da7056633fc02d808b23f20e946c3921119aa48540d380b5242647a290ac06701e2480416f8087242a07840ee81d91c8635246b291f32433041406792178f4e1ea43d5877f0f061e1c3ec87c70f7a079c0c485b3028548563ab83e324270dac12e8dc6a423016c045875b01e608ac05a803302ca06e4901c1d9239947e61d288fd241a37743ad80d701b6038418082f71b8e37cc15882b31b4e33fc02d80b504ba33541158165006647340dc4a8b8f7e22ac3f34a858f72231c3c849fd8fb6242e46487b491fb1d5c47e8a8512160e644fe83e292172a141f28df311fa242c3ab822d1b4e094c6e389fd06d60f8a542c90b1c0a2a141168da704da099c66a8df313fa03e418c4a859c0a23f448587570e1a1c0437c83490696017c11781fd13fa371c1f1838904c2056466a49fd92160c0417b8dc71be6096c1298e051b4e0e9411648fd91fa27f454548fd8eaa23f490187530e161c0406a81e103ba07647218d491aca04148fc8e39231a38c42a2851d1509483e46788b295171d543a9870b0e0207840ee81d91c8635246b2857d1c72463471885450a3a2a2a906c7570ea608d60478234a417129c24751d381fe04148e952098122124a903c78f0fd127f63ad87550ea61c2c38080d501b207840ee81d91c8635946c385b90afa47dc71c918d091e15144fe84a70375228646588a0a40b056c1f751fd8eae1d548fe423585fa0aa2116c22d004608d2901cd87240307043ab8755038607146b28d4923ff02348fe51e58b96390a485c90b23de47928fec10f034947ee46387a6a3f335946c391f723e602143ad87550afa27fc0c481bb03721f2c02c80b90f161254427847b07ea12cc71151f7834e06a40d58d2719fe47d602c80b4a3e71d543a984c3097e47c6718918d1c7147be3ab80dd01be0f8a8f2c90b23d2479418082f71b8e37cc12e91bb19a9479648591e9237633548f28e0507ca37cc12e82691b8e47b68ef8da6a3d715b429f51bba37601fa8f4c75723cf035406b83e2a3cb09b41308da71b8e478e03991e18602477e0fe82489217242c8f08cd500de477a8f0d1cf0e021be48f083a30e9547868e7890b0e8e1a04702826104da371c6d38073060207f412551cfa3b6473a8efd1bb00fe05ac8eec0f907dd476e3b891d98eee2aa28ddc7590e121be402a80570c49242e48587010df246ea8eac025006e08aa485c90b23aa2a9a8ebc05722c9475648587731555474e8e68d64a3a303cc03f51cf95561dcc55351cd8eae1d54549c08d0349242e3b88a770eaa2a4c3ab8a6d121638f43ad870b0df2154c2ac8a8b150614348d9812b0346281c0c08d64a36346c440e51cb8e36159c3a651c9840e082438a51c782a60e220d8c1810361471645f91c3919620328dfc71d237d4706396843d0a4146fe191834aa37b1cdc38b91bb87421d328dcd17f007146de09891b4902f233c40b51b58e2e0c941d4834aa3671c6c27085690b5a04cc28651b1919e202a8d7c4d709f522d645a86f4a35b1f44431c8c110c546ae42f8879919e21e2435c8cf10d546a63ab83c107860cc415351a78fa2203e460880ea34b0eac1f451a389b61602054c5af015206ea8d0c7090df645728cfc2fd0549467617d82a6a337152c8ccc4d509f1465e0108035085d465610081ff0789464e1e083c5011e07fc17e82a6a32314dc2978118a31f1004245518d8122100424943c58eae0f128c5c0d50b9520a64638828a31301d422587390891461e41f918591561efa8c1c44b0c7318e43218714a3030c941a4517f8402080c38a517d80ea11228bdc0910ea6124a3a7c7330e9d45e63ab8b9aa2ef1ae43b147518e2e1d428bac7530eae2e528b9c06f22e303e403f516f80de01fa8b6c129043a00e22a1c2f90dc1122e048848a8a7b150c382853ca2d717643b15169998e15f4667516381220fec8b1516780ea0fe4225516580de03ec03f51638942122a8b0c229044200e28afc70b0dfa45762d78762a2b708141524891919622428acc70b0dfa455e35c91558b4e1d8a8a9c7130e0a075c0ec8386a2a311d42c248cd919e23328a7c117033d139e27284e7007145362d984db0afd452e2a885531631) (ReplayFast.packedGroup 6 0x1e9c06784c1098a09748e8c7550ea6331c8c68cc28f0f0004172800d25664744938878703ba498c6a78d6b0386057c0ad8caf1a12019c0d4922c8f0f003493891d11a621e1c0e28d6aa4e31d5c3a98081010a021c6a78da903b249c28e8c0f11ad51e1e0068d3100d2000495982e5019e1e9c3d5877f0f0e1f643de91d11b5235ac952d2a500d21d543a981430a2a07b42e885c71b8214742d985b71b72316c8c686911b7547463ab8753011e0bf415482ad246a008c01481ff1b1209a48e88caea56b069c0f252b38eaa1d4c26084c5256336ec8c68db8a55f01a4067925502914a9607f810525494ab619c91b107654aae467881ca55318b43188e2ea54f03bc075920b19314a969018d4ea5471d543a98091231a123c2538cf4a54303c40778ca6a53f07140e58d4aa53b0ac4671480d901a0ce294dcdbb0c62389294cc8c90f394a5e9058ce4a52b1d543a98d4f1abe18c48c68d5c97271dc45c952938ee23162907c605111f1bd4907888e8ecf1d9c62d529180b602d2947c8c90fe14a360e181ab019e0284945c7a7118e1e6a944c08b00a202d2943c7570ea62e443608b8ca50b1d6c91452838eb6014402981bca50313042628e24a4ff1e1c93ec7ab019d49ee45d883ca4f301ac0368db8a417022c3aa8753241549de1fb92758a3a1112935c75524d549ce3ab8753010a021c6a98dc924e3473417e926f80660ab2936c2fd055947f60e181c51aa647f469a526b8a6e173a934c7550ea6130426292679bd246346f352658d220fdc2be8480a4c702348fe5261a31a38aa92fc06924a527fe07f810524063542006c001001a27fc1f7525d80aa459292dc05522dd202640480cea4970414929522580d20502693c09101c527fe91a920d060201cc3ad87570eaa1d4c1b583e3049203640e081e103b200dc0f881fd0376124c69392251ade354c6748d8d1b9237b46f481ab0afa0ad44ff522580d24934912925b24960ac41598ce2a4b70b946bf8cf71abe38d407881ab098e4862912c75b03761d546738d8b1aa235b46e98dd7056e06ac2be89fe9a4f077406c920d244a34ca006c30100e600340fe8d2707dd496692a80cea4a7494c067525791761ef292ac7bd11761eaa929c78b0f59380e7018cb904ea334a701c27304ee380a404c7af06261e3e3c78808a4a349446b081d31a5149460e581cf1a85493e3488d40a49b02140438d50a47f231c3dc521980d248628fdc0cf23f61e42006c00d247d492628e8148a47f0fbc910c30100e6349e1b58248801b1d64180808b05020b54000875b0eaa1d4c0118033006e480c91f80d50382078405c80b5092606e424a81a7001a0774693400d8066480c0f8875906020a0416a808705d64924034800d249a354c6f68de9020a131c2be869108fe48840c447cb91561f2a926c26904ce0ac49258dfb02ca331a925c2eb010e1d543a984c10d222a3c14687f10f061ea406780f11a9615f46c1400d9b1a35346b48da11b3a0414078800ca47f0c043ab923ea4931d64180828105aa1d5c91283e306d60df469b8d3504ce34ba912c033240600dc3aa875303c207742498d351a5e34a46a08d4305621a442be8a8e9a4f349c6994d979b2e32ac22a8d9a9a4f35b46e48d511bae374c07882e5010a0414006c4c70afa0032140c7570ea64922000c7590eae1d4c14080010116349c9238301244a0b54924c205055948ce0fa80870966129c7118e39009e0fd400d52259a4e491c1f28e0500e6369c000923304da4892923cd271b4e00049198dc704ae33548f2c06f2445474e02891648f171e2c3df81409a4f000414082c7059637746f9808705be474c0e081e103ba07647218d491aca361c8f9806901e2033c8f28dc701e2097412d8cd51c0a349c8fc524584920d440a05243860248fe1f1836b07dd474e8e981a7243e35940008281059637cc8f28dc704ba096c66a8e051a4f05946c381a91a4d47960008281059637cc039830103fa09241b58e0504e6479466a5201839605028e9d1d31b0d4796000805b00de48cc03f51d380020a041658df30eaa4804078923f0602371c035924319aa49141a8825b1c0a0db40b58d491c7a474c0a087b90efe1f640f385d10ba64792922d23f0602371c9218cd500d6000414082cb1be603c490082c71bba0b7c04387552436057c0f28d490fb2474c3bf87a70f72033c0a191f30a2a173c721524380020a0491f83011b8e0b2c920c25d1be548fe0008281059648ee3ab83e311fb0e7c1f7400191fa036400048fd99fe0a0491a8d8701d20bdc041875b2476377447e800101ba07840ee81d91c8635246b281bb0356041403491f324021d4c8fc80cf05ce371c124835102821ee43dd877f0f061f643e381e70312061c2da828714a9000614092351b0e0bdc67f82af0eae0f8c1a88001034e06ac90f8d64800303a4900808303ca1f643ed877f0f061ee43ce809f00020014022803d0282349c66a81591a9123f6140923505ee48cc01480e319fe0a046c38033240635940d5923b1bba1d6416c81fd1b8e0b9c035803701d2480404187550ea607840ee84931c86352471c91f3020a15f447e523d91921f1a91dc281246a0bdc3ab875305820ab401992031b4e0a041578cff008e361c0749201010635940d5809f0f3a48e63c192378fb6079291ac7590eae1d4c16b82db011e)) (q (ReplayFast.packedGroup 6 0x1d5c5318abd162245d457889411286031414081d907c60c0417b8b710d9220246ef82531b212dc60d08b598ea61d5c8ba8b2f87562e4a140c7550ea61d5c5bf91750eb61be43858d030372288c08e8b710a1a15cc2b492e1170903163ac92bd1aaa0f946a98b2f1a9a085412980c51a9e0b541808280965f4af41f28d5323c2353c12e81651945298e3a9875703422c4437c870d074a0d241a58a630d92355a531c7570ea6250c3aa8c7c83431d4c0d091fd071e298c1088aa31a3d298e6378757034247f459781d907c60bf495e875307ca0e3c37c870d0eb20d3416a8ab514c62d0e18f821525592cbe3a983e523d224bc5ac8d53165e0bf418083051aa21e1c0fb8253190a3532597c7550ea62cec5ac87010eae1c2c95f83e303c235842dc85b5165e47ac5a151fd8ea6068493991fd16ad49ce3a9877116b147f63a98b590df21c043a685770eea2d0a637cc6f07d1347e1d28ab498df1d4c0d0881d96b21dc41d58b56834320740d086c907d1202637c870d1a9e36bc95e834b15e11b268f783ef24360bdc0ec81dd1aaa34a41aa91df1a9d068640e92fb0eae0e940d091e907ca31bc1f180db05ba0bf418083050f0e08e46429263240600cc010822b055e1b246b7825d24b6329a364c78700d6000492d8809254209746588ca1038a1b22404d27323fa37249348cb5051a03b44044c8580021d6c6a58d531aa203c412e8ca31a3e01543648165055e0acc0dc80b519b931be0d092fb03b207740f08c6f1ac106861d2881d25f64bdc6ab813f25fa37840d081db1c1e31be1d5877118dd068604687550eae06940d0875b006600840848c8504554bf618483ea990b0b2c0df47878f0e36aa40ec6f90e1a20741d2834898fb04a409881a2903b4bec40e8af18df21c043a9838f072a0e44581874d0aee1dd4578487b919621ea40ed2fb0e560c843a9877125fa0ecc40e8821119e2304405881b06720d7410c825904a608f463e8773191d31f637c87010ea61dcc63e874b1c220f946f84c7d990a1a0463e52fda5f61d4c3b98b00a5f71d4c97d92eba5d6324a97dc75313c21d5462d83210df21c34380875725f60e3c1c8874d160a15bc2bb834b187a171c6388129026216cc0d18d60a5f71d4c37c870d0eae0ecc40e88cf10160eac6fa8d5503b24af41f1834b06020bdc5828daf1bbe094c19c4c6f8ea6324c3aa8c590e021c2c2d885b90b6a30ec8f58c6ea5f31ebc06752f79aae498c69c52e18b8e4b8297acd3724c63552430c8cb10c14bce18f833aa5e30c7c1d952ef8926382a976c2ad1b994bae3bb8c90a5d30c7c19c52e79c16130470952e3811a1d4c3ab92e2a5cb07641f152e385560aa401980e123994b862da8d60a4c7075c93152dd811a1d543ab92dca5bf02343aa8757007a00fc6778d1325bb04240da81a2a5b70c841e583b2a5b312cc05c52d7860a1b7a3dac7b511921e4a96acd510d22357a969d16919454b46062830907dd4b3616f82e11b5149260348dd71ba227fc0e99248a563130c25f92b0a57f1d5c0ee836d07c54a260799288a57b042490140c58612031495cd2110f0d47d606a80d923e94a7e94f92b919b206a466e52b9835e06ac681529f9a0a352c0d68cde8f071d5c3c140c5818a48461828a8f8ea61b7a52ec34704551e0e1cf83e2818b1e0c0628d1f0382473401a808d0eaa498c52e8001241a1d4c47c8691092629ae6bf81c51a812976062878303821d543a98757151e29ac129818314ba347e0af8d0694bb1d5c3a98a6b071e0f2437c870d239a00cc01081090f160d3452e8aa3863e4ab23c5c3a5045503163c180c503820b84035920d0eaa1d4c3ab878b151e29ac12e825f257e060c6588cd3194607dc8e6828d0066008401a80ff02121fcc117917b193a22ec30d8cc70f0a32fc1fa804d00351e2e3c18001241a23e45518d07011a1e2a683d29f1a52070c6954aa38f0607049318d1f03864ae247cc1c11ada070c0e28d5124c634ca3c5c69104ba07043aa87531942331c0e58493194600d48e6478384ba094c0008237241a4b443c58cb115461e0a3c5c25325a24b3495e80010efe0b84035920d02ca23e46c58d2f1a0e021c0fb81010f161b4a47cd2cd241a4b4c043808311f2339c1cd9210a5a7094c96892cd00021dfc170806b241a4b4c69989ff02821efc45587ad019e130426292c8a5a7094c96892bd25a60002369c06b0f5a1f9c06786d304814b4e0fb86c8a5a3039495080f124b635a2966d2bd00020e941a891e9241a094c12e8239259a1b246588807a4b6362a364c2e100d6021c40386c10d924b3e1468809819e213c3f84807810e0b84035880906261b3c403828d0fdf231c3f752cd81d64a840788cdf242235a295ec3ab23b34764555529da57a4a7467352cb8bb61502551c4c1098a47423c1c06b00020b9404380cf0f521e0c3f881f70eaa1d4c3848701051a1a4466391d1231a18c432f8aa30d822022964c7550ea6374c8c68dd0a58f1d543a9848f25461254962c03d01414b0e0fb863104814b0645d87e4a57f094c12e8caaa57b0adc1598d8a8eff1d5c0ee836d07c60bf43bf815f25411dfe931924d0efd4aee3ee92b791761e523bfd2630efe057c68fc25d19451dfe0af815b02c64adc3bf87d91a3e4ae612e8ca69a3f1d540f281ed0352174468f85cb0ba6348295bc06b05ca) (q (ReplayFast.packedGroup 6 0x376c314864724ee37428efc0e101ba477a98bc351262e11ca8f6c35101c203748f6531781c203740338249049e07f431492771b4a38c46d3864704e2391a6d2c6530d9a366c1388e2e8d9309a413b8da488e708dc0bb8b9303b6076493181c100ce34c46958d391a864ab4076931f1a66021c17480cf0f5622ec41e86c906a24c5c6a086911a921b346a3847304ee34d298bc0e101ba036403387550ea646342498d3f006e0fc41fd82511a7a18a493ac4550881338e314824a8d93498c0ed8d43263e076469c82371a624ab469982e91a5603b40e08067010e033c3d688ab105a03843a986c903824cb2366c0e10ea619043714473a4c608dc69892ad1a6605dc5c980e101ba03643aa875303422d641278d2f006e09c42498d471a8219043488d48846f05dc5c981db03b2498c0e080e101b2019c3aa870d0e021d4c3ab8237071a49d43668d2b1a72350c07682ed263e338c9909317019e336c3d387a90f5600f446388c911761e6c3c087e504ae34bc9398d3303ee11cc12081a30c52069c371809f1a920a143b68b1499c707641f546cd80ee338c36680ed254235ba366cce324ea05dc5c981db03820384033825d04ae35bc6c686cd11561efc3ef92b4a63b131c8f953139afe46346be4ce384ae2dc493a81db0382038406c80670ea61d5c98e82ed264a4cac6c58da1260a0ab467181f10dbe020c9898da7265b1db41e8532b83b649cc6eb927303820354070875306321b7c1658ddd19ce131c3b68083019e0f443d69329915620b2993cd6d24e635a25b8c0d501c203b40738d6916e2337a992c2ed24ea05dc5c981db0382038403387530d9a22ac3df87df105a0f4495a8d830eda4c8e36f8d86a56b070406c80670eaa1d5c95a531da4ea05dc5c981db03b2070407080d900ce1d543ab8d751b2603b49398dcd0d9a22ac3df87df256b05040f280ff263949d60bb8b9303b607640e080e101b2019c3aa8753256a0d646ba8e0f04ba095c11d823d01da37846c992731b9a021c36f8e13098e1a440678e0b0f56463424988bb1c120fc441e9274a56b07641f59263262e336c01e81db1a864c7c0ec8d3905da34ac07681c100ce038499080cf0f5223243c087a7118e1f643cd8177172603643aa8757047211cc95a81a288e7498c69580d90eaa1d4c01a80ff0212124c00d8d011a8211cc0d780a0a62f498c0ed8d43263e076469c82ed1a5603b40e0806701c24c8406787a7118e1f6412b8d2f262e2ba2990c087010634cc9828cdaa63f1d543a984bf098635048c68d3ea63b069c0d1531b83b235d407681db1c1e070403387550ea64c6c689810102861474704918d1c16022425f80cea63707646ba80ed03b6383c0e080d900ce1d543ab92dd021233bc0d18083034e033c25f84c3258e382a98ccde106b234d298bc1a724c607040f28d2aa62b07040f28d688d9b0b9c0fb80870ea61eb43f380cf048218a436686e323e6390a917c75705ee4b92427c01b019e213c3c047f791121fda6c6c7530eae36346e4808f245d4c4e3a9882b105e22ec44487e50f5e09040678629098e47cc988c2f90dc54c3e9878d64a4e707fc939530f875e3772986c4931bd14c2e118930983fe0b5a983c2f31b51210e4188842a60b022c3a9875705860aa2518c771146147168e292e8a5174a2c067530380b60b1c980c1ff04554bfe3d480ce91b70ebc06788db030d4bf60768d6aa5f7040c0808d4f24c634c297bc1c1243e341a970cdc9075e3782956c08f05014a460d381ab15d233b2939c7530eae023c16082aaa45707f491051fd8ee232028f5c05f03fa08aa8f0c3af030d45c603380e722e145d607680e71ade35a45748cdea2e3027c03e8d63a56e1e7a68fc1050281340e1d7828a990b01cc0d04c7d810e0a2a406c8cb101931be8e68109037d2af6046875b0eaa1d5c010805f00b62af261ec2f305590a063a9875705012e4e062881d00ee0e7c931870d0e0205b495e8386903f232c40f4adf80ce03b40e281e50282495c3ee481d95be20746818c3d1726328a61ec0c515be354c139839f1aa92e4e0b283ee95bf20746818adf170b01bc029917095bf03141a887550e021d4c3858ca300ce2b7c1ee83e507b635549098d4b04da098413c80ed1a9a353c6b181fd06fa092c6948d070c8e35740b98b851ac2151428e8147184e1ee446387d9187a16d40f64b858eaa2e142b685ca970b1d54597c5db0b8d2b7e062870d0e022b7c1cf838695bf20744048d028f471fdc44487a2948b191c226481d818a0e7c1f7875b023620746aa839715be06e419b8d4d0eaa1d4c597856f0aee171c6b08ae9253e295452085b514892ba60458ae8965f1d6c0dc875313ba294c94f8ae981ea0b2c9484adf82361d6c37c87010ea61c2c286874d183204740dc8a52903b046c38686f906961d4c40e8b030ee22c1240ec7550ea62ba458286f90e021d342b7857715be171c2dc8d608503081417d82ac818b03141408b2f10391e363fb801b11121e325b8c2cb06312cbe1e583c9165e0fa25acc2f504912cbe3a983ab25d51fae45887ea95e300840288abd837e068a40ec0c507920fa43a9881c94c748ac0f5494182ca0fa2404c15b07d11b2636f8d4885031d4c3ab9175018a0f2459783e883430bd48ef40c58ea61d5c0d091751622298c57880c516b237d2062c7530342) (ReplayFast.packedGroup 6 0x355404280ed0382036403392732522372c0f291f905ce1f7c06788ab097e130c3d092c71bf511ce11b825d08e6354c13083e51aa911ce0e0825d01da019c04281051a3e2b7c3df81a7035622ac3d687e704ae11cc1f2877d04c233b23becae904c236421a9c0ed046e070403383530efa09746848d571bc2041468f8adf0f72069c0d588c7165e33bc3c8807d15d201046c94d098efa0d4c12b825d027e1c34380838d046e03843aa87090ea634245c98d531a9a49cc6a886df1aca4b54348918d252a197c5a8cb530d822d42684c1c101da0bb412b80e100ce1d543a98085020a347c56f87bf0f7a22ac45d87ad10560fac06783cd0dbe0ebc0c08d050f2b2cec3618b3c8efb0d4c09f823703c6070407080671a9e36c40828d1f25da2b7c3de8ce5034e06a445d8d09105647d497d8da905d20ebc1e64353827e08dc0f180ed03820384033877d1a9e36c4042810506a636bc9768ce5262a069c0d48d0923ea0abc97d8da905d20ebc1f58ae91b1205a402081f51b7a0a2c3f987f1117623243ca87bd0fb601f40a1854f03d94c6e0708a8ea5f74c1416392faa62b4bb467282371a9e03b40e080e101b2019c3a9875725b20ebc6d482ad260a07fc97dcdab04d23622976c2371a9e021407681c101c2036403387530eae06ac0f292d90fbe0ebc4558da90f420aa4157803d013d4b66082808525be061a3bec23701da070407080dd00ce1d6c1ac8d57258a0214082877d034e06e40dd81e500b20fac3ee87df260a22ec4558dcd0f0a1e543de87ad05ce050c067851525b201f400d843b07e2112470452d981aa036402080431b26381c16592d88efb0d649628b2f046e355c0828085027e078c07681c101b2019c3aa875325f601f43c888c70efa1ee400d814307e2145424985c71c16174497652fb81aa036401d803d008633bc97e8e06a5db08dc6ab808501da0704033807d0f221e5446388bb0efa1f7400d81e707ea4c5470352c581c203643a9875703e207dc9764b2f827e08dc0f18755258a381c22a845f1c1238342938b2ea58b08dc6ab8105010a04fc0f180ed0382035403392fb02861ee4463879b0fb24c540f385d1099a125425992c519dd4c5606a80d9035206ac6898cef00b24bf625980b6a5f703743aa85150b8e176c706851b1c120fe422452df8eaa1f243e388bb11921ef43ed814325bb079c28a85d10b8d390601e8e40a56b18a43714e418356027a682cddd24e6369a239c1c101c21d4c6c681f705ce033c12092690c520a0e3718df2846f070407080d90eaa1d4c3ab81db046e11cc72082831b8235ac9908da925c60ab41578033006e068c24981a71b76022499592fd03ca2b7c3ef92fb115634243d092dd013e3392141c0e10ea64ab49988d0526360a0a682c08701060224673879da416374a141d2ad03b2070403382831b9a35b40768d050f3a033a682d2ad01c21d4c17886df1bb91e7623992ad1ada03b4720933285071e74720847303b207040338283000a4b7c0a082e924b10a0e3ce93311c8211cc0ec81c101c2037406c80670eaa1d4c3ab8283034600cc01a80ff092605043df88ab0f5a20fc06782e905d6092c7058e130c52194c93b8e088f3b039c3ce4abd85d20b7c6f0428383b2070407080670ea60a0c3ce8abd019e0ba417586df1c252af672084730382019c3d387ab118e22ec3ec87bd0282040495a8cdf25ba34123cec177172603843a980ed19be482c9918d7e8507069c0bb8b9303b20704033875b0126039c0df879d055e0a0c15a80cf0f4e231c3ec931507d207f455e8a5c8f3b039c9988e4108e607640e080dd00ce027c3cf879d117623243de87a9028e033c28a851d05d20bac7048e130ca61132998d2ad1c8211cc0ed81d90382019c7078d831bae03b404382e92662033c999c7a70f56231c45d87d90f7a4ad2998c1db01c21d543a9932f1c6a463471584c50dbe390a997c0e10ea612f42608e2b1c8648de32986e29c8348dc0ed8351046e37048ef8da1255a375c0bb8b9301c2037406c87550ea609c41248e41006e1b342498e43262f1a4471a5237846e070407080d90eaa1d4c3ab931725fa35ac99593211b524b8c15682af006600dc0ff81a3092636240d38dbb011248dc464879d013e339498282691b554c8611b92b103b236c497e81771726070407080670ea6021c17480cf0f5622ec41e93211b761a4436f8dc6a65700f401f8ce525ba3422992c0670086118403e5321846e4ac423980d900ce1d543a9918d092636e41f883fb0a3a10fc22a8db4a5631d543a992b0a62f03843a993172637131c36f91f2a62f4ab423981d9262e20e441e883f118e22ec455879b0f561efc99293211b9a4c6c1758e1304e21b347085321a64a4c5c41e88bb0f564ab40e08067265635b407682712642376c04486cd019e4cb61788ddca6574c5c41e88bb0f5605dc5c981c101c2019c3a9808705d2033c076932126471a449915325a62e20f445d87ab06a207640e0806723be4c946c98d69010e0ba407680ce9b2f036403380770eaa1d4c6ce918d0926366c1f883fb0a3a365c21f5325a55a477c6c55317a62e4c86956835103b2070407080dd01b2019c3aa87530eae092401980370346124c0d38d7f1c16374c076808705d248b298bd2ad06a211cc0bb8b9301c2037403393170d22477c6c58271049e)))) (q (q (ReplayFast.packedGroup 6 0x36403387550ea6123c24984a1241612546788ddd1b9e0bc467180ce99e34bb411b8239255a49340e080e101ba019c17480cf19c63564678803d251a35e2671c7ab117620f41f8803700ce11546718440a5db4c6c21c8239255a08dc0e08067098a130c9408d651bba0004721920b1c26077c67f83af1b0e35240d592d89be31454366c10502851b263be8d82850708e411b81c101c2019c3a986c91aa60a0c6f081dd03c2003469a8ded0dc61b348ef81050c5237c46f3845b098614740a1918708850a0e11c92ad0d92372411b8d5301c21d6c3ab83af050649a46f986cd23be37c46f3845b097a37a49058d6f037633a450fc1ab143d0a0e11c92ad0d92372411b8d53075e03843aa87530eae0a0c6f3918d1bd2477c6f992378d221da45ca51df8ea648da00cc2e9075e005c00c818d08f20a4a141c23704724ab492686c91b920ba40e08067019e1eac45d883d01b21d543a991df1be2116c141844107e20fdc986428381c21d4c314862b0505477e3d688ab105a1eac45d87bd046e1b246a98239255a37241d781c101c2037406c80670eb21b346f98d6f25da37b40ef8d35020a050496c8351034e06a40d58d0d19d2477c16a91f4a5db4ab46e482e9075e1d543a987570eda2e0c1e9857d06a237a4249803704914ae68c68e34a56b08e49568dcd046e493406c80670eaa1d4c02081f500360a341f892b18d224bba364c2390d9200341f55281a50238c425e8e38a4eb383c0ef8d38a3e71e9c0674e03a416382a364c6c903c20faa364c2390d9a1b22694cabd05c63732364c239046e01dc3648e0323be0dc41b581e2847303843a986df04710d4e8c68e08847308e40ee835319db33b417782f11b6133b66e382ed1c250d4e694823903ba0d4c07080d90ea61d5c6768dc71b0e384c72191f31bba0ab40ff82571b4d47ce11b8d65010a070403391f3019e1ea446487f10f8e035406c87550ea60ebc0fb828b055e47dc0c3818b000a15f471c848f092a4a34938d20b19fd33b6694823903ba0d4c11b87550ea633b46e08e0f1ac249c46eb83af24ea13042629261a4c238d293ad2711bae07dc11b8d61010a070406c80670eaa1d4c06787a90f56232445d87f1107a0a4c3488e35231a124c71583f107f618c493a8e1ca4e3038406c87530eae390615681ff04ae3682676c23903ba0fac2638d29046e070406c80670eaa1d4c6768b931a9e39049268d5125aa033c348918d09261eac94a8d5d07e20fec45d8d59107a49d2720c2371a9b49cc12b8d4c99db33b47208d6b04ae4c9a720c4c71a5207040338085019e1eac45d883d19da49c43d688ab110e1e9c463879b0472077407080d90ea61d5c95a876d256215f46e982a9260a0abc7208cf6a56b021407080d90ea61d5c6e682a9260a0abc7208ceea563070406a85bd25231744268527181c2036403387550ea61d5c2358493006e0fc41fd82ad1b9e36a48fc92c899db131c69481c100ce021406787ad115620b43d588bb107a1e9c463879b0472077406c87550ea633b48c6848f092612541f883fb241649c4952929119ea06ac96352a5810a36d4672804303560282948c08500ce18c4220807908aa4a34678527180ce35ac6be8d7923f318c493a4ced83821d543a98d9119da382a6c8c76d075e0f3a3f2c7550ea61d5c3f28d749ae71a445bf4d29847207741a9823701c21d543a9875701da03bc0738d4b1aea360c6c38d6f19be4c149058d6d0fcb35fc1d786910afa2dfa11cc23901c203643a987571a621f9469982ad03fe095c69747e584721f9498d8d488fcb08e469882e706a6350c98f82371a521d543a987e51a8233b62be87678d221d9a3f2c2371a5202140e080d900ce1d543a9918d092634fc1f883fb0c6234f422a8441107a22ec3d580cf01da34aa1a9c239046e1c3438087530eae07840ef838d1a7234a4698825d04ae34d469792731a660ebc98d8d4906a608f458a86cb16210d4e11c81df1a62097469a931b046e34a40f08d3904ae34bc9398d33075e0d4c04282ed1a5603b40e080670eae35cc3f28ced172135ce6a487550e121c043a9875705262e343f8865f119246343d48d410982033a676c1df047234c412e8d352636352411b8d2903c234e412b8d2f24e634cc1d787570fca1b045c747e58eaa1c2438087531a92197c348918d1a810d4e07080d90ea61d5c0f881f7055a34ca11cc70d0e0204fc11c835319da0f241c687e496e31d543a984c1098a4c4a415c3c907d51f9611b8d4b04ae09741ac82ed0382038403387530eae02146b78b71264e07dc1d78b15079a20ac41688bb11561f943698241256a361a676c23919da35d2684c6911b9933b611c835304c209746b983e51add1df60f08d7488e70abc14543539ad608e60e0806701da0d4c0f082391b824ac423983e51b5e4c6c6e3877d1b5249cc1368d888efb49c417580cf0f4e1eac46388bb0fb21ef4952447386a608e46d592b907dd08e60f080ed046e070406c80670eaa1d4c239877d19da1f743ef88bb11561e143de87ad1a12097411d82391aa637b40428105019e006c25f83f12619342607681c100ce000c002803d0286097411d8ded019e147425f92a31bd133b60e080ed03ca07b43be83ef03c208dc12e8d531bda06a42e98d0d02d237aa3bec47306aa07841f28dff0efa095c6c8477d846e) (q (ReplayFast.packedGroup 6 0x382408291e088db34840ef8cdb263611b43f9cb711b0d11b611c92ad0426365c066817f0302069c1418237249a070406a80dd00ce06a40d5846d09824a8c6a08d1b19ee389457491f51b3a0abc02081f505161fcc45d87850f7a006c67883f10a2a1122236c1ab019a05fc0c087530eae36848fb8cff08ee11b415782cb16d60a3c6d392330fe6376e45d87849b2f4b242608ddc99b734840f08239255a365c66d8d19a5de4ce266dcd2103be365c0c081a704260a0c11b8239255a49340e080d501b2019c3aa8753019e1e9c3d487ab118e232445d87d90f8e1fc442587bd1b4a11cc8c68cdb1b0e1df46bf80190d2211f41478495013a0abc05d8cde99b705fc0c081a703be0a0c11b8239255a49340e08755035206ac66d8cf10a2a171c680c5d103d9336e6808cdb15d24bf2239c1a71afa06a40d58d1919ea2ba48fa84731b35369611b8239255a49340e08067019e1eac45d87bd0f4e231c3ec82130506038406e8dd11a664c345748d1f1b160d44138824f0c8e376a6cbc1a704260a0c11c80e10ea61b8c8ef8d7d035633d45748da49a43084c11b8239255a49340e0806717024ad493281e32636000417580cf0f4e231c3ec8d211b2e07946c14d979a4208e49568213170208dc93281e32636000417592b5249a07043aa87530afa365c8c68d7f243235026cbc213046e08e4956924d038235f490c8d3e9a4308dc11c92ad249a084c95a81c100ce2e0493281e32636000417580cf0f5223243f887550ea6069c0c08d971a4238aa6cbc181034e08dc11c92ad249a0a0c10992b50382019c5c0926503c64c6c00082eb019e1eac45d883d0f5223243f887550ea615f4976918d1afe35040d481ab1a3633dc57491f5055e365a976c57d1afa3894948c1ab2545499611c8213256a4ab45c08237249a070403387550ea6077469e83af05d2033c94887a911921f1c3f8931b030e005414992651c56390c8c69316a4cb08dc11c92ad249a070403380cf0f5a22ac416821324c94ad607087550ea62a3c98e8e2b265e4ae2948c1a704724ab41098b8103ba34f417483af046e49340e080670eaa1d4c06787a90f5a232445587f1105a4c6c9488e2b1c8634866c1918d035206ac71a8d2119f61a448fa82af051d4a4669e82e9075e49962be8da123e31db41e74da18eaa1d4c8f84d3d8eaa1d4c7048e0f231a15f47054b81a59215f46eb4213846e08e4956924d0382019c98d92ed042635946a8932b05d6033a109c213263608e495687550ea61d5c9488d3d16fe2e040f08dcd1c264cd43488e0a97031d5494887530eae34f45bf8b8324ca4c6c11b81e300021b045c04d3da522499410981c100ce368469e81e10efa4b6469c4d3da4ca4bb498d823704724ab492681c100ce078c0008d3d019e0bac99b81051a6534f66d0932d020a34f26d0d26525da4c6c0bf92b503c24cdc6d05291a666499410992ed263608dc11c92ad249a0704033933d2522033c99d84390eaa1c043a9870b0a8a078c9988000a523499411b8239255a49340e080d50f4e1ea446388c90fb21f1c0c481051a564a440f3533da666499410992ed263608dc11c92ad249a07040338185265a033c99b933b83c24ce66e682eb1c254cde11c92ad046e070406c80670eaa1d4c0f1800105d634cc6eb851d0afa33c46e987bf092622ac1f883fb107e10fc22a8dcea5bb49d496e8cf0a65b1eac45d87bd0f4e231c3ec9265042607040f2932c9a7b4994976823901c2037406c87550ea6350c2be8d410926338c1fd8d3ca4cb084c976931b046e08e4956924d0382019c09f81dd24ea373470982eb019e1ea4464884b266a49947055335846e08e4956924d25da070403382132636384c6e682eb019e038406e80d90eaa1d4c2498ce307f6381a999c18102fa4ad40f0931b256a00040ee843904724ab43aa87010ea61c2c2a28da126630bac6998dd70a3a309c3688c2c9b434ad40ee828304720f940d3821325da08dc956924d0382019c06787ab11761ef499681ab1a6e33c428e8dff19f62ba41368da09a6f34dc66d8ae904da34ba996c1c100ce1b24695851d02854ad60d3821325da4c6c141823704724ab492681c100ce37347098d7505d606a40d580cf1a2633bc3d48ae923ea23246c982af0f021fc495a4d97846e08e4956924d05160a3c0fa8da71b421a446cb532ba5da4c6c11c823701c2037406c87550ea64c842498ce307f63562991c495091d342e6b681a91a154bf66998cdb1a5e47d4239c1f508e533c60338142842708dc11c92ad249a4bb40e0806726364bbc06787a7118e1f6467893212646374c6b6930d26260fdc3d488c910961e043d388c7106a4bb4141823704724ab492680d501b2019c0d381a915d2342c6c5805900824bf405b8dcf092a115423d841d02fe084c00d5323a63633c4990823704724ab492692ed0382019c97780cf0f5223243f883af26460a2c157932aa6474c6c6789321075e08dc11c92ad249a4bb40e0806725de033c3d688ab105a038406e81f1255a4bbc9918248a6570a0c993c0d501c20c62991c35107994c8611c92ad046e4c7e5c99315a5aa3592240c69109014bf606a80d925f94c4e0e081e4a61b08e49568d6d046e35440e08ce725f706ac0f24a438eaa1db42be8a42a5df0ba49964cf1a5da4c6c11b8239255a49340e080e101ba) (ReplayFast.packedGroup 6 0xa40714da7a3ee0f2467687530eaa3674048931d039e02140338757019e1e9c463879b1b4e4864948c2ad006e124a91cc03d014548663b691f7263a02140e783c919da019c06787a7118e1e6c38087530eaa36748c687090cbe02443ab8b811b5218c45c88181047200f499180a09b4f024404287550ea61d5c6ee82a9055a0abc01b81ff0922369c24a84a70082028c67f4d9d8afa367490c8e0b06020bdc68d43cf915620b41e75219a3ee15f471c92191ba6367416e931d039e021403392391b23073c3d688ab105a364290ccd9d0afa0bcc6f480db0502336a3d7c0cf0f5e222445686e70dad36768fb857d1c7236746e982eb263a073c0428067243248e606780ed1afd48668fb857d1b3a374c0e7818500ce1d5c3d588bb0f7a48e490c8e0aa4731eb4455882d247238e2932ce390e121c043ab92649b3b15f46ce52658cbe4a6c5c8523985d6073c6c84d9d8ea61d5c0478d9ca4330f8c1a89239243236ea91cc26104ba37ec1f28de89b3b0a041568dbb03fe095c6ce51f7a3ee2a3c17c83031bda09746e052338386360a90cc37d1a3e1fca8fbca8f06060be416e80db0afa073c04287550ea635a48c6848f2416128424983f11bca1d4c36d86291c0647b66dc917584ba379a701c067098649fc6c54de581de039c6744d8b80ce20f422084551b6a09746f24d799b9209746d44d6986060be468dcde919b709746dd47e58ea61d5c04782ad00521d643a98757011e0aa415680e303fe1f925b5c00500f92da601580e2965f0ac496847e581ee0b6a3cec757011e1d4c17f82ad006e1d54249478d85ba1b7a11bc75304270bfc36f41858ea6038411b818501ce084c66e920b0dbe4c8223fce430a3a3522237d20b19f511267078cef0afa380a11ccdd719ce15f43ce4213830a039c0768239255a1d543a98d6d19be482c6bf931b1b0e1a4410983c90d9215f403d8bba8427061407680e719be482c6bf8239255a35b498d8d870d221d543a987571aea084c1d783f516fe35e423884b316d5084e0c280ed01ce337c9058d7f04724ab46b6931b1b0e1a440778d6f018208dc92680dd0eb61c343808d750fca0ebc6c181df1a56041410991751ad206e40fe82cb00b6068452e83868427019c02081f50f1a0a4a0c2c239046e03843aa8753042606146ae918d23be4c82141c3af031906160c28213046e08e4956924d0382038403387550ea61d5c22481e103be478498d828319b64634237847f0f8e23243d480cf249e4b9c1d78b8316fe48643678d8688ff06240c58105075e34e2237c0e10472084c0f091e1046e4ab492681c100ce365c68d80ce85074c6c22481df03c20614109823704724ab492681c100ce1d543a98757034e11fc1418473231a493c9738105075e2e0c5bf818d0d9e1f246c38da1117606ac23787850f7a33fc68f8b69246647b2239cd7d25224a02141c1a708fe4c6c0708239042611240f091e103be06141418237255a49340e080d500ce1d543a980cf0f4e1ea446388c90f221f1c3f8884b23ee11cc8c68d8b020a06341d78d751c162cbc2408da5801201f26c5cd391a8227fe00c848088e738241d7847288ff4c6c0708239042611240f091e103be4ab46cb8da488930614109823704724ab492681c101c24c6c22491e103ba00041758d6d1a6627fc23f81891a6f48e43e3447f84724ab4224931b01c2084c8f0800105d635b414183e51b96069c6c54449a63608e41418213256a061411b92ad249a070403387550ea6033c3d488c90f8e212c23f83e503ba00042248189002e041469f8d33231a34da224c23704724ab492681c100ce033c3d488c91096061414187550ea6499496c918d0892005c0828d3789023502224c7530eaa4b648c6828324ca08dc11c92ad249a070403380cf0f5622ec3de87a91192212c0c28d371a5635fc24081430a2a112269bc7530eaa46340d3823704724ab492681c100ce033c3d588bb0f7a1ea4464884b030a0a0c0d58d3719e2145422484811bf633dc574826d1b39112606e83f108914b660d38213050635f46fc81ab19ea2ba41368d9aa4cb069c11c92ad1ada372c6c5c1ab19ce2ba41368d8a88ff1ea4464884b0fe21f1c92681c101aa1d543a981e308fe062c0c480171a260ebc7048e13231a12047054d138f5a22ac44387a91192212c6e692c91bae377423d876d092a16f42e884cc88ff070406a80d90eaa1d4c0d38d0b23ee49947048d75231a06a40d58e0b1a2633bc348805908fe125405b52658eaa1d4c3ab83af08e62e0c5bf918d246f1db498b51f79b0e384c8fb83af055e063400a828a9a17202468547b18f62033a690c3af0ea61d5c91b47f39a8615f46a0446d9c8615f46d04185842608e40e080e10eaa1d4c69081e103be11b48f0818523ea336c8c691df25ce0ebc92792190fe5493e6a484c11a81486603392d899b7077c0f08213046e08e4956924d0382019c6be8d3f19b6041496f51f5a55a37448ef8d96a3c3478417482eb1c12477c70951e1a55a37346e891df25dd06162368d2103be0784109823704724ab492681c101c2019c3aa8753019e1ea446487c70fe2336c8c691df1a3606140c38015020a0a4c9278d48830b34842368d1b0f5622ec3de87a7118e1f640f085b103821d540c283af25ba35d268dc7a7118e1f6411c92ad262635b266dcd3f1ba2))) (q (ReplayFast.packedGroup 6 0xfec1f88037231a0f24033875717220a043ce82ad19da0bcc06787ab117620f490c91ed00ce10fc22284550c6236d25c8c75501221d4c24983f108d6019c9648b91107a22ec3d580cf05ba2a3c9774d97830a37547038e03098a4a042608d9700ea023c14092b304ba37a41798e409c07381c17881cd047202140c280670eaa033c3d588bb107a1ef470192ad1ba638746e8926b1be234ca70ed2ad07ee2e460c280670eaa173c2e58515087e11645c84e039c0e08e470191f71c3a08e40e682f1010a019c06787ab11761ef48ba9233830a019c3aa8db924d634c46f8cdf10b9d45d61788067019e1eac45d87bd079206143aa85cf0a2a45d4935825d23f3019c98c81471a69387617881cd1a36021403380cf0f5622ec41e81850eaa0fdc70e85cf0b96145421f84591b7b176c6de4e1d87ee019c06787ab117620f40c287551c3947de04781850ea61d5c8f8c2f3055a00a4720c0fd01c5380e1788085039a019c06787ab117620f40c287551ba636a47208dd124d6380c6994e41830a019c3aa83f71c3b18c42228e138a2a173a703cdd51bba023c1408dc71a0a4902701c5cf020a0d6428a92ae9bcb176c2e54d059bba023c1408dc704ae34126eac7531baa0c0c36f4dd5830a11bc6d28d789b9f0b8c1768daa9b4b0bfc3f24b918bb63752237c75307a70be436f43cf820a0d6495742398eaa1d4c8fb8239079e463471583d308de2dec707923308e3390c17584c5010a06140338757019e1eac45d87bd08e2370418083e306a20df468f8d4296f711bc04281cd16f511be073846e96f7390c17587530eaa463471584c50122019c06787a7118e1e6c5c88ded24162dec67d4b918ea61d548c68de51c8638ac26282eb00ce033c3d388c70f221eac45d883d1722390c71584c500ce37043188da508810f4e11c83cf1bae02441408dc11b9e0f4a6f2c7530eaa4634715845522c638726e7c18505e62da21e7c239079e03b46c14d9d8c562e326c5cdc11c861c2438087530eae38ac32f8ce98c622e32224c2f326090f3e8fb82391c8638d4260808502ee06140338757079e383c2248dd705d633a46e0830107c60d441be925124961fca674c23908e30f4c1f282611bfd11263a98757011e0a0417e8e411b810f3e8fb82391c860f3c9568d211bad0f3e8fb82391c86130404281cd00ce0bc406787a911921fc46e083cf1bae1a441d781f705250f3e11c8dc123ee390c2608085039a019c17880cf079e0f4e12e8dec879f023c3d488c90f021e9c463879b0472021403387530eae0bcc98282a9055a33ec15781f1007a48e404f847102fe006a11cd1f7030a367411c83d3079e33a4073844906022da40064ce9847247dc6ce83d3079e338c1758091263a073c04280670eaa1d4c06787a7118e1e6c674800d1bc22dec2244ce99b3a0f4c5c8c185105b0bd45b443cf839e02141d7882d05ea379441682f505d24c7403380cf17221eb43b683ce905b01cc0488185105a2dde07280e2905b0ba498e8067019e1eb4455882d16ee47c45c8d31d05d2019c06787a7118e1e6c6f980910eaa1d4c9388b7b85664c8c91c43d3847236748fb8b7b07a62e44073844905ee37925c8d1f71b3a08e45bd83d319c602443aa875309260fec1f882dd231a4c740e7808500ce033c3d588bb107a2e4417b91ed1c0618c46d5878704e636ba5c8d1f719c6019c69e8db123f2381a1e9c0910eaa1d4c24983fb07e20b74380918d0e12197c98e81cf010a019c3ab83af07a6033c07392a324e21db45c88631252d0f4e16e87010e12197c0e787530eae33a43d688ab105a1eac45d883d0e021c2432f931d00ce371c7188e2307a611542dc843e96f736740c28b7b16d237925bdc23923ee2dec67182eb0ea61d546ce918d01224c740e7808500ce033c3d387ab118e22ec3cd8dcf23da482c8b1848f092612541f88d8b0c624a946b54dcf96ee36725b4c0910eaa1d4c5b44b7ba3ee1c043a987551b3a4634384865f04721d5c1d78b7b19d31db46744b7ba4322dde3a98755012206145b4c0fd0f5f2da424943d38eae2e4411e83d284731d4c3aa8d9d231a47dc98e81cf010a061438087570e1608e467187af255a2e046e6830107c64b641a8837d1a6615146b681050a3a2b7c957818116ee1b445bd47af84721ebc6e782fd05e636c412e8de09b9f1ebc6ce80910eaa1d4c3ab92909b4f1d4c36086c5250e06045274ce38002384a3d7c2390ea61d546ce918d23ee4c740e7808500ce37746d48dcd05de338c96c927f0f5d338e11c8dcd05ee35e23d7c7bd030a1d5c1f183512492098469992bf1b9508e66ce809123ee4c740e7808500ce1d543ac875319c60b742478493092a00dc01283f107f61ebc95682f51702373c6e4804308aa03bc11c80cf01261e9c16b88c70f3620d4051841d253a17f411747af9b3a02443aa875319c6124c01b82dd0eae369c17982ab0f5e37969058de48f5f0abc8fb87010ea61d546ce918d0e12197c98e81cf0eae48643b6920b0f5e33a65ca8b910d7e2e623d7c08500ce033c3d388c70f361d4c0488755091e12540c080a5258e339467486310f5d48669208dc69b4f47dc6ee921901ce08e2671cd9d012247dc98e81cf010a019c3aa875325b2369c03992ad17024bbc06791631b9e338c24952d9812206143a9875701ca039c11c82ad256b) (q (ReplayFast.packedGroup 6 0x41467887b98f72231c6f85241810a019c06787ab11761ef412e8d3524370414678477f830a1c043858db91afa379c2a081c30efe054c90d51c79c1a1d5411c81850b9e1c34380875705ee0f8c1f291c69c1b38cc35e817b02fe1d543a98e091c1a46349734e3382fe338c2378e332477338c8f6c305030a48ea719c23902fe1d540c285cf0b9611bc0bd85d10a2a02143a98db11c1237846ba918d24d6369496681c31c1634e46e689fb08ee04140fb8cf10f721efc46388ab0fb21fd40f381810525386e8f089fa9c2315b42a04e0d99da27ee0bd82390eaa06142e7851502fe02140338e0924d634e408281cb0f1b033c92a814282f708e43aa81850b9e14542e5817f010a019c0bd878d13f6338c00684c51bc238346ba82e508b2070c68dc0cf0f4e1eac46388bb0f2220f403e8009087d27ee0bf875306061b8c32092111bc209dc708478d82f605fc11c808500ce1e3467184c51b7a287c41e88bb0f56033c0e18d6f04ba35aa3c6c755047206142e5817f0ea6386c0bd878d1a3612f40bf81770eb61d64547830505fe37847058dcd241633bc16b81bb1aea06ac15989fa8f1b1d4c3c64d1b84721d540c285cb02fe1d4c68d8e1b88b24b5c706c5db1c19346e0bd82390eaa06142e78515010a019c70d80cf0f5622ec41e843f07e20fdc7118d1a9c3705fc0e18a8f060a35d20bdc4390eaa08e40c285cb0b9e05fc04280670e021d5c385817b105a0bd47198ce3250245ec1759219019e47b470d8e0aa43305dc3ab81c31a0e35d48fbc37d07c547b61fb82f500e614540c280670f5622ec41e84450c52092c01791df81fa27e28bdd2ad0eaa172c2e787010eae1c2c6e68e1b8bb60f8c1be854082f705fc11c8085030a019c2378ce3098a386c6de883d11761eac06781c302f635fc6ba830785ee2da20bdc17f08de338c2628085030a386c03382391b7a20f445d87ab019e05ec0c181c31072231c3cd81770eb61d4c3ab846b060e0a04049803d014211d40dd8a229b7b131421c8755030a173c28a85cb00ce36f41f883f71c464a6c1e984429c471d548bd4e1b85ba0bac1778ced1b520f9404780fd1bab484c0714dbd898a1d540c285cf0a2a172c033843f088a11643188dbc971f1d5c9438b8e943f0b941778daa82ff08e40c2870d0e021d4c3ab83c902fe039407680ef01ce35bc14083af19be022c50f89f9254635fc6be8d6b24d611bc1c68d2b1b0e369e1ac8d698d222c4250fc17f01da039c66f808b01de35bc14083af01ca06144fc920b060d27e603982f501c50c1e21c87090e021d4c3ab846f0cbe35fc6c38d6b0d2233a2140cd6d0892337a0bfc18505020ebc183817f143e27e4416882a93f31d543a9918d04fe05dc3ad87590eae35a42378de72546024c15982d71afa06ec0d589f89ad31d4c3aa918d08d605dc3ad87090e021d5c6d0865f2546024c23981bb144a369c5134a1f82fe0c1c14083af098a287c1e48dd496cf116422a8e1a943f02443aa875309260fec24781770eb61d5c71184a724e211546c381bb143d05fe3aa8239030a0c1c2e585cf0a2a02443a9849307f60fc42478495231a0a0417481cd010a019c06787a70f56231c45d879b107a1ef45b38e17008605fc919882d1bce4a8c15980a282ff0c1c04887550ea608e424983fb231a06142e583f10b9e145414082e9010a073403380cf0f4e231c3d588bb107a2d9c70b80430f5223243c0879b03ee006c0bf92c696cf019c21f845908aa176c70d4307839a08e40c280670eaa0c1c2e785cb0a2a17445b38d691c4a49ac6a0810502861ee446387d903da35fa717c30323bd35a611c8281060e2d9c3aa81850b9617441d781cd098211dc6b48e031c0f45d43dc88c71b0e37c63ec81ec9ad31d4c3ab818507921c34380882b08de4a047038dc724d60d641c68b1096cf10e425e92811ad22a3a183c28105d2073411c8085030a019c3aa80cf0f5622ec3de830716ce3484712926b1be235025b3c30705020ba404281cd00ce033c3d588bb0f7a08e48ba8b670ea60c0c8ef86e31c66379c32082771c5d45d63aa81850b9e145403386cd1c0d38ce17a8a8e96cf1d5411c81850b9e145414082e9010a073403380cf0f5622ec3de83af079248cc1e78e0707d60be45b34e079c6249ac6a443cf839a02141e74b678792061438687010eae2a3c718807524d639041c68d4906b2248a183c281075e08e40c287550eae0c1c69085cb07a61da45b343d388b2176c7194307860e0f4c71c8e0386062a3a1e9c28105d202140e68067019e1eac45d883d0f5223243f887c7047206143aa80191c0e0c0c2e78e030b950c1e1e98d1b05020ba404281cd00ce033c3d588bb107a1ea446487f10f8e09fc1e48239030a1d543a980191722173c1838515088a18a436d4e0785020ba404281cd00ce033c3d588bb107a1ea446487f10f8e08e400c8b9087a71d4c70383d31c71381e14082e9010a073403380cf0f5622ec41e87a911921fc43e38239030a1d5400c8b910b9e172c17c8e038a2a10fc2ed8d9788b238f25c8c18500ce1d543a985cf0b96145421f844508b218a437185db1c790a060e68239010a1d543a987571b2e02448c68493006e2e4470182810f3a0ab417991ed098a4862701c46b07924b242628ddd1bab2a3c6dac2f907d52e463aa81850b9e145404887530926) (ReplayFast.packedGroup 6 0x33c3d487ab0f5a232445d88ab0f8e1fc442587bd110e0a0c6f388e70b7a4ab44ff8dc88b7b37846f981cd02f606146d5882d1bda1b3c3b68dc90b7a1f942e880d709a10a0e00c8de1039a021403382371be60bc406787ab117620f43d488c9109605ec0c2875505064ab46e486d10d9e11644d68de51bd50a0e6f98dbd0efd08de70180191bc207340bd8085030a019c3aa87571b9e36ac06787a90f56232445d87c70f7a08dc6f38da5105a4b846f88dec846f00646f081cd02f6021411b8dc925c21b440c6845902060414141493b875e0d6458648e78eaa1d4c933478784e609743c38dae905b06143aa85cf0a6e14548fc477f88721c04384865f0eaa37846d58df31bda1d9e3b6863118a91b46042806700322af406787a911921f1c3d388c70f2209fc0bd92e116d51b3e6f083d31be51b366768a1f248d11c696682e71b550a0e69a8deb02ba343200cc17b030a1d543a9801900e60bd4141847123ea2a3c3668ce301fa038c4d886cf134d1b360bd81850da111c617a843916d211bc940428380320bd40c28283039a4862141c01905ea4ab4039817b02ee06143ad87550ea61d5c14183e306a20df4547800108e203f45b480e30116269c0dd869111ce35fc0d58cf688e306146b68d3301fa04140718adf011606ac67342838506006417a92ad00e605ec042818500ce2a3c8f080cf0f5622ec3de87670d9a1b44238476799c603f45b4877f01c51b463aa8757127511c63aa8ddd1b9a1db407e89b101c50f4e3aa8757075e1db45c1428380320bd4956817b010a06143aa875708720a0c1e483e306a20df423780010da204141e984710b9e45ec28a82eb255d17562ea80ce87a710e4380870b0b6215141e946d1850600640c282f50eae0f8c1be92ad02f602140338d3316d20bac6a080cf0902175667887a887a702143aa8753020a14746138c2d0da24aba141c01905ea4ab40bd8085030a019c3aa846f1a32033c3d487ab119222ec425883d16ce175414189ad0b9620b43b383d307ee12045c845d5810a019c00c92ad05ea11bc68c80cf00e605ec0c287550eae24ec2ea4b679b9a338c5b484811c1517563d688ab110e0064956817b1a0a1db42de85d51ad91dfe3bf8e0a8d9b0bd4956807302f606143aa87571456173c366893b875e24ec72046cd8a2a019c6e885370d9a34ca515c7550ea61d5c7158dd71c8646341d78d731c690a0e3d588bb107a1ea4464884b0f8e0064956817b010a06140338755135a173c28a882d087e1d9c00b8282935b05ec0428e431bae2dec71a848187ee1202238c4711bad268e62d8795988e16dc61347678f5622ec41e92ad1c3a374a1a9c1cd039e383a00cc01905ee06141f2921302f61d543a9835301fa2da423780e31b76000404789a70d2236a21a9c01902f611bc00082f7030a0f9490987550ea60d4c1308df9231a03f46fd80e3011e269c3488dca86a7006417b818507ca484c0bd87550e121c0421c846f0002197c31889a31c8100660bd87550ea600643b3846f25ce11cc1a94767803205ec042818500ce1d543b38e0f1aea070c23785cf19da11cc28a80cf1c121eac93588bb1a721ef490d4767803203f40bd81850eaa1d4c2378ce308e6382403a918d1c161dfc07182f30ecd1dfe3aa8753011e34244d3447399c636c43aa87090e021d4c21c86310cbe386a00cc17b030a1d5438687010ea6073400c877f0b9611bc2e889ad08e64634935838d249e381c95983590f2911ce3aa81850b9605ec0bb875b2502482c8b185db0376385c2398e2908be28aa4d6c755030a172c0bd81770eae10e4262928116d2458c2ed82f316ce4c3c5b0477f8eaa1d4c237931d1c86131426092b916e100660e6808500ce00642378ced019e1eac45d883d0f7a1dfc6de9233003207340428067030a11bc67680cf0f5622ec41e87bd0efe36f43d388c70fb21d542e585d10b9e14541e789ad24d607b469549ad9afa079c12b81a70356366c5748cf48eff1d540c285cf0a2a172c03391750bb6365c3bf401982f606143aa875708de00646e08dc70eda03f45c189ad1362038c1d7930680330734042806708de33b406787ad1156221c0bd87550ea61d5c7068439231a00646d083af16fe48dc5c14da180ea06146d08e339bae38be07e8ce49b4307340bd876d0b7a1744521c0fd09a1062e0d58a42803307340428067019e1ea4464884b0fe21f1c0bd87550eae34146d080fd075e07dc00c847b1276062c1458495013a069c15780bb19fd38360bd87550e121c043a9865f16e238343188e1b98a231543608c529c1b05ec3aa87571c8634141d78df18ed62e0a6eac83b19e323244254ce5811e0bcc0714cdf8122123a5b5cb6b03192dc63aa87090e021d4c7158e310cbe1db462a8c5b0d7e317a3b3c7671b9927ee6d4844919c91dfe21c843f08860fc41fb8e23253638e20bfccef089237320bdc18502fe05ec07280ed01de039c6ba8d6f0473337c17b808b07ca37520bdc1850eae1dfc11c924304721dfc956817b02fe1d543a98e091bc246347178d2925ce27ea11cc77f0eaa08e40c285cb00ee1d5c17a8b7107ca0f8c1be85db02e52dc60bd877f05ea2a3c0c2882d02fe4b9c70d477f82f61d5411c81850b9617442e7851502ee1d4c71986bd1c1a471c50f85db0efe46349358d0707de1e1c9208b71249e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5e38087090cbe03e47188e430afa0c1c1ab435ba62a20721abc7550eae0ebc1e98b7d1b8e18bc7234307a3761a1a140c0190eaa1c2438087530eae32bc65d8cc719aa0ebc3488b7f25a649ac32f8ce9198506166e9846f1bba13046d4806b003232c46a88145249a35b40c280cf01d2339c0d2c05101f201c403f41859bba13046d4806b0eaa1eac45d883d030a49ac2e78dd10a2a0fdc4d08444830b1ea446487c71bba130400c8cb101f236a46e68dd70afa342c0c486cf002e344a0a2c14505d20b9c6d841459096373200cc145003206143ab830107c60dac1f781a5028a00640c28280834b051400c81850eae0c041f1837d1a0e0c1a00cc1850eaa1d4c3ab8019012211c441a4019828a06143aa87530eae20d404681a5006649b441a9263028a0d6c000830700322e4c47c869114d50c1e0a2830706ae380c0064357830a0d5c0a2830706022da2183c357012206143aa87530eae0c1c238c1a5006a124a183c3570fce05140c2830686af05141ab81850eae0c041f1836b08e20fbc0c2814505030c041404471828a0d5c0c2875706020f8c1b592ad00322d846aa846f04e6354a1abc1450e1a1c04238847f24c60d5c3bfd22f07ca0e2223fc0ed0032352a238c145030a1d5438687010ea61d5c23f82dd07c60d443bf808d24c6487c0d28389034e00cc07f83e5055a11c4546477f8032353c17082ef1aa611bc6b2447f828a06143aa87530eae20d404681a5006649b43d3877f028a00645c9835b000220b423f435b8eaa1d5c41a808d030a0694013921f028a4af4182835a8f4f00645c9877f028a20d43d382fd060a11fc0008d790d22336a3d3c7550eae02340c281a501fe00cc90f81a724c60514033875307c60ab41a88a8d010e033c3d387ab118e22ec3ec87bd03ca050469548358efe1f9e00c8d5304ba353a3bfc1450032061438687010eae0bdc1f183e5071204fc93192f504c2353a26cc067019e019c3d588bb0f7a4912247c9ad1a9111fe6f48dc90d2237ca0a2c14507d50d6e071875b01ee06fa1abc0ed01de35ba0eac5cf1c22172a0bdcabd1a5237220a2c019172606143aa87530eae11bc0a28d5719c602340d28035256205140ea82f31b9905162378185028a4ab417a82811489051600c81850eaa1d4c3ab8357028a02448c684931aba00d40d2414586ae11bc67680191726061403387550e1a1c043ab89ff011a498c0d28281071a009c01a80ff05e605ec2e78515091e11fc3488dbb1c4a35040fb835906b6051223fd2631ba634cc0e8847e891f019c6a48ddd1b8e38c40e8835903ee269c1adc7bf11561f9c1208629089505ee17987550eae02340c281a501fe498c00c8b9300ce05ec1ad847f25921f946dd8d4103ee1db41ac81410f7e22ac3f38b5d0d7e090223fc7550eae02340c281a501fe498c00c8b9300ce022426086911b5234cc1ac81410f7e22ac3d680cf01da35b21adc01902f61d543ab808d030a069407f926300ce377472189a7010e4c743df88ab0f5a1dfc067435788de33b400c818500ce1d543a9875708fe173c28a88e708d602442478493092a00dc01a83f107f647346ac8d651a9e4a540218455098a111441c883b1082231c4648889106a1e043f4841d083630f400c8b930bca019c9268d5103ee4b0c00d826504ae0d6c1ab84d9241d239e3aa818508fe173c2e5843908de1c0438589ff24c6384223fc70108de1c2421c865f19da00640c280670eaa1d4c0bd847f08d60244249803507e20fec8e68d591aca358494a8455098a1db422089d5107a22ec3d580cf01ce482c66e447f8e0211bc38484390cbe33b400c8b93030a1c34385928113a6498c140838d0a8a0bcc473808708fe1a4494d8e351a821db450f447f8eaa1d5c0468185034a03fc931801902f6352423f8dc706b21dfc95749d38e021c2421c865f003206146b28d4f1ac22d8407e876d0c62023c17989d301c50a063ad87550eae0a025b0c019263d2a3e04392ae951b34cc56f8d6c948b00645c981851aca2da496a4a1f8a3a30e2473c7010e1210e432f8dd71342239a4ffc019172635946a78d4d25a926c61ac9252934f019c6a489a71b8d26b63488d32934f0d640a049a19bba18c46d448e79bba36a4699876d06b22d4a425c2ed1b510a06046921f034a009c08480e301ea06fa11cd2270f21075600c81850eaa1d4c3ab8d571b9a023493781a482f707440ea8d4324c6358200cc01901da03bc6b7817b0032039c07680e5030a08e20bdc01902f603b46ba417b85020ebc0bd47879b62338c3aa87090e021d4c32f8e090c6231423bfc0ed1b0d0a0600c80ef01da35bc00c80e701da0a02367c7550e121c0421c86310cbe268462a876d1c6505ee00c817b0eaa1d5c03d8b60846f48f441d4019803208dc367877f000200343c3882d84ba4aca3f2c7550ea649823c3d2691be508de00c82370d9e1dfc00687868eff00648f686ce8da301cc52246cf80320faa2dec1cd038635d2141c495099d08de00c817b030a1d543a98237050637cc0068dab0b7a239c3678dc90d22316c1308ddf07564a4a367c2fd0fc916f60068dab1be61d5438487010eb21d4c3ab84390c62197c6288b7d04ae16f413f8691050a37a4546920b05ad16f66e482fd1b190a0e11b83c900321af491d4237803205ec04280671bc2073411b8df305e2) (ReplayFast.packedGroup 6 0x8ba0c5c095003206940c58cba834b025400c81a50316331a0f1c02322c90696237809503164ab400c8cd51a4232c20d0c4bf0982390a0c5c0f905ea4ab43ac83e90316068416c8318834303e40399222831701cc1cf81a0830b077c935417f811e1d643a9875724620aa20a2c56d0bbd025604a83ea819f1eb406740958ea61d5c04a80d901c20514237835b055a008c00c91651945051604a80e101b200643a98757030a32ec0a282811b9905160c2846f25ce338c67680951b624b147058019197605fc0e080d501ba1a440a281e30efa488c03580191976021467780e9019e1ea446487f100fe0a3402a82b51b25051606a81df0289061604a80e101b2006438687010ea61d5c2378185198e36ec0c5838d1a820d640d28dd305030f3c15641a59c721d4c3ab83af162a2c443608b128317061400c847f198d06162378ced012a038406c875b0e1a1c043a98757030a0e340c5927308920ab40dd83cf010a00643aa8753195e328466a8ca71956326403583590982011c0d580e9142e4a3423a8a12831702543868701030a0e3423780d501ba0d5c911870d0e020e341ab875b0ea61d5c0dd818b075e06943488a2312824a7a0d2c7571b8e361c67f8d4906b206ac507418b9bba36a46738d331ada0d640d5876914390616237817f0872025407080d90ea61d5c0ef8185250a06940118051055a062a0d2c0d501ba01fa0c5c7550eae062c1d781a514560f4c51084731b0d06963a987570afa11b46c18cfb0d2206ac511418b9bba339c6b6818b1bad061600c875b19aa4b4c6678ca707a632c422481bb031632620bfc085012a070493c846f250233b40c28e0b1b62338c70492c507ee18c40d28d39020a0a043488dcd02fe49cc6c9804700361e0446487a91076033c93b80e90d910a060d28d390e1a1c041c68db108de338c7048631003232ec384865f0eb61d4c3ab8787171a2d3c0c08355149e37d40b281b8834b36c42378ce31c1218c438087090cbe1d6c3aa813f24ea35d42be87870d2237340bf8449035606ec51f41858e02025423787090cbe1c343a981851b7638e494d847908de38e494d87010e12197c3ad875503be38d43b6926518aa0ebc0c08dd314a211240dd4185812a11bc38087090cbe49e404280d501c2037406c875b0e1a1d4c3ab81a5071a123c140827f24e6112415482ad03760abc0f88477060e36e46988d6b13f636241fb81050356011c074801b030a027a183c01906b23284697830704b2351a23bc019092611dc6dc8caf0c560c1c6e24477892611dc18392a889271d543ab8b0f1672060450a44778032330c64c8ca70c6206ac50a42818e021c2432f87530eae0d5c140830708ee36e46d48dc5075e1a446ce448f8e021c2432f80190eb61d543ab8cd51b8e3524718830706b2391c3178b0f16724c3c0c08449037628520d2c09508de077c0d2847f82be0fa223cc38d1a820d645a88b4e88ef0d6424983af1a650a063a9875705020ebc6b44357803232c41d7835688e303e407143cf81f20d4e014828a812b1d5c04a8753011e47c2145c02300fd07563bb8c5e834b1c04384865f00321d546578cd519864b4c3b38cce830b376c3cf4183a516028a04ac7090e021d4c3ab809508de0d6c0e681cb06a6382c6d88dcd19c634e493586910cbe38243c3863103062e3204ad24d00321d643a9818508de0d6c23881a500ea025465d8e0b19c603e4348807f00a601540289283253e0b646c98cef056a280a0a2c019197610e403a87550ea634f403f805300a24a0c94f8a40812b1c34380838d028a1d543a98757075e02546dd8d411c7201ac0fb810506b22c54588876d0d9638d412085cf0fd2145444487c1029102563868701071a05141d7835701f2025423f83591a42352204ac3af0eaa1d4c3ab892112462c3458884770afa123c3488479020a371c72181f70b9e14541e781490f7e1ef445588bb0f121fd43e4801b0516061c01d8095055e069c05a8cfe834b11c4237835b0e02006438487530eae197c0d28cbb1c1636c47048ce300de03e431886910f0e2e340c08a4f250601fa0d2c70108de1c2432f847106b61c340c2838d0eae0ebc0d28dbb1a8238e494d8359161d0696238846f06b606140d287550e021c2c0ea44938ea61d5c1ac8d3f1a92123c674447f9a42371a1abc0190ea61d5c6578ca11b4e33520d2c1a500de0d5a238c46f06b61c343808185071a051400c8755196237346e98da91a66377403780f906b21304140843908e2173c28a83cf1ada03a49118ce688e31d546eb8b810eda2d02140cddd0e121c046e8865f13421da45a941a58e1a1c041c680190eaa1d5c6578ca119764b4c49d4185830a11bc1ad847124d610e414081450eaa1d4c23f8e0b1aea34f46718691250a069452081ab19dd11fe935843906b6493423f8d211b7635fc3f2806b263a364406781a501d233da23fc3af24d610e43aa87571b0e11b494281a5144211ce0d58cfe88e31c04384865f05021d6c3a9875708e2382c6d88e0919c611cc3188691171a06049148a4e88e31c04384865f075e11c46dd8e251c7218c45c74471875e1c04384865f01f201c43aa87530eae0d5c2e78529060e11c43488b8d255236e43158dc488e31c04384865f0eae371c7188e3d1c8e115c3178b6286af0ebc3a9875706ae1a445ca876d1b15)) (q (ReplayFast.packedGroup 6 0x269e8ca822a93430c14370494186a24aba49dc5ab0ec5248e25b80b89243186c21948f9896a1d8a476c0f70169239e07b84b30171233e1fc84329197048c2a5814287fb0ffc1fe871485a30b443b148c986720d7440bc81710150e2e3a3868a87070e0c383838a89b301cc26c41838106060a369c2ef0da5231e074928c918301d48c148bb826a45b245cc0871a0512060448480916f01b496148b5897e49da459c08322e122c63ab9192818b071406248af80ea3902456c083247122ae00c92d2914b017c52e489f803245a203ec06700f9061e04281868147020c0514291810e0a42146c087051906260428188831b02140c6444180da110204fc083013d11f6044847c887f01b421f444580da1112221c06d088509060358240829301a40a4414380d2050a0a3c069028d11ee044847a8143020c05040a581060292149c08705250a3e043828e9127230445a486d918221b240dc8c11035223646088928ffb232c3fe478591761e12439c8bb10e51ede45d87b69093231c8f94833918e2122413c833104d20564198814900b20cc40247ed90661fb23ebc8330fad2206446888090cf2234433485b911a216a423c88d108d1f5644687d4913b22c445248959162227242cc8b110b121164588844911722c444a4789919e1e22444c8cf113d20c641888ae910f20c44454877906221da43ac8891159214e4558886909722ac43a47df91561f7a3c0c8c90f0120de46488368deb22e437a4841916e1bd23c4c8b30de9006e3c4801a8f0b1e1400d47818f02006a41ec3af039a0ba41e64839820a01a49004479838611e241ac07316b120be39a91ca905b023c8ce4807811e467a3a7c7170e9d200607d84d0817b022c05e40b9811602e2310c7190c410d3638e834c849301cc124448d81221232248c09109211a9e3a986a684a301cc128424d80e60932125c0730495093e039824e855b023c15642a5811e0a92153c08f054d0aa604782a88feb023c8ad42ab811e0aaa1e0c75707811d2638b87488a1b1c6c28645958eaa1652355c7530d55165e3aa85968b331d542cc45938eaa164a225c0750895055e0388156816f022c05b40b5811602d205dc08b0175187e38c861e8c4f1c6431346238e32188a312c7190c49144e38d85128a1f1c6c287450b8e36142a288c71b0a211aa63a986a88d5b1d4c35646a58ea61a921a5c71d06950d3e38e834e86931c741a4474b8e2e1d2a3a6c7170e990f1e3ab83c687871d5c1e143bf8eae0efa3f9c08d229d067e046819e833b02340ce41a3811a068a2cdc7550b35113603a844c80ff11ac03f47f1803247423f4c71d23011f9e200917c8fcb01548b947c7803233523e2c019199d1efe00c8cca8f7b006466347ad8032330a3d5c019197d1ea600c8cb88f4f006465a4795803232c23c3c019195d1dfe00c8caa8efb00646534769803232823b3c01919391be600c8c988d9f006465146c9803232ea249c01919a5123e18280e288f3021408181a9030d11de2fc803888e71ac43b1446d9022113e458880088931ad43b143d3839a01ac1ac8d1e871b06ac830435780ea113a145c5cb0b9a13a42cc418b911220ba03fc0950e1a1c0403f92630efd01fe04a828b23d247bc17b875707c6062c90680d9071a008c04481c103ba07849398449055e01fc00c83d31941062e145818b06ae11b404a83e505ee1d5c1f181dd0eaa1d4c59d847300a247bc8f4807e88e700646508cb906aa32ba236c18b103a025417b875705160f8c0ee81e107ca00643ad86f90e021d4c96987f30afa37046ff83551622060450b81b90262059c55a874d072e2d5a1abc18b103a025417b875705160f8c0f081dd07ca1d6c3aa87010ea61c2c0dd835708da316c520929f08e6059c29f85df0f2911b604a875707c607840ee87530fe615f46e08dff08e60d5450b435780324b4c236418b851602541f2818b23d20d5a239cd83035633ea145c09508e6484c23b80f908f2023c145838c88f311dc380870d08e60e2424784790eb606ec3a98159253e29543b88a5302c246f2247c095242603e4911447f9062214a23cc09508e611dc07c835786ae36a46e58255100d11de2398019197232bc23b927304aa32aa23bc0950e021c34239838903ba484c0c584770116025417b8e4088ef025400c8ca719460bdc3ad8753037632640d588ed1c8111ce1f2809488db0064653881d0eb61d543a981bb193206ac52043d38032328c65392d3195632640828047035603a404f81890f360d6e46387c486af1a442379246831700641ab4141810603ac15b8047013d025604a83ea818b04040a0409587d2062c039809502ee0e7c0628b59004600cc8e680d500fe062c956835a879f02340ed8e40871b1d4c3ab8c3c86b70064663835799621a442378cd4831702540c58e0b003232ec046875b0eaa1d4c3ab835708920bcc1568033034625040df435782ee498c3868701071a03146e6869108de338a0c5c09524c61c34380838d031645cc029808d0eb61d543ab8af0860f2c8c3b88b24850301a40358d30831705dc0629263011a00643aa87530eae32bc6638ca7194201ac1768089038e0d642378cd509821a4465892e324e6112417982ad055e32ac64c803301d2011c0c191cd08ea076c5a0876d199d02561f5818b012a4ab4237835a8317062c1f541a583fa) (q (ReplayFast.packedGroup 6 0xf2c71a4e39805a007c714c3a502792d0e1428475168643b220cc4190b5240f25a1d01506b242ba551c4fb0676252640a88689037138c2cc4419811602340dd43b388320ecc1c783a51686246a20cc3b31266036c017808d1036092420c8215074a246a40dc2af003e00bc3c543b39266241c7ce83b2883340c41ac8ff887670e3c045808f074a246c551821104320b6435b89c886c7036c06c8949083227b47cc83e3005a03640ab813f011a3efc71588f312660c8471490490766208440d8e3902b23a44830826106c5418639589f4a09300b406c8157012206044d58b93207b26f43ba89f49c53022c0468e2920913efe1d588f302b638e27ccc9ed129200b406c81571f3215bc7df4f9992920364016815713da3e627e5ccd305b13e667cc8fbf92663e761e589f49f330eac72149ed8eee1dc44f64f7181b6034418c4f6d874a0fa27afc3e307d138e60458e391c6b38d47e581ad1ed938e6045808d1c713c063b888f69c7338e48154d638fca0fba494c71d0ec5244e01e88b380fa358c456441991660fa420c8949027e022c04683c91c7a06dc08d813112261de449449139e021de44894f018e4e0c841c9833b1c9b205c1af4e3d811602342d481ba9167022c046815b036d10664a4802d01b238f40ab91b3034e022c04681b70376046c098815b02b216bc2d18e4312fe26ac499898f12360e4426b80910116023c979881310ce13f420884170832272451f89dd08ea3e7478090eb050a22ca721c7350e9938f6045808d02ba06da4a4c0d901b60f8c1f489490756251a4a4c771129138e67df81af1ebd38d60d481ab1e8d38ce0d68f709c571cd42b7874c9c533e640d5906a9c4b0bec102824a950b4c9454292249c3b0bd47074e1b80ba02e270bc20b041a1c52708c08705be4be2707c1fd04953836082878c9c17022425f88489c13410424b903c9c0f09dc6f990c69c0703ac0788e4c9bff016407a82c3017137ee0ec8df9877606726fac2f3058207fc1524df39be63bdc13090b89be709d412d82731db537c63bb8ded8ee22f6a6f4c0711bd125ce2748d3892b31794304494b92b2252c20a897292b3105c2088958996b32d421f4deb8d5a1ac4245487790ee1e626f4c0750a79379e2be847a8f470acc04f87a318f9379632982509bc31a4423e4ddf839604140c349ad809a26b26eec08f05fa038a6edd1631e991ed622f84f70f6a01f26ebc101020a3ce23dac7b502451e36034878c9ba7018c01c4dd183ea0ad463e4dcf8bea1cec38a4dcd81ae1b7a055c3170d7202ac16b4dcb8c4a1ad435b80bc9b930b7c0fa82b105190d4e1a9824a9b8f075c08781569b8b149c2264dc1838a49640a34dbd8776201a6ddc737073a1d3267fc09d093e33fc0d94db981ea02e26d8c3d506560efa6d5c5af016606fa6d4c2f707c5369e1d4834a9afb16946be4da58bc618126d0c4d50a9213ea6cec5771b3716a42ef4d9782620d2a6c9c139074a0d2a6c8c5a50ec536362d2850a9b1704240ce4d8989c6142a6c3c5711ad1360e1d5874c9aff10042254d7d8bbe35e61f78d7594d60fa221bc215057910b62168025086d35ce07b80b89adf0fec2174d6d902a0ce26b5c7110c4927562e085de939f27543b989ce9ad3167c271850c9ac30c941e24d5990c2224430186ef09f1161e2dc85869aaf138c2884d55874a0d3a6a9c4e10a1d3536270850c9a9710943124d49a3624bca1c3c73d02a60e1a6a3c6c10d29350e2f686a49a83168424385929a7f168c69c4d3d8e7a054c2b4853e9a73065c2ca4d358be200e2699c5f10bde00e2698c1330a1934be08e81b29a57201415e4d2982d206e2690c29d077d347e42c887e9a330c7c1da4d1383fe0a9a686c0890106126a685c089010e34262f286969a0b135c2c24d0385fa0eec9724cff90b21f4a67dc0890982212267bc021045533d62d0859899df0fe48be4ce980ba02da673c34700be08c2671c0690a3a22d48c3814899bb48fc3cd4cdb835e027a66ac2e30799334e38e87190461333e2f986a499970b8c97c8cc783160f32661c0eb092e01240514cbf81d6125c0248182997716a40df4cb9808611542208cb5847201f2658ccaf2206117c87d4caf88aa116487e4cab80a202da653c1d7021e0672651c6b9097532862c687f2993b035c4d085f30dbd326607c8c4780ae45ba61ec1d106b248925c9c4e90b3a17042c94b91845a08bc193834a971b0fe429b917c947f1abc51f4b83833a487408b859288ef17ec23b4b81880a100c38a48db810e0ba446d4b7f87fa10ba491c2cf12452df643e857e96f7113c15c4b7189ae15fa090c1a7066a04825b5c85b10252da6191834896cf0fe4296917c96c701c40ee80e296c301f45accd6301412d5e35886aa96a348fc90b4b4f803e45ba5a0c5ed0c3d2cee029916e96730be418c4b1181fa0c62587c2eb24f92c361ec80e294d70bdc5354af183c2123a55ec6e10dbe2ad62f986aa951b0fcc21f4a6b83c2390252ec6b305b12956083815694a70774038848e94a3079c0508a4fa5321f6a522c3fd086529061aa8838947f17b43554a2b8f6e1e7a511c1c325f5288629b844c91974adc3db9257119601f250fc31f0761285e1a38a15886200dc1184343868608c2509c14315160902507c037086127fe38b876293f72a8c09049d38a3a05224d6c4f70245) (ReplayFast.packedGroup 6 0x115422d8459227514262d885df245d08ee11d922f1e0a33244528caf08aa116428480191962037c0699245099d142628485d9227132be7828cc9114a116422a807324e2433412e8caea4e33c1466488a508b2116c039927121ba0974884527184763c1466488a508b201cc014927121e642d48168257211d49c611d8f051992229422c8073005249c4861902d04d241fa938c25d1991492e10d909f86823f96830860a99633fb470c48a599923c1403a8cb1245e08ec7f28e2700e6435488d85d9003200a412b909f114a32e467352418ec6432e06984b1099d423612b908c9963332422f922f04763c147f285d90032037c0698075099e490470a90cb196249168bb8318a19701d4039825d2195490606984cf245e08ec7828cc91fca176400c8fed09621d8a89ac5530a9626327f2c075227e117c7f291348a1300ac00e8509222b169c2174cc99e0a01c4037817301a633242674fe99e4e114478f4cc9a45e08ec7828fe92496445403a806f199233042288cbca22b490424a85d9248a037c069807500e201bc032802924e23c8c7408eaf1d863c6c0e2804f0ec63f7435c86b1096e3cac18c82a71cba12f477a911501d23fcc0c15271a4821764922807500de49cc78b845d1e4e49c403780751d7e01cc76980df01a61ae418c82531de149ce06f80d300e601bc2288ed11d7a1d8c35c831904a63bba938c3ab24c94906922801d00520d1c9208cd322d5492e11d922f1e0a3fa42588fed22d6491606e807500e21c2c38087550a82173a897c06f130e1e9a88ec1c503d94456039806f05c20b7c76450ff84a639427f9c2b3056e3ada7f8c2b51dbd3fb6015801d0e361c642194fe980ea01bc7968f2508a23c747f2c5df1f7300ac00e84af0a1210ba782d22f047601bc7dc85db1e093f5602482b303053c160b48f04965f2cbc3ca498780e601bc0158e2312d301fc3de494b929625a420989869f7348bc11d8fd51f713f7606984a5099d3f5622a80750bb63f527dcd22f0476176c7dc4fd582d244727dcc5dd0ae63ee27e7d12f07ca43fa7dccfb902d244527e1c4cf0d6a1a327dcc01900560074219842f0e32112211dc06f00ea08ec7f480711cdb4914917423b81a639b422d845904763fc47f98d158bb6134211dd22f1cda115422c92711a2a01bc3b3807300e201947f78fdd1f723f942ee8fcf1fda12c4250823b1f86492c2c985011242095c7ea4fed805600742b9842e847704140e280ed092a12842598fed1ea212f40d5823aa4e301bc03892458bb605ba736ce6d245e01c403781fb8ada05ba0fcc1fb03f21e22736c06f1cda01c40b785db00de4914736526f907e49ec8c2927d001e050a936c5d1245d49ae2f58620a4d3009c00e85ab0b5e38a2933c70f0e06150277bcef71db54996346868b0bd61892930c0df01a61a3435b8318918f0214463525999e21f8a816c61b19cd197625787628cb3197438186589a2b00ac00e871b0e3210cc68a492180560074490423b810600f4050879f0f36495c424823b244928ae0d78a2a9ec33d8481681ad1edd3d860d781a91ec149561ac82ed1b8149462808578a49f0fdc23d4e0d83963832925c0dd004e45740cf52498c2e10c2515c0a11456048a923c4d52381491606e85cca4871684494507d8e6e0e843a54cb98d6e1d8a4cac3f31971255683e82692165254e4aa85490aaa254a4aac9550a962652789c25304ae3bd2741c07100de3a0c1ac8f129def094c77b5241803a00a435a86b9046548ee74f825f1d4548e6132827720b148de2d18762a4672524979523184ba095c8444d6b8d6e08946b58348a45f034c26844a38056128c2c5848a99ab071c66a522d87e6114421f450f804a00ac018803709ce143a914c6471c1d418e834825d20c547de18091f6a44712ac90fc3fb0915486e0e3922ca4330b94075927c8f97163454947a3a39209220c3c3af05661f2c0c38005002a1e8a3e5c7cd0f961fdc3d088b9000e027a90bc0b522ba02e2909c57d03191e8e16f87a2a41f072c08281489ff3034c06883fb00c200e2418c58f231d1b561738240862307440a4430d81121a440fb830d051a1fe4947883125fe0c4436a430d861e0c347fc86d4a40310ac02f8624a3f306ec65d8109152517fe40588150f1223142ff8740a3eb01c4037816ea3e701cc125802f01c547c63ab8762a3df13848f6c73d0e2947862728430a3a310548e5c5e50c05471e37586ed154546ee1cd91bea33f216c44b4d6f8c42187c0318d6ea33b1afc2f48692a32b1ae405982d6a327017405e4ab58122023c55a51839d9a42f422a90bea30342b48608691219145ee36f8656a2eb17943028d6d9ada22628b8c08b011e1adc11282d8a2db15d43a6516981b6024404787030e663f228adc71b0ec5453e10b860aa1fb1ccc3a550fb8ad6390a876c5770e993d7e1d980db01b23d7a875c841215f219c27c4fc98dc21ab27decfc91f7a06ac7a243b3875627b41d9506b8c0a41864458810a0930c7419d50158b4a15946a64ff990ea4be27dfcfc703563cf2415c30910553e7610b8f998bca1812748c0db01b202441f180949c7319cc3024e3588ea15fa40dc091011a167c40d43b386c6251c1d9841911e606044d58e350b3a40f271ac94706c60ecc20c88f3030226ac49980db01b20244045808d0b32138c71c83e313ea)))) (q (q (ReplayFast.packedGroup 6 0x3b40fc845b08aa08ec01f801912a60404039922f0bb615cc2b685771306331c46f8dbf1242433a663c5d101da00640698073003a495c3ee81e7034e02dc05a84b7096643446d982d124c9260e4a985db0ba2071411d810103f201cc4c18f81219e06bc5a888de9307254c2ed85d1038a08ec0fc807300560074217849511563e2428e8982824b039c01f802b003a00a430d8125086208bc3db8495055e1e7c4564c9b835e06a47b249538476046c8fa4931894e02da11fc045010604040e28cb701d21e7c3cd92570f0a212411f92249243432c06984b3099a24c43b148f18bba1d8a470d0cb1fda034c32e84ce91bf074c28e8142918712848b1878b9ad210ba092c01d0052248430d823109ea0cd4092450988c238520fcc509047601d40fc906d1186419c3c588d5059e237c069801d016e01d46bd806f0f5a1d8c2d484cc91bf235416780751af601bc3d688f891ab037c06983188f1701d4039905f007e3dbc07388d511be1e7c04f82af0f16095c829478b803a00a43c548df80ea01c4803810100e6417c92b8c3d07ca41ba46ac07500e2401c080807320be037401381a71ec206741d683e520de07441768359187a331c3e048c38a1207e403a807304ba417a435c23b0236254a0fcc1f9038a01c403a81c9204208ec037811b1cd907e606981f909a121160d781e4881f0b9467d41f98a1208ec73187dd03f2356c076803f00ea01bc3d6807300e2103c8098db70202232c29190d4881f01d403787ad023601c412b840f02de148e2ee8c9a881f01d400e802919a636620fcc509047600fc3ed9299023601d4039807100de019465d8cc911aa05bc2a385730ada15dc46f88e111e21354392867f0e82230c45e884510d611942918411081e040465b878103f23e0a731c5d10a12389e07681ec999303740d3802700ea08ec2848d5b1ec2067c2ce81af1f3633248658fa508be11847d58fe31f59332603a8cf31991356e0d481a700ea01bc3d680dd01a6009c00e80b70b4e12cc6ad819f1c4e385464d4e2781a6007405b84a70b4e01d403787ad08be398c37e8e270bb6164a731c0d3003a02dc2d38c9a9ab701d403787ad1ab6326a65bc1af196d3956069801d058e02d2714c08703ee1e0265bc0e9014126663db87c8926300ac00e85a5222922ae0d78a508a1348bc11d811b0a1247d42bb807500de3c9c33f807500de3c9c33e89e28a1308ec037807500e248bc755811b0a1205ba3d2c04501d228aa284c23b00de01d477f8509073e01bc03a85db1e4a1d1c06984cf0b4e01c473e81c500e63b4c66087ad12620d6478683e51de203c464d87631cb2011471445058c3e0ea63878510847748bc4cc83a90476141403781691cc5141611d899900de3a9211dcfb9133214141d4823b00ea01bc0e488ab0f5232dc77f8efd09860fcc2ee8e670f4a326c72a47a58f4a034c0378065004e020c07480490f620bb417384cf1df63b8424a80a1034e06ac6fd8e8e9ccf01bc03a8eff00e239e428e84c301be210c22286290c621b8478448ab93320ea403a806f115605a47344c9b99361d8a714c0df01a601d403780650052133c24a86b90d6212941538f211dca12fc173818305660c647784c9b81a612dc26748ab875214144cc85dd115601bc7148e6708a639bc2bb8fc2932701bc03289930f62380c0748e5293270b8473d46838986037c0378843088a18a431886830dc23cd2455c23b0a8a0ea44cc8c9b0ec515162d880dd00ea01c4037802b004e1c2c38087550ed2388c8e685450a3a22ac4c94c9b80de05a464d4e7b85ce3b7a341c0d3099e1ad43414df780e201bc3b48c9f1cf6114c74285dd0e8e37da7dcc999075201cc0378ecd02d2399268bc06f00e632b43c38df693330ea403a80731332345c85f81691fb537de7e187629a2f266400c83a900ea3ee491785dd1a2e37dc3b14d178bba01d40b48d1700321d8a7f0c7390a893ee67dc846113320ea47f08e2900ea3fac7f1c7471f853f867dc8043133208ec06f80d300ea01c40328029203a3f740e984cf223241b424a86b90d6212dc25f80ed054e3e6c87482e703060acc18c90f09f87034c7e14fdf856e028a7dcc9990a0a0ea403a911102d23f827dbc5eb0c3d266622a823b0a0a0ea40698fb709a214744cc48878b76221c3e14fb780e2406c0b48fb69cd7034c26747678ece10ba282c3a900560074282842f01a61d9e2b984cc8a0b14141d481690ece48ba6f4c25d1e851d9e2d3806f0ece37a2714c169075137a67f692408a0b432c282806f0f523fb43b149998ada15dc4c1c5091331254e038806f02d914263b8877713d114161d4802b003a1414257842e8753034c015801d0a120ea44a98983095e10bc2d284cc930701d403789831dfe117c888498388b2114477e49538752142403a806f1fbe3c0c88d8fb908aa444a1d4c509047616c46f4802b004e00744a985a70b52169421783a91c5239aa1d4c027003a3f8c09e83a9226a260c2ac89989fc701d40378fe31cd2117c7f04fe388b2114473349538a1208ec2d88de901a6133425785ab219a39ac1d589529cd701d40378e6b1fce11547f150cd8a12034c93484cc92a7254c89a89829e0b430c12e90f2999301bc3d687629963115c22e8f16995f01c403781728a13142411d48a5914a44cc2319136914b117c23091408bb3) (q (ReplayFast.packedGroup 6 0x240e48c8d0d0ff523fe04180871212272c10d82bc91f7086c47d82bc8dcf1fec3738089010e23fc6858d47120525760fe82489207242435b89ca91ff1fec37388a3111a1dcc48486b7139622a62f2896e8dcf022404180870dce1a5445488a68dcf020c04388ff0dce0aea47fc089010623ee40188a990b6126a3fdc089010e1fec35786b70d6a25e44bd88fb1152351c4c048a98106021c454880512b91fee4818083010e25d435c86b111fe27144e187fb12bb0c3c15d47fb8112021c3fd88891a8e272a481c083010e240c4ae897b0d6227644828d0b043634ac454495d8d7225ea481c95d12061acc35c897d12f125764b58083010e086c15e87fb1112342c4a686b112b9240e47d86b1120625f668585e5114622344b7c2191c7125ae4b5896f0d661ac447d496f92d619c44be86b912de25e24bec90312df342c2f288a3111a0864302496b8ce202140448083010e086c15e87ff0ff6203c4468879111218143058d0b0dde1bc420a8585067e1ddc3bd811b12d61ac44ed8989134a361c4db496b92de25ac4b88d8712f9246648c8773123932d617a824e996700cc01082308007346c0018013196932b61b3824c995707f41264ca58e22196a64fc5ed0d5e188264dcdeb0d4d295652a8174987b03dc05d4bd383c2172a36ac1f70da92f4602f813c979b105c4ac4a09993638cc8174a018b4a14324fbc9f117a61afc5eb49f18d8a1b045e649b18e7617ac32a466b8cf619ac5e84993878a0b0445849878e7a14dc1c449838cfa19ec5e447cb822e1f2a247c06f01e6123a4aaca8b028d254e0798caa929707fc11748d789c6165246ac1db1b1522ae38a83fd10d717dc01c482d878a0f8a3c1c63f08951e06102882c8593186c031822f059223c43b184af09951d9e4aa825d21191a0e2c785ca8cbb19744fb82191401197610a82171411148e14e82d484770bd4125401d803a254a0fcc5af037d0076917801d03f208ec32e84550d0600fc2ee85db0ba201c4037876901a61d8c29190cb200a407c7ab80ed03920a0c455468380e23fb469d465d80e201bc00e876910d607e464f88f1219637da25ac5ab0a21128e06f86de847f135c27c4065808a22aa00ec95310d60074032823e88771ddc3b989f0847f1e0c32e41258bb615ec2e44065803a01944a941218b1e067a032c4a10ecd007600e8953047607e40928121245e128c21d81010ba2176c25a83f3009a39ac0e2806f092a129c03280c3098622ac72f406580e601bc03286831d9608fc7294683838a0404039806f01e222ac72888d71cbd12d60e2807300de3b447778f1d05c203c428e84c30f1910ee0378ca51fba00ac71180d3198d04860fc8953003a128c092886b04760404039806f00ca10ec34184bd07ee04847688ea91dde3c2c17081c501e226c2090c10100e601bc032804d096a3a7c7518ea705c2074461e835924a61eec701890b0f0238a40f98ea102423a7225ac04d020201cc0378065038a12d47768ecb187a0d6417687bb24a6242c3c08e2901d207cc76f8e531d72048698181211ca912d60e284530202046c06e80d300e601bc03280f112963b6c767874705c6236446a85150a3a07b40f28ed90ba206bc26685790b92394425a8d56929703c40e2810101ba0194170925311b2145428e8e831243176c2e6468380e601bc0328ead1daa3bcc0e280f105c2235493681ec887707e44a9801d0946049411d810101be01cc037806500521a0c7568ed51e323bcc0e283f3009a03c4170843b247a4a643c08e2903e63b9c76089211b7a0a9474a83ad0352377a490c2af058e336c72d48d9838a03c43c6468383f221ac3c18953003a128c092823b11b248bc3c184a300de17742ed85730aee1a0c0e281d31d611a0e490876307ee12f406f806f005239ac24a8ca30d620a9c4a584530d063f0c759468380e601bc3418d171db51a0e1fb84bd00de019411f89931cbe1474341494b80e601bc0328ed11d5208fc72b492180de1d7438c8cbd0976252a46cc4bd020201cc037922f0bb6148c6668ca5195a32cc46bc1d30a3a03c4170878c8f07037c06e87830129128e037802b0112128c71187bc8947128c044806f11ae12d425384b7198a1d8a46bc0d300de133446b85730a4623642088cbc89470214044808300de325c37c8e4b1cb6128c7ee876288771eec21d92fe91c331f43fb8e1091ab1f743ec9257109210ee21d8142824b00744a9886b024a07e23dcd18708890496037812511c2034c26784d111aa177435c87b891c333442298cbc8f73261c3b14125930e034c3a3926109a21a342ee87190ec500764a981f901a6007400c84550f7204944908d7711c241944918cc691c301cc00c892104ba4172092c7b903f2115400c8073024a238482e41258f7207e422d84550032254c43580d3024a260c6bb90730e8e4984663c8f109a1260e00c865d9fda432c32e8766824b1ee40fc823b13060974092476781a600ac00e8766824b116c0808f6920d2095c092904e93071ee40fc845504ba41923dcc95301a61ee42ee84d08f7307e422a823b12a621ac069898304ba13440e280ed007e0404015801d0ba2176c2b98cc9198e10bc24a88ab0f72237c61e8fa307ca3e523dcc0ed0f71331e0e28101198d33262e881c501da00644908cc78f72237c61e8fce92433fb44904983838a) (ReplayFast.packedGroup 6 0x2e92831c54d0ab22ec2830d17d0cb130ce046802f1f492f0e5e1854b18652d4e600854f17551c8e39087270e462d4a56dcadb15de16cc5724adb8b6e16d456d505d85e603d418c505387820f0c0479020a05f023404783c2a0430cc41998038a03f06fc079816ea03b17c4107501ba41212ea809c2f3054d27f609189fd03cd401e1fd848ca00b1c643ab83310be21c527f6cfcb09953f9e23a84989fc71a0487e4fdf826606fa7eec21506713f6e1228fd1a2fa196a7e7c0e103c246a27e5c7190d6a3c7270ac4db1c293f163ab8039066222aa7e1c3fb09213ee6290886d10f93ede0bb8e6a9adb1bb46b64fb180b202d26d2d0611b493eae5a485b3166917de39d85f70e293e961e283c105fa0a9a7d1c5ad026614427d0c711077d3e6e2cf84e30a1635a41fd806108613e5639c87149f1b41ac1a04f898b3e138c7c0c06300be14427b7cf6523953da620a91d11ecb42bc44b4f6389aa30aa634c77918d13d861c883389eaf155420a84f89e3b1d5c8ae4ea59d4a283272fce791cbd3c6620b8d589dff132405a4efd8dee1bec32a4efb84fe3422733c11d1cce2562777c32b1b620f5439b83a10f020e12776c02310693b9e1d5874a9dc32b3c3b88acc999b17a43658ccc9a6b189c31084291a69254600e89509da30c7419c4ec1a0c20d02758c56f0e913ab602d80bc9d53104c5d64ea7863a0e4c19c4ea58ee2282a750c4d509f53a46555877515313a3e20a8ba09d0707143c64e7b8e2e47c273cc7791311262e3bc898a9cdf0c7419f4e6d99061dd46334e6b86560f541e04e6980b602da733c89711322054433833f0de613f2731c0f7016d397e585877515e933268e18cc89caf3f147e881ab1ea9395620b91989c971d5c1958dce9c7310042464e33880e4822714c5ab0942142c27284e32411357606b8d5c9c2b16e42bf4e079c0e1dec3bb8c0e9c0f30343bc8c1c9c0737dc3b98771183937de60f8777184137ae6f587730eea30326f5cc1f0ef6304263bcde518eb31d43b9877118e531d66f28c750eee31da6f2c7750ef61de464a4a49949237063ba877b192136de6db8dbf95e61dcc57b4db78eea1dec5844d9981c235726bdc025046135de0198a92943f46c450f4d6589fa357e43388969abb0ab401b92089ab7155c2ac8bc09aa3075c087819e9a9f22fc8e1886106761bcc27d4d3b8d0217ac69d4d47a35613f26a1c6811f6d34ee39986549a731b043658bce8aa315442ad8ba29a5700e41998d1b89da1c5268bc4d71a0a46ac27c4c2f8b7230ba686c6f70ec5342e52a817299f70c5c16d4ce399ca0faa66dcad90ee62b52666c43d0c652f5620a919a93e327c45ea4cc987264122662c429196f089c31249e994ae047460e49e3a5d61dcc3b88c8e887710ec4f4877113c532b63b88777161132863b98b0698e326dc636c7730eee2c2a632d16f02dd2ed6634877318c92926638877318d9277e0348dc093b715542ab8a2e93b315542ab8bc8939719c48e849c5840a0bec15649c394ae26e63b88a58936f2c243b88b069353042409e49a58aaa155c2a48bb493171dc452449898ee22bda4c0c5550aae2b224bec5a923f1061e171818692f71d5c90b497980ee381a46dc1cd11b50196074806492e71d747e5496ba472418a4afc0832431251607681e69283074c671448f8116123a291c6b30a45248e0238fde914b098491845d98bb2229248cc1cf2425241638d91ee91ff03f426748fb808a336a2c3c4db0b0d22e617488b8890312f424048b785d622da45ac06d116923be2d188fe915b081c656468383b61a0a090c1db0241229e0228cb691130eac8b6485d83ba47da42ac6631b49208e1818de48ff7168c4b9479d81ee248a062c06901891a5607388ac8a8b02143a987550112357c8c68d5d010e35449568d4f0f3a359438487010d29037e3aa8757034600d43a9921d2412076404a402b8eae00a43a980df055a009c06e91cd249a01c403787690d9e041403a87ad00561d5490487bd097a44bc039878705c215143e285cf0a2a072c04a92a112820f8a3fac325077d1f4e3578d428f97076c3e5476b875638aa373c1db1941178617d87f4886f1d5c74840bb81761b9c35789c512321fec0418089010e1acc47d890481771b9c48c80850112020c04385e113b202ec3e98fb11f1a3d8c42a8905086e208c402894507763e843b589ea8fa7246437385e10ff612543b0885d120a10dc3e98823100a25144af88ef114e222466f495f810a020c0d9811d0236262c66f848d09c60fec28848a799be123401b84071a720aaa05dc9190dce178445380f70175240e48189b88177276442a87fb092a1d8404280891c3602ec05c8059120a10dc411887f100a251447f89a90b0a34142698511131523fe0cb8596914f246437380f70ff6125442e80b9004a1232444c761032e165438983c490bb276442ac8a70ff5201604280871a31178637389d912321b9c2f0469785fe038a34ac6310cbe273a2f0c7fb114e125448285e10d7510de0418087089e10da2f0c0890106021c47f89e51a1a215442e8889100a1a5434b82bd0d7a17842f48211139e1ccc34087490c461954484c52719dd240e3ba89ea91ff1dc44f548a78112020c35b89c51a16229c42d849d0826257a373c91911fe1b9c3b989de91ff1abc359891912062174402877311fd))) (q (ReplayFast.packedGroup 6 0x215e3bb8b5c83f31d5c2a485a903f21c6c3b186bb10ae2bae3ab85490b521c6c3b185df09622d4c28584e309c22baa583c7210e4a3102581c7210e4e2d72575c5cf1b3525860148ddc90ff0fe41ab48578ae6152211fc01d12c107e611f81f90e7e278a2ffc8bf0e8108fe0fc87770ee208fc256d06516b908fe0fc873f1c061ddc3b885490b521d5c2ff87130dfe0c943b18b090d7608fc25684d718bd17fe0fc873f1c061ddc3b88d9701522c242ff8c5e8c6700a415340a9832e02a460245ff89ae08fe2f285fe841b105c5e641f9841a18cc37f85490b521d5c42b832503f2380c4f185490ff621fc56b84d716461054331823f04362a9a43fcb03160e2bb443f8ac883f30cac37f831b0e2615242d487570ec6380c25689e30bca2ed444d8bbb16fa1e2442f84fb023612dc0fc44ad832e12b42cc4a7995de1dcc57546338a921c1c5f544998ee62b2a106c20d177a278c24c820d177a18cc77d8a79173e105410b823e8c6712641068633177a15243fd8bbb17d12a461eb83ea90af1aec3b144998c6608345de85490ff630645f08c0908ea2eac209849910ae223433c91ca8ff717043fd420d8c661dac4f18a91041a380c56b84d716461054331823f16f72a9c10d8b06952315242d48757125230cc21d84c9096e06ec0c78a9116892c8e5ee877317b12b5e5dd8c60847f48e411f4a9187ae338c1df487f89ae198a420d0af14fd18ce3198bbd10fe2b5c4208c3b17e6324c62c84d5082e16e427c885f10f216040bb8c04908315242d485e517d2365c4208efb082e2a446158b7b15d921065f38be5159a2df42dc8729108241945914be998c23bec5fd4ad78a9218cc2d4819717d121fe3198bbd180230645f085e5180a05dc0cb8c0916fa11d48a8887d10fe2274684827f1b622cac8fa8d9715ad30162a485a917d33e940dd80231ae52ef62a485a90eae1aec4ff4b7b89aa086c7b246338c662dea5a9c18f16a52dee4f18bb5177a2df45bd8773187d2dee2f285490b521ca42dc8e030ee62a9c6cb8c71043621045ad8db11cd60f5413f817707d616041848b7b10fd21068fa831d10fa21042c0886702ee41bc27d4bbd81522eee3b98c5c976b310c6108c9509aa198c5ee489b8e521cac599471f874e0fa2319c5490c6615ec38f818f0b9e367238fc5490b521d5c4ff84b70375198e20a86711edd18ce0548c070e3e1ccc3318bbb184e316c6028c5718a21054338843d0bc61b146ac889b0c65198e5f48bb50ee630b462a8663177d2ed66148c53177a13545da466389aa198c7b44c078a922fae2bb8d8297d3301c3b98c0a8153065c1e083d707b230cc0cb8fa501524ad25e6c415173d2ed620a86651edd2df626b84db18012d1626480e2952f104c5e248e19ada1812435c7390e2a17d62fa886a91a30e7c1f445ff8e4e17fa3c0c037045d0836619819711623e941e28781041915262a488d118e90a7e18e872b112508360cb83c5041a00dc1e083d90b4613a42cc829f01521232468c5491bc922f627585f51f292226419879a8c030b7c47045ff863a0e4c3c490eb0bfe22f419c86010e8115262a48fed176a15247f687750ef632022a4c8890a91223e5a48773168915263b585488deb252427e457fa19a202a2a4ceef0a9215fc8db92311b7e29246f591110bca135c37a877317d230c45a2847516f91bd62f28c3515362d245f5873104360c744478bcc8aff152477785af149237ac2f28d3f2222135c8db8db707560fa41f783c906121bd43b98a9718622d1410d87310b7247d43ff887d11a20ae42bf86910edd1bd661a8a9b169247dc398821b063a1ffc37a82bf102a024c19f811b037d34fe0cb8d3f01521c3c3898c33078222c41e28fa507b21e0414f4549911215226e0c21b23dd15263b58548973b105c20a8b9c8a933bbc8db877b0eea36dc6e08c41183e2d7418e85e50e62152426a90eb082a2f6a920c4112336419c24f4b7d8b722df291ccd5f12b1393672683389ecb3d945e652318e2e3fb42d186bb23e1486606788530b752df68fa8b7ca42f11d470a51f7969230d48fb8af6a42702bc0fc47af81221eba8fcc41521d522262d68888a3ef136c8fac31d0e62224a8e8c17703712226444870523a147be10c8a60a3a304cc2ba850ca36311b41a04d3f832e34fc5a985cc895b12b40dd519d843645d28c3c15b037113ce01b84f2a27713f46af91caa26f086c7684efb88ea105c11f8d1710ca05dc44e8efb078944d62aa8f68a2672e041ab512f882e08fc88dcd5f0c1544661928d96a22b172c29f51138e0e3b9a888cc4b0ee63122551c31d09ae2a8a879c3030f4543c630f8063045543a626a90eaa1ab35cc0dd4d97874a365a868c4eb0e29433e485883aa19b21e42c04fcf90f23f3a7b0c31d1ec142be3b98a829ec308547b0508d88ea4672837c11b037141b6208919aa02707fc80950698bd6188a833c85910c941961cf906387aa0fa27e7c4d722a126360118037085d25462108624924b2544492839313192f0e2d786b5004a02bc214901a95a70c3c15c4ac5968e155458e4ac3863a1c9c1ae498193022b2457a855515ad260656289810ab62b0a562cac50ab22b4a593cb270ab22c625a9c0d91f9d269606884d08aa32f0c4d2855116a52ff681083be853f00a4107829f01c52f0e5fe906317852ff65fe8c0f0aa6) (q (ReplayFast.packedGroup 6 0x3ba425e82df10914b4628d855ca58f3c8c7788ee50ac60acc16f92c6a59b1adc3b892b4a4a7071409f81ab01d2494c0f687dd256e21cc961855d0a2a146c6778e92a5930fdc25e8440a58f1ddc18952c58b4a475c0d592bf0a0e177c0d3871b23e223543678762a58700f403e525381d23a5c7ff803d038a494c0f652bfa3ae2e7a95cc0d5099d2e7e80a85a50ae605d42ef816f0a1a0e7c0ef811302ad29d653a809d173d4ad653b809d17414aa601092a8a567076c0ce52b18d623732954c03508614a963b98a5aa5470154118822b0d6e187a94fc5eb0d02188294ec20505f6092294dc40106ad4a5e11681a507330c8c1cc805f069525963578964a52b0c0c1275293823a4122948c15302e5238637488e0a51b159c3a4528b953200e4094834aa50f1c4c383853e9fcb1c747f252858b76062491e8884a5071d4c35889fea5030e7c1f6527f87322da2921c755248546a62be903a809f0f0437f83c3011e3c7435886b92351006e1fa804f003549de29a852f1c2d49d63239166a1cb00fc08181a901da0624872807ca4e722b41ab9133006e0dcc126522d898648b2938c0fb00de0784071526f897a0fdc21f526d8206070c0c44b6188be125c5b049458ba607244a25269821e0482930c4a7187a02dc012805b0a4612323dac03f0f69274e0e989d2818b229c66e80c484271a8410949658bda1a9a46bc59f11ad18de11e8636803b00744b24d318b5a34c292ac6a10919494e95d807ca49b0c7c3c452398b3e164a603c653180d48c68dd8230a41b0e6c1a551cb8e6a472a53ec0b314f9331635c8cc49a971ad46a5448f83c2123a491c0eb124523ee07488fa832b168c0ca50af8d6e42ba6c4c59f1b1143b639b83a321d938c63aa87531c6200048c68094a40701ac92a4ccb838e332a8fbc06924dd28ae0228a2aa3eb07146ac51ed862e0c5407151cb8ad61d228dbc11d25e5469e030842e836306c48d392f2940315cc50051118ae6177a87ac2db05b20c541564cfb814e33ea878c0e10dbd3c6e0458091097530262ec8f1b18123cba837c7050e0e04620c9d0210072049c0c984ed20dd03ce07980b8a1d717bc211861e830f03ac0c350e5a47a1e4a86ec6510e29434626b84fc962f1cec32d4ac5962e2b12866c491012942be2f8821f0c4142161978a92a0a700e40c99052a0df053408c4df39be6172a830c73d21a13fb68538f2f04ae43727f2c3231b9d0ae614282b89f4b017c1154f8f8f4e3bbc37c4f758eae07e27b7c815118a1d027b4c42309ca144268dc7391a353d96046808f078935de6bb82a49bcb02446f24f6383c20f024bdc97b21ca3e4c15a908e92f725ec15882b71f1d25ee7ba82b3210908d63d38095046a1dfa0cac19512f53c1627491ec9e072f348304c6f8ec631bc0dd4efb85e60be43534c0b8bda188460580630c3d3bbe90692d105661e52155c1ff05550806388820121e13bae192834a9d07035c2664e0d83b22a4a6f9c0d5099933de0198cf6805700ac0dd81bf011a336c08492bd00c202546f2c3fb0071367624885ef07f618926b6c00f1091356608081429a7f03b40f24b2f85fa0ab211ac753046a2cba671c6910519336e01b8033240631d6711809498b7101c2454c5980b635ca62bc133164f15cc2894b17964e156c58b4c539e0a3c0a628c0d50b9d30a66148aaa987714747064c33864647b2604c4531e452df6246859896332df47b18c08832306442ca4b17962e2c642ab8b1c985b1cec540871496a7040474148a596a63aec4529078985708549744c2999260a145cd4c278e7a346a60cc6210e220d22605c5ed0d564c043104a99864e0ca401c4a81865a302a473c05d11cd155653a8a990aaa2a02602c1df02e52d4e6028b5298170cbc01c4c078606092a186c2ef06191bae37584f8980b09a41298ecc97e73c1c87a825d218d2fa639e84ed065e1c525f3c5ad09ce00e4096850c977b04c41a74ac5958a2caa5a9d0b1114a3baa001c06d00052c366f9827904ea098c7654aeb8216043438a4aad8d661d4c3b1489b8e42226a492c925216209947754a7d8b5e328a53cc5a30b2529c607180a712f925ee278859492c31dc45cc492584be09dc76648938fde1f62420c7190c660a7435980af09a11fee1eb8b0c8c671acc3a981f98b521d8a057c0a7062e0b5a054d06503f2151c057873f0152278c2a485a90a8e177c88c873f16a613245758e3d0ff619d42ac8cdb124a2d141eb83e90c660e3c18d919d10811fee2a485a90a8e177c88c87fb16a616c42648aeb1c7a25841f48633071e0c6c37f8f1d096e06ec65d8177023619dc449919d12f518ce1f583bf05e618cc672496187ae1dc44b28b44815315242d480a8815f07e405789610ed6278a4b0c5490b5207e42a385df015e1fec5a985b109922bac5de876b12c21bfc7018f1d15ae12dc26b81bb19762c8c0bb811b082a272e6a3858092c315243fd89611c0605dc56b84d71646160420a887d111a272c5bd895892f729dc3b98a729127179453c8cdb09ae160489d887d082a224c556872b159502be2a485a90a8e02a62ef8b530992173c0cb80a903761bfc05784b712f529be53785590a9a29c2537ca7d0aa629ba4b0c3c11f4a25841e24bcd8e72195a5d9cbb30ee62eda5dec7570a9216a438e8763096e04c40df4bbb9a261fd25dacfe50671) (ReplayFast.packedGroup 6 0x34f25a7d0150b4a1594030850a87630f2c19083b08ecf2d3c3b381ad205135d635a862699cf16b42884b838ebe06e25a7c1af0ecd293e0d781a91eb5285e1808248942b0bfc1564a05940a434c31590d8940b18bc316913c940745f4012916e8f1f3d3c7e081ab1f991d9e7b581a91eb91a660af869907dd19ae1298f3e8ac719ac2b14745804245ba361c215042e2be234cc0710bbe057c22b8d748cd719b433b867b18f1158e2b1863d97b219e463f45638cfa19aa22bc0fb169d103e07481af114e293c0f743ff84ba3e2a189c34707dd001e020807c800b1a6495f856301d2475c04985d103de1f743ed925725321b0c3c788ab000e001418980950f4e48d4777436f849e092c1b991c88627001c148c5a522b500162d2850701fa1c6c2678495014200143b187bf25ee1da43d6851b0285001e455878f0ece1b0c2e8856301d207bc3ed9299247a1a642d292bf0a0e177c28191d70e361d6425890cb142e0fbc1f581e106de0eb41ea83d7099e0344148800702820ffc6ef83130212067c1dc83bb0af6103c3a243ffa03239dc22c9016800f12c403084cf075a1d6491e85030a0e03a42d2871b000e340c1898ddf201a39cc22c900a852301841a3861d1429001e94c809305a6001c21886af0c2e373422b809f14062814503803d0d823b1a003c09305a60eb40f087590e36108c35d868f07fe268400384570c7a15041fe85cf07721662003d299251e027c003803d05223ada46ac03108610dbe2d285070bbe1c6c3ac8a1707d60fbc28188d50b320dba4bdc03d013d115e049897b08ae28ba1b7c4b106de133a517cec508b242821b7c0d703c231441f1836f0a8122ae95f85070a0634c222bc45708c63fcc778478f8b4a4afc28385df0a06024c38d807507f246248b38cef0b8a17044558e3d0f1e06ea455c71b115600641fc85a5257e141c2ef91890a06459c03080e90ac617440f787db253200f40508495086217ac575809f19de01d40498beb142e28bc5c1803918fb3c044794b83a4ee45fc4bd4a2f99de14540f787dd10e613d42af88f78ee21ddc52c48aba57e141c67785150ba2158c07481ef0fba21cc92b869923ae13d4517808d1c7a23dc45587710abd28be2d292bf0a0e177c67785c10b8a459c1fc918900ea17442b180e903de1f6c94c87dd24ae1a6428191d70e361e3c0958093037633bc1fc918900ea01840748039170607145174b8387f201d4030803919de46243b4927722fe39cc50b8744945f14540a18005020a027c53a927722fe3a2c15a8e8691573a0474b81c50fc304140a1478f80c204247e28a928ecf158c95f8767026628c23b3c5630d324afc28391d702e604cc1d58a2e8d874afc2d280610e36458c3aa84a1200e0fec3b186af08611a6695f91d702b61a643614745808e05047f8809e8d87169438d8763258e0fba34cc7570eaa458c04a885d02b625a41f7465183b20eec5c146119e4a15f47904205840a190412545638ac64afa300c57b033d158e82391d7034e06ac53a85630b4a174438d84f500c2141c28185df03c2285c74c83ad23e20f5c1ea83ef0962432c0ad8313011a04246fd819f07721fec090857b172633bc20786010c2239f422b8e850c2e10c41fe87450d191846074911d0fba1f6c93d8873251e33c43088ef31dbe3bc425e83f70902146c2228ef90c522682308c6110a363b9415982df1ba231f475f81f10c3a339a308c55f0ee21ddc620460181d23a047918f2b1dea3ba403481c5097a0acc30081f103ee092476b440f82b6018407480930ca2103c0f683ff038a184430b8699203209dc812469988c61164811465181261f6c6788061081e0ffc30886170c3a194434c8463220a09a48504699a28209dc881465188b2116c8a290ef09024522308c06108621aec01b8ce705a50ffe35786ad07fe10c2207c9a11b9a22ac35786b30c7a19442188037045e1d9c22c845b1fd90c4e0ad84b100c203a42e88e7100d207140f687db0fc21f64947878f06263ff41fc918922ce10c43d186170c221abc8bd431389623a341898e8b0d861a6c34c840e8d87401c36f840f9d2a103c74d431381060acc16f828f10920c4c34786c30dbe3a6a74cc5a50a0e177c0d388d50e36158c07491d7035629d48238a1700c2174427a876307de12c40ad8e71038a07b43ee925710e63ffc6778ffd1d263a5c74c851b0c2e157c800c73f0d193ff60308ffd1d32116430b9033086200dc8164ffda08a3ff412e922b207d3ffe25881e10a2a051c1a883e31f37035c2674e719ffe39c47cd846307f24924800504b8c761c52823c71b0b4a475c0d381ab14ea285c1f54ffb838e3fea81ac359028d40ce74b904704d240d274cd03308b2115c74c50339d2e116c8254ffd9d2640cc13490449f3739c47ff84591ff929d606f86ce942f4b1c3b14563a58a169495f85070bbe140c0d580e923ae174427a925325a60fac1f7815b142e39c47ff92c30f2e212c2b1855d0a2a078425885cf259a3e6c2cc4a17a58a4b4c1f792bf07d6018425881a7012604246fd83ab14ea1adc50b82d294eb4ad43b88a74a5a74b14963c4b111fd494e96292bf0a0e069c07491d70ba213d40e29253021207b43ee87e10fb24adc439878f258616942ef812103b6067c5c980690962020c2e884f519de133c07e83eb1bf64b1c9688ef51e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b41b1862f013118463838ca48517115c14586110cc218ac83e89d08c570a2c330862b0cca41f44b1462ba0fa2722145c611051619841b180990c5e0f1e77389d08133036c06c808f011a0264371893f0e2220b44ad409981b600bc12880911daa12f40458e51011a3a240478ec900da03643308c111dba18ac4e889cd0d521ab435986b10e221d244808977105a0f1c04e809911b63b3a1e3c08d1d12040c0828e6502ba39d21b1c7030e0e036c017825101b2023c046882d078e0d8c49f892d125d24fe06d8091011e3f22496c9cd13c2250c31783cb1d9d0d8e1b180db005e0944047868f0dc628146038c110c5e24b44eb83cb127d304676486911db9301e77186911e29281606d802f04a202447878e7f1daa28141ac892c938306ac0f349bd8a0e10ca308c6110739256e8178f5e873b0e744e4492b811e02346b04237916a08dc48c439d8ce6279a145c39d0c220234749808b1cb20a2c71e88f303563aaa308c6610e661d2c1d1873301b6023c017808d0cc2092432d8711078a0eca1cec95b0c22199c4e080db003e00bc1258ed304b208f475f892b073a08c2308c6671391166e018801f12fe10d423a881b13550a2e4fa89c90f5a03640488031003e02344de859b0516172c2d0881b12fe10d44c784171e2d166e0468e9301223c9430885b71356266c274859a938319843a580db005e45a439b86e304a218b6794862d1da5256e4e0867912b5300635a8d3497ff1ad430f43a98b5610941d48d4a974f00d42778cf52566164a5d1c2c305ee0f140ec80e2970704cc6d54acb862a2d1254ac08f012228fa525c6b7085632da523c29d0a4628c616c8a2b81ea02da514c5f1043e352a4edc7e91dd6017c77249818ee230da43bc7711595175e16192888aaf1dc458445558202074c0a1440f83fa301a1afc6ff1eca3d7a0a6c9f90cad012e5d387190e36175c27b804b0ba234b46c28e1f085a125443b840f19f9047e572877115c5012e38b871d00961c6c4c0404b8bae13dc2a3811b009605bc0ba8ba70ebe04745d1811f037e2e0c0a6835f0aaa36ac05687190e3a155c6ca8cbd059608c46f181fd04ba36ca2abc7190e3610b22aac7190e3a08b44738d9486bf151c0b78b8303ae3bdc0ba80710aaa0fac8f6835e8aab08443ae83e506be340c16a435f8e320d7c2ab855486bf086410a8a94829b371c0878ef700e21d7c2ef814d01ee17043fd8e0c823f2e8c08f804b0bae04745d38a2906be276c2ac8a3093b70864525435f8e2e04744ed811d0a8e046c0b7817506be0c7438b813f071e291c0a68a5b07921cac726435f8a8e046c0b7831d02ea047409f838f0e4e20341af83c9029a28aa514c5d7023a30042ac8a289747046c2a3804b14230e7c0ba48778e321c5c259868d1c3d197624f919f0c15047e2eb811d0a8e046c025816f02ea2e9c3af811f1b8e461c508414d8e2e1c741f58151029a3bdc038875f0e321bec37f85df01fa170472091ed19ca27e417c8eef077e21dc54991870cb9047e38b811f0aae2b463ba8b5e958b1bc419c411f8236151c08e816f023e1d7c56285df0a6e34b46c28cd11c5a03b422c807d257607ba562c717168e1dc45a448778e321c5c38e91ed045a1a146d145d790ee2e9c38d85d718221dcc606480d901a20622ebc7190e2e175c79548778a8e046c025816f0ebe1c6438d871d0bbe2b145688ba310ee45f45c68037004a08c4654845f1b2921de2e88d2d10ed2b162a3811b009605bc3af85df0ba21c6438b85370d1a21de0258ba71b0a3344716803f01da116403e88770ab91a66076807c8097046c0258547071e05c43af87170e361c7434c85511302054c1c88ac480972e9c02584f71a5a475c70f4a2d835e1972515c7170e361c744c0811d13b6291c2ac8a2c80972e9c38c87171e56012c5d38a2b02be34b47004a2b974e474c6968cfd1a8a03a407d84cd020212545154ad18e321c6c38e8bff04322b42696c7190e2e1a32670d22710e1012e2e8804b19c249746b34ce181f6496c8e9916f1b1e338401d815f01d206bc4fe8d2c809717445d387190e2e012c7ae91d30d1a380467e815f01d206bc4fe8d449ebb1c6438b8f2b8d1a361211cc23924dd3c8e25380f7099d3c863b98c2098cf4a644534ba583920192516cba5023a28b257cc0f7096633a2525c7190e2e1c7457c811d1495300638b871d1801303e3af85c50bbd300657187170e36300408e8a3a93b3291c08e8c0e8aab1c7438b871b13021c642aa821b182a27646334f018ee6320a77bc6ff1eca0d8a5d3cba70cee19e4339871717b12e9e5d387190e2e3bdc2ac867d18fd3bde38c8717179219ec38c8bc6974f1c6438b871b1dee305433f8ba69def1c5c38d86770cf22eaa779c31f050a0ed2777c68d17993ba62f986a69dcb0a74151822e9dbf04240904eb784320e4418e91749d374a7432f4e998a4e1f9a14cc2990789283e0118a0e9d2f1adc8ea4e958d6e1882746c5ab084a142a477c48711dd3a2e0ed8f6298b713a462d435d847a0c841ae4e879d0e3bdc7624e879d0e097412b90909d0f420c13490b89cfb019c73e4e858eb20b5411a4e7d80d201b473e4029806e00bc014802317f93a062708e778e7a054c2a04e738e361d542cf876293fb04040e289fc9ce316742d4819e81e701440794ddf98ea0fec04a4d3d89c2) (ReplayFast.packedGroup 6 0x1f42788009088212f46ed4ec99ada3922326ce490c9a35b613b8f428c9b39240768ed51e72076c7a884c71d923d1c0e080e101ba03640338cd919ae09c413c8f3d1e8a07f44ae8edd1c3a0d441b983671e96193438a811719ea3d249928a851ada1e4276ec0ed03820354070845b0a3a130c00182e305d23d0c7a08edb85820c6276acec91c923b747a584c51daa3b6a76ece491dba3b560fe8ed49dbb04147648e491db613047a68ed50802070407080dd0102392466c8cd712ba0d445428f4900c6459c6f28a810c9a309c8be4edb820a02140e080e109b13b2672482eb05e20b947a08f471e863b2476ac2711e793b3e1a882489d9332141f08df4924307844904ebf83ba055a75dc36b04f23d12758c2e31d613ace16f8eb1a3be3d0a755c0f922de3d4c1cf80551e7a09bc7a24e9386e20df41f447b9860203ec79d81c508ae475c8b792711e92008c7a883f30496147431487b8953738447a38f3b038a095413384571e7e3d0c64c830101f230448b78f4915360d4401183f3049618a49388f510a3a1ee63dc81469c230f241c783e88dcb09bc7a941ed8c520bec7a0808705ea3d0c1818f5500d20b7406b8e111422212443a927b0fb207b436b86d90dca1a447a98f4d0c8e3d2c22283f31413282426741ed81c21db47a885cd0ba207b479d4a1383a201a41ac801124fa4abc960801504810046007801114253a4616e82f505ee3cfc7a381f706b23a261208a8b241d0c36260830c9d0f21243ec92f903160d441b88cd5107a3cdc1d68f3924be34fc07f8db29cff07140e38f3706fa3d1a73ace7501f6392273ac64104e23d4a732c30119b2335c01981151cca1c54613873904a1399601983010c96092a72cc3e51e89395e92d8f3c9ca3145479b81c51c9b475c7a480fb22de496c4aa8f3d1e96095412989771e8a3d0c41f83e5230a40d47a3495580aa3cf41298f4313ae3cdc12a8f451e76071412c8f5303e600943c18f5505de0f94225917d1e8e18a428a835912aa0902717c647089511c603784709c1311642ed8f4e9bc703f47a14dd3875a36ce0d3819c9ac3458c7a44d49838e0b8c42443cd838e021c17480cf24364ca40d3883d079a3ce41d6819c9423021c174927c86d30da40b18f45142239240a9814f1a923d2c26189211ea1352666c8cd7089a45f439d8b8106f6098479f4a1182c20da21bac2e105ce3d0c7178f4086d30da407d8a1086d3054c0a7807119b2335c6a48e4902ea0dc41ba83691e7e35847a58d67970245f26b0c4bd098a3d347aa809101c60be46f44d4982a6053c038815f1e8a280c7a584bd098a3d347aa809101c60c0c17c8f3f04b63d0a69ac26d04ae3d141b88f3e99eb0ff46e94cb781ae1b82102c2dd05be0b841728f411e7e08147aa4ca99e7a09ac7a14a9b89862a6c7a84ca5a4ba3cf2608ceed22dd301e0878dfa97e7094c12e8f3d24ba3922586c4a1200d2ad60f0806f01f637741828af101222af426786b10dbd2a6e25e8f4d012249c2504c4a11e9128161348f3c93c303b479d49d78fca3cf44e8c15f04aa3d124e6c15f1e8926c6012916492ef18c41f984c5088925ae6a492f092c7029c0df47678ece3ef24adc52f0a6a47224a1ce91127f1dc43bc8a9a92671cf429f41918b460642497cb3b02e124b60129172924b1c6438e81fd0461244e080925e9203039c48948db80b204f2464c061027922ce3c691f70f1f005c21f47498e92425c86382571e0d1d263a4826504b23aea3a4d07904e23b32332c665210609e475a466584da09bc76d43ff87fe1994729825f1ca1199613282771ef50ffe7cb83ff1cc118be586892517e518b64b5923b1d65185608a819c81333a1c31680990c2a3a1c31680991d7118b6743826b04e20964765461584be3ad22c4c5770ade171a254c4a90b12487a308c4e11f2902064f680808b37047472b446d8d6a11b224fca090f1d11b62d584251e350d8e00f802f046102061b1903d010200c42258031010245f439986611d610d8e04080310cc20d8c8e5917c88331acc55a43b38d7245721cec7070e2219521c6c09d093d05e655e86a8810305e4040428b9f7e3eea0d6cf67204e06b47e341798cc241f47af80d901b6198483e808f011a40bc889882c8133099413b827120ed020620c809904f209c41328081128e24ac48d808d1cd640bc49983c913ea0c7439588c8810305e44ee809904f209c413b826501b600bc3308081049609241ce8611136105f6615846d057105e654a839c81030eb44798099051605e40be838d01020eca1c6c08b011e023481b8f790356415a0bec091011602347c2838d208105e6045808d1f0640fc0d5905e81030264145808b011a198422d80811ef63d6c1d783e51efd02061fb84bd0d220a24142828700ce020404680e7007a05e48219039206222cc3478091011a1254704859b0c2a2c5c988417982f205f4427428b80ce02440458081011e02348608f7d207642fc85680e7007a05e40be84bd07ee0a1c144884e81330264330907d051518ae047808d06560f12145c28b13a219bc4b1428b81320a2c33089b1152a184606d86de878f475c951409988ae02621b1c9e70ee627d204cc36312b6036c06c808f011a198441680990e0e0f1a1b1c95b01b600bc330824901b60364047808d0c2220b204cc0db05162a54371802f04a2)) (q (ReplayFast.packedGroup 6 0x8dc7aa82eb1e82271417883d51e8d08de1ba82dd004e00b4019800701c608dc1568f4105be0ba47a18f4708e2392412586411cea3d4c79e8ebb190908de01682dd004e0dd401a80210066336466b9021046e092c3b6c64b21b908de01a83ad06ea0b7407f8007022613c408b84ed1e6e482479c8f4d0dc618a43298f4b046e173c7a84375804e3cfc00383748dcb3acc1738f3e8daf0bbc28e86311d111b4e26284c11e963d3404888ae8cd709b479e445781fa001c03784570cd63d548b786d31e7e1b5c4aa8f4a8daf3cec1e98f510392275c79b851d1c991b4e07e916f004a497479e8c111c5e3a4c1cf8f4b1e6e2a6c7a2466b85f2038a2dfc3f3098a1144314844110861e6422880430d323cea221c2eb19c50f4e07d83d31a2a3d3a1e9c3d304b309647a18f5301f6496c1358f3c84b303ec0038f53010227e412c8f3e87a703ec0a38f4b1e7601bc00383d31e86115c07189f914d60be479f8f471eaa071c4eb8f370a3639321e9d1d724ba3cf407d81471e9601bc0038f4907e611441e98f4d0122038c22182671e89110e1028f3b01e23cf40af8f37038a146c22184c51eaa0c0c3354443a3ee10fa1e9c1471e963d2422882051e7603c404484bd07a63d140af8f37038a146c45943d3a4ba099c79e41479362112c0a38f3f0c8e3d4c040800701f6496c4fc8ca884b3096412f8f3d0fca3d0a0a3cf3b22fa14dc79b81c50a2a112c314806f000e03ec1538f550f062ad47a98f4701020d64071814705fe1f047a083d1a40e1b52153ce511e75081e0ff82c1054d07ce0b58f44800f001c79f80d5040e39240f98f5304b2395a1e3c56d09a107ce79d80071e7e336466b837b1e860b8407881f286f70354070831909a2455c95c41f3800e3cfc1e88f5104820dec042800f1e72075c0ec8f371e8e0f1c1ac81f287a30f440ef8f3687a3076c79c81e11e8e001c79f835907a607ce54581f28483130c2218f4a83e7001c79f82071c92497479e81f3048218a48d2868a86f7081c724925d1e7a001c79f806b0382033c8c283d11e6e0dec7a881e103b63d1c1e98f3887a3001c4e88f3e86f7081c724925d1e7a3cec0038f3f078e375c0ec8f4704aa0dec90143c7840e39240038f3f038248940a1835506f714647a2816b1e9d081e0038f3f07a23d1c0ee81d91e6e3ce4103918514823d141f28de8840f081c7a983d11e8e07847a881d91e7603b41bd8f4b08863ce404280071e7e01ac0e082571e7a0f1c0674443898e12fc7aa84431e990f1e0038f3f01c20b9c17083c686f70f447a381d91e72021479d80ed03c23d440ee8f37000e3cfc07084c304ba30ec7a182e71e82095c1bd8f3c87a3081c7a980071e7e070406a82ed07a23cdc0eb81df1e723d4479d808501da16fc3ec83528b7f001c79f806b0382382c4248f4d098e130c7aa8f4b088710043c1440f84ba3cfa1e8c0071e7e0d640e080d501c2336466b83d107a6051c79c81db04ba3d4412b8f430a323cf45888f4f059a331a1e8c0071e7e0d6417681c101c21f048c2818b240e095c12e8f3d1e862c441608f3b1e820f44076808703ee1b5436986290a863d521e3cf411e860dee1608b1086a7340426842099c2e0ab2103c00704ca3cfa0aac0f11e75005e323824a800f070406a80e1002e3cdc0ee81df1e8e3d4479d800702aa093c4ae8f3d02be05847a28f4f081e09bc2e98f551ea6131c3b68c470c8e3d241048f4a82ab005c0a78f36802f055400b800682ab0384124802301aa45bc0034017802e055432086471eaa3d2c26283510f723d1c708839f1e8905561228f531d563d0c13a826b1e8a3cf402a9231073617ac1e3401781aa03841a94009898a3d52003c0e11c92001c707824f1e7a34d41038f36800f00247a98e4900ce070406a80e10c52190432386451eaa3d2c26280071e6e07740eb81df1e8e3ce47a88f3b05e21db404280ed132a4bfc97c8f49251e21d436b801704924a740f88f4111720abc18783191e85005e06e80d919b2335c1228d3506f6055467a8f3c800f00247a986411eaa191c7a584c51c92110c00b8f5103c2001a221c0e1049207f479e82079c9209b47a282691e860f94003c0071e75005e7a5851d1eaa18a40e08351028e1f0c4218207088a01ec009801724be0bc41ee8f4680133924070827104f23cf47a2895d06e20dac79b80091e75103e070814f02be25741278f451e7a190437242098a2e48b42df8853107d081e28e8442800f00247a98e4901da3d1c0e080d501c2019c66c8cd7081e0d444ae8249253a093c79e8023006e08241038f410c52191c322864104d21c547a58f551e8613145088995256e3d2400384591e9e1404217831922b21342207c0091ea639240768f4701c2336466b840f1e7a09a41368f431e8a29747aa82f11bb63d2c323824b1c4a49cc7a0851512b6021c7a884c713bd297606a80e10c822ce436e8e2514b9376e0e082f1098a2a1428e8f5103b63ce46eb808524bd2a168fb89df010e19360098f41088a18a4712440f80123d4c72480ed01c207f44ae92291c1e3d2c31486411eaa13144ca8f4900c6186c91840099c9203b47a381c101c2037406c8cd919ae19347aa8ec904e209e479e8f4503fa257470e840f06e60d9c1a886290c963d2c38a845b1dba3d440ed8f391bae20e454287c3230a3d24421879719ea) (q (ReplayFast.packedGroup 6 0x97409241178a2a045a0c6c1131e6e14540018f3f06b2045e0088f5102323ce4003811701123d342c785ce822f044c32a8f3680073cec00180111ea20bec7a083031eaa021c06682f51e8605540898f3700d20c047a381d10f6211fc00988490fb203fc003878d03a2145468085c88027046479c81471e9615ec2c784811e99000e0088f510c96046479c81471e96044c79b80cd01fe009c0168033000e3cec07181c501f6392400185150a363d3c2ed85c90b1e3d3404484d8800700447a881191e72051c7a581131e6e033407f878d0006022422a8f4d1e92163c8b140118066004479f818d06023b3c0088f3f031a0c040898f3703a6051c7a5851d02323ce408b8115019a03fc0198cd919ae274c3e188430c964abc043808900263d047a68445077618a44e282510d460dfc38a418d9e8e051c7a580ff02263cdc0c689d30f86210c92b80111e7e074c28e8069019a066c9578a110c99066e0aa8f4305ea192a0c6c0111e7e1d147a1815506a2044c79b81d3028e3d2c28e85b102323ce408b8033049a09247f081ec8023044c79b801106b208dc7a3401197e63d0c0a38f4b031a3d54318819b02263cdc0e9851d019a03fc3258011255d08de5f98f4302263cdc1aa8e588337051c7a581131e6e03fc17982f71e823d1c1ac87cd13a506365f98f4302263cdc0e981471e96147406680ff05f2192c3c681191e7200d4019808701123d047a686a1055a066c904412582d6392208cc12502323d0a092c1251eaa009c016800702970be472041198296046479f8027005a001c07180fb0d39052e0aa81251eaa046479f811302ee41bc79b81cb028e3d2c07f8007060a0bfc7a38f4106b20ebc0a588b9031a130c2bd8f510b9e172c27692ca824b046479f81131e6e1b940928f4302aa201c11b8e4906b2214c7a341258dca051c7a581191e7e18c40898f37039603fc00382f305ee3d047a381f71d220ebc1ac86d70a2a146c45b8f511e9e1f8c91e812503191b9632581191e7e1b9448ccbf31e851b960898f3702323cfc11b83551e8a0d641f28f46846f051c48c8f4a823300cc11b811902aa08ec7a1411982ee08dc08c803308e222e2188c5db0b9104660a38f4b0226009c0168033000e13142618f551ea20c0c12880e3065e046427884ed18a108de0bb81471e96044c013802d0066001c11b83010c9609241a8832f023213c427688b90986038c6288f50846f08dc7a9831102aa3d0c22b86e4862318a47a382371ea618ec3208311028e3d2c7aa8919898a22e60898f37010a072c32ac0ff019a497a188c1471e963d5426281131e6e072c0428069019a03fc01a800706a21d147a18155253a4bfc3d88f41247a210c1d7818d0af6326c9048f4d07ee24642228e131ea108de0bb81470226009c01680070cc20c44181823701c50c46837839d0caa1c3c08c41f3838a3cea0a3c1131e6e0c440f98f3f06aa3d141ac8f47028e22ce1f28f42828f051c34e485385ee37a20f9c1471c92214c18883510066191c41a8d6d1ea5051e188835102263cdc01a80210066051c8b780d7049245f48c48f3f09da14fc1aa81f28d3f3d1c34f8f429047044c79b8027005a001c4114853806a112a411ca6b01fa3d1c4fc83591e7d0c46010831122ca3922188c3111e8600d4225825d1e7e191c3dcc2771ea50c460898f3701fe00d43dc82f505ee0bcc79f8f471e8245f422585150c520c443e6ca8b0da91ee60168007115d1d1617a80331d9d11c61a8824c82971f340c583591079044e0a581131eaa0be47a183031e7e097412d89cd1c91044e3dc814b021e3ce404281130222033466c8cd70e8a3d0c17a8f3f104611c44eb8e4904ca3d4c42986391e95214e79f806b098a278497f44719046052c3a28f4305ea3cfc035810f1e721ee404280cd08e24bfc4eb86e49047043c79c814b0e8a3d0c17b8f4705e63d041d782f51e7e07dc3dc80cd01fe00d4947923d0526063434786910af648247a6474597e63cfc3a28e49006604440898cd919ae09dc1398f531e8a0dc4126864520951d160a580d70e89201e1298ca48f73043c79c81c31e751b964f08e488d3f098472c414b82963cfc0168027000e038c72080fb1e861a7612e8e488c97009c016800716ed11c6088810f098e13142608f511e963d348c8929a86eb15ec904414b829611c2066c2dd00660dd40668248846f03f407d8ec8819b03347aa869d1e9608dc1ba80ff005a001c66c8cd706a20cbc34f86290c961db4613811309e23cdc2e78f5112823d3435086e51e811a7e1ba82dd0066092a066c23706ea0b7401986bd05e20bac7a38f41019a09241258ccf0d660f5415240cd86ea0b740198249046e0bac7a086a305ca3d0c1788f470d7a1a747a58375019a030416e803319b2335c197837f0e2a13c412586290caa1a7c22b8e488d3f26546b0469d846e0dd466c8cd70d3e3d3434e87b91ea91a7601a80331046194c34e832f11651ee601682dd000e0b944578f428d3f08dc1ba82dd006611ac3dc832f0d3e3d1c1be885311723d541758f41100e1acc667824a917300d4329835709da399408c469f865e08dc1ba803519b2335c17882e91eaa3d04329869f1167309c1ab48538f720dd41be832f006a00b400386e51e820eec08c84ed22f91ee61ba82dd08e300cc124423786ea0b74019824906ea) (ReplayFast.packedGroup 6 0x94e17d82531d46095c82c425384d2094c74f42fba09e3a7412e904c85c31acc14e82d885632a641a642a7882e180a149c427096909661cc927e84a313ac2238540849708648ba424387f64822120c4a719bd003e0078f971eee0ac47c841ed984a16dc622419b83b617220c6c1db1525062e195908482ab1c6465c41498d72133a000c75325ae0002093c4e11d1904662b48d4c82271adc31240cd850a0ec203ac54d1ca901ce0938daa80771acc14e86aa804f121c5ab40118e221c0c1c2400f801e439c15a9090801f0adc159908680130fd46f040078d62333a001c009007639240018f3f05c20bb434f400380120044068800700063ac47a3400380763924066836b000619ac7a2400980e63d0c01d8e4904ba3cfc0398f43001e00ec7248a0503fa004406b803b1c92092c0398f4304ee3d4c914864100123d2a001c01101ae07f4125873b01a6034401d8e490006336466b836b06ee3d1467a82731e92009c7a1400f8022034c068803b1c92000c66c8cd7001e01d479f80cd06d60ddc1bf8f4504e609b47a18f3d03fa044c0138f48819b004401d8e4923c63cf41348de2801f00446f1800f00763924134825d019a3cf40fe8f3e819b004406b803b1c9209741248f3e801f3d1c0088de30232021479c800f06a2033479b81d10076392400180071e76489456f87c1034e062c0a4411986a2033479b81d10022039401d8e4900ce212493e87d924ae033479b81d10022039401d8e4900ce000c00380fd1e763d0c41c8ccb1e72374c69f411383fa33d2066c01101fa3d0c066811302a63d0c00880d7007639244ae8a04822700ec7248003000e055c0398f4300ea3cfc1b8811280eb2464039c0fd002301d40668075007639243dc80750076392466c8cd700223d2c32386d1089610140398cab20c222b4089c2731e8901ce01d8a051c91004601d8e4900e601d40088cab1409004601d8e4902260bec7a083011e8e004479d407382260c0c7aa82fb1e82021c1808f4705ba036c03980750c8a090c0aa8f4d040a3d241f9811882ab3d547a0808707ee046631484c502aa00ec72480670006336466b826904e63cf47a281191e9211542df84411e9e49ec0b1927d03a23cda08cc0630c360d0c67a411380e601d40aa803b1c92019c0038cd919ae349c7a6808902263d2c25e83f704ee09a41398f5302323cf47a28f551c1e48ac4ae837106ce0dcc17286290c763d1c79b871503a249f493d8441088a22d422c84550a2a3d447a78f491c121d1c928411380e6001c0718031010238bc7a940759e86001c0c68f530482044c03a8f3e82270bd432391f280eb06341208cd719b208dc08c8f55000e01d46728f4105d6044c47f8495033607dc18c82f703da3d1c25284b11e9a3d24260869107ea11f4426885125821fdc43a86d505260f2c36c42418336063466c8cd71e9604647aa84cf022608dc1208319092a131401d8e4905e63d040f684a509623d347a4869108aa11f46ea844084830fdc1f98a091e9908de267811322ed081625084ce83e70bcc76d41ed99b2335c3b1419b83363cfc314818d1ea607b459c8f550c623d2c8b386871afe23fc08986b5097507b60cd8f3f031a0c54314800702323d543188f4b115e00c4225419b8c5206347a982f51c3a389418c82d90d6e1a1a0c6c08100763924003826513f23cfa01dc03b04b105260f9819c807700ec0cd866102323d540c680fb22de00948be8e2f0291066e10281550cc204647aa818d1e6e3cec1e98f51098e07147a591650a3a008c02b91f71e9225dc1f98f3f088a18a42388a84831b057c7a2925d1e7a115c1338f428077115c7a1401181da0d440338003000e00ec7a183cd01fa0bd400386d313f200447aa403b85d2021c73f80ed06a201cc0338003000e0c2413b8269031a3d4c79e8e8703fa066c01d807d03da3d240318236807701cc001803b00863d2411bcde524ea3d3425e8f4a83371e440cd882903e70eb466a41ed88aa117c1208f4b1e9e3d443238dc48337000c00387910f2e20a43ef883d1a7e36cc79c418d9e860d440aa806700ee000c00383cd06d205b20a4c2a71e7d04962f686248233049407d8e4902323d0c7a98149081d049608c8f431ea6001c09280cc8293035c32086e0828f0fe43c14125860619048f9411999b2335c08bc0fd05f2133c08980fd2489044e26785a709a1009e17a80271e96092c314800702263d5436989e11329044e03980070c823d4c040814a804f0bd400380171ea6020445740138392382a008c031012202047a68f53097a1e0c7a54003800e00b40138035028e3d2c08c8f390006131426184bd1eaa3d447a6858f09161a0c5a2830305f23cfc7a183d30d39000e0088f510026046479c802700060f3c7a14003800603365f98f3e8027004c0018f3f028e3d2c0898f37019a052408b8f550c62284c0928f468293004c0018f3f00223d440a38f4b02263cdc07f80bf02aa3d0c41182f905e605247aa8f410f8218c41e841178026000c79f81131e6e033407f830505fe3d1c7a081d106b22a3a009c0031e7e00447a881471e96044c79b80070a2a146c7a7811702aa192c7a185db10460be417985c91eaa3d0431886d524b2004a08bc1131e6e07cc08b412585ee246208bc1131e6e000c79f811706aa3d140c68f47028e3d2c28d8f4f1166)))) (q (q (ReplayFast.packedGroup 6 0x260c4a083ed0602078c1244bf3801a31d24c1d165004648841cf8bf28c7b18f433b89830cfe2f1a31ec63d0ce6260a606cc731ab630325f9c94107d52fc6219842f0d6a49aa5f6d1dd22dd0c4e18991ba8d471a8c08e894896eb02348a98b7506e52f7e5dc877317bb27b44f34bb993da27d2390c7250e412ed62d28512975f139c2884ba799061dcc63f4b39860609221cdc09116720e6a5b6c77716d92e763b88b778eee2fe25bac7550e2a2d062788b40969f16a40dc4b4189de00e259cc4071fc92cd66208771187d0006000809487470e8c39b916c962f12e4674429b8d6617ec14d86a683a32c5c0e581c503a240aa58bcb17038607348014b179ff63fda34bc08f0d2d18560ec83b90c292c1606a84d095bb2bdc2dc8adc960316d42d98bb695bf47143a0493b8e3624ea10bc21723dd2b565ee854b18852b1652d877314ad2b0e61f8ac18ee6310a55fc1dd07d126f62628994890706dc0df85a31c19037630a89bd01ba16842418a98956b021c16f927c8ceb1a7433a4a9b92c637549374a93853a2592547c7070e22195a545cd670cbd2a16746870f1a9529762a38170948313842b4850a91ab007c46a4a25a3ae4a42509c035004a04f2508c44b24cd28261fc88b6940b060426b857f25e527864f087dc93f32b04513811d16e9278692b87c293bf465c46449d789c236324e9d233235d274629f853d0e7235fa4e6c0e90145092e18f824a830703ac0c149cb96e6289408e8abe85db05dc96d42e985da0ba4856494992920cfa104c7070dfe1c3438982088223044475f49c1833a16624dec11503451c863938721166926c644d873116bd261e095813700711f360e187cc8e930e1c3a4497b838643921e6c0430799184638d86108907120c5d349798eae3a124bbc0f724c102a62fe80a8830f07340c3483984ba20e24b1c4bd249d1ed637d87b492bb1ae49214955858641724a0c0f91821246691a8f8e919715b460748b981ce4b0a45bc5691d0122d628b922c916706a493648ad8d5e2d02443c4e1169d21d60eb91fe90ab1d4c38087090db6196c3aa918d25ae0252429c5a5164d0b260ff82c890a30404465484d8ae635f241ec3351b810c36035830c90730c244bc42358eae08d2417c71d186520a63aa8f0490470e4c56145f7865a17da403c5911c6516de5d78bbf0b6e2ee23fbc8871ab11f8e27091b32472067a0cdc58f03351f8602f91b88f9b03a44e047c383961f823e0c2b312f51ee61dd80d501ae38346bb810912c51a8617f86a11a251ed638187110e1244ca3d8c301049d115e2b38457105d1d3639a928c8e931d242a446378cde18da3a4c6b91e390d76397835c8e8b113c15f45cd81aa173231bc731087a18da374c5731a611b9608d91d08db317ac6a546d78e66360a36acb010ee62c12369c6b923e11b462d291108d9708f486446bf8d0241f2351c11d09fd1a7e62f818114b11a7634e8c890d96323a34ec6c10d8a321a33acc8d192a1afc649466b8b421ad424184210975199e39c854087370e6c9458135237d199635586a505fe1b8232ac5ab0a15193604392ce8c9701844de4645961a2e4a31dccf717a118162f58f94841f0a8c1074603863e0cfa2f0cec110a9172610c8ec112dd16fe10c86671b4a0d022ddd0ad075e42ea276c3a709b30d24383874c88e30864897445789c23534285806108620fe40ad8540870f1ac478e436587aa0cac1c341258d5e04921a1c21b1122470c5628604860b0e8c71540118022195a17dc34305f5034e1b2875d01a6115c18281e108e206ec04684d9168a1a0c55e8d0301fa23f226cc9a106ca1c6437d86f70dfe1c5c38d875d01a6115c23881bf060a07840dd808d085a13b426c86830b962af40cb8d0311fa07841f291ed1bea49942f08987162d13b64d0808d03c20c14628858f032e2af41f1839f07de47b46fa92650bc236f401b8fd089b31bdc3ae86fd0212078418285c115260eec55e88310ada150407e920486cb034c22b830503c211c40dd81bf257a046c0bb83c90d7a16c41b283e3032e0ee42e78bd3134247c439c92b1193a1c5430884d318b603f41f792d700761abc27684d90ee62f2c60b8bf10b92313a26cc11b0ee61dac3bb8c6117ba2fec26c8c2089db046c27686030b7619848e585bf175219d460e45bf8b7e13f442f88790ee2160462e460397da2f1c6098c4d0b9310444e545bb8b7616fe5ce8ba908262f7a2ddc38f0ee2046c2dd8a7f183a0e9c9258ad48b771dc408d85bb0ed62fda2ddc4fd10ca217c44588cd054e1ba43b744ed98be2f6c5fc8c81183e13662c084131a8d0d96069845708e206ec0df92bd07aa1f2c4d0873b193a1c541b284b581fa0fba252c76b18ed128e39f8c7681a711c40dd81bf257a10ec069847113fe128c35884ce890307140f344718b4616a45e9445783c22bc404681bb1c7a168c2e54441863e2ed2207c641252906760ce81a303b6164a004c4c1001110161d2834887a70e9477540c38aba21c443992270fba10fc06580c303cd0f4626185d30a2e10fc670855c879f12fc2e985ba879b117c4a292bb0d310e6608187b4870b12fc6f3437f837601640dc41bd80be016c0de43778d6627fa1b9c109033d0dc602c8e6286d3016405b4359843219dc7c643558d56488c16c43438e92098c33242fb8e92199413082551d89) (q (ReplayFast.packedGroup 6 0x11b41d48d4b025604dc66342b1856245c41128d6b069204d44c14e2b823a0d026abc6ef09f92546047808b05b10ac611286b9069a0ac43888950856308948b8834d05621c4466246558ad2138432a4c878d6e1c6491b4c698eaa48da61bcc170a9a30da622d1d319320b6a213c46d1452109c7464a99884a31124c1c42115311ba61db8c8715b902b62d481bf015a36ac374857323c2260a632c6b524ca35d25bec5a9026615cc0dc89831b8e10ac80f8c648277138c5be412d827604b46634c01a3c64a743fa420984120b525f4c6db22492d860738b6085eb17ac6ab401185ea00424d8c5af18d11c9639289b08f83039c3e04add876e300239ac2471cd907be3a981ee8877076421d402b8eb600aa1dbc5ef17d10de61db8adc82230de408844578e6a115a1acc39706b12e8e0458ba296c301245b04d49839e4a12428c03f10a10f3e0e483ce9a8303c46a44a478d66291a00dc0890035302e3578c0a97fb40bc5fe4a69a33229a2310c6b50c411f2e38287ca8163009405880612035300e2468d408ab71cfc2ad4bb78ee2300c5db854d1759300e2a98559180538962d48cbb021206ea6dcc2cb1b71385e0b98e111d7d384e62084db18bd35b635a8d6c9c2305d4083817296270c745894a8f8e261c1c3d18a8e985f0bbc0fb86910c9921ae192886b1dd50e7637f839c83db07b42da8c2e9c1f135c71a4e098c2a07646c5834a9bdb0f643fa4de98dde182255dc7711575379e2e086d09aef35dc16a4de59a8235a26f1c6b91275275e2f5873909c2159444389d70846205a6f0c77116b91a7e34f8b989bbf15a427085ab083e04664c381189bbb15b466a4ddb813a04740014dd78e7e381a5ddc0e107b22eea6eac9191bbd2d263b88779169130360b483e897cf108c5f342458bd6020433090eb0c3e3f441228c0c97d310845ff482f80b6017c0df451189c21c6404085eb0bee2fa44178511181b108c60645118bd61984834861f1d2e14426e9c42517fd37160bb8ef29b831cfc7014dbd94f2329a5a0cb410b2536ce1918139241919ee33d867f1bd936963b0839f07de364e1f48a6b0bbd19b63368c8a9afb035418c4d7985ea2c42698c5eb0e760204330862120d21d6421584231fb634c2288c7190102198430f87590ec21442606c5eb085634c22adc55b1819280627383e1930e28021c1c7190ea617b45f4414f829e0f841c14d779cd20b5a69fc73d09c234fa313c0810cc2189c310842b198d080638882010c4135b6040866121d61094282861f0be2261a6b0c569024d355e2f78a109a9b16743b14d47806e00941174c7b8cee19b463d437d82e20df40b94d4189c6167c4e081090b3134fe38d87150eb6143269ac71b0eaa138c38a4d3392d22462698c71b09ce30b2289c2f105ca43e21efc3df07c2038a213c5ab09ca139c4c384270a25349e4438d269a57221c2b28d278862275a288c7e10a21344e0f080e28aff15fc97940118e760bdc17c80109a071ddc8fe4d0187ba038a4a4c4d5023a252427d486b91760d22275c4eb10d533d63fd8bfc99cb135c37a92f299c715944eb4bb18b6e16d42dc8bb099c302cc2d781ba99b31dd45e04c738b4e31ca591cdf11645335671e8cd51b35335e97984db0aff06042bf4a8b831e32e23e5c70f0e262a2a1b0c5ad0dd204cc2b985df0f9606e200ec01d06c12ebe00e8bae8d2f007434b4b75803a2dd25a0c01d16810e6e00e839a902f007440b47e1803a1f824c3c01d130d335600e8d788563007415845f5803a17d2435c01d10d5333e00e8d269997007467a414b803a052a5d1c01d17452b2e00e8aca985b00746164cc7803a34ca5fec01d17f932e600e91ec995f00749454cab803a414a0c9c01d032532a600e8de48ff700743fd4be7803a2f9a54cc01d15312d1600e8b44950300745404a71803a29c2652c01d2041300600e8c00993b00746724c9b803a3772426c01d10992bc600e8af094d700745354c8f803a390245dc01d1175321e00e916081c700740714039803a00e2273c01d09cd31ce35c892898d31b4c1c380a898b70bac4244c118eee30422ffcf190bfd313e38e83231acd31362d79282988f43b45e044f3806613ca60cc181013a06ca5e4c29d1f4200ea477c42b2402144205ec0bd2326016c09246519a8223bc38785a1090e009c3288596841b2eac1068bc888ef007423b441f883e195221dc3bb2439106e1f9841a847f089435b8c1883d31ad40f441ef8d6207a62d38928817f1acc353406f83de02fc0f4401da45e00741c7806f087501c604e82be80df15dc657401d80de08fc3b8801c80df0eac038806f245e15dc0b94c458b3e355a61dc57b031130ce12d8eb8984f09a476b4c2585460f12608c77917812b9e2a186a68cb70e9409c8d5515ce3db48df8d930ad204441f787e502d90e7638887070e1a1c4c32d90f307392b9e09c8d930e2614342d58a0109952b7617e82088a0b1ad421285ab0a09260e2d68512902f1c643ab90051a550d8638d8aeb0a061f82180c81706c10a2e2f881fd0c41091e3b88c68835b0a2c0d681af03523d620c3c1ab030d078e4c181e3048e0c0407c831922de007c6084adb95b62b745734c138d4a43d2608c06f23da303e1ee83e8878f054c0b8430186020df602991648603078c180837d130605c407d83c722f90c064c183ec83c7) (ReplayFast.packedGroup 6 0x1d2c87e907d0e060e9c2038ba91bea1acc5734407874e0fba1cdc3a507de0e9400887531bea101c20c868d0d1628fc110839b157d106638f86d71825101e6fa83a500221d4c203868d0d1628fc110822507362ea2203cdf5074a00443a9871d0e3e1d0c1a58c13068a17cc3408715132617cc35984191176101c3554809906a285c1f547818f023c4c761825d211d1e0685a8c2720fd0d2e1d2834b07d110ce75f8808856b186c2194259a0f23df415a90ac8447314c111825b04c23bd2111ced704e642d2104c3a5175900461d280111bfa0964008c01104120e946dd8abe802300444f1420984460e943f4927f1752088c40e8405064e1c44383870d074a1fa438e82090f0120761118405064e0e9493f8b688f031a340088a488447004411189e288671e04219422392520e944358bbb00221c7430d86870d1a10b42198577006e00d4117822312ba068c40e8323068a2f5a40ec43307f615dc3998a45103a162444f89a30f8921ae00889e310d624a61d2857720fa1d2c3838bbf1b4d21ae1d2892910d618641d28d4318020fba435ca2b0d1a1a1c399886b0aee0e9458b91b5064a2efa58bc3a50d1a1a1c3998993975221ae1d291bb06464a5c0ae838884471ccc11183a50e3a1d5c8da892b064a04a4606886b0bea1c541f783d909de1fcc4c94a2b844a28ac3464a87990a478c1f34a2b8aee38ca104c1130d6e08243b144b9a3322a1a104d0f500ba12e458b8a2b16fe035c1044bad84b237f2008c011074a37f40088259874a358a008c011074a09647024b699ad607a61d283ee80230e9412c8349069e04d43f48b69002240045d683ef0e1a1c440f44bad874a2da439f8be4925335f41f7425984b20894158c3a51a710966008867b2002124c1d2871d04b205cc0ba834500be2eb41f78f6d1c120bdc1c08a45162238241d283ef0cf64004249821118e60b3462789290b3a2edc60482b0975b0964008867b20021cfc2a88f2f074a448c521827322110aee24a84ca84b300441d283ef1eda0bdc58883a50e7e15e41f7867b20020962158c67b0ee22eb2008c2bb071e00441a7813517da0aec00882b1071e38165b48349064e0fbc6b5c83505f5004615882bb071e004411f8d399ad60fba008cd390c7a0ac415d838f1ac600441f78e1d0cea1b6c87182611e6921763ee8e26840f0b04809401185760e3c1f782b11a7218f415d838f002232141038f6d1c120bdc1a5805f04b208bc18c803704063734781425989261c747024207871e2f92008c63d09260e3c008873b040e36c45218f6d04b205cc36f885d189e196212cc49306461c7412c873b237605741c481a51c0b0b344784be58af22afa158c2bb071e0ac45f28dfd869e014c5f642b185760e3c69c868d17ca36a20f4c1e905622ea26d4cb691c120d24386857907de07a447f4be597ca34e46be4abf82e62afc6854d7d8d1a08946b5cb1105ee3db25dfcc0d07de0bdc2658b0501fa36a418c899312ba0dca5d8c27304da098483b4b0191fe0fba2dbcbb10b6e2c045e24bad975a2f2c5d0912f177d34e615d84d9199b0e3c70b434b869604440b64c138d0e08945f44c018d0e089438f8be985ee2c425f2c2bb13ef0e3c1f7431b93ee0c6a5ecc91907cd2eee0308063069d18b62ec8fe887ff18b400283fe963f1dcc5fd4ac1987e31742dc8c9492b3109426548b18d6a24ea331c77316bd10be3b98b1e863734e45ed42bb9c6613644588b231eda0e941f782f70dbe136418d842f05763c842a5899b188628ec3608d7d1c0a04a409a81e91456331c5f28f9f0562027454442bb874a0fbc7b684d9063610bc17b86df061237f45f4912503d217ac3608f2114b6310c6be811b026a0ac415d442f9c06198c2a58ac086373db41d283ef05ee1b7c26c8a57187e307464a8d7d09aa152c394811b025204d46fe8be909f6219442f888b089e4aac18d842f18fd22c671984d9164638cc458854709b2256433185eb254a151c26c8f6d074a0fbc1848d7d023604d40b387a903d23c8415882bb15810ac651583a51ad61adc11282b1131a1fa450a82d88577135427d8865089e0aec3f482110ee62fec0388aaa857713ec432844f0ee62fec5558c29013a0aea331ce031776198c7804bbb89aa2b024acc3a50cea1b6c33e868b225122c62a384d91eda0e941f78bd914ae279c61f8c1d1afa135408d8129026a059c27d87a910ca217c445844f112a4aac64a8729199a0c6c63f842f21e2052a217c9e70bea0e941f78f6d192a0bdc18482b1154e22c45ad842f019a2e5c3f48bbb115d22c693f906304220ae45cb442f954e0e945ad80cd172e0c943f488b11776300473886590c3224a2158c3a51ad61adc11282b1062e055421783fb162e26343f48c12863710547208959063608442024ccd987e32543948bd90cea1b6c6448f09199a10f42308e3489b30e941f790ed0aee13643f28e089c8317948fc4e35a22e21fc8904e33874a385e52183ee97d319d45f44e09874a385c7b64d7d9dd60d3c7048ae90ecd29262bb8a489ab7105488d8bd497af2c1492e815702d927c64f88bd697530fbc1f48da905ee35f22adcd5b0ab62ea2643c755190d2ebe6638a81120928a61d4846d084a16ac35a8f692036016c5d78a2911d902b609980ac8277138c09d83fb0b3138be6e785f518592df68d98b7c9307))) (q (ReplayFast.packedGroup 6 0x17fc2ac8a7685532c945678be3174215641544a39882e3aa2518cafb169a2a8460b82a90ab22f2a506ca0d013a2b3a515c84d1ee20fba513c13319aa289c5cf4a298eee3202513c0f302ca32ea4f8c5591c05095e6d18dc304ae33424edcca916810ab602c82ac93af15cc6c6412d8e1e04b467349d59326256a4dcc42b08462eba4d1cde51ad236241fd8c028b5b16b47ef495b8ee21cfc4ad49938e7e25761cb8c70878f054c1e3856d170a05ca09dc8ff0275256e3bb8c711c0621dc52c493f8ae61b446f285ce927713842b4873d02a644520f5c16703d51fde8eb816c827723f409d43c78ada0f1a322c7710ef230442a98c348ab7327c39f868a82770044121813b0c8915365258be682771cfc09d854d16fa31da2a6c54d0d6e04ec67d84ce8a9b128c2a6813b1276199c33d91db1ec20aa4405854710f2366c3b887770b62256a2a6c6670cf615343fb855b05511fde49f854d8cce19ec8ed82a90a8e1dc43bb8c1f0a9a1fda4adcbf9183e32447078c5e927704ec477c4a3046b1abc3a9871903f104ee477813b002208d2477c395027521de08e91c71a9e1d023a2c55910ed04ee3bb8de102761d146e048578b3a15b44ea474580221ddc2ab8777137219ec3939293102a23143a287408fef16744ea8c408e8b15646f846f5823a1bd49494667802232b2322c77110ad0e4e3bb873f1c062c8c638855907250c6e3a2881085531c9c7b78f608277128c2d2871902761adc0aa84eb0e161d4c3848d9d11de044c04a82d5188a47a494e82fd19d225a40bf424f8022090e1ca8235872e2aea09dc8ff0eee004438c873f0636093c2b986d12572133c06880d701f621345cf815b195a04ec671864509c2199c12189d7081a108c1f087f7046a0f8c154877123b6278c5ce895b16ba2d0c62f413b8ae61b44267813b1b12314209dc67b0eee169461e86d1099e03ec5cf831b25721c6421185cf180604ec8f883eb0c2e0eec3b8800f15511fde3b88a27162a29b45b7838d16d63d82127c73f0d16133c06b80fb049e026218dc7770e7e2a540928c9f06361b442b991d7173e140c34584cf109a056c3fb8de70f021dc459189298aa631023fbc7f70cce31421c9c771072629645ae88bf023a332245dc11d1439227e206838c87271dc43a08b5d07262c221aac29d06a921ae523805d05c1156e3bb855a903b121c33245418e7a1c542a0836d01291fde31f918f0fa50ab616a836901ae0ab23fac32508091fa60e987f68e971ddc5cc474381ee0b4a29fc5691aa504d63f98d510a7d04a609481350071120e2108c64865319cc5fb405b9b2e04c41d28d5506520fbc1f4848300b636e2399c77b165108fe345823e876b0ed4682871f84fe1ba62358a3e8dcf135c26a8a388d531ddc5b94681953228a2126c6af049a0c6c145420d89da08320f6c1ed17ed0a9e26b82a68ca33e4c72e825d1f0d143686f8f3104ba442a23bc81b08ed0ac635882b088ef11dc69a42a7882e3594153434d8ec21434389834c8c5b1c743ab88f08bb312c435d42258c5a1764112462da2563c2c22c912c8beb301468545d988be114478641eb81e606fa0f4c1eb03d10b5651882d489db13b42ec8c14845f1ac45ab822f0d491766208841517dd13b6209841517c111ce3a9847289d71d546a642b18ea624ea155c0350b3e12244e042259e22115489841ed882e30720f5c1ed18aa16cc61c41e983da31aa008c3a5175a07a41d280111bba38ca0f4c3a5002238cc87d82b10e1a0d2411283a505621c341a487550ea61d5c71981e905561be45ec879503d646346bc896883d7037c2a28a750ba21eb403687530efa0fa41d380e903564b5c0f587c70fb2131462d42b1874a0fbc71982b118e623fa26cc56519c60fe46934225844a0e6e346839a8833121451f44078e7217d432f43a78386071436792630ed10e6e31e8492869f30242ec8cb10c590d2e68d84eb0071004600883a50696358c1a74011826200421a5c01102620d2a008c65b00210c6e94e840f12c90bfe3b88bf8854b198c5ad420985ee0c620f4cae907dd069618d89f0833f16ac25d40118412004208bd1271e6609848704011833e49fc1d28405064e2da40cf80110d1a0e946d44011833e355409a8405064e0ca438383a500221d2c2768c0d022e1a1c0928ca913421f4a08bc19f1aaa13b4606840705ee0e9420287070e960c9c38887e90022045c3f3863f0d4a1ab435982a4822f067c6aa84ed181a101c202832724fe285c383871100221d4c38e81170cbd067e0f482ff034a0e947758129033e24ac37488fe85ff06944958011074a3bac02f812908ee0c944ed8ded078a0dcc0138b0084531b84353419f874a00443a981a5033e0884114860f05fe1a2c4958caf074e0e6c55f43a79dd60c9438e8fe50e762dd4735439b8e3a00440cf82ff0ea61864478857885ff067c340871f1826101a0cfc1a5064a00443a9871d0d1a1a1c1d385f30e663bac4ed871515d61fd46f683c50dce067c32884d9099508be17f82a4834b0e941f784191c220e6c0088df5034a2a542f686af0dd220720d2cdf502ea017c708886b157e0694117802f006e17ec3a1889f1df61b84354489f8d623694265486b862e1d4c38e8236903b35bc51f4419873610642bc801103de2c02354c6a70d52024423b47438e763f4220cc011074e) (q (ReplayFast.packedGroup 6 0x99613286411e4e097c769464184ee097486b4265a20a3bc413290b286cf0c0c1b7876d0c820d9c1ce473780da022425e927c84cf099c452405d80c6017487a462b8eae18ac41e434f88960d3a371c6b1103914d674585ce894b1c64252452f8a6a14bc8bf43498c7e1132075c0eb156903764d480dd0691130e91f92270a3a130c3c788de8d7f2f1c3b98bca8d3b359c1a7459ba0e241d422a8eae894b1ad48aa4389884a35d2173c8f7158906b685f84c32189036603582e6805b00444a381ad01b21b8c71e84a5152a1afc1c480db0dbe00b400f813d0116023448d89dd13ce23cc4fa898f0d82166a252c0d108da133a06cc38f01b212b425240d9928e023473581ad152a036404886e321da38f449f89930d391b8e4d28946835b251c0d68917072e272439b8beb136a1dec4e3469d805a007c09e80db0dc6022c046891b13ea263c34e859b11e5206e06c881b127511261e4809485cf07dc173864c876f1c642244073876e01cc4c34947871e251c4fc4987a15e00e41138adc928f0fa41f783dd197115962d285731402139c211850a826716a40998425164d049e2b28126925f2c7c5fb491f872e2622114c5ed0451141628285f11ba514161db89870a09183603180388a23183409644498b5e11221e3c25b221906b6008891f0f7217f41c783c7011a007c016808b12360d8c10c8e6b128e24bc71e88f3035a046c09e860310361b4440589ab0a2216c443c81812346266a497c91f078e1ee481e43c78f72247c1e38ca116150f1e497891f0f7217f41c7884d07de380c10c863d16460f1c6ad8ac293f30e3c1f78be907d124be63b891fa1da004418283a320fa198448f8deb13f21dcc5e28af7125e30d24fccc3115e62f04497c2191ab5247e83e86611bd61dec3ba8b0917b608646ad877b1881099e1338bb118663ad2133c26704aa09b476548ed97361dcc5cb48e1970e1dcc5c448bb8fce33bc25d45f98bf228420cfc8ed033d0e263b88388907b0cac71747b98022264a393c08f01160b5a242c153125e4a421b0c4850071090e0978038826305a46d5405b872602bc02d85fd072602bc09883a5177a17fc6d58b90815f19ec12180ae85fb48541f440af85fa1c6c1c980af094626c41b047258e8a1f8233bc7011a1917fe097921285fb1cfc63b8393015e1cfc2fe85ff0cee16bc05981bb03b638f4565919507d60bf45a246779b56366c0b3868d07360ecc0b48e008bff1cfc2ff89f11be117fe65685ff117e0d0c8ed45ff8ee21d04393872514c902be39f8c77195a17f403a8677072602bc3b885fe815f1acc2d4882f046207fc05784ce8e8b00dc6bd46e5a5e61b94978449d893a32aa33bc22d00e912761518bfc872719dc00883930d1e1dc42ff8cac87271cfc4f1839305621272392c21b11c10e4e3bb8b03072502ae14e8d2101561fea24ec5fd09391bb63ea81b2893b00445ce867b04861dc41278cad093a08443bc8b491da220444458a970c151276127849d045a0aa42ff46eb863e2c4a2ffc7770e7e2d7475b89e2893b093c108849c841f0cc410742ad855a43d22fdc41709f9148e1cb8e788a2315cc5128ce2849f01d4127927f132512b60a9856d06f910ee1cb83951565107e07d84ce849f093c03a4389872e247a02dd11900b5083e2fd820e8557138c15540dd864a03721acc5150e490b86272841e830b1d543a9918d012a2f4c3ad81e10b9e149c3ab82f707ca364c040870d030a1c041f18389003e45cc24990fb0c8e1a2a162c7390a21037604680dc84af1ee421d40ad8ab221da03ac67b094601d409d82c5015a095c514877105c2199a12bca2904ae1dc4333873f0eee278c75b84ac858b199c3b8807504ae28a41ac82c50e7e08643a5831f22ea278a162c5a50e3647c439f877713c63adc5ae8db107aa0b1494043599452095c3b8866706b2086424ec73f093a380a1acca3517c62fd408e85e506b1127619a84170c16226440a8ed10e8a22ec1a04257894628a43b8866700ea0aa412b82e18e962e7439f82190882105c701425780ea095c71e86330dfe17fa12bd06502761cfc2918a4705c20c54011802500a2092434685230d66095c17d84eb093917fe3598cfb0a460b845d185fe85531c6c15445ff853a2a2c1e1449d89160f945e442a98ea61acc6c840758e7e31dc154927f144e1dc403a839f145501d633d8075107a12745f185ff11322054974906516dd17fe747860a893b01d441e867b093a375c3bc8417088241945c4449d893a01d441e867b13f20d0c45f85ff1132205419c86ed0dd61d024fcc67b1506105c220906514d9127603a867b093a2f8c51a88770ab22e8224ec67b107a12743a28811111617fa3a2d2e9068241944fc45ff9472453a24eca83140e105c08e909e80eb19ec56c8a61159e085c20b8779229e2bdc44b885b10ce01d4572849d0bfe1bae2a3839f19a917fe20b86eb0bfd127633d8ad9159e1de457b841714c2283424e846b17262bbc3a2912e944f1dc409d82a924fe2a8457d82150cf61cfc1cf868d212d0aa633d84a3002204ec3b882a91452476c2b98a27042e1cfc34688ff1be24244518830f17f128c6209865d1462027450e4a318c16197444c8a0d102a44da514c771027628a2154c0110ee204ec5188217148a04ec39f842d055228e4346909c948b299453d8a830e4e) (ReplayFast.packedGroup 6 0x19c07b8f7d0106039497f929901f63b3407b8f7d20b603f485880d11072099c30d8063026200d4203856f0d1104c6218864b092a229c7ec40df81fa42c417280fb01ee3df4041905b01a236b46d783f919de462428a80df121214b429290c52022131c46c826701fe45fc30640df99de0fe48c480fd21620b9407d80f71efa020c82d8dad1b5e037c5c690110262130486084a122c6170426541318a2a0fe406888d904ce03fc297860c81bf03ec766905b2186145407e90b105ca019c07b8f7d0106039406a90c50ba6131c0e48a632432069c0d5857b026a40ea06cc28b167102be6928d230ec5029601680af087501ce2a59246801b1c2466286b7001a3a5430f84b300e645bc64c80d702fe0b5a039c4a1002f025469991e3245600b43d4400d8eb61d543a9875700561254157800d138a005c10f82c10c360b1c5978a15194633b4235918d24ba1fc493c87ab14ea1e9c37c87c7098a01242de8182802f1d5c3a9800d138a1c3438487010e161adc1c58c4509660b6c2508968801b1c24662802b0d6e003416c84b31b9500363ad87550e121c043a9802b0d6e186c78d8017001a0b5c651846f231a03f492e87c70f5a038c8ef8a750f2a0bdc3c3865f0d9218c41d78b8e801b00ac1578ae92416497404a8a750f2a1e9c3be87bd2422070c07887c7001a1a4426080d90f0d005e35b875b0c363c6c01580df0a8a1d543a9849501c203540e08017006a406c63a920915d207845b1925d24221eac3ca87a70efa1da43e287bd0f8e2fcc366800901e201a498e85d4802f1adc3ad861b1e36087c01582af0c8201cc57481c101aa0384384870b2416497420580950f7a1e543d3877d0872005c0f08b63242206840788e31050230bc3c340738c361d6c01584950d6e0b5c651846f08d649743e386f90fe21eac53a879500da131402482eb118e1df2015c02b0dae36ac67081090c82497405985af0d6e1c6403983ab13fe17fc5ec4073816600ac36b8dab19c20424320866b044e087c36780730c36497430787190d6e2e0c53e840119c2201c6d581090b5e02cc0d38495055e1a2c31485ff232a084c37481f9046e2c1434180e51aba095c1de862b07da0d2c0ab929d0262154473e86510a1a020c05285130f361c0c2db84c7044a166c38fc1c710911c0e89f8f2d137a44e2374c7571b3247322ffc317197208dc0ec88d100d500ae36b85af0e3202cc35b8dab19c204242ff8cc70c4a00ac3b1407380e61b5e0688e3d09a11b3e2d7871908e51b2e8db880b10f24aac682871f1a311b0e77d8d768c9b135c89a431b861e3d8410a831a893318244338d56890709fc3748584854b00b4152442f99121dcc64643e78942458c10284cb141e10b49548ff91b0d0e9e0768a6287171c6431287590e290e1630d842c861b0e5c557430387220e5457142ef8b1e122a12fc3f5092e0e1444480a0810f021c587425b96b602bc5a541f7998e2ffa0e6c57d1a91061e417822a80ff01fc361821914bd05ee99383ea80ff1b0c54f406b806e01ac03f8a17106a0f9a03fc02522ca01ac3d4830d0eaa1c243808753006a00dc3c3818702f625a403f918d19521fc432f87ab04c6114407e84d109261efc2bb868a82f700948b2806b0f5205ec3c341878eaa1d4c96b90f11b9a02543d782f902f7096c3d3406b804a45943aa87530eae00d401b806b25ae28548788dcd0d9202543ca91cd0f5e1b3c17c87a71e461be40c3877c80d705ec186802522ca1d5438487010ea600d401b806b12d201fc8c68ca90fe2197c3d58453039901ae012916502f61e1c3e382ef00d60c343a98757006e1e9c12f80950f7a2cbc26080110f2a25e43be92a103ee1a448ea83a7055e193212fc7870eaa1c243808753004a00d401b846b231a32a43f8865f0f56097c0e6c45109260e2c3df417b804a45943aa8753006a00dc9568835142e09243ca87a702f61b2404a80e106064a9c2358ca9239a337c3e387f10f561b3c24a806d098a3c8c0e68fd50df10c360129165006e20243aa8753061a4b5c8788dcd012a36d43d7430d8f0e1d5438487010ea61d5c01a80370f8e0694314865f0872111c20087f1012a25a45978e0d1d7e1e9c3ca8d070619106639f848302750e863e986d486bb00441ae8499004d0d760138391005a10ba1aaca1f25e502ae2f68cc5053a106465280aa804f2c8c5ed8cd9004e15dc1d586d70d0e1d42089c3a120c5009e5ed888d06aa2f6c58d802716ca0eac0088ac71fc62f3c3658d830e060d7440c91c31da241246158211023629cc0ba86b702251b2e3658bda86ab0d5458d40279636009c1aac01107222b1a013c02706120eac1f7402786aa2c6c0088ac7004e29cc1d58fe3179e085411e9089196a41e2365c57719b10d563b583ab17b61dd45e0857707de1f9455f402787562c6c7f18bcf004e2a1c46f823d06aa150c85843558ed62c6c1d588a511e64322013c6b716360eac94f8bcf11be009c36d90f7196a1b2a013c6b70bda210414e812506aa009c43548f3847a2f3a46fc6bd15260692180c31d047a0c047b0488d8eea311a1aec3cb06b9044e6228112907b0c3c41e47ff84322b4c3ff880f111a3f74378896e8c43188409d48a58d6e34ec6778d42907b08540be481d9c9e43fc729476d805a1db23c7d16b1be51db658e839115911906113821f0071))))) (q (q (q (ReplayFast.packedGroup 6 0x69c2e8801d1b5a36bc0828ecd008603b40f387dd256e01f422f90c3099e12dc478410581423df40da903b034e044400e81672186056480884cf020a17446d68daf094e12dc860916b218a15f428c84bf1a910b1e00e84ce858302847be801d0966133a145d1d71d99099e3ce88f08143416c1458ecd04ce42f40888dad1b5e0284861850711e212c421686170c3a0bea050c1a7003a133c01e80e71b5a36bc24a84b1014245ac3d090c50fbe2512145c267034a42f2133c26701d2416a133c11104ce404402481a70ba2007482d84810fb64a6414180a084cf0a2c13342b5a07604442e8845f11721e5c3ef82b38f9a416a145c1110a8e3352140c8b901ce2d62133c15d218508de16e80e2844b0da47be4223868a2f42109c68d0c7a431a0e0c47b0263125426640dd9d9a12cc7be84a1218204c422d90c7097a0fdc06e84450c521a2a06ececd01ce00f424a806110764a6434a80a1055e069c0d582b501ba40ea0d2c061003a45ba0cdc1a50db643220bfc0111191050628a917c826b1164098c2391171044600e84d0821f0d8c39240eb92f640ea072c1ab0af60dcc81d40df835640ea064c1af16a247d2051c161202100760728dad1b5e03f407b80fb21623df482d8ecd010600f403380df21920074134807d20f2032406588390446028c85f91830262186c16492990d1a42b41f382df218212f497f40a381be432407e90b101f63b3407b8f7d003a20e401e80e500fa032c11183490c7e15bc345401d81be432407d8ecd20b603dc7be80fd2162039406b80d11b5a36bc3c88793256e20cc94c801d0192032c86181c11fb2043c86280a301d642f423090c70c7e1e0c6bf86dd07e243043478497097e11f2075c50722ce0fe4677814700c2193c3248bf10a4a0442051cecd00ce00f404190bf230606b422d850700c2350407590c7217642b405190791246050424a81a70356465c6fd903a81470e1430d849512960abc051410f9d9a032c861803d0bb6043c85f918308b6018486384cb092a248c0519079055e0acc30d894b2159043e06590c31212149c85e834908c2431a065c45f08c6116485e90c7028e42fa064c1c9038a066c86290112186117c22c8225217900763c992990f22489c3f780df219203ec76680f71efa00f482d80fd216203946d68daf026a084c06480cb0392071c0e181c5218a42ec81d901101a6329c603810f24d20eb4856817f2182374424b9079217a0074112cb8d217d084e07e90b101ee3df407d8ecd01be43243c99299042608dc3cb87df20b6125411284ca84af048481d42379202248c15782b320f21a848564213a18208dc10990be846f1e4491380df219203ec766806701ee3df4041905b01fa42c425e92c91a8218a44d090ba842743043c9929901be432407d8ecd01ee3df407e8213216108962e88e26842720e40a390bd0426009a09ad05b01ee3df4072819b03823f6409a8257218208dc112425781ca03f407b8f7d20b603ec06f90c9033607047ec813508021e0c3174237a0b6066c07280fd216203dc7be80fb1d9a07047ec87970fbe1e4403380d500260b8c16f90bb215a07940d381ab207604246fc41c18f2e1f7c422419b8392071c0e290c5217640442948920826b42fc3cb87df0f2248fc06f90c901f63b34033905b01ee3df407e90b101ca04d425e81ad2182176c0cd85150a5240443e186832075066e2ed819b25f640ea09ac791244e4adc0418d4101d642ec85681350a2a248486281a1898605748084135887e2a3493783f1217a4304250925481bf03ec76680f71efa00f407280df0342460c03e81a1217e13140e090c501fa42c417280fb1d9a019c07b8f7d0106416c0728791026a21240e1903a8343068486181c1044b43142ed85270b99084e1878cc2838303f485882e501f63b3403380f71efa020c82d80e5098e072442487d90382080e4228fd88383416c0e480f71efa020c07d8ecd098e03f485882e50342430c06f90bd00ce257c95b8277218e07048c1826701a236b46d7805f02ba404410985150a4a14ac46c917f01fe00e420082031701084e6d68daf22fa11343f384030c72080e8608345197e0abc8ea41c191723b320d0c0df217a03f485882e501f63b3403380f71efa00f4041905b01ca117c34c87910342431426381c91091068607280fb01ee3df482d80df217a3b3401e845f0d321e5c3ef8135144640ea0c1c1c303c904d63c992990f22037c85e80fd21620b9407d8ecd00ce03dc7be803d0106416c07281351a82212485d81c52022043c0bf84972182163c9348875034e1f041dd90ac82ff028c05082b3034e37ec856413581aa035c06884c5098242fc86088310b1e2d148c5411195d61f8206fc0fd21620b9407d8ecd00ce03dc7be803d0106416c0728dad1b5e037c85f84c5026a430c22c86990f22489c6a08849217607240e181c5218a40ec8088267003b03ec0ba810f01a2007428a85390a6210fc1f887e0803b043c07d80d501a22954088838119960ff4101917f003a1634279413581be42fc26280fd21620b9407d8ecd00ce03dc7be808320b6039409a817f25fe4a64133813180c600f441c861b0262351c15780a311f612547ec8507070905fe82d81c9218a176c2e64135a0b604d40e481c5218a14a4808413581be42fc26280fd21620b9435e80fb1d9a) (q (ReplayFast.packedGroup 6 0x30c81d8103135a1edc05181df01b9041607f8f7d003a36b470d84a9155a401a061c0ff1efa129c06181a712a60572061c19b0b2236bc6d6801d01fe3df40c190c5094e430c061819112a62be482d8ecd079a42f2061c19b0b1601246b48daf003a03fc7be84a721863f6466780c3016e30f457c8e69004a42f4127848d09ee0ddc51b40c3833636bc6d6801d01fe3df40c190c5094e430c048819520b60724061848d02ba1a3c16e805101e600e4157829703e20a6c856828d11260412061c5d300923f641f883fb080242f485f84f708a2145c061419b9b5e36b400e80ff1efa060c86284a7218601247ec9223231e122c85e90bf07e2416c27b845107a1060e253858f03b60bbc120802501721acc8b585ca81ff430c0248fd90126011482d80e9035e060c86280ff2076163c8b190bd09ee066c80889fd0ba21a0a0cdd26919761a0a07fd05b030643140248fd9035e430c08181c301ba077c05187b7135a03fc85e87db22c648f461d40a38fba028a0c1c0491fb20114861801d01d207240d785d3050629420bfc0ed01d23b340b3d1d31ef903ae0248fd903ae03ac82d415d809205d20a7c23900f9050e1579079056e42c4049825905e6007418c414187f61e2c8c7413580923f6428a852d0aaa4042098c01d040904860e280491fb203a400e91f501921eec2e892990262229a085c0491fb2129c0848f7d0f3e1e8494c808301d2495c3ef81212076042c0b087e7202214548fa412181d201247ec81af0305042e0248fd90216076c2c783110a2a14a4086d1f52021042e85f806d00923f6400e90c5035a072403092ff1ab20b7480881d7199d03fe0248fd90352040c86180ff135a3b3402bc057217904260248fd9092a129c4538f7c8147007466780491fb21f2423c80a32162327417b85ba8147070c051410585f2028c858405787f6015c46140ff80923f6406e80ed128a0e6486290bd171a458c85f857b08b225ea073c57b22c503760248a5c814703c40f240a1916a433c4d640618a2e147405190c28093012485f80dd00c204446d68daf0142039c2d28ce30a161c143898d6681cf039c808810701ba42f403090c302b23b3422f80fe8143012485f80e72022041c06e90bd00c2430c08885d11b5a36bc3cb884b020a45f48c485150a660564766845f0ac2028486380810fc20bea050c0dd00c2028407390110222012485f917d19c614cc29b81071b5a36bc4608223049e169c2ef4105809242fc06e8061014204442018d8d0022284a07fc0a1022200746d788b91efa3ec407f836881cf018409f801d167605ca072c0430d31012606e90bd00c2430c05081110ba2114402484f50b4a142c08680e52022146c9688871244e48fc261926f0f86431412b90c081cb044402480dd00c2362427a90bd2186114405085d1003a354482d903b02b23b3402180ed00fa1e4c3cb88370fbe106c3e68495044901260508111003a36bc02480e51efa3ec40739011020e03fe63988da81cf018486180dd217a114428d8bb300c204fc024801d014203947be8fb10d7210e40888dad1b5e45ac29e40e580c2430c06e90bd08a210e405081110ba20394808851b176614f42e085c506e6416c085903a81cb012408880dd0126169c03090c3217a11440ac81051d9a430425d80e7097a1ac44ca86290335012603090c301ba42f422880a1003a0da47be80ff2182125c024901102b23b345b088b9026a1e4428b8833218a258c82d81df01c9012607f90c1097a007405083691efa037485e849700920fcc03090c308a204442e8851b151a2a6c41d883f0af620dc8c2884b083a1f0c2b0903b072604241b9814f034503fe00e80a106d23df421c8061218604442e881052022146c07f81ad20b6042c76f903a821727843e6410580c2430c06e90bd08a202840ac8ecd11721e4491388b5218a49a415a40ff803a02841b48f7d00c2430c06e90bd08a204442e8851b151a20fc421884b0f32158445c824f24ba3b3206ec0612186028408885d1003a037485f806d15f23df404180ff218212f408281a51d9a22e407381350f221e5c28a85170a361f7c862901103be416c2fa87cd207602346c580e307be0b7438f90ba820b037485f80612186116414540ff81ba42fc03090c323ae3b3422c91d71d9a0fec25080a115f23df406e90bf11721e5c3ef884b01fe13d48d340ff80c2430c05081110ba24b442ae90110a2e041c8628121056640ea06ec0dd00c202840888cef21f605fc28182c71d1a084a06ec0a101ba037e57c8f7c81bb0fe40839011021240ec0e580ff022217440a0814324ae1f741594061814204446d68daf01ba037c08290bd00c2141c1fc817f119e469c08585a70d6a22ec22585eb1a35041608881671d9a037c7be85d10bb6416c86281c9020a430471380e7007a057481d808d092e0724033801d1b5a36bc3ed87d92532382c4e682dd0616038c1bd90b082bb06ac12f4105822203742b687e681bf007408880a11b5a36bc7d883690d7223c206ed0bf022202840b38ecd0bba176c82d90c5020a42f40308af90a0e3df40ae856d0aee404428e8bb301ba116c8d3842d232e277c4c690c70062185c4ed83850c5a093c0d180df14750416088905b0bb643140b38ecd01da42fc22a804300fa06843c840a1858242f40508f7d20b606d481d81c30222) (ReplayFast.packedGroup 6 0x27f4082878d034e3df428a851d217e45f401a80250806067405b86d3016901168c1816100c2043201fc0ed0145005600380572182002c85e8009097e072404490c3002a3b3440090c3001642f402b90c100923f6400480452076022425f81c9000e0054766803f014215ec6a891d31975028686180491fb2015c8608009001642f4022903b097e0fd400e803f01820f3c4428cf1014103060eb85b100ae36b46d785150a2e371c85f917d089a100c6e78e4b1b7a062a050c28308f5011608181a90afa26b400dc9991165001e00e801b0a2a001c7668031140642fa018c0610011001e03b801b0a2a002c85e8057003a36b46d7803108c2460c863844d0c7e133c32190c9000e359c17882eb21760de48564031801601dc00d851505ba012485e8009003a028485f917d0062038c022816c8143030416e8057218212fc4ca86290dc243243638026808b015c86081d7235203aa00dc0c100923f6400590bd009a015c86080452022006c766815d014242fc8c1814e81430b7400e852d22fa11345d9803108c22d8c86390bb0c7e0bc4864401b808a40440248fd90036040c06e903a8037011480880cb21621f9483c80c70182002c85e80090392015c86080491fb2007405090ad05d20bac0fa90bb2192006c5298a430fbe023404585d1149e079a050c0452022032c85882dd001642f400480491fb2023c06f90c905e242ec0ee88af217e03940508161218503960248fd9034e06bc2eb8f7c81bf015c8608009097e01247ec814b1486075c2e8903b03520732065c01d05c60b7c17290bb215a43240478a52808b01247ec91f524ae1f740608009039200741a9400b80921fdc00580572182002425f81c9011236b48eb8ecd00ce011481d808d03ae039486180df0af6354443a80cb074e17443a484ca81cb019c02b90c1001212fc0e48089003a174c11b83a681bf2d9c85f91d7008a40ec06e80572182475c76680ed00ce002c00484bf039202241d392ff0ba233c415d896281bb075c065c08d003a08da022cecd01da01247ec800b00ae430400481c90afa34dc459400b80923f640d381af01bd002686280dd00ae430400484bd217e1304864800b218601247ec80ff217a13dc01f8537144245f41a4874f0a1e431c33d8baa807f01240b8400ba186012407f90bd08ba431c1a4853702e1002600590c901ba430c00480cb1d9a00fc8eb90bc807f002c86480dd218600240658ecd218a114422e90bf218e474c1a48f7d0a2a14dc09090108013002c86480092176071c06e90c3218a015c860808900923f6400e80e51d9a00fc076869902121e5c17182e90fbe42c434b804503b63df481d82c303520e6447390bc81cb002c8648009217603748628049003a04c40a080e505d2042c34b414181ba431403690bf00d2404429b90c300923f645c6917d217a143c27b894e8263431406e804901d203c47be90b10116052c085c1df02e1039600490bb038e015c8608089003a21243ec804523ca3df2022c1c70092080a005c0092176071c02b90c1011201247ec82f1001642f40728f7d008a03a4085828b0213019c084410b80923f640728f7d035e03a400590bd001242ec17881c701ba430c8628057218202240858ecd00ce116493e90bf10a22e34808410b81ca3df40248fd901d2002c85e800921760bc40e380dd218a015c860808902e22e3485f806d25fe4a6492e814311f504268fd869881cb002c85e90c5003a36b46d788e7096605248b584cc8017002485d82f1038e03748618057218202240248fd909ee005476680e50016059c082c4970f49039602b90c10112037486180092176071c17880151d9a01247ec91d31efa03a424b8c6725fd0056033845f01da47ec072400981ba01240ba80491fb203748618015217a13dc86280572182007400490c9091e2bc47be808d092e1e94081903a801301247ec8015217a013486281e1003a326c856805721820bac0048a6b011a022c81d81b70ece3df44698497118d002602b90c1215a1a4485e801d2162497483c8dc90ff211fc1418008802b0a2c86281e1003a326c85680dd2186015c860808900923f64076801508b2032c85f90c919de2e34175851516a6404200ac0ed00923f6401f90c503c2007464d90ad0d321e4c94c80151efa06bc04f87c1055e2fa485840158f26242c3c887ef256e03b40248fd9007e019c0f0801d193642b41e480572182022c4738af915e2344c53582af034e43248c082dd2162110c043828f1b9200540e189fa81ff2e340b840dda18a007468a40a3a3a63b3202bc0570146037474c90c48147028c7be905b00923f640d78131217a013402b82c7092a042c76691830501037682d81c901463df40248fd901d2015c00e87e70a2a14b409a90110f76032494c85d102121332061c0672022058476640a3894e0b1a02bc04901fe3df40ae805100ae028c85e84ab0281028e06e81a700ae1004061903b014643140e780491fb2040c07f8f7d218626b43d9835b031215ec253848a81bb03fc7be815d00a20074498405781fe3df40ae8051003a24c405190c5218642fc0ae80491fb2030c81d8103034e028402b40a381fe3df425380491fb2041485e80c3207603fc7be90c301460094028848b1d9a15ec22f897b20b5028e08290bd01fe3df400e80b7034e416c0248fd92186))) (q (ReplayFast.packedGroup 6 0x39ec44188e1104e2012088c76b132e136c0428089002216146df8883104e201447089bf0226249c088876b132d04463958761003a151c042808909b616e42c3887d10c621b42ba852112ae37ac21e919b17aa273c2068d431365026e042808303361c5c00e809b002204446df876b0aea265c4ab8deb017639ec63485a111d225c469791ad20d9044604d80110e2e04440d78c690eea23d2088c0bb1cf639cc2d081b1022206ce3ba8990822300742a380850106047469787d110c613fc6d080dd8ed603744b6409b8022240c08889030e2e026c05d8c69036606c46df41b3810a020c40288250faa34bc3b988f48137026c00e41b18eea24720d7c011017506b63b989f2833727cc3ba89ba830b00b402d417987b6340206dc08f0122036c0bc4161a6120b6a0aec7751615017601c8ca50531003602e800d120a054c2b482f4801b15a43ad8709149600343aa87570d6e0174018802d09c21c6c69f850b1f8602540ae854106da0dac499818517a60784393923506e229c42a68295043e40720aecbed0f510176182805c828f0ce44db405d8e2201740a386b70c3e292c45b85690d16111c54080d1073e12120a3d1b300ba0cbc196832b06461c34018873d09c21c6c2b486550a7e142c087876105590176022805d065a0cbc40d8a0900710176196832b0062221c0cd805c80630574196832f028e00c40488039080222da018c6b302ba1c44355808f028e0cb4197871b0e7a00c419591b302c234f40d687530f1d06b635981ad0d56023c6ef41ad81220d820a3c13700631acc73988b702ba00c438884e105264054359918f0d4a14fc0a3874d18ed06ae24586aa80630574196832f0d6600c44a88039141214fa018c15d0e2236cc0d58a95006106ae29f815d065a0cbc6d98753137208c20aec753120a054c2b4815c8353343c6888762834b226c1ac8c4283471fec1e0401d875600720d0c72f0601067e10c8417067a2044409888b0931034e06986ac833b1dec631419b8962132a0caccb7099d06462a58ea082e312344e04071861e01c20a4c17102ea371c0a4401d9c8646f48d28abf07de03e400e4149a3a6127a01fc03f0aa637c2099c5f523ae2ed409b9164818704c436885cf029238a44d1403f976e191401f839f0186213201fc5470c8a2edc368805b026604c44c0803f13464ae42e741338b4a1c6c8f8898102fe18746c48d8d0e2614d201fc42702660b8434084250d6a04dc6c4803e83171dec5a541898ef62cc205fc5ed017e08a465b86c2830700b41868b3282ff2a1409d416d801a22c20b3c5ed1ba5058609b812b05562a0423b4141858a050209ac6fd026901b67b2806c81b3103c06c415d8be617e20abc1070865053e2368504829b0e7c1b24149826224fa02cc0591dfd050e0b28d6282831cec12241358e161f2a096d0fb025904c62d488ab18ad04b62bb90ed0bbe17d48b2837d0042077c0ab4123875615dc66a41218eae26c41db86be80d71d4c3aa806b219902b60568dea813715d46f5409788ea06040d8896b25e6071c408880b1026227443c92ab0faa45442c18d1903661bbc26e84df050e0a2404d80970d26131c42741118ef62382086c02d07222d6a003c391047a001a085ccb50f620fb2084ccd1020b38b422a8e1e82070fac1f48309071e09ea07fcd4b027503ae2d2845681cb169c36940df8cf211c206ec4111765032e8b785f4818f00340aa40c38ee22672060c5ef0c4902de0c086ca816b0f641f540a38e321812050c2171542085457d407d80fe363a036c7fb077d01a604e807103661f544014065805a004455c4061805a1dd402bc77b16b901466e9842508da04b2026c5910fe5012643e8821076901161cf84ac807f48240cf4031805e023c00f809104661acc355401d9c8645bc01080531d7e05c200dc01b003a3cd413490aa803b09dc1358ec68037443c77c8271212500561f7820907d1004e57a8391168d002e06b82f90299001e003905a801314542e34007802a001c00590bd0012072402b90c100923f6400d801d1efa03a424b88a700ca1e7c3cd85b324ae004c8fa80c2803b0054003800b0012072402b90c100923f6400e90bf02fe1cdc01892570089007600a800700ae430400484bf0392022400e8dad1b5e0184296813520224614034803f019d00c600380491fb2002c85e804d0012072402b90c102fe1cdc93d92b70061006e00d8015000e015c860800b217a0fd40248fd9009a002425f81c900da3df405090bf02fe1cdc028927b256e33c423d8411006301f493780311d99028602b90c1097e01247ec801d1b5a36bc03085150a5a04d480887bb0fd233c42e881c080db0fd424b88a7111211ea030d17d004a018447c8061099a07e405b4061896e05246b94051800e015c8608009097e0724044806d02fe4bfa00dc0491fb2002c85e804d0012015c86080512076040c0d4857d0036048a028c015001642f400481c900ae43040248fd91b5a36bc08885d100ca3df403080ed01e23b34858805104cd0186088801500c240440b080a080cb125c03240a1802a17742e8800700923f6400590bd009a015c8608009097e07242d880891d9a019c1d3927d034e4adc6a8807d1726164c8c184ef22f9018600a81110bba174400380491fb2002c85e804d00ae430400484bf0392022400e8dad0202) (q (ReplayFast.packedGroup 6 0xac35a81170bd6042c45f886102660844312840d042a29a45334133822e1aa408588bf238600b43338861024204b401583390de61ad438c873f09f2103463280df0b5e042c45f91c3005a0d0408d8335012d04b6333810b117e470c016812d027608449748b6c825b199c016810b117e470c09d821125d2045c430877716e62de483680268243045c3338335021622fc8e1802d025a04ec1088120825b045c333873f025a04cc2a88215018e29ba099c667022e04b409981490eee085453f80c78b4e031a0a4c73f0266045c70341338d6a17ac09682110c4a10a420684190cce042c45f88610cf600b443b85eb0e3213e48cc84d30dce23943aa8c2c825b045c3338335005a042c45f91c302434ba41a087771395045e33385eb01fe00b408588bf23860844974877712c104361138cc50275042e39f8c77073e27b43bb867b005a21340228b07176e1d0206fc77911c1025e0fc81b919b6061a039c073012d033e0398912816b01cc427408380e6033a038c0730f09019620b8219000e067c37886f30c12357c2fd4057a55621e40c084831a31001e666805700220e3c003859d025a31c2030c05b1a05015e1cb806100ca0e4401680570eea019600e8391005a15dc4474061872200b45af83350ee60382009c21500e100262ba801c800f001c00e8009072a0e445858009000e00741c881208013001c00e802d0026002408b4013800e0074004877902150026003801d001202d40168013014a2d7c016877304b5004e1c78ddd003a004c0ba8e1100c2133c6b088c917a23192030c38f0969004e00e80fb23ae133c92d8c648013001c00e802d071e1454009800919aa264c50d814902ae0df2004c007003a042c3bc810d000e007408585b3002600b4032800900c23cb4139826d04c2441c8528c8521b5018607d916f24b6014c85283371fdd004e00e802d00c2452c0c1801280c3145400e802d071e0d742a9854b165604cc3684007821a00b42a3800702ba1dac2ba857700c2020c4478661005a0d740c481b703161ccc10c877b082a19345ea80df16aa21945908c4d1116286430386f11291020e0ae83910aee36da030c15d0aee001c3b586610a8e04341ae8061072236fc041877b15c1020e1c8838f1fc6020c3bd8afc81071cc42d984db047a10f404191c108d621bc44a86370c6a1af42f483a080c305742bb8060836f1dec55b4061805a0184447415d98e20e4401683970cc6038208bcad10025001e01680070ade15b42918013022e0e440168ad0822f001c2b7856d0a4600b40ae4007800e257408b8007054905760ae8012822f001c1c88c70821700b448f8b46800f0434016838f0aee43f42c4810b022e07a456d80071f5616d42dc8b2c822f06dc1318255022e42a20dbd0e104de09e413a90811db21f9485b410b871e43f4016810a821b06dc1c883950022043400e85771b7e070e3ba81b083831dcc0d841b7805a06dc59f802d003a2cf42bb877b166d06de016839700222ac208bc38f022e43843f283c6836715c400e41038792040a014c23507d616a41038029030d06c60d88c5f0ef6021462541b183aa31820d7c547003906b6714848c831f1004204865e82e3475467b8170828f1bac0a341838a9e1db2086c02d167e0e4457640e1821a26da05ac3030305013e07083d9031e02d40dc81bb009e37fc1e1419b835e2e5c6cd85a9026244642b68c1d136e06cc61f80270336317458c811b197606e40d6817723e21c645608c7f0b0246ac5ea41af826206d46cd85a9183a066c08d8cbb037205dc2b68c3f004e3c8c26a81ad035e4bc4410882510c622048368bf722be29e40db8c5c835f0f244688b5b079632520d6c093096e49045fb419b983a366c2a381ad07d20e3c0d78b9703364bcc4e98b5b1016317495581b105da32520d7cc1d035a06bc61f8d9b0a8e06cc62e91af10c6070443e8b5b1cd62b040bb91a283830fa41c78aa28367065c0d841ad835e30fc71e81b3172e0f641eb8b4517ee009c8368869102a04340d641b7958216020d6c3d5035906ce0d981b5802226da0d9cd9b036615cc60e41b38336366c2a381b318ba04344e941b3875a0f240d8817703b225ac1c782fc836316a40dd8f230b2d06be2d48144835b41245ad419b8b52051401692f31026219c4f38c3f0262234460e83dd07b6009c5a2906d17ed04863b989b682274ae44be4111816632ea06ec21515a502ee5668a0b013a297a055c67b0eee26dc5838f6f0681026e3a987010e12124c42a867b0cae19d43e3407380e61dc43bb89ea81130a7405580be810716cc8a684db0e5a10f42a78fb880e701cc04180858aee0072041c1ad13c901ce04d8111033600440398775135d01ce00e857501760eac3b585470e2e021404480830226220c3eb882700e620140d88121130a345c69780dd1e3a238a090c01d0aea06cc2d984db07561dac00e85750226220c413880503621f5c43e886d10c6151c04280890106345c697840d0242273c8e0877512cd048638b8d43035e237409082bb129906be7ab906d11d61d244ba4073822621f443688631222243448784db0b663d5c03981af122906c6089887d10da218c49b8939126a135c2d98f5700e624f40d7cfe3139d044e04280891a0a45344c241118136021404489bb133e1dac4cb84db022200446df80bb0b0a) (ReplayFast.packedGroup 6 0x40248288f73099a071407885d1019103ae01386790432104c0c1909d092a17f4075868c830708640138679082612542fe91d701d61a340c1418b892a009c21c818b08ce062421684d90995062684e88ff0c8e062484541838362009a075c4cb004e03ac2b5842d030506c684e8a2f214e06a62b4842c8317459c343909c8313097483d418383063af20c3c21b0681060e84c84592135025e20a854b21d1002e005809682ff002c1b3410f8016043a0bcc00b08e505ae00588bc82c3002c547414b801607e209ec00b070d04ce00586d2825b002c1b7411180163dd2084c00b20c10416005882881ff002c63740f9801617da077c00b23e103b600587a281cb002c16840db80161d8a06cc00b0e2902d60058aac80db0a8403640b3801607e404340b180c21ad458040ab815a497405682110f720044030802701561ad421285ab1ada195439080b1117e002c8f8812c81631dc43a08777125102ae251800b0b4a018405680ab0c36187405980b1008247c47568f5f099e159407e81fd07fd02ae00580b3015a08443dc801100c21cfc01384a30b4a214c2b98ce30236142c6c487050e161c3c38984e50d3a186405a803f015502d654a81ab03fe1592059c0ad00c21cfc215805f10a631da058c06101622df426540b180c21ad4212915f1f4502b6030813b015a02c407f838908da1442058c061015a1ee40088027027616bc35a867b0e7e1dc43bb8c7118ee380c7e583b70cee46848af8b030ab22e64386838b0e8204cc45f40af801631a2056c061027619ec3dc80110e7e02940bf83a90db2151c08d87230e8222fc8e187710eee31c48248b5c814b19ec3dc8011004e021e39f89f112b5020e39f8e5f015a262a025c5a10011008e00585a90c661ae40298111076602cc67084eb0162336c11890f4803f1abc06c801e8013012c0118123001101fe334802680fb366c02785ce80c7104c01340098012008e0118ad680a7002c07240098012012e0e081c3189100268768008808719e4013400983820022020c227043e1adc14884370ac900de20b8de90bf50026004802318b9002600e8577038600243b58027002236fc51e8b371bd6308c18e811d032221a440a80070675008e3b881b0803f4a74774400b803e475c38c87171a5a18f4011801f02ca009c005875f0e321c5c38d875d1c3e02bc2288041009638b4276851523a622ea005c01f01f6497400f800b0ebe1c643ae871d23a645bc16d805300c605ac01b8d9f19f2010c6c04063800e1d7400582db0ebe1c6438e8d8f035233ac6b88043837e28b201bc01f02d600da020c553009500de0b28d1c806b47d466e88a6804b1164013402380160fba00fc183003e002c38c871700461a346f782691b45008e38c87170d1a334200fc01f004e34b40848d2d004e002c38c871d030633446f7818900861d14225917d0a2a149c2968e3f1a8a008c329825d1b85008e0e9800b1bde03bc033875f0df61bdc3ae8e450cae0b94263814b010602bc8c28d58803f018c00587190e361d7438e822d0e8a334c21a84b302c1002e0c187190e2e1a3400f800b19a2036c4a0401f801601fc37d86f7003e34b47e8892d19a1007e2a1800b004e01fc38c87170e3a007c344856319a2391407c8c9922de387c011802504760d5c6e18e2d0c6211442178e3b014a05ac700401f9a5a002c38c86fb0dee1c5c32b8efd003e18f4668401f81f245bc01281e2801703f4267807f020a34b422680fd003e1bec37b803506324c9c00540358e3a1c64082807f22fa1d1469687170fce1c6c0138cef0312010c2bc863d1b461d7c3ae88bb12aa37640fa8d8501da176c71f81c91c6e12fc37d86ab00820fc40128035006e1134033801f0dee29f409e80af010e01f465c880921e2195a043cdd90e321d7438e80a51c02058c6a2810100e202d404382dd157a3912082c077004e01fc3af87190e2e1c6c3ae8d2d020a10b42598007092a05e40c18e2d1c02116471d85790bb617440b48e3f1b0a2e94057410580ee061c082418988c6117c70f40439c32118471d4041808601046ca41098212061e0c385091981061e229845b197905e667e8cf308b6325a00fc01f011e00bc04589731ee1052e02f892480fb00b41cf807d062e05e41f440db805a0e7c700407f800e34b403f839f0e321c5c31e8e0080fb1c6438b871d045a01f203fc7190e3a061c11680db0e2e060c0a5877100fd061e18b835f1972232c26841838e321c5c31e40db8e32018438c8717192a320c33980db0d1a380206dc717192a1c64641871d16160864339871b1842036c18b86ff07ca052c0f983bf173611040b8c415004d052e38c87170d1a368a06dc35f0df61c5c3ae871d264e036c0b88b0b192a2d7c555831d0ce61ffc8ce827f1926052c35341718e321c5c64140db8e320182050c0a100fd009e591801d02e2009a044c0db011105c63bd877302e105d60038c2b10164aac06641718aee2f120aec1170d15055e1988c24829331fc52b8b7b129104b68e187770e7e04b20a3c2cb00e904b60a385568243167c271817081431dc40504117a0ca1cfc08b8121025a00fc11a85508267470c979811b0b5e207c2528cbb09561124372412d825a1ad42f58667005a042c45f91c302664ba41088625081a0484015811710c208543bb84b914fd04ce3338121025a)))) (q (q (ReplayFast.packedGroup 6 0x10621680370e7e029c2b68734807f1acc044403580221ddc2ab80110eee00fc1168035117e470c03087b9006e2a748328c2b171500fe3bb91db042a00fc02080ab0f72042c45f91c325d22582020c00d0002156c01f91db042a1ddc00887b90c76010440a880f118a042c37580490ee23ab452c8c1f1bb62fe2024c0010bda1ddc006873f0dc600243b88e0317321a7c0244041a5d2272c1a0403f801a41948ed82150eee1ee43b88b5d0cda322c753831d047a204440688230fd6040a014c7b90105005e2d380ee801b01d400085f30ea62a543578011001a045c1c184a3002e04ec0148109020a19040d581ff26023e9402a815303f500a600681170002128c54a80110e2600a454084470ada39da014c027000219ec35787530f72221c05940178002128c2d386af0ea6036a006c73f18ee009c33f80ab00021abc00887530f7202ca000c4a30022003403a80290d6a00040578bc2800300fc0228027001a01d40148051002e169c35a8771015a052c005814323aa4c0442b856d0f2a1efc90480010ab21ef43488c1a807f00a400b800d0b4e01d435a803f008202b40a580ef0016050c1158ba90f7e336c69440418052016c71e804080b7005c03a800d0d6a1cfc08b868b004e00a4028867b0f7233dc31087090165010639f8075002e045c0858c71001a1a2c45f91c30d6a169c01487b915ba08441a0811b001500a600b800d00ea1cfc0528063084a049c340846d002202ac08b805f19ee1a2c0fb4017801a031c03a400d80ea00342ce875502aa004439f8c71002e042c45f91c3001a01d409d82110ee21ee49748857007e00a402d874a8053005c0068075027619ec4ea8f8902424c046d8401780222e74006859d00ea1d540aa813b04221dc433d87b9195a005c42b803f0e421d0445f87fd23863b4450e8a6500262d7200bc00d0b3a01d43aa8155027608443b8867b0f72016c42b803f0e422b7c3a5400d80ea04ec00b800d008200ac052400d80ea0044004813b04221dc439f810b117e2284006811716ee00a44db86d5211a2bfa014c009021622fc43d91c30f724ba43bb8c911c262e647db9150801b01d409d8017042201d4006810b117e470c00887710f721cfc015877718e2380c7158a58802f1cfc00b8099239d005e04385a900ea04ec4178cdf00fa00a430c80ef01b6025400b91e7017101f62d480f3197607ac0b28cd48053021c03a813b0cf6124c0a586130c3a00a4249814b016205a462c8cba805316a44178cd51b3635cc71281bb197606341a391eb005201f48ea92d7179a029e1a78026813301d43b8813b021622fc8e187fd04221ee439f877713c641945cc8c2b057226dc1848312810f1dc403a813b04221cfc043810b117e1ddc5ce91db13c61ff452c809d057a09fc1428db11731021e33d87b9004e0044055808680a301440554075806e340a031c73f00c6093a02dc5a3032e016a031c6b5084a49941c4405b837a269a028c73f024e05740284037830a016c01b8075013219ec08588bf11220844031860a81331ddc04c409f9f0208c204cc03705fd025e0158c76806f025c3ab8036812f016c08588bf2386199c04b821925d1025e333821900b619ec08588bf012e22447cc87711729025e3a98037806e01c4251407b8b5e05e201bc03723b501be2c98008806f016c33d802d021622fc1a184a310c2224439f87710eee26dc93f91bb0422046c7ce8c9103de2fe432d8037183d011e46b8008807b1044013402b8b52048c098802b004600f4106800700c201d41cf88fd181e051c16680fe807b00ac0988023085a048c2d485d1055e069c31e868d20e6388403780db0fb64a6403d8cbb1f4e03a404f8047007a42740a18f1e80f738848e980e5059e3c7c84e8269220100ae2d486b70056321c0778113014e133a03cc81310ce064401340778a96009a011c011004501c635c85a701b5019e10e8404806b042c05640198432009c33c905500f60864013867900ee429c8eb8ec500f2019c0039097003217f401a842d0ae6132a01accef2142009c25084b321463ddc1fb816902c63f5c80788a7020200d4062879f0f4a01c428f831d0bce025a03dc219004e19e403b90a7000e425c00c85fd0a2a06a42598f7702d2058c7eb9055006a403a03bd1d7004e19e410c85fd145e33bc1fc8077085a34ac2654077a3ae08643bf84af0962036a00cc0270cf20864209801900ee42748eb8ec480ef17f434680270cf20864209860b112e211c00c81af08d1006610c80270cf2125420980070bfa03c400c807700f61d1c84a8183085901ee2fe8219004e19e424a841301e200643468077a13a42442168573148500660788219004e19e4209860b000e03ec03d801900ee125444b8847019203ac2fe830902be425c84e8099085a283c280850702fe3f5c85582e5098a058c2b99055201e3a0c0e2824906a2033a0afc0f10432009c20980070bfa057c84a87470d19057e2fe8495085a03c40af81838ae2132a0afc5fd0d1903c601380fb08b2086433c85fd01e2429a07dc027043219e424a84130c16225c42380c901d617f485084650a8e03c600e868c81d7009c21c844d19de062423340c98432009c33c84130c16225c42385fd0316145410c80270cf2104c30588990fda12540038183212a03ac03b816502be474c07d827d1fa6) (q (ReplayFast.packedGroup 6 0x260c3ab8107027e1384040802f0662401402e80a30a7214ec8c980f1008e067c0458099011e3a940a3804081333b840a38306811f11d404e8faf1cb600947d4408b803a1b444a140819482108c00e84e1023232a404780af18fa066423a808101321adc16a40818102022c04e8fb30c2e03ba097c5ab0b4a132a093c15b008a054417e4123800e0d0208dc01d18ed044680a8c76803b159c00e40458746011463b40f59de6278a06dc00b00e60402069c04f0d5e01b2048c007042a0d047018fcf101501b63ab814b18ed013e63b809702220474091804f01e617cc71e85a9028a15b46ee80f5025e056c6b981270376064c177849d0546034a027c111023a013c2d4809700da0ee41bf80da80db23fc1f5404f812e4464088811d0246028411685a90122013c08d800b00da2c441f7863d0d1a05a47eb411b8342177a06dc5a921a902462d4818301b6046c0ab80911eca0f1434d819902f6090c5a740918306055c2d4811b0e260ccc0cc809106fe00e2091c0970eae1aec0a5411d812e1ac401f40db8eae05e406d411b82fe06340cc4115807a2dc468f8fe6800718ec03480028203057c0b180da81cf038408940bf81e21a2c01380f3018e1adc0158101017e0a5c37080b502c622b407387d2820303cc06386b70056002c06086db1c8e036c1488163020231c41d2823e82033fd44f183351426067c8a3847501d503ce08085a70d0a158c0798071016a030436d8e46821b0044638410181d6040c07881010cb6001c00585bf18e1040608186850ac603cc003800b020231c40868163016a030436d83a52251043607885e300160a9c701410180ca380a079c0110016040c07885e30ac6028400380f318da178c2f080f3814a04544db40cd98e20f2c3b98029239e058c00580e102ea3d844b589e3102205dc42c819908d6065c06b849b01d501de008800b02c603a419083cb00ee16c42ef8c710a8e08543b98949166901de07980350ee631c403b84d50dd6018c27d810110be2334955876f0762033435e827f021901a606b82e68093046c7708049136e0c3c034411b8682204c06b86ec822b086c83581868227270c0318cd71669035e8e7809d01d502e602d877300e90186030811d00a9008670789e28017035c042800b00420474701402180220214638400b801602141734015830a0512005c11b0b5232ec71e802b037203dc08b80150eb24b8c90591cd012a008405c8b4505ee00448e9800b12f100560918113023632ec07d85a9005600540498011073e1dcc8ec8061063601d2089c11b0bb603d665d80f70b5206e48e984cf02de12dc931814a802b0fbc06d80f5059e005206bc11b00d74afc429404382ce066408a92b2806700cc215863c806731dc040863d0846010c5008573027200cc110834d0c4d010e31e8425257202048eb8141099e035c0218c8f01ee246403540438c7a109463b91d70282133c06b8043033a06942f58661034e18446e68112834f18f421284cf19de1984021863d23ae05041ce842518ee16940aa88ff11ce06740d292b9081a035c1f585ad173e4b5c08d8659253a20b40d381770152029467f89c28283109402184cf01fa03dc6ea8141058a187469841a58cc20aa4605419da3ae010c2118c770cc22c3471182051e461abc0a080fd003e0ffa0b3c16700dd01fe081821918e1010e03f81a912b2009c0218c7880ff06a403f81a5099610940ce41a98366009c078404b832e012c117819900de00cc95940278cde009a0d3c67d004d06963388026834315ec2e7419f8af61242004c5950011066e2cb8008833316640044197890e00220c8c1990011063624480088317170c00441898b1a00220c2c5c10011060e0cb800882ff13bc004417b89e200220bcc5a30011059e2cf800882c71674004416189d200220afc75500110576003819e82a7001c2e44067864e019a0a4c0070495051e00381a08277001c41e406d81ae01b200fc01f0499049e39c82508243001c7ee411783b205ea087ccb3021d016602c8c3c82271c340b0410d92ca278a085c43d004d0426043806100ca37da000c00113b104160008328820700045d341018002052205dc001017503ee000819a81c3000407040f380020692078c001085d03ae000892e81d3000447640e580022dea06fc00113d1033e00081ec818b000456a40c1800219d2059c001185102c60009178815f00044bf40ad800227ba055c0010abd02a60008bf6814f000451940a580022a9a04cc001120d02260008c94810f00045fd408380022e6a03ec001188501d60008b5e80c700045cb406180022c2a02dc00116b501560008a5a80a3000454440498002297a020c001143500fe00080a91f962e9a01bc001154e2a943608aaa806b000456140318d6a1084060402989c60022006c5a702f100063bb8001006e47f2000c00d11de0002006c00d000200d4018803f0cce1ee4014824f04220294055810b117e470c9748001006a00c410f85ed021a2a542b280de8053003439f868b004e19fc0008031006a1acc00887530f72059c05980010062059c013867f002200a2018c0310cce000401a86b3001a1d4c3dc80370ee2091c5268c7b0522305c61b8876806301840008035006200dc123875300e100c639f800d0d12000401a80310d66004412787450082474c3f280552615) (ReplayFast.packedGroup 6 0x99200ac001000a000c8ea835700121a2c07880270022132c0058211002a03c4000800523b20144362810b032a450a00ac00700020c3c1a08811089e0afc04985ad00d100460a78000801303cc63b40038cb60006008800118da000a000cc77002a000c3b980b10016000404384a5001a040c4f185e502a500060018e030ee6005c00a80e9000201f426a91cf00120b9c00580c509f6419c0174013842a46c40094017802a000c3b980b10016002419a807101d6042470182e701d2040c00390650d6e01d408084d7007a1bd200ac00700061dcc0048335002a380c63b82e7004a473c8db8811089e00e42d3802100fa05142d88a05030900567018009066a31dc17391b71022222c00a800d018e278c081807f0c7a3e6200ac00318ee00243b98335004a02b417380eb0212040c35b810101b602dc4f14009812e0cd40018c770ee6473c00585a9000e085418783411022113c06e82bf012606ec08b80ff001202cc357800d0212040a004c17718ee002c069811d0306278c04880ea800731dc00c8e030016169c00889b70006031c35a80a5002e018c0048235076e46848af89e30cee1c340af828501c233941aa840d07920e2c04a91d506e9002635a801700c6031c0528011136e169c0058e031386002401680150302008c3e7880b10be34bc30190d10126084420684bb006204941ba401580b6270c0528e030112005403b40098d6a005c03180c7014a169c00592f310164aac0108b35004600740b0818513c637140044023a556135c0c0805701e90086005807925e5000e00c8011136e169c7018103000600844e1802300c6005c09986b101ca278c0b88e6680472cd408189b701c2135400592f31026219c0b884fc8043040c4db800b004600fc003807b014a039403189e3050a05f441583548007040c00889b70b4e002c701800300c6008407d8007030a05c46724021802226dc70185a70006018c18f8103138600840af818500e205c402e80e50a8e1a8a010ce030b4e000c031801109ae00842d881448043270c4db800b01c215fa00cc01100c231dc0058e03015226dc00c802b0d6e270c070810109ae00f402786f50041006600c86f10dde02944db8c770016380c05481211026219c01e84fc803302944db8215136e006418f831d0043018c832805a803302a470180a5136e018463b800b01120cfc405881310f21f540328b350002006403184d7183249341738765046a0082032c4d50e521e22030cc770206002c0548e0300ca06d201dd2170b7238544f1858108d617cc0c0803b00c5017e4f1813b18e101760b0800900de329c4e8401d8bda1d4c0cb8a3f045e1994105801c807f04f401f404f807a3392026c6730291011e44f857310a6363409b815709cd011605f8c76808301040c880d503461c4c63b816303160022020c041062a2a42020ccb911fa31dc3fa8cb902c60fac020804503320eec16980f701c5011604b846b008a25dc16940458eae058c0aa89f7016a278c081800b18e209fc68488a30172203c824404198ee01043ab816302aa03cc05a8071012e1c1438780450dbe013471c8e9b0789011663b804119720fac0b180b525ae05841f5875702c6055407980e3008a06241e2929d026901160b1819b07761d0a020ccb906561c1c389875702c6055407980b500e2025c07683eb0c2a01040cc86df031d01062468198803b0584051400380021d5c0aa80f300060c94495806702d60072001c001016a278c3ab81550206002c0388005028a04242d8818500061dcc067400389ae434489d885f00060412000c0051c060004027806d01a615243b0804113c61ad40a285b101d611d408a404182c206140c18008800721e47074001829a000402d8c7701121cac0028e030032135c086831d1386037c19a87570006278c07090490dea202c3c485e50206129401e80ea800700140008e0318ee006426b814d00b6043400680eb063a270c70180df066a038437a815d081a040c09280bd00050006832810d0eae00043b991d9000e1dcc03a82e718ee4124408844f0082278c824881111160c6c45480d7094a040a020cc77001a00e600980ea805f00f41c64001821a0014005877b000100960308df6803b04a41e9401982c60052002c01d18ee0064002801d09c2405400880f30e72050c1cd810e8033004400e80050206006463880c901d5007e30588971132216c40a801f0cba0e3405d8e6f0081007e1838e6f1dc1006600e800502061954638868d0031001600e8111000a04bc00e812b1482108c00f8bdf0c81007e002805f22ca00140978a410c36187409c84e1003a46cc6b08423040247ac75685690136028c078802700d239847da802508963eb2002c98309960074002802f02ca04bc52091b309c20dc47cd84cf01fa3754051812d0d160ffa002c02f02ca04bc5208423025604dc2b491b3003e011427084f50a2a1c343839287023617440c285c506e23e6c26788ff0c0203b4068878104a63294055800507c621cc40e81d110b900be00f8569083e05ca00fd1b3024e041c0978045026e2904211802f152a00e400f820e805f049c09b8983020e04bc00e89e3005e17c4663808d010100be09781271482108c0a881370ad2041c270802f011a205c29c81ad0fc500be00e89e3025e01140938a41084604dc0ac81390ad2))) (q (ReplayFast.packedGroup 4 0x4400b85b90ee6039a00bc01118ee003401580010552278c0018c71001602b404480550106001c0268073020605b40434011800231dc00682a913c600ac0018c71002a169400580090eae014c83281550206179400881530111004626d8773138602a4008887d007500368e78019002e03ac63b800d20ca00b400a84db0016043410a82e701d20d042bf88110b72113c0108088801b000463b8005003a00341c785730da201ac09b84c901950036086801d05ce000400a8c770016001410a81231022113c010808900b616e40898757001a12944f181030c7a3ada010c001002a136c63b800b0ee603745dc827f0ae61b44035813709920b842d88cf50afe03a200ec01700063b8405380a9060e035c18d4017802e0066000813118ed005e003800318e2000c63b800b092a005c173800118ee125400a800b00060854009812300922f740448811101605dc42c8879242e011c4f1401798e2085407482e70302012200ac001000a00d2008c001000a022459a805b09b60a7a004c045001203c40018001000a1a2c0138011193e1b6c06090ab002a1ed443f8622802b03c4013868b000200148a1810b023e0854028401181e2009c34580090006000400291d506ae004426580170216047c00a8b34802f001c00580031fd6447c8f5816511fe) (q (ReplayFast.packedGroup 3 0x12c447f800118ee001400685a5005215cc2858b0d0332475c0778033026201ac02c83eb07ae0eec36f85d90c3a185c00d800f006d0016000800d18ee001400485f3000e0004006802902be31dc2d280110e7603e406c8bdd0032010c0c683e08023001c00180110002003463b808900c6006402d80cd1385001e0018c71001200544f185f300220004006802918ee002c00c804b000e473c173801301d5005600180110029001600285730da2062c06140158d1e473c02f80e880230004006815f18ee1694005800318e20aa40aa89e3020617940a9810300c618f40a4400d98ee002c0018001000a00540068c710056) (ReplayFast.packedGroup 2 0x1075600040428e168003000c0008c77001616940068029000a03bc00390650d66034c15886af020602842b9850b0066103400f91ce800f0014000800d0052057c63b85a50006001c6f1815513ae000401488d5141e027c020400798ee00042d2800501de003401485730a16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39880 : (runProg 6 (evenMask 217) (s39880,get4 s39880 0) p39880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h96 h100 h103 h104 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s39880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7186,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6562,Z2576,Z2576⟩⟩,⟨⟨Z194,Z3739,Z7498,Z194⟩,⟨Z1025,Z5275,Z1025,Z1025⟩,⟨Z1897,(R (R Z5861 u120 120) u127 127),Z1897,Z1897⟩,⟨Z2694,Z6760,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),Z4236,Z7710,(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5412 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6104,Z2164,Z2164⟩,⟨(R u121 Z2954 121),Z6842,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z609,(R Z4551 u127 127),Z609,Z609⟩,⟨Z1386,(R Z5563 u120 120),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6334 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z6963,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3593,Z7275,(R u65 Z21 65)⟩,⟨Z899,Z4971,Z899,Z899⟩,⟨Z1744,(R Z5788 u127 127),Z1744,Z1744⟩,⟨Z2608,Z6624,Z2608,Z2608⟩⟩,⟨⟨Z269,Z3803,Z7550,Z269⟩,⟨Z1064,(R Z5302 u127 127),Z1064,Z1064⟩,⟨(R u104 Z1951 104),Z5964,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2761,(R Z6781 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R Z461 u12 12),Z4313,Z7753,(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5461 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6160,Z2210,Z2210⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z649,Z4630,Z649,Z649⟩,⟨(R u96 Z1427 96),(R (R Z5662 u100 100) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2382 126),Z6392,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7326,(R u1 Z38 1)⟩,⟨Z943,Z5032,Z943,Z943⟩,⟨Z1788,(R (R Z5815 u120 120) u127 127),Z1788,Z1788⟩,⟨Z2646,Z6704,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z3861,Z7591,(R u7 Z305 7)⟩,⟨Z1103,(R Z5339 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,Z6800,Z2827,Z2827⟩⟩,⟨⟨(R Z514 u12 12),Z4406,Z7828,(R Z514 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5487 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2239,Z6212,Z2239,Z2239⟩,⟨(R Z3095 u58 58),Z6889,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨(R Z1496 u94 94),(R (R Z5690 u100 100) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2428,Z6440,Z2428,Z2428⟩,⟨Z3428,Z7064,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R Z7417 u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z978 20),(R Z5207 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1834,(R Z5837 u127 127),Z1834,Z1834⟩,⟨Z2666,Z6729,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z330 71),Z4086,Z7630,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5387 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6046,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6819,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4506 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1365,(R Z5524 u100 100),Z1365,Z1365⟩,⟨(R Z2267 u12 12),Z6284,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3207 126),Z6925,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4720 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,Z5715,Z1591,Z1591⟩,⟨Z2507,Z6500,Z2507,Z2507⟩,⟨Z3473,Z7145,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7207,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6576,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,Z7512,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z5283,Z1041,Z1041⟩,⟨Z1914,(R Z5866 u120 120),Z1914,Z1914⟩,⟨(R (R Z2716 u84 84) u100 100),Z6766,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4251 u127 127),Z7728,(R u65 Z418 65)⟩,⟨Z1182,(R (R Z5416 u120 120) u127 127),Z1182,Z1182⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨(R u121 Z2958 121),Z6847,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z621,Z4575,Z621,Z621⟩,⟨Z1391,(R Z5571 u127 127),Z1391,Z1391⟩,⟨Z2323,Z6352,Z2323,Z2323⟩,⟨Z3323,Z6968,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3606,(R Z7297 u80 80),(R u65 Z26 65)⟩,⟨Z910,(R Z4993 u100 100),Z910,Z910⟩,⟨Z1757,(R Z5793 u120 120),Z1757,Z1757⟩,⟨Z2613,Z6640,Z2613,Z2613⟩⟩,⟨⟨Z288,Z3809,Z7564,Z288⟩,⟨Z1073,(R (R Z5311 u120 120) u127 127),Z1073,Z1073⟩,⟨Z1955,Z5974,Z1955,Z1955⟩,⟨Z2769,(R Z6785 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z469 76),Z4344,Z7768,(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R Z5470 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6172,Z2222,Z2222⟩,⟨(R u57 Z3030 57),Z6868,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z653,(R Z4639 u120 120),Z653,Z653⟩,⟨(R u76 Z1436 76),(R (R Z5669 u100 100) u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2390 126),Z6404,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z7016,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7353,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5041 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5820 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2651,Z6713,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3868,Z7596,(R u7 Z314 7)⟩,⟨Z1109,(R Z5361 u100 100),Z1109,Z1109⟩,⟨(R u104 Z2071 104),Z6014,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2833,Z6806,Z2833,Z2833⟩⟩,⟨⟨Z519,(R Z4420 u127 127),Z7851,Z519⟩,⟨(R Z1336 u94 94),(R Z5493 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2243,Z6232,Z2243,Z2243⟩,⟨(R Z3118 u128 128),Z6893,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4688,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z5696 u100 100),Z1553,Z1553⟩,⟨(R Z2449 u103 103),Z6452,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3445,(R Z7072 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R Z7442 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z982 20),Z5226,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1844 u40 40),(R Z5842 u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2672,Z6741,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z336 7),Z4095,Z7645,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5393,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6060,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z6825,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4514,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1370,Z5534,Z1370,Z1370⟩,⟨(R u76 Z2272 76),(R Z6296 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u64 Z3220 64),(R Z6935 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z4726 u120 120) u127 127),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5735 u120 120),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,Z7217,(R u1 Z13 1)⟩,⟨Z864,Z4957,Z864,Z864⟩,⟨Z1723,(R Z5773 u127 127),Z1723,Z1723⟩,⟨Z2592,Z6596,Z2592,Z2592⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3776,Z7520,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1048,Z5290,Z1048,Z1048⟩,⟨Z1922,(R (R Z5870 u120 120) u127 127),Z1922,Z1922⟩,⟨Z2735,Z6770,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z4279,Z7741,(R u65 Z427 65)⟩,⟨(R u20 Z1201 20),Z5427,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2187,Z6132,Z2187,Z2187⟩,⟨(R u121 Z2962 121),Z6852,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,(R Z4587 u127 127),Z629,Z629⟩,⟨(R u20 Z1396 20),(R Z5580 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2339,Z6364,Z2339,Z2339⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7307,(R u65 Z30 65)⟩,⟨(R Z914 u84 84),(R (R Z5001 u100 100) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5799 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z6652,Z2632,Z2632⟩⟩,⟨⟨Z292,Z3830,Z7578,Z292⟩,⟨Z1077,Z5319,Z1077,Z1077⟩,⟨(R u104 Z1962 104),Z5984,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2806 126),(R Z6790 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4362,Z7778,(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),(R Z5478 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6184,Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z6880,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4648 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5673 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3390,Z7024,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R Z7403 u80 80),(R u65 Z62 65)⟩,⟨Z969,(R Z5050 u127 127),Z969,Z969⟩,⟨Z1820,Z5828,Z1820,Z1820⟩,⟨Z2657,Z6718,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7610,(R u71 Z318 71)⟩,⟨Z1121,Z5373,Z1121,Z1121⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z6022,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z2840,Z6810,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z526 76),(R Z4474 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R Z5500 u120 120),Z1341,Z1341⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨(R Z3123 u128 128),Z6898,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u32 32),(R Z5700 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z6468,Z2454,Z2454⟩,⟨Z3454,(R Z7081 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,(R Z7464 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z986 20),(R Z5249 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1876,(R Z5849 u127 127),Z1876,Z1876⟩,⟨Z2678,Z6748,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),Z4114,Z7690,(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5399,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6072,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z6832,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4527,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1375,Z5547,Z1375,Z1375⟩,⟨Z2280,(R Z6310 u80 80),Z2280,Z2280⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6942 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z811,(R Z4730 u127 127),Z811,Z811⟩,⟨Z1659,(R Z5742 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6528,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7168,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,Z7244,(R u1 Z17 1)⟩,⟨(R u20 Z879 20),(R Z4963 u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1730,Z5784,Z1730,Z1730⟩,⟨Z2599,Z6614,Z2599,Z2599⟩⟩,⟨⟨Z263,Z3783,Z7539,Z263⟩,⟨Z1054,Z5296,Z1054,Z1054⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5956,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2749,Z6777,Z2749,Z2749⟩⟩,⟨⟨Z436,(R Z4303 u120 120),Z7748,Z436⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5447 u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2196,Z6144,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6857,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z641,Z4614,Z641,Z641⟩,⟨(R u96 Z1421 96),(R (R Z5585 u120 120) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2346,Z6374,Z2346,Z2346⟩,⟨Z3359,Z6992,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7321,(R u65 Z34 65)⟩,⟨(R u20 Z919 20),Z5021,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1765,(R Z5810 u127 127),Z1765,Z1765⟩,⟨Z2642,Z6672,Z2642,Z2642⟩⟩,⟨⟨Z296,Z3841,Z7586,Z296⟩,⟨(R (R Z1098 u30 30) u54 54),Z5325,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z5992,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z6795,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4387,Z7812,(R u76 Z482 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5483,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2234,Z6200,Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z6885,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4663 u120 120),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1485,(R Z5680 u100 100),Z1485,Z1485⟩,⟨Z2413,Z6424,Z2413,Z2413⟩,⟨Z3422,Z7050,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7412 u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z974 20),(R (R Z5055 u120 120) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1827,Z5833,Z1827,Z1827⟩,⟨Z2662,Z6724,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),Z3935,Z7622,(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R Z5381 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),Z6032,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2851,Z6815,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z574 76),(R Z4490 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,(R Z5505 u127 127),Z1358,Z1358⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨(R u126 Z3197 126),Z6918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4711 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1582 96),(R (R Z5705 u100 100) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u104 Z2482 104),Z6486,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3469,Z7097,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3733,Z7491,(R u20 Z157 20)⟩,⟨(R u20 Z990 20),Z5266,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1888,(R Z5854 u120 120),Z1888,Z1888⟩,⟨(R u20 Z2682 20),Z6754,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z366 71),Z4195,Z7701,(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6086,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2950 121),Z6838,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z602,Z4539,Z602,Z602⟩,⟨Z1379,(R Z5556 u120 120),Z1379,Z1379⟩,⟨(R Z2289 u100 100),(R Z6320 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6959,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4923,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R (R Z5751 u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6544,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3525,Z7174,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R Z7193 u80 80),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4933,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5760 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6564,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,Z7499,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,(R Z5276 u127 127),Z1027,Z1027⟩,⟨Z1902,(R Z5862 u127 127),Z1902,Z1902⟩,⟨(R (R Z2713 u100 100) u120 120),Z6761,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4239,Z7714,(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5413,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z6844,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,Z4554,Z615,Z615⟩,⟨Z1388,(R Z5565 u127 127),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6340 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3320,Z6964,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3594,Z7276,(R u65 Z22 65)⟩,⟨Z907,Z4975,Z907,Z907⟩,⟨Z1746,Z5789,Z1746,Z1746⟩,⟨Z2610,Z6628,Z2610,Z2610⟩⟩,⟨⟨Z270,Z3805,Z7555,Z270⟩,⟨Z1067,(R Z5306 u127 127),Z1067,Z1067⟩,⟨(R u104 Z1952 104),Z5968,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2764,(R Z6782 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z462 u12 12),Z4316,Z7764,(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,Z6162,Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z650,Z4632,Z650,Z650⟩,⟨(R u76 Z1430 76),(R Z5663 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2384 126),Z6394,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7006,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7331,(R u1 Z39 1)⟩,⟨Z956,(R Z5035 u127 127),Z956,Z956⟩,⟨Z1790,(R Z5816 u127 127),Z1790,Z1790⟩,⟨Z2647,Z6708,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z3862,Z7593,(R u7 Z306 7)⟩,⟨Z1105,(R Z5353 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2828,Z6802,Z2828,Z2828⟩⟩,⟨⟨(R Z515 u12 12),Z4408,Z7832,(R Z515 u12 12)⟩,⟨Z1316,Z5490,Z1316,Z1316⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z3105,Z6890,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z707 7),Z4679,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1497 u94 94),(R Z5691 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2431,Z6442,Z2431,Z2431⟩,⟨Z3430,Z7065,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R Z7421 u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z979 20),Z5218,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1838,Z5838,Z1838,Z1838⟩,⟨Z2667,(R Z6733 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4087,Z7632,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1137 7),Z5388,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6048,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6820,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4508 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1367,(R Z5527 u100 100),Z1367,Z1367⟩,⟨(R Z2268 u12 12),Z6288,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6926,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4722 u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1605 u127 127),(R Z5716 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2509 57),Z6502,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z7148,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7208,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4950,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5767 u127 127),Z1706,Z1706⟩,⟨(R (R Z2586 u54 54) u58 58),Z6580,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,Z7514,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5284 u127 127),Z1044,Z1044⟩,⟨(R Z1919 u103 103),(R (R Z5867 u120 120) u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6767,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4252 u127 127),Z7729,(R u65 Z421 65)⟩,⟨(R u20 Z1183 20),(R Z5417 u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2183,Z6124,Z2183,Z2183⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z623,(R Z4579 u120 120),Z623,Z623⟩,⟨Z1392,(R Z5574 u120 120),Z1392,Z1392⟩,⟨Z2330,Z6356,Z2330,Z2330⟩,⟨Z3324,Z6969,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R Z7298 u80 80),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),(R Z4994 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1758,Z5794,Z1758,Z1758⟩,⟨Z2619,Z6644,Z2619,Z2619⟩⟩,⟨⟨Z289,Z3823,Z7566,Z289⟩,⟨Z1074,(R Z5312 u127 127),Z1074,Z1074⟩,⟨Z1957,Z5976,Z1957,Z1957⟩,⟨Z2770,(R Z6786 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z470 76),Z4348,Z7769,(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,(R Z6176 u80 80),Z2223,Z2223⟩,⟨(R u57 Z3031 57),Z6870,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5670 u100 100),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2391 126),Z6408,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z7018,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7393,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z5045,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5822 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2652,Z6715,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3875,Z7605,(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5362 u100 100) u127 127),Z1114,Z1114⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z6016,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨Z2836,Z6807,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z522 76),(R Z4470 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1337 u94 94),(R Z5496 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2244,(R Z6236 u80 80),Z2244,Z2244⟩,⟨(R Z3119 u128 128),Z6894,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4691 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,(R (R Z5697 u100 100) u127 127),Z1566,Z1566⟩,⟨(R (R Z2451 u103 103) u127 127),Z6456,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3446,(R Z7073 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R Z7444 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z983 20),Z5231,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1871,(R Z5846 u127 127),Z1871,Z1871⟩,⟨(R u20 Z2673 20),Z6744,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4099,Z7646,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5394 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6062,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z6829,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4515,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1372,Z5538,Z1372,Z1372⟩,⟨Z2274,(R Z6300 u80 80),Z2274,Z2274⟩,⟨(R u64 Z3221 64),(R Z6936 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4727 u120 120) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5737 u127 127),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2535 121),Z6520,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z7156,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,Z7220,(R u1 Z14 1)⟩,⟨(R u20 Z868 20),Z4958,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1724,(R Z5776 u120 120),Z1724,Z1724⟩,⟨Z2593,Z6600,Z2593,Z2593⟩⟩,⟨⟨Z247,Z3778,Z7521,Z247⟩,⟨Z1049,(R Z5291 u127 127),Z1049,Z1049⟩,⟨(R Z1923 u103 103),(R Z5871 u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6772,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4288,Z7744,(R u65 Z428 65)⟩,⟨(R Z1206 u32 32),(R Z5428 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2188,Z6136,Z2188,Z2188⟩,⟨(R u121 Z2963 121),Z6853,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4590,Z631,Z631⟩,⟨Z1398,Z5582,Z1398,Z1398⟩,⟨Z2342,Z6368,Z2342,Z2342⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7313,(R u65 Z31 65)⟩,⟨Z915,Z5010,Z915,Z915⟩,⟨(R Z1762 u100 100),Z5800,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2634,Z6660,Z2634,Z2634⟩⟩,⟨⟨Z293,Z3833,Z7581,Z293⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z5986,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2807 126),(R Z6791 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4364,Z7799,(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5479,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6188,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z6881,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4651,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5677 u100 100) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,⟨Z3412,Z7025,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7404 u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z971 20),Z5052,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1821,(R Z5829 u120 120),Z1821,Z1821⟩,⟨Z2658,Z6720,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3898,Z7612,(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z5375,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨Z2842,Z6811,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z529 76),(R Z4478 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1347,(R Z5502 u127 127),Z1347,Z1347⟩,⟨Z2250,Z6252,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6899,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4706 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R (R Z5701 u100 100) u127 127),Z1579,Z1579⟩,⟨Z2461,Z6472,Z2461,Z2461⟩,⟨Z3455,Z7087,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3727,(R Z7466 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z987 20),(R (R Z5255 u100 100) u120 120),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1877,(R Z5850 u120 120),Z1877,Z1877⟩,⟨(R u20 Z2679 20),Z6750,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z361 71),Z4116,Z7693,(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5400 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6074,Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4530,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1376,(R Z5548 u120 120),Z1376,Z1376⟩,⟨(R u76 Z2281 76),(R Z6312 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6951,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4731 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6532,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,Z7170,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7249,(R u1 Z18 1)⟩,⟨Z882,Z4964,Z882,Z882⟩,⟨Z1734,(R Z5785 u127 127),Z1734,Z1734⟩,⟨Z2602,Z6616,Z2602,Z2602⟩⟩,⟨⟨Z265,Z3786,Z7542,Z265⟩,⟨Z1056,(R Z5297 u127 127),Z1056,Z1056⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5958,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2755,Z6778,Z2755,Z2755⟩⟩,⟨⟨Z440,Z4308,Z7750,Z440⟩,⟨Z1235,(R (R Z5451 u100 100) u120 120),Z1235,Z1235⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6859,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z644,Z4616,Z644,Z644⟩,⟨(R u76 Z1423 76),(R Z5586 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2347,Z6376,Z2347,Z2347⟩,⟨Z3372,Z6994,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7322,Z35⟩,⟨(R u20 Z922 20),Z5027,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1770,Z5812,Z1770,Z1770⟩,⟨Z2643,Z6694,Z2643,Z2643⟩⟩,⟨⟨Z297,Z3854,Z7588,Z297⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨(R Z2821 u120 120),Z6796,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z484,Z4392,Z7813,Z484⟩,⟨(R (R Z1311 u30 30) u58 58),Z5484,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2235,Z6202,Z2235,Z2235⟩,⟨(R u121 Z3059 121),(R Z6886 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4667,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1487,(R Z5683 u100 100),Z1487,Z1487⟩,⟨Z2423,Z6428,Z2423,Z2423⟩,⟨Z3424,Z7054,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7413 u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z975 20),(R Z5056 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1828,(R Z5834 u127 127),Z1828,Z1828⟩,⟨Z2663,Z6725,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),Z4068,Z7627,(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z5382,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6036,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6816,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4496 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1359,(R Z5506 u120 120),Z1359,Z1359⟩,⟨Z2259,Z6266,Z2259,Z2259⟩,⟨(R u126 Z3198 126),Z6919,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4715,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1584 96),(R (R (R Z5706 u100 100) u120 120) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u104 Z2485 104),Z6488,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3470,Z7100,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3735,Z7493,(R u20 Z160 20)⟩,⟨(R u20 Z992 20),(R Z5267 u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1893,(R Z5856 u127 127),Z1893,Z1893⟩,⟨(R u20 Z2684 20),Z6756,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4211,Z7705,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),(R Z5407 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6092,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6839,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z603,(R Z4543 u120 120),Z603,Z603⟩,⟨Z1381,(R Z5558 u127 127),Z1381,Z1381⟩,⟨Z2295,(R Z6322 u80 80),Z2295,Z2295⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6960,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4925 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R Z5752 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6548,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,Z7179,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7194 u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4934 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5764,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6568,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,Z7508,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5277,Z1032,Z1032⟩,⟨Z1903,(R Z5863 u120 120),Z1903,Z1903⟩,⟨(R (R Z2714 u84 84) u120 120),Z6762,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4243 u120 120),Z7716,(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5414 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,(R Z6112 u80 80),Z2173,Z2173⟩,⟨(R u121 Z2956 121),Z6845,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z618,Z4555,Z618,Z618⟩,⟨Z1389,Z5568,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6342 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3595,Z7288,(R u65 Z23 65)⟩,⟨Z908,(R Z4976 u120 120),Z908,Z908⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨Z2611,Z6632,Z2611,Z2611⟩⟩,⟨⟨Z271,Z3806,Z7561,Z271⟩,⟨Z1070,Z5308,Z1070,Z1070⟩,⟨(R u104 Z1953 104),(R Z5970 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2766,(R Z6783 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R Z464 u12 12),Z4330,Z7765,(R Z464 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5463 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6164,Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z651,Z4635,Z651,Z651⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5665 u100 100),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u126 Z2386 126),Z6396,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z7009,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z7346,(R u1 Z40 1)⟩,⟨Z958,Z5038,Z958,Z958⟩,⟨Z1791,Z5818,Z1791,Z1791⟩,⟨Z2648,Z6710,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z308 7),Z3864,Z7594,(R u7 Z308 7)⟩,⟨Z1106,(R Z5356 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,Z6804,Z2830,Z2830⟩⟩,⟨⟨(R Z517 u12 12),(R Z4411 u120 120),Z7838,(R Z517 u12 12)⟩,⟨Z1322,(R Z5491 u120 120),Z1322,Z1322⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨Z3106,Z6891,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z710 7),(R Z4683 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1498 u94 94),(R (R Z5692 u100 100) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2434,Z6444,Z2434,Z2434⟩,⟨Z3441,Z7067,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3712,(R Z7436 u80 80),Z88⟩,⟨(R u20 Z980 20),(R Z5221 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1839 u40 40),(R Z5840 u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩⟩,⟨⟨Z334,Z4088,Z7639,Z334⟩,⟨(R u7 Z1139 7),(R Z5389 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6052,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2885,Z6822,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4510 u100 100) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1368,(R (R Z5529 u100 100) u120 120),Z1368,Z1368⟩,⟨Z2269,Z6292,Z2269,Z2269⟩,⟨(R u64 Z3217 64),Z6928,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4723 u120 120),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1637 96),Z5723,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2512 57),Z6504,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7149,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7211,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4951 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5771 u120 120),Z1712,Z1712⟩,⟨Z2589,Z6588,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3763,Z7515,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z5287,Z1046,Z1046⟩,⟨(R Z1920 u103 103),(R Z5868 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6768,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4267 u100 100),Z7730,(R u65 Z422 65)⟩,⟨(R u20 Z1194 20),Z5423,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2185,Z6128,Z2185,Z2185⟩,⟨(R u121 Z2960 121),Z6849,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z625,Z4582,Z625,Z625⟩,⟨Z1393,Z5577,Z1393,Z1393⟩,⟨Z2334,Z6360,Z2334,Z2334⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R Z7300 u80 80),(R u65 Z28 65)⟩,⟨(R Z912 u84 84),(R Z4995 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1759 u100 100),(R Z5795 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2620,Z6646,Z2620,Z2620⟩⟩,⟨⟨Z290,Z3824,Z7568,Z290⟩,⟨Z1075,(R Z5315 u100 100),Z1075,Z1075⟩,⟨Z1960,Z5978,Z1960,Z1960⟩,⟨Z2771,(R Z6787 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z473,Z4352,Z7772,Z473⟩,⟨(R u121 Z1276 121),Z5474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z6878,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,(R Z4646 u127 127),Z657,Z657⟩,⟨Z1447,(R (R Z5671 u100 100) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6410,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7020,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7398 u80 80),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5046 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5825 u120 120),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2655,(R Z6716 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3880,Z7608,(R u7 Z316 7)⟩,⟨Z1115,Z5371,Z1115,Z1115⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6018,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z2837,Z6808,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z523 76),(R Z4471 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1339 u94 94),(R Z5498 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z6240,Z2245,Z2245⟩,⟨(R Z3120 u128 128),Z6895,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4696,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u32 32),(R Z5698 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6460,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3447,(R Z7078 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R Z7446 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z984 20),(R Z5234 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1873,(R Z5847 u120 120),Z1873,Z1873⟩,⟨(R u20 Z2675 20),Z6745,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4108,Z7654,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6064,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z6830,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4519,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1373,(R Z5539 u120 120),Z1373,Z1373⟩,⟨(R u76 Z2275 76),(R Z6304 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3231,(R Z6937 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4728 u120 120) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5740 u120 120),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 Z2538 121),Z6524,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,Z7160,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7232,(R u1 Z15 1)⟩,⟨(R u20 Z875 20),Z4961,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨Z2596,Z6602,Z2596,Z2596⟩⟩,⟨⟨Z259,Z3780,Z7523,Z259⟩,⟨Z1050,Z5292,Z1050,Z1050⟩,⟨Z1924,(R (R Z5872 u120 120) u127 127),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z6773,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4291,Z7745,(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),(R Z5430 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u121 Z2964 121),Z6855,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z632,Z4594,Z632,Z632⟩,⟨(R u20 Z1403 20),(R Z5583 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨Z3353,Z6989,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7316,(R u65 Z32 65)⟩,⟨(R Z916 u84 84),(R Z5011 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1763,(R Z5801 u127 127),Z1763,Z1763⟩,⟨Z2637,Z6664,Z2637,Z2637⟩⟩,⟨⟨Z294,Z3837,Z7584,Z294⟩,⟨Z1082,Z5323,Z1082,Z1082⟩,⟨(R u104 Z1965 104),Z5988,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2815 126),Z6793,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4375 u100 100),Z7800,(R u76 Z480 76)⟩,⟨Z1288,(R Z5480 u127 127),Z1288,Z1288⟩,⟨Z2232,Z6192,Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z6883,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,Z4652,Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5678 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6420,Z2404,Z2404⟩,⟨Z3413,Z7032,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R Z7409 u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z972 20),(R Z5053 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1822,(R Z5831 u127 127),Z1822,Z1822⟩,⟨Z2660,Z6721,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),Z3899,Z7614,(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R Z5379 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z6028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2848,Z6812,Z2848,Z2848⟩⟩,⟨⟨Z531,(R Z4486 u100 100),Z531,Z531⟩,⟨Z1349,(R Z5503 u120 120),Z1349,Z1349⟩,⟨Z2253,Z6256,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6900,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4707 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1580 96),(R (R Z5702 u100 100) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2464 64),Z6480,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3456,Z7092,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,(R Z7470 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z988 20),(R Z5256 u100 100),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1879,(R (R Z5851 u120 120) u127 127),Z1879,Z1879⟩,⟨Z2680,Z6751,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z363 71),(R Z4119 u127 127),Z7695,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5401,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6835,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4531,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1377,(R Z5550 u127 127),Z1377,Z1377⟩,⟨(R u76 Z2284 76),(R Z6316 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6955,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4732 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5749 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6536,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z7172,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7250,(R u65 Z19 65)⟩,⟨Z895,(R Z4965 u127 127),Z895,Z895⟩,⟨Z1735,(R Z5786 u120 120),Z1735,Z1735⟩,⟨Z2605,Z6620,Z2605,Z2605⟩⟩,⟨⟨Z267,Z3789,Z7544,Z267⟩,⟨Z1058,(R Z5300 u120 120),Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z5960,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,(R Z6779 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z459,(R Z4311 u127 127),Z7751,Z459⟩,⟨(R u57 Z1239 57),(R Z5452 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6860,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z646,(R Z4620 u127 127),Z646,Z646⟩,⟨Z1424,(R (R Z5660 u100 100) u120 120),Z1424,Z1424⟩,⟨(R u126 Z2377 126),Z6380,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7324,(R u1 Z36 1)⟩,⟨(R u20 Z926 20),Z5029,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1773,(R Z5813 u127 127),Z1773,Z1773⟩,⟨Z2644,Z6700,Z2644,Z2644⟩⟩,⟨⟨Z298,Z3858,Z7589,Z298⟩,⟨(R (R Z1101 u30 30) u54 54),Z5336,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6798,Z2825,Z2825⟩⟩,⟨⟨Z491,Z4399,Z7822,Z491⟩,⟨(R Z1312 u58 58),(R Z5485 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2237,Z6204,Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z6887,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4668,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1490,(R (R Z5684 u100 100) u120 120),Z1490,Z1490⟩,⟨Z2425,Z6436,Z2425,Z2425⟩,⟨Z3425,Z7058,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R Z7415 u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z976 20),Z5204,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1832,(R Z5835 u120 120),Z1832,Z1832⟩,⟨Z2664,Z6727,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),(R Z4075 u100 100),Z7628,(R u71 Z327 71)⟩,⟨Z1129,Z5383,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6040,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2874 u103 103) u120 120),Z6817,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4499 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1363,(R (R Z5507 u120 120) u127 127),Z1363,Z1363⟩,⟨(R Z2264 u12 12),Z6268,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3204 126),Z6922,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4716,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1585 96),(R (R Z5707 u100 100) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u104 Z2491 104),Z6492,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3471,Z7104,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,Z7494,(R Z163 u12 12)⟩,⟨(R u20 Z996 20),Z5268,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1894,(R Z5857 u120 120),Z1894,Z1894⟩,⟨(R u20 Z2685 20),Z6757,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4224,Z7708,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1169 71),(R Z5409 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6094,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6840,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z605,Z4547,Z605,Z605⟩,⟨Z1384,Z5561,Z1384,Z1384⟩,⟨Z2310,(R Z6324 u80 80),Z2310,Z2310⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4928,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6556,Z2560,Z2560⟩,⟨Z3528,Z7181,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7195 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4936 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5765 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6572,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,Z7510,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5282 u120 120),Z1038,Z1038⟩,⟨Z1905,Z5864,Z1905,Z1905⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6765,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,Z7727,(R u65 Z415 65)⟩,⟨Z1177,(R Z5415 u120 120),Z1177,Z1177⟩,⟨Z2177,Z6116,Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z6846,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z620,Z4566,Z620,Z620⟩,⟨Z1390,(R Z5569 u120 120),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R Z6348 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,Z6967,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7293 u80 80),(R u65 Z25 65)⟩,⟨Z909,(R Z4978 u127 127),Z909,Z909⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨Z2612,Z6638,Z2612,Z2612⟩⟩,⟨⟨Z287,Z3808,Z7562,Z287⟩,⟨Z1072,(R Z5310 u120 120),Z1072,Z1072⟩,⟨(R u104 Z1954 104),(R Z5972 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2767,(R Z6784 u80 80),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z467 76),Z4343,Z7766,(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),Z5466,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6168,Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z6867,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,Z4636,Z652,Z652⟩,⟨(R u96 Z1433 96),(R Z5666 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2388 126),Z6400,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7014,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,Z7349,(R u1 Z41 1)⟩,⟨Z961,Z5040,Z961,Z961⟩,⟨Z1805,Z5819,Z1805,Z1805⟩,⟨Z2649,Z6712,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z312 7),Z3866,Z7595,(R u7 Z312 7)⟩,⟨Z1108,(R (R Z5360 u100 100) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z6805,Z2832,Z2832⟩⟩,⟨⟨(R Z518 u12 12),Z4416,Z7842,(R Z518 u12 12)⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨Z2242,Z6228,Z2242,Z2242⟩,⟨Z3117,Z6892,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z713 7),(R Z4684 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1499,(R (R Z5695 u100 100) u120 120),Z1499,Z1499⟩,⟨(R (R Z2448 u103 103) u127 127),Z6448,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3443,(R Z7068 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R Z7437 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z981 20),Z5225,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1841 u40 40),Z5841,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u20 Z2670 20),Z6740,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z335 7),Z4092,Z7641,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5390,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2887 64),Z6823,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4511 u100 100) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1369,(R (R Z5531 u100 100) u127 127),Z1369,Z1369⟩,⟨Z2271,(R Z6294 u80 80),Z2271,Z2271⟩,⟨(R u64 Z3219 64),(R Z6932 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4724 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5730,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 Z2516 57),Z6508,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3503,Z7154,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7213,(R u1 Z12 1)⟩,⟨Z859,Z4952,Z859,Z859⟩,⟨Z1714,Z5772,Z1714,Z1714⟩,⟨Z2590,Z6592,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3775,Z7518,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,Z5288,Z1047,Z1047⟩,⟨(R Z1921 u103 103),(R Z5869 u120 120),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2719,Z6769,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),Z4275,Z7732,(R u65 Z424 65)⟩,⟨(R u20 Z1195 20),Z5426,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2186,Z6130,Z2186,Z2186⟩,⟨(R u121 Z2961 121),Z6850,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,Z4584,Z628,Z628⟩,⟨Z1394,(R Z5578 u120 120),Z1394,Z1394⟩,⟨Z2336,Z6362,Z2336,Z2336⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R Z7303 u80 80),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z5000 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u100 100),Z5797,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2623,Z6648,Z2623,Z2623⟩⟩,⟨⟨Z291,Z3825,Z7572,Z291⟩,⟨Z1076,Z5318,Z1076,Z1076⟩,⟨(R u104 Z1961 104),Z5980,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2803 126),(R Z6789 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4356,Z7773,(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),Z5477,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6180,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z6879,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,(R Z4647 u127 127),Z663,Z663⟩,⟨Z1461,(R Z5672 u100 100),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6412,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7023,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R Z7400 u80 80),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z5047,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5827 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2656,Z6717,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3881,Z7609,(R u7 Z317 7)⟩,⟨Z1118,(R Z5372 u127 127),Z1118,Z1118⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z6020,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨Z2839,Z6809,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z525 76),(R Z4473 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1340 u94 94),Z5499,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨Z3121,Z6897,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z720 7),(R Z4699 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u32 32),(R (R Z5699 u100 100) u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6464,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3451,(R Z7079 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R Z7454 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z985 20),(R Z5248 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1874,Z5848,Z1874,Z1874⟩,⟨(R u20 Z2676 20),Z6746,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4111 u120 120),Z7683,(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5396 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z6831,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4523,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1374,(R Z5541 u127 127),Z1374,Z1374⟩,⟨(R u76 Z2278 76),(R Z6308 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3237 u61 61),(R Z6939 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z4729 u127 127),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5741,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2541 121),Z6526,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z7167,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7241,(R u1 Z16 1)⟩,⟨(R u20 Z877 20),Z4962,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1729,(R Z5778 u127 127),Z1729,Z1729⟩,⟨Z2598,Z6604,Z2598,Z2598⟩⟩,⟨⟨Z262,Z3782,Z7529,Z262⟩,⟨Z1053,(R Z5295 u120 120),Z1053,Z1053⟩,⟨Z1931,Z5954,Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z6775,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4292,Z7747,(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),(R Z5444 u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6142,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6856,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z635,Z4595,Z635,Z635⟩,⟨(R u20 Z1409 20),(R Z5584 u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2345,Z6372,Z2345,Z2345⟩,⟨Z3355,Z6990,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z7320,(R u65 Z33 65)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨(R Z1764 u100 100),(R Z5806 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2638,Z6666,Z2638,Z2638⟩⟩,⟨⟨Z295,Z3840,Z7585,Z295⟩,⟨Z1088,(R Z5324 u120 120),Z1088,Z1088⟩,⟨(R u104 Z1966 104),Z5990,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2816 126),Z6794,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4383,Z7801,(R u76 Z481 76)⟩,⟨Z1302,Z5481,Z1302,Z1302⟩,⟨Z2233,Z6196,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4659,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1484,(R (R Z5679 u100 100) u127 127),Z1484,Z1484⟩,⟨Z2407,Z6422,Z2407,Z2407⟩,⟨Z3415,Z7045,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R Z7411 u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),(R Z5054 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1826,(R Z5832 u120 120),Z1826,Z1826⟩,⟨Z2661,Z6723,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),Z3931,Z7616,(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z5380,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2850,Z6814,Z2850,Z2850⟩⟩,⟨⟨Z545,(R Z4487 u100 100),Z545,Z545⟩,⟨Z1352,Z5504,Z1352,Z1352⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6909,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4708 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1581 96),(R (R Z5704 u100 100) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u64 Z2473 64),Z6484,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3458,Z7093,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3732,Z7490,Z141⟩,⟨(R u20 Z989 20),(R (R Z5257 u100 100) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1885,(R Z5852 u127 127),Z1885,Z1885⟩,⟨(R u20 Z2681 20),Z6753,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4120 u127 127),Z7696,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5402 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6080,Z2151,Z2151⟩,⟨(R u121 Z2949 121),Z6837,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,Z4536,Z599,Z599⟩,⟨Z1378,Z5555,Z1378,Z1378⟩,⟨(R u76 Z2287 76),(R Z6318 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6957,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4921,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5750 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6542,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z7173 u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7269,(R u65 Z20 65)⟩,⟨Z897,(R Z4967 u100 100),Z897,Z897⟩,⟨Z1743,(R (R Z5787 u120 120) u127 127),Z1743,Z1743⟩,⟨Z2607,Z6622,Z2607,Z2607⟩⟩,⟨⟨Z268,Z3801,Z7548,Z268⟩,⟨Z1060,Z5301,Z1060,Z1060⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5962,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2758,(R Z6780 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z460,(R Z4312 u127 127),Z7752,Z460⟩,⟨(R u57 Z1242 57),(R (R Z5453 u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩,⟨⟨Z647,Z4623,Z647,Z647⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5661 u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u126 Z2380 126),Z6386,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7325,(R u1 Z37 1)⟩,⟨Z928,Z5031,Z928,Z928⟩,⟨Z1787,(R Z5814 u120 120),Z1787,Z1787⟩,⟨Z2645,Z6702,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),Z3859,Z7590,(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5337 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6000,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z6799,Z2826,Z2826⟩⟩,⟨⟨Z493,Z4404,Z7827,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5486,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2238,Z6208,Z2238,Z2238⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4671 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5686 u100 100) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2426,Z6438,Z2426,Z2426⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R Z7416 u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z977 20),Z5206,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1833,(R (R Z5836 u120 120) u127 127),Z1833,Z1833⟩,⟨Z2665,Z6728,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z4082,Z7629,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5386,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),(R Z6044 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),Z6818,(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4503 u100 100) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1364,(R Z5508 u127 127),Z1364,Z1364⟩,⟨(R Z2265 u12 12),Z6272,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3205 126),Z6923,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4719 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,(R Z5714 u120 120),Z1590,Z1590⟩,⟨(R (R Z2503 u80 80) u128 128),Z6496,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3472,Z7133,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3738,Z7497,(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,(R Z5274 u120 120),Z1023,Z1023⟩,⟨Z1895,(R Z5860 u120 120),Z1895,Z1895⟩,⟨(R u20 Z2686 20),Z6758,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z387,Z4231,Z7709,Z387⟩,⟨(R u71 Z1171 71),(R Z5411 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6100,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6841,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z606,Z4548,Z606,Z606⟩,⟨Z1385,Z5562,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6328 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z6962,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2563,Z6560,Z2563,Z2563⟩,⟨Z3530,Z7184,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39880 ok39880)
