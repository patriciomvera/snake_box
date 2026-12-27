import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s17086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117004865827602504) (lf 57349) (lf 57349)) (node (lf 1387139475112869924) (lf 1130531062570352702) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 62129454243913) (lf 1053936877918584843)) (node (node (lf 2214731789) (lf 9150593983432754987092) (lf 2214731789) (lf 2214731789)) (node (lf 12819316918) (lf 882780301137838088) (lf 12819316918) (lf 12819316918)) (lf 2056371) (lf 819740902544556060)) (node (node (lf 18143888236565) (lf 1080990362862747750) (lf 18143888236565) (lf 18143888236565)) (node (lf 1974497) (lf 6051225692985136201750) (lf 1974497) (lf 1974497)) (lf 3383707) (lf 123159530176596)) (node (node (lf 12215181474) (lf 137998776188950) (lf 12215181474) (lf 12215181474)) (node (lf 14832853205) (lf 882798990151155754) (lf 14832853205) (lf 14832853205)) (lf 3195211) (lf 8265060178308352278580))) (node (node (node (lf 2483101701) (lf 1053965465221333064) (lf 2483101701) (lf 2483101701)) (node (lf 105015642841239) (lf 134704670687320) (lf 105015642841239) (lf 105015642841239)) (lf 1630363545429098570) (lf 131948912115723)) (node (node (lf 7748434236364146507923) (lf 8412724221582542372950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 6051225687487578062860) (lf 46734412161093) (lf 46734412161093)) (lf 8523800631) (lf 1116978477951549468)) (node (node (lf 6375612447) (lf 1103478674856214536) (lf 6375612447) (lf 6375612447)) (node (lf 1531272257522516036) (lf 828746997589868570) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227927) (lf 126458870415456)) (node (node (lf 1417261) (lf 137999849668640) (lf 1417261) (lf 1417261)) (node (lf 1843297) (lf 972878680487936056) (lf 1843297) (lf 1843297)) (lf 3490139) (lf 1008905281033994292))) (node (node (node (lf 73735) (lf 8265096220299510841420) (lf 73735) (lf 73735)) (node (lf 1515703) (lf 6051207670890045292552) (lf 1515703) (lf 1515703)) (lf 8855504637150434525356) (lf 1053962166686400523)) (node (node (lf 84023517546408279781031942) (lf 1008926171754922074) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736542807803314182) (lf 6789167508031340363788) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1121531563521933528) (lf 12080627764)) (node (node (lf 11208532131) (lf 137997836992520) (lf 11208532131) (lf 11208532131)) (node (lf 135254360342678) (lf 118753564753952) (lf 135254360342678) (lf 135254360342678)) (lf 3227943) (lf 136355548954736)) (node (node (lf 8707709974640019669132) (lf 137999715745828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1876069) (lf 118753161986118) (lf 1876069) (lf 1876069)) (lf 3539307) (lf 9150548930943806783542))) (node (node (node (lf 95118293049477) (lf 1053954471447314508) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150620029082) (lf 747672311242735624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 974899) (lf 10469572636)) (node (node (lf 118759605059732) (lf 8855473106447699329120) (lf 118759605059732) (lf 118759605059732)) (node (lf 12175328519691862294538) (lf 76973196689420) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1126034063100707004) (lf 13690830920)) (node (node (lf 125906229436579) (lf 1130488178797658132) (lf 125906229436579) (lf 125906229436579)) (node (lf 136904298930389) (lf 7969759143044550311974) (lf 136904298930389) (lf 136904298930389)) (lf 3473717) (lf 8634085127377715462188)) (node (node (lf 16174686381) (lf 138000118562858) (lf 16174686381) (lf 16174686381)) (lf 1892455) (lf 3383707) (lf 9150539925943575281722)))) (node (node (node (node (lf 286739) (lf 1053958868151468104) (lf 286739) (lf 286739)) (node (lf 99517816152213) (lf 134703328510020) (lf 99517816152213) (lf 99517816152213)) (lf 66527500738633) (lf 963869282075574283)) (node (node (lf 3288604689) (lf 1026937271729553492) (lf 3288604689) (lf 3288604689)) (node (lf 12752224440) (lf 74774173237256) (lf 12752224440) (lf 12752224440)) (lf 9224480056518695862450) (lf 1116978477548503068)) (node (node (lf 1279038238836817932) (lf 1117021358905032810) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5839167571) (lf 1044917583901622294) (lf 5839167571) (lf 5839167571)) (lf 3293449) (lf 14228111444)) (node (node (lf 1400875) (lf 137998776516630) (lf 1400875) (lf 1400875)) (node (lf 15101305037) (lf 93465870909482) (lf 15101305037) (lf 15101305037)) (lf 3375445) (lf 9150539922645040398388))) (node (node (node (lf 4630683653) (lf 1117018059967332424) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925158) (lf 134705744560232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 137454793089194) (lf 981896874993221643)) (node (node (lf 10537312403) (lf 9150593984532266614870) (lf 10537312403) (lf 10537312403)) (node (lf 125907840311491) (lf 747674506507845644) (lf 125907840311491) (lf 125907840311491)) (lf 16712130791) (lf 128654404042796)) (node (node (lf 4228112407) (lf 1103489669972656136) (lf 4228112407) (lf 4228112407)) (node (lf 9003002018649834406036) (lf 792718203121172506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244315) (lf 15033417824)) (node (node (lf 26941055082509) (lf 138001460477984) (lf 26941055082509) (lf 26941055082509)) (node (lf 6913040483) (lf 101161378594872) (lf 6913040483) (lf 6913040483)) (lf 3514795) (lf 1080962875072053300))) (node (node (node (lf 1122313) (lf 963882478899740748) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 8559964864919107715080) (lf 16711622837) (lf 16711622837)) (lf 69826438324327) (lf 1080987063388209163)) (node (node (lf 10134659209) (lf 1035947769519194202) (lf 10134659209) (lf 10134659209)) (node (lf 40136939708425) (lf 6789194529629104635916) (lf 40136939708425) (lf 40136939708425)) (lf 2056427) (lf 117659958689846)) (node (node (lf 11476983971) (lf 1103472078054785036) (lf 11476983971) (lf 11476983971)) (node (lf 66526426882133) (lf 8560054952304818077732) (lf 66526426882133) (lf 66526426882133)) (lf 3375405) (lf 8264961094718503436332)) (node (node (lf 7449485359) (lf 1130496976098770982) (lf 7449485359) (lf 7449485359)) (node (lf 1603338648727339044) (lf 127550328913990) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359091) (lf 8855446061760190873654))) (node (node (node (lf 94568470126724) (lf 8265105231896812109908) (lf 94568470126724) (lf 94568470126724)) (node (lf 12685107373) (lf 765686708141637640) (lf 12685107373) (lf 12685107373)) (lf 1666396739890462770) (lf 126454307012636)) (node (node (lf 50029725442067) (lf 9150639026026098540640) (lf 50029725442067) (lf 50029725442067)) (node (lf 182524098199564) (lf 6493929535256949604372) (lf 182524098199564) (lf 182524098199564)) (lf 14093884494345342271550) (lf 15301640264)) (node (node (lf 125906229436549) (lf 1103483073708097556) (lf 125906229436549) (lf 125906229436549)) (node (lf 1117015867454570708) (lf 91264431734822) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211577) (lf 1053936879261270060)) (node (node (lf 3959857203) (lf 138000521019440) (lf 3959857203) (lf 3959857203)) (lf 61029808136231) (lf 1008892084880637963) (lf 8486484160886587736122)))) (node (node (node (node (lf 1597573) (lf 1008923970718318664) (lf 1597573) (lf 1597573)) (node (lf 9002857884217955877012) (lf 16844931142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136905372803303) (lf 102259413696523)) (node (node (lf 10134659219) (lf 9150666041026793046100) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 8560262102494514708488) (lf 1597507) (lf 1597507)) (lf 2007221) (lf 8265105201110486532124)) (node (node (lf 121506572181645) (lf 1103464381204840456) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698586323) (lf 747680006213517334) (lf 14698586323) (lf 14698586323)) (lf 3162383) (lf 14362329174)) (node (node (lf 102815948431523) (lf 1130500273828397082) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738461) (lf 1044928579421143082) (lf 14832738461) (lf 14832738461)) (lf 3490133) (lf 8265123228703135580212))) (node (node (node (lf 11074084997) (lf 1117019159478976584) (lf 11074084997) (lf 11074084997)) (node (lf 1515577) (lf 6124949611188743929864) (lf 1515577) (lf 1515577)) (lf 15906726093) (lf 1080976068271767563)) (node (node (lf 14295474325) (lf 9150639020528540401750) (lf 14295474325) (lf 14295474325)) (node (lf 1026937276964839618) (lf 1044912086343483404) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16577781943) (lf 112162266251316)) (node (node (lf 10625756950164884652048) (lf 137997836697608) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1761367) (lf 972862188216320026) (lf 1761367) (lf 1761367)) (lf 3522845) (lf 15301853284)) (node (node (lf 1351106279510409228) (lf 134704670638112) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15772459235) (lf 1044936275599802424) (lf 15772459235) (lf 15772459235)) (lf 3457381) (lf 8265060179407863906358))) (node (node (node (lf 106507) (lf 8412724216084984234060) (lf 106507) (lf 106507)) (node (lf 34638576050203) (lf 693629115714191368) (lf 34638576050203) (lf 34638576050203)) (lf 1657386792662138928) (lf 1080989262411497483)) (node (node (lf 14563860617) (lf 1080983765792981082) (lf 14563860617) (lf 14563860617)) (node (lf 57730333745221) (lf 882782497745174540) (lf 57730333745221) (lf 57730333745221)) (lf 2056413) (lf 131953610063926)) (node (node (lf 15235113123) (lf 1130507969470382092) (lf 15235113123) (lf 15235113123)) (node (lf 53332287332425) (lf 7231952429390097743908) (lf 53332287332425) (lf 53332287332425)) (lf 3522861) (lf 1116987273641525292)) (node (node (lf 4228243495) (lf 137999849963558) (lf 4228243495) (lf 4228243495)) (node (lf 128108474425509) (lf 127550731649118) (lf 128108474425509) (lf 128108474425509)) (lf 3252619) (lf 1053942376819408950))) (node (node (node (lf 918828892453707908) (lf 963886876946251860) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1548445) (lf 7969822176946659196936) (lf 1548445) (lf 1548445)) (lf 2007251) (lf 10470015004)) (node (node (lf 102814874558611) (lf 1117015861346893920) (lf 102814874558611) (lf 102814874558611)) (node (lf 15906480325) (lf 693635711441780756) (lf 15906480325) (lf 15906480325)) (lf 991345) (lf 1032264)) (node (node (lf 1026919682161262724) (lf 137998642298900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1558297154224275482) (lf 972868785286086694) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440955) (lf 8264961099116549947444)) (node (node (lf 12148170915) (lf 1103509463866605616) (lf 12148170915) (lf 12148170915)) (lf 127558852821158) (lf 12080021515) (lf 1008908579568877626)))) (node (node (node (node (lf 106663500726404) (lf 117656200593480) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307581975) (lf 134705744511046) (lf 34638307581975) (lf 34638307581975)) (lf 136355080093924) (lf 102263037575179)) (node (node (lf 10403111059) (lf 8634058128869695373398) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 6789068428839538032652) (lf 14161584323) (lf 14161584323)) (lf 8121147479) (lf 9150638988642703196188)) (node (node (lf 990895282651873420) (lf 137997836353544) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430134467) (lf 8560117995003019984918) (lf 14430134467) (lf 14430134467)) (lf 3293455) (lf 131956025983066)) (node (node (lf 128654404575394) (lf 137999044821018) (lf 128654404575394) (lf 128654404575394)) (node (lf 69825498701911) (lf 7969876246530466807864) (lf 69825498701911) (lf 69825498701911)) (lf 3490135) (lf 8486511179185817124916))) (node (node (node (lf 13221601413) (lf 128651317035080) (lf 13221601413) (lf 13221601413)) (node (lf 171531867463732) (lf 5534689829625983565832) (lf 171531867463732) (lf 171531867463732)) (lf 16175177901) (lf 116556688949259)) (node (node (lf 117110136348821) (lf 8412724223781565628506) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670172895966150788) (lf 738667309669056524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121147481) (lf 123157382692916)) (node (node (lf 1335331) (lf 137997836861448) (lf 1335331) (lf 1335331)) (node (lf 119311441748119) (lf 93463454760992) (lf 119311441748119) (lf 119311441748119)) (lf 3277089) (lf 15436071014)) (node (node (lf 97318390243469) (lf 1130494776941264932) (lf 97318390243469) (lf 97318390243469)) (node (lf 15504007363) (lf 1044942872669372484) (lf 15504007363) (lf 15504007363)) (lf 3359083) (lf 9150539923744552026166))) (node (node (node (lf 1155085) (lf 9150611993433217990732) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 7969732104954111623176) (lf 105015911276715) (lf 105015911276715)) (lf 16175145137) (lf 136347898544139)) (node (node (lf 14564139157) (lf 8855464099248444571744) (lf 14564139157) (lf 14564139157)) (node (lf 50032947060803) (lf 76972122783756) (lf 50032947060803) (lf 50032947060803)) (lf 2007229) (lf 123157785346106)) (node (node (lf 10773348923200854310916) (lf 134699570413580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564384981) (lf 8560172045895129923620) (lf 14564384981) (lf 14564384981)) (lf 3309873) (lf 8265123224305089069100)) (node (node (lf 1369121227842879504) (lf 1130500274902138922) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9003074085041039229092) (lf 3539321) (lf 1116994970222919738))) (node (node (node (lf 253963) (lf 8412724220483030745172) (lf 253963) (lf 253963)) (node (lf 1564735) (lf 882780298453483528) (lf 1564735) (lf 1564735)) (lf 2023635) (lf 810733703289798684)) (node (node (lf 119859250954395) (lf 1080989263351119972) (lf 119859250954395) (lf 119859250954395)) (node (lf 121509793800333) (lf 7969741118750436147220) (lf 121509793800333) (lf 121509793800333)) (lf 3195139) (lf 131955086458956)) (node (node (lf 10846928735012479320070) (lf 1130494776001740822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 137453719216282) (lf 6789194546121779052586) (lf 137453719216282) (lf 137453719216282)) (lf 3277119) (lf 954862082686779444)) (node (node (lf 12550824083) (lf 138001058218040) (lf 12550824083) (lf 12550824083)) (lf 1908841) (lf 16107044875) (lf 1053944575842664506))))) (node (node (node (node (node (lf 90117) (lf 112158642372680) (lf 90117) (lf 90117)) (node (lf 1387139475112869908) (lf 138001460871230) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 66527500755017) (lf 1080958476085461003)) (node (node (lf 3288473613) (lf 1008922873220038740) (lf 3288473613) (lf 3288473613)) (node (lf 12819341489) (lf 74771757318152) (lf 12819341489) (lf 12819341489)) (lf 1859795) (lf 9150422815860589019164)) (node (node (lf 18143888236557) (lf 1117019159881777254) (lf 18143888236557) (lf 18143888236557)) (node (lf 16175079629) (lf 693636812295585814) (lf 16175079629) (lf 16175079629)) (lf 3178761) (lf 125358553464916)) (node (node (lf 15436406946) (lf 137998776221718) (lf 15436406946) (lf 15436406946)) (node (lf 14832853197) (lf 882798990419591210) (lf 14832853197) (lf 14832853197)) (lf 3244363) (lf 9150503893848021368884))) (node (node (node (lf 4630585349) (lf 1080987063388209224) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 1103509466550960216) (lf 105015642742935) (lf 105015642742935)) (lf 1630361895557480490) (lf 8456306699)) (node (node (lf 1220629) (lf 8486511197877514797142) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 6272586616372495335436) (lf 55530505183301) (lf 55530505183301)) (lf 7986798679) (lf 11543314476)) (node (node (lf 2080595991) (lf 1130500272620437512) (lf 2080595991) (lf 2080595991)) (node (lf 1531272257522515988) (lf 84668703834138) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277079) (lf 128657893703776)) (node (node (lf 26941055131685) (lf 138000118136864) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510338081) (lf 101161378562104) (lf 6510338081) (lf 6510338081)) (lf 3539291) (lf 9150639001836842729524))) (node (node (node (lf 188423) (lf 9150539935839179931724) (lf 188423) (lf 188423)) (node (lf 16711622839) (lf 6124994647185017716744) (lf 16711622839) (lf 16711622839)) (lf 62129856929895) (lf 119855223881739)) (node (node (lf 14429642899) (lf 1026940570264436826) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 765688907433328652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1121531563521933496) (lf 12214403126)) (node (node (lf 11476967587) (lf 1130484879725854732) (lf 11476967587) (lf 11476967587)) (node (lf 1777753) (lf 7231871364596804927524) (lf 1777753) (lf 1777753)) (lf 3260711) (lf 16107159664)) (node (node (lf 8707709976289488437388) (lf 1103500666968145956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57731139264581) (lf 118753564753990) (lf 57731139264581) (lf 57731139264581)) (lf 3285391) (lf 8265123229802647207990))) (node (node (node (lf 112710479093893) (lf 1080976069211586636) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224218816401005428890) (lf 8560036922513145774088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 811091) (lf 119857237147676)) (node (node (lf 118759605059720) (lf 9150621011627589025888) (lf 118759605059720) (lf 118759605059720)) (node (lf 1679437) (lf 5682272796012252938260) (lf 1679437) (lf 1679437)) (lf 8523735103) (lf 14227767368)) (node (node (lf 99517413499013) (lf 137998641659924) (lf 99517413499013) (lf 99517413499013)) (node (lf 15101272277) (lf 8560054953404329705510) (lf 15101272277) (lf 15101272277)) (lf 3506485) (lf 8855446056262632734764)) (node (node (lf 16107577516) (lf 138000118693930) (lf 16107577516) (lf 16107577516)) (lf 61029942616135) (lf 3441023) (lf 954865384040333370)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080980466318344264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716973625493) (lf 1103509465208782916) (lf 101716973625493) (lf 101716973625493)) (lf 66528037642313) (lf 1026919677798285323)) (node (node (lf 1204243) (lf 1035944470984310868) (lf 1204243) (lf 1204243)) (node (lf 12752224432) (lf 1044909887320571912) (lf 12752224432) (lf 12752224432)) (lf 2040053) (lf 85770363273244)) (node (node (lf 86322065875085) (lf 1117024657439916144) (lf 86322065875085) (lf 86322065875085)) (node (lf 6107603027) (lf 6125057705276382412822) (lf 6107603027) (lf 6107603027)) (lf 3178765) (lf 123159664394326)) (node (node (lf 58827831877675) (lf 137999044313114) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101304989) (lf 93464797200426) (lf 15101304989) (lf 15101304989)) (lf 3391829) (lf 954862085505450036))) (node (node (node (lf 4630814725) (lf 125352782102600) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 138004279443560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1126029664987136170) (lf 1008918473160097803)) (node (node (lf 12147925139) (lf 1008923972731666518) (lf 12147925139) (lf 12147925139)) (node (lf 125908377182403) (lf 828739301008474124) (lf 125908377182403) (lf 125908377182403)) (lf 16712130775) (lf 136350985551916)) (node (node (lf 6375596055) (lf 1130511267736879112) (lf 6375596055) (lf 6375596055)) (node (lf 9002984002601856041108) (lf 7231952423892539605018) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440925) (lf 126459138850916)) (node (node (lf 1351106279510458404) (lf 134703328296992) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7181475939) (lf 1044936275599638584) (lf 7181475939) (lf 7181475939)) (lf 3375461) (lf 1116991672091082804))) (node (node (node (lf 1188959098322862084) (lf 8265123241897275113548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16711622837) (lf 693629111553441800) (lf 16711622837) (lf 16711622837)) (lf 69826438324271) (lf 1117015860944044043)) (node (node (lf 12416376981) (lf 9150639022727563657306) (lf 12416376981) (lf 12416376981)) (node (lf 57730333745223) (lf 8560081960708442816524) (lf 57730333745223) (lf 57730333745223)) (lf 2056411) (lf 123157516910646)) (node (node (lf 12013854883) (lf 1130494775330652172) (lf 12013854883) (lf 12013854883)) (node (lf 53332287348809) (lf 6789194542823244169252) (lf 53332287348809) (lf 53332287348809)) (lf 3440941) (lf 9150404810258172526636)) (node (node (lf 3154468903) (lf 1130500274633703462) (lf 3154468903) (lf 3154468903)) (node (lf 1603336999258325028) (lf 1044953867785797706) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424627) (lf 9150593966940080570422))) (node (node (node (lf 112160656171140) (lf 8634040113371674230868) (lf 112160656171140) (lf 112160656171140)) (node (lf 12685107357) (lf 765686708410073096) (lf 12685107357) (lf 12685107357)) (lf 2023669) (lf 128653330300956)) (node (node (lf 50031738724379) (lf 1053965466563592288) (lf 50031738724379) (lf 50031738724379)) (node (lf 1495237412451287052) (lf 6125012668180596998164) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1040505) (lf 15435874376)) (node (node (lf 810742502000967812) (lf 1130504671472320532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1794139) (lf 1044926379994955814) (lf 1794139) (lf 1794139)) (lf 3227961) (lf 9150666019036560490540)) (node (node (lf 3959873587) (lf 138000521052208) (lf 3959873587) (lf 3959873587)) (lf 108203214755541699262988326) (lf 1026906483658555403) (lf 8634058113476532584506)))) (node (node (node (node (lf 1335443) (lf 1053959967663112264) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424645268) (lf 134704670638150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 136905372803301) (lf 954865381221548043)) (node (node (lf 10403094675) (lf 1080980467258097748) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 972852293685411848) (lf 4765294659) (lf 4765294659)) (lf 2023543) (lf 9150548916650155622428)) (node (node (lf 846763051944411276) (lf 1130485978969063432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295916739) (lf 747680007824130070) (lf 14295916739) (lf 14295916739)) (lf 3211535) (lf 123159932829786)) (node (node (lf 129205167038635) (lf 1130507970409906202) (lf 129205167038635) (lf 129205167038635)) (node (lf 8265136760400524181660) (lf 972874282844225584) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3539285) (lf 9150566944242804670516))) (node (node (node (lf 13221568645) (lf 126452293746760) (lf 13221568645) (lf 13221568645)) (node (lf 66524279136309) (lf 7231754255613330292744) (lf 66524279136309) (lf 66524279136309)) (lf 15906726061) (lf 1117004865827602443)) (node (node (lf 12147925125) (lf 9150666042126304673878) (lf 12147925125) (lf 12147925125)) (node (lf 954875284410613892) (lf 6125057699778824273932) (lf 954875284410613892) (lf 954875284410613892)) (lf 16577650871) (lf 116560312827956)) (node (node (lf 1297089471455674396) (lf 1103500665089097736) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 52232641372183) (lf 972867685371379744) (lf 52232641372183) (lf 52232641372183)) (lf 3178785) (lf 128658296356966)) (node (node (lf 97318390292645) (lf 16442441760) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369789635) (lf 101162452500536) (lf 15369789635) (lf 15369789635)) (lf 3506533) (lf 9150503894947532996662))) (node (node (node (lf 221195) (lf 8634085144969901506636) (lf 221195) (lf 221195)) (node (lf 1414164371814629418) (lf 747672307484590088) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16175177961) (lf 1080992560946429963)) (node (node (lf 14564139159) (lf 1117012562812010586) (lf 14564139159) (lf 14564139159)) (node (lf 48933166948361) (lf 76970780573708) (lf 48933166948361) (lf 48933166948361)) (lf 2056381) (lf 136351656640566)) (node (node (lf 1351717) (lf 134699570216972) (lf 1351717) (lf 1351717)) (node (lf 66526963769429) (lf 828752496087728164) (lf 66526963769429) (lf 66526963769429)) (lf 3178801) (lf 9150539918246993887276)) (node (node (lf 7449468967) (lf 137999850127398) (lf 7449468967) (lf 7449468967)) (lf 130307766132901) (lf 3375481) (lf 9150666024534118629430))) (node (node (node (lf 139275) (lf 8265123246295321624660) (lf 139275) (lf 139275)) (node (lf 12685058221) (lf 828737104535552008) (lf 12685058221) (lf 12685058221)) (lf 2007219) (lf 8855211860285916020764)) (node (node (lf 120409073885339) (lf 8634112179761805312100) (lf 120409073885339) (lf 120409073885339)) (node (lf 13758931085) (lf 828743699054985236) (lf 13758931085) (lf 13758931085)) (lf 991329) (lf 116561923440716)) (node (node (lf 8412526040113556504708) (lf 1130488178931875862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1558295504352788506) (lf 8560262118987189125158) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723) (lf 9150404814656219037748)) (node (node (lf 12148170899) (lf 138000521347120) (lf 12148170899) (lf 12148170899)) (lf 1108013067185963174) (lf 13690830859) (lf 8634112156672061128762)))) (node (node (node (node (lf 1089541) (lf 1117012562409111624) (lf 1089541) (lf 1089541)) (node (lf 105015777091751) (lf 16845226054) (lf 105015777091751) (lf 105015777091751)) (lf 136355549880550) (lf 112155286896651)) (node (node (lf 12013723795) (lf 8855419057754612645974) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 675616912067182604) (lf 15235326147) (lf 15235326147)) (lf 8121147447) (lf 1053928083168247836)) (node (node (lf 990895282651824268) (lf 1130493675550572552) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14430134419) (lf 828744802190688278) (lf 14430134419) (lf 14430134419)) (lf 3195157) (lf 136354072559706)) (node (node (lf 128655344107691) (lf 137999044952090) (lf 128655344107691) (lf 128655344107691)) (node (lf 69825364451415) (lf 882806688343162936) (lf 69825364451415) (lf 69825364451415)) (lf 3359067) (lf 8634085131775761973300))) (node (node (node (lf 11074183301) (lf 1117024657037197384) (lf 11074183301) (lf 11074183301)) (node (lf 12416639157) (lf 5682263782215928414216) (lf 12416639157) (lf 12416639157)) (lf 15906676941) (lf 1008923970718318603)) (node (node (lf 7822230220957683957892) (lf 8634085152666482901082) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1026937276964839556) (lf 8560027917512914272268) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13872496543862660726840) (lf 125356405981236)) (node (node (lf 2617548835) (lf 1103509461182251016) (lf 2617548835) (lf 2617548835)) (node (lf 135804250415255) (lf 101159767834656) (lf 135804250415255) (lf 135804250415255)) (lf 3178789) (lf 131957099724906)) (node (node (lf 130304007577765) (lf 1103478676735262756) (lf 130304007577765) (lf 130304007577765)) (node (lf 15504007331) (lf 1044942872669405252) (lf 15504007331) (lf 15504007331)) (lf 3441003) (lf 954863185017077814))) (node (node (node (lf 42334217805837) (lf 1026932873683042380) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015911276699) (lf 6272640657369000624136) (lf 105015911276699) (lf 105015911276699)) (lf 132506990739632) (lf 94568469331996)) (node (node (lf 14564139145) (lf 9150612004428334268512) (lf 14564139145) (lf 14564139145)) (node (lf 58829979623499) (lf 1044912086343827468) (lf 58829979623499) (lf 58829979623499)) (lf 1941725) (lf 131953878499386)) (node (node (lf 10773348927598900822020) (lf 137998105296908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 136904298930391) (lf 90166262317092) (lf 136904298930391) (lf 136904298930391)) (lf 3375413) (lf 9150566939844758159404)) (node (node (lf 11216124826914795126800) (lf 1130507971483648042) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9003056068993060733092) (lf 3187075) (lf 102263037689914))) (node (node (node (lf 385055) (lf 8486511196778003169364) (lf 385055) (lf 385055)) (node (lf 69823216705591) (lf 882780298721918984) (lf 69823216705591) (lf 69823216705591)) (lf 2023603) (lf 819740898920677404)) (node (node (lf 981886983818403986) (lf 1117018060370149476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1062970472097415308) (lf 7969786154746709934100) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3219847) (lf 136353133035596)) (node (node (lf 10847144907794593103878) (lf 1130496975025029142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1126020867820241050) (lf 8560081977201117233194) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3547567) (lf 1008905279020531764)) (node (node (lf 1482805) (lf 138001460543550) (lf 1482805) (lf 1482805)) (lf 66527500755045) (lf 16643981323) (lf 9150666026733141884986))))) (node (node (node (node (node (lf 155653) (lf 963886874261880904) (lf 155653) (lf 155653)) (node (lf 1387137825643986964) (lf 134703328313412) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66528037642341) (lf 98960878764043)) (node (node (lf 2214731785) (lf 8855464092651374805076) (lf 2214731785) (lf 2214731785)) (node (lf 12819308721) (lf 972852292208869384) (lf 12819308721) (lf 12819308721)) (lf 1859763) (lf 837755301054070812)) (node (node (lf 15944730714125) (lf 9150666053121420951658) (lf 15944730714125) (lf 15944730714125)) (node (lf 16107962572) (lf 738672804677025814) (lf 16107962572) (lf 16107962572)) (lf 3227913) (lf 131955623329876)) (node (node (lf 126456052375714) (lf 134700241502230) (lf 126456052375714) (lf 126456052375714)) (node (lf 14832853149) (lf 8560172049193664806954) (lf 14832853149) (lf 14832853149)) (lf 3457357) (lf 918833288486420532))) (node (node (node (lf 1409392645) (lf 1117015860944044104) (lf 1409392645) (lf 1409392645)) (node (lf 135802505322663) (lf 16442572894) (lf 135802505322663) (lf 135802505322663)) (lf 13355938164155175485482) (lf 954875276826345483)) (node (node (lf 46732801187861) (lf 8634085150467459645526) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042054213) (lf 6789095450437302304780) (lf 55531042054213) (lf 55531042054213)) (lf 7986798647) (lf 123156845821996)) (node (node (lf 4228112411) (lf 1130504670667014152) (lf 4228112411) (lf 4228112411)) (node (lf 1531270608053633044) (lf 7969732114849716273178) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293463) (lf 131956428636256)) (node (node (lf 26941055131661) (lf 138000520839200) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101305049) (lf 1044936275599605816) (lf 15101305049) (lf 15101305049)) (lf 3277151) (lf 1053941277307781172))) (node (node (node (lf 319495) (lf 954875279644983372) (lf 319495) (lf 319495)) (node (lf 16711622839) (lf 675614715594063880) (lf 16711622839) (lf 16711622839)) (lf 69826572574827) (lf 1026943867054456843)) (node (node (lf 14429905047) (lf 8634112174264247173210) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964805) (lf 765688908775505932) (lf 48933166964805) (lf 48933166964805)) (lf 1121531563521802424) (lf 112162400469046)) (node (node (lf 12013838499) (lf 1130488178260787212) (lf 12013838499) (lf 12013838499)) (node (lf 53332287348821) (lf 7969741127546529169444) (lf 53332287348821) (lf 53332287348821)) (lf 3309863) (lf 16644030584)) (node (node (lf 3288719403) (lf 1103509463061299236) (lf 3288719403) (lf 3288719403)) (node (lf 57731139018789) (lf 1044953867785797702) (lf 57731139018789) (lf 57731139018789)) (lf 3408241) (lf 981884782781349942))) (node (node (node (lf 112711552835717) (lf 1117004866230616140) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548475) (lf 747672312316477448) (lf 1548475) (lf 1548475)) (lf 811059) (lf 123155772080156)) (node (node (lf 118759605043336) (lf 1035951068054077536) (lf 118759605043336) (lf 118759605043336)) (node (lf 42336231399437) (lf 675621310113693716) (lf 42336231399437) (lf 42336231399437)) (lf 8523604031) (lf 14362001480)) (node (node (lf 125906229502117) (lf 1103472078591655956) (lf 125906229502117) (lf 125906229502117)) (node (lf 16711885013) (lf 882796791127900198) (lf 16711885013) (lf 16711885013)) (lf 3522869) (lf 9150593961442522431532)) (node (node (lf 1466419) (lf 1130507971886301232) (lf 1466419) (lf 1466419)) (lf 61029942616103) (lf 85766739034123) (lf 9150548933142830039098)))) (node (node (node (node (lf 1204357) (lf 1117009263874179144) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759972) (lf 134703328641092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 132506789404901) (lf 98964502642699)) (node (node (lf 1543675923) (lf 9150639019429028773972) (lf 1543675923) (lf 1543675923)) (node (lf 12752191664) (lf 74774173270024) (lf 12752191664) (lf 12752191664)) (lf 2007269) (lf 918820094346887196)) (node (node (lf 121506572230805) (lf 1130480481410842632) (lf 121506572230805) (lf 121506572230805)) (node (lf 6107619411) (lf 6493992586751244533782) (lf 6107619411) (lf 6107619411)) (lf 3195149) (lf 131955757547606)) (node (node (lf 90068884478223274941366282) (lf 1130494776270176282) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832804045) (lf 8560262121186212380714) (lf 14832804045) (lf 14832804045)) (lf 3424597) (lf 8265105214304626065460))) (node (node (node (lf 9463472261) (lf 1053968763756265544) (lf 9463472261) (lf 9463472261)) (node (lf 9076626847213796245654) (lf 5534653800828964536328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16175177963) (lf 1026932871938015243)) (node (node (lf 10537312389) (lf 8855464093750886432854) (lf 10537312389) (lf 10537312389)) (node (lf 125908377247941) (lf 76970511826956) (lf 125908377247941) (lf 125908377247941)) (lf 16712130743) (lf 11543756844)) (node (node (lf 6375858207) (lf 134699301781512) (lf 6375858207) (lf 6375858207)) (node (lf 9003002017000365523092) (lf 828746998529589274) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693) (lf 131956697071716)) (node (node (lf 1351106279510458380) (lf 16844898336) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7181492323) (lf 8560262128882793775160) (lf 7181492323) (lf 7181492323)) (lf 3391845) (lf 1116992771199664182))) (node (node (node (lf 9740205138888510980100) (lf 9150566957436944203852) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2039993) (lf 6051225685288554807304) (lf 2039993) (lf 2039993)) (lf 1974385) (lf 123153758814219)) (node (node (lf 14563860629) (lf 1053962168028708954) (lf 14563860629) (lf 14563860629)) (node (lf 48933166964745) (lf 828739301948194828) (lf 48933166964745) (lf 48933166964745)) (lf 2056379) (lf 125356540198966)) (node (node (lf 15235080355) (lf 1130496974353940492) (lf 15235080355) (lf 15235080355)) (node (lf 66526963769431) (lf 7969786163542802956324) (lf 66526963769431) (lf 66526963769431)) (lf 3457325) (lf 819749698637578284)) (node (node (lf 4228243499) (lf 1130507971215212582) (lf 4228243499) (lf 4228243499)) (node (lf 1603338648727093284) (lf 127550328913994) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506547) (lf 1008906380545622070))) (node (node (node (lf 112161729912964) (lf 8855401042256591503444) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548469) (lf 8560054936911655288840) (lf 1548469) (lf 1548469)) (lf 2056437) (lf 131951865233436)) (node (node (lf 85231410240267290920763402) (lf 9150666047623862812768) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 182524098150412) (lf 6493947549655459119124) (lf 182524098150412) (lf 182524098150412)) (lf 1040497) (lf 16107044936)) (node (node (lf 1026919682631049378) (lf 1103489670777962516) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 52232909840411) (lf 91266847653926) (lf 52232909840411) (lf 52232909840411)) (lf 3277113) (lf 1080958477025542188)) (node (node (lf 12282405043) (lf 134701986332720) (lf 12282405043) (lf 12282405043)) (lf 128108608643239) (lf 85770362912779) (lf 981886981804605498)))) (node (node (node (node (lf 1597587) (lf 1080981565829988424) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 16442441798) (lf 1499191) (lf 1499191)) (lf 1117024664621465828) (lf 963872580610506763)) (node (node (lf 12013707411) (lf 1117009264277127252) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 1044909887320735752) (lf 5033730115) (lf 5033730115)) (lf 8523817079) (lf 963856090620674076)) (node (node (lf 990878240020267148) (lf 1130488177992351752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295916691) (lf 792716004097916950) (lf 14295916691) (lf 14295916691)) (lf 3244303) (lf 126458467762266)) (node (node (lf 129205167022243) (lf 137999044624410) (lf 129205167022243) (lf 129205167022243)) (node (lf 53332690034775) (lf 882806686732550200) (lf 53332690034775) (lf 53332690034775)) (lf 3359063) (lf 981883683269722164))) (node (node (node (lf 10000375941) (lf 1080992560946430024) (lf 10000375941) (lf 10000375941)) (node (lf 171527639580724) (lf 630578719588712456) (lf 171527639580724) (lf 171527639580724)) (lf 16175177957) (lf 963886874261880843)) (node (node (lf 14295670933) (lf 1080981566769725526) (lf 14295670933) (lf 14295670933)) (node (lf 1026932878448541828) (lf 6272631652368769122316) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1117028512710705334) (lf 117659824472116)) (node (node (lf 10625756950164884652048) (lf 1130522262853320712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103367511432038939215151174) (lf 91264163037216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211553) (lf 131956831289446)) (node (node (lf 97318390292621) (lf 16845094944) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369789603) (lf 1044936276002537528) (lf 15369789603) (lf 15369789603)) (lf 3539301) (lf 918834387998048310))) (node (node (node (lf 352267) (lf 9150593979034708475980) (lf 352267) (lf 352267)) (node (lf 1414164371814629402) (lf 74771757006856) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 132507057856689) (lf 1117021358502264843)) (node (node (lf 12416360585) (lf 8486529217773582450784) (lf 12416360585) (lf 12416360585)) (node (lf 57729259970569) (lf 1044912086343794700) (lf 57729259970569) (lf 57729259970569)) (lf 2007277) (lf 12214845494)) (node (node (lf 55528894341157) (lf 137998105133068) (lf 55528894341157) (lf 55528894341157)) (node (lf 66526426865737) (lf 882795691884707876) (lf 66526426865737) (lf 66526426865737)) (lf 3211569) (lf 954857687458938924)) (node (node (lf 7449600047) (lf 1103509463195516966) (lf 7449600047) (lf 7449600047)) (lf 128108474179749) (lf 3408249) (lf 1080963974583681078))) (node (node (node (lf 253969) (lf 9150566961834990714964) (lf 253969) (lf 253969)) (node (lf 12685058205) (lf 8560117987306438590472) (lf 12685058205) (lf 12685058205)) (lf 2056439) (lf 9150359765465805717532)) (node (node (lf 102265051635858) (lf 1053967665586847844) (lf 102265051635858) (lf 102265051635858)) (node (lf 14832738445) (lf 972858889278324756) (lf 14832738445) (lf 14832738445)) (lf 925793) (lf 125358016593996)) (node (node (lf 1026919682631049348) (lf 137998775877654) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12765570287405265141786) (lf 1044926379995152422) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506491) (lf 819754096684089396)) (node (node (lf 12550856883) (lf 1130522266074546232) (lf 12550856883) (lf 12550856883)) (lf 135255501365414) (lf 15301640203) (lf 1035930177333149754)))) (node (node (node (node (lf 872488965) (lf 119855223881800) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 16845094986) (lf 101717107859607) (lf 101717107859607)) (lf 136355549880548) (lf 123151745351691)) (node (node (lf 12013756563) (lf 9150566962934502342742) (lf 12013756563) (lf 12013756563)) (node (lf 124258908405955) (lf 6051207673089068548108) (lf 124258908405955) (lf 124258908405955)) (lf 8523800679) (lf 9150666010240467468316)) (node (node (lf 2214846491) (lf 1130494775062216712) (lf 2214846491) (lf 2214846491)) (node (lf 14698569923) (lf 882787995034877974) (lf 14698569923) (lf 14698569923)) (lf 3162391) (lf 14630764634)) (node (node (lf 1053944578930204834) (lf 134701180551200) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12913288357932669026334) (lf 882806689416904760) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3440987) (lf 8855446060660679245876))) (node (node (node (lf 13221666949) (lf 131949851967560) (lf 13221666949) (lf 13221666949)) (node (lf 12416639157) (lf 5682272789415183171592) (lf 12416639157) (lf 12416639157)) (lf 15906676909) (lf 1008926169741606923)) (node (node (lf 10256632915856606773254) (lf 8855446081551400173658) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 56630687899719) (lf 747674508923813900) (lf 56630687899719) (lf 56630687899719)) (lf 136905775456473) (lf 128654940913716)) (node (node (lf 2885984291) (lf 1130531058946473992) (lf 2885984291) (lf 2885984291)) (node (lf 135254427492562) (lf 101162452189216) (lf 135254427492562) (lf 135254427492562)) (lf 3195173) (lf 136355146301546)) (node (node (lf 8707709976289488486564) (lf 1103483074781839396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772442819) (lf 8560262135479863541828) (lf 15772442819) (lf 15772442819)) (lf 3457387) (lf 8265105215404137693238))) (node (node (node (lf 80999653353768227677749252) (lf 1035940072937799756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015911211163) (lf 747672309632122888) (lf 105015911211163) (lf 105015911211163)) (lf 974947) (lf 98966515908636)) (node (node (lf 101165137297544) (lf 1026943868799320160) (lf 101165137297544) (lf 101165137297544)) (node (lf 12175256454401242972170) (lf 76973196525580) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 1941693) (lf 136351925076026)) (node (node (lf 99517413499043) (lf 1103509461450686476) (lf 99517413499043) (lf 99517413499043)) (node (lf 15101272279) (lf 972867686848200740) (lf 15101272279) (lf 15101272279)) (lf 3391797) (lf 981879285223211052)) (node (node (lf 11216124826914795126800) (lf 138000118366250) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9003074083391570215076) (lf 3219847) (lf 918836587021303866))) (node (node (node (lf 9961448981879765155846) (lf 8634085149367948017748) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 11732696719070832476190) (lf 7969876220142187741192) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 2056419) (lf 7527091322972686172188)) (node (node (lf 119859250946194) (lf 9150639029324633423974) (lf 119859250946194) (lf 119859250946194)) (node (lf 1843405) (lf 972858889278668820) (lf 1843405) (lf 1843405)) (lf 3285391) (lf 13691240524)) (node (node (lf 10847144912193109417990) (lf 1130507970141470742) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 137453652033690) (lf 828755796233224234) (lf 137453652033690) (lf 137453652033690)) (lf 3211591) (lf 1116991671688036404)) (node (node (lf 29140480991253) (lf 138001460576318) (lf 29140480991253) (lf 29140480991253)) (lf 57731273498697) (lf 1032203) (lf 1116994970625966138))))) (node (node (node (node (node (lf 286725) (lf 1008922871206674504) (lf 286725) (lf 286725)) (node (lf 1387139475112755220) (lf 1103500669115629636) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 62129454227529) (lf 954862082686615563)) (node (node (lf 3288473609) (lf 9150611997831264501844) (lf 3288473609) (lf 3288473609)) (node (lf 104466222612656) (lf 1044909887320539144) (lf 104466222612656) (lf 104466222612656)) (lf 1728691) (lf 1008892084880998428)) (node (node (lf 18143888187405) (lf 1080992561886003306) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728595) (lf 82469680578582) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 136353669906516)) (node (node (lf 15436529831) (lf 137998776385558) (lf 15436529831) (lf 15436529831)) (node (lf 15101305045) (lf 972870983906541610) (lf 15101305045) (lf 15101305045)) (lf 3490125) (lf 8265096207105371308084))) (node (node (node (lf 2483134469) (lf 123153758814280) (lf 2483134469) (lf 2483134469)) (node (lf 135802505322647) (lf 16845226078) (lf 135802505322647) (lf 135802505322647)) (lf 137454793089250) (lf 963882476215304203)) (node (node (lf 10182981046450943836164) (lf 8855446079352376918102) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042086981) (lf 738667307118886924) (lf 55531042086981) (lf 55531042086981)) (lf 7986667575) (lf 126455380754476)) (node (node (lf 6375596059) (lf 1130507969201946632) (lf 6375596059) (lf 6375596059)) (node (lf 1531272257522401300) (lf 747682206847385626) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195163) (lf 136354475212896)) (node (node (lf 24741897609229) (lf 134702522892320) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101296856) (lf 101162452303928) (lf 15101296856) (lf 15101296856)) (lf 3318163) (lf 9150666023434607001652))) (node (node (node (lf 581639) (lf 9150548943038434689100) (lf 581639) (lf 581639)) (node (lf 1515701) (lf 675614717204676616) (lf 1515701) (lf 1515701)) (lf 69826572574823) (lf 1053965465221333003)) (node (node (lf 117659959222418) (lf 8855473103149164445786) (lf 117659959222418) (lf 117659959222418)) (node (lf 57729259987013) (lf 8560054939110678544396) (lf 57729259987013) (lf 57729259987013)) (lf 1121530463204868280) (lf 116560447045686)) (node (node (lf 15235063971) (lf 137998104789004) (lf 15235063971) (lf 15235063971)) (node (lf 48934106603593) (lf 6789167521225479897124) (lf 48934106603593) (lf 48934106603593)) (lf 3195179) (lf 8264952087519248678956)) (node (node (lf 3288719399) (lf 137999716040740) (lf 3288719399) (lf 3288719399)) (node (lf 1603338648727339076) (lf 118754638495814) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3482023) (lf 8412724203990356328502))) (node (node (node (lf 112711552966797) (lf 8043744303011894837332) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107381) (lf 7231889363602151653384) (lf 12685107381) (lf 12685107381)) (lf 679987) (lf 125354795368476)) (node (node (lf 1269787) (lf 8855491120846208843872) (lf 1269787) (lf 1269787)) (node (lf 182524098199620) (lf 6124994653782087483412) (lf 182524098199620) (lf 182524098199620)) (lf 69826438225983) (lf 15033172040)) (node (node (lf 125905692565637) (lf 1130494775867523092) (lf 125905692565637) (lf 125905692565637)) (node (lf 16711950553) (lf 8560172046994641551398) (lf 16711950553) (lf 16711950553)) (lf 3178809) (lf 1008900882987483180)) (node (node (lf 3691421747) (lf 1103489672657010736) (lf 3691421747) (lf 3691421747)) (lf 57731273252903) (lf 963856087935844363) (lf 963872583295090746)))) (node (node (node (node (lf 1335429) (lf 116556688949320) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759956) (lf 138001863524420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136904835916005) (lf 1008906378532012043)) (node (node (lf 1812127763) (lf 1053958869493825620) (lf 1812127763) (lf 1812127763)) (node (lf 12617973936) (lf 972852292611670024) (lf 12617973936) (lf 12617973936)) (lf 2007253) (lf 9150539909450900865052)) (node (node (lf 121506572230797) (lf 1130484879457419272) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430150867) (lf 7231862349700968775702) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 136353804124246)) (node (node (lf 90068884532267569981440010) (lf 1130496975293464602) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832803997) (lf 1044928579018407978) (lf 14832803997) (lf 14832803997)) (lf 3473749) (lf 963869284760207412))) (node (node (node (lf 10000343173) (lf 1080990361923141704) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 5682227753418909384712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726117) (lf 1053954470104891403)) (node (node (lf 12147990677) (lf 8634112172065223917654) (lf 12147990677) (lf 12147990677)) (node (lf 125907840311429) (lf 76970780262412) (lf 125907840311429) (lf 125907840311429)) (lf 16577781975) (lf 12080185396)) (node (node (lf 1297054836638056464) (lf 137997836664840) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 9003002018649834291348) (lf 84668704178202) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490077) (lf 136354743648356)) (node (node (lf 1351104630041640972) (lf 16844931104) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15504023779) (lf 972878681964478520) (lf 15504023779) (lf 15504023779)) (lf 3424613) (lf 100064014434358))) (node (node (node (lf 1122436) (lf 981896877409255500) (lf 1122436) (lf 1122436)) (node (lf 1531963) (lf 6789095448238279049224) (lf 1531963) (lf 1531963)) (lf 7584210993) (lf 1053967664244621323)) (node (node (lf 12416376969) (lf 9150666044325327929434) (lf 12416376969) (lf 12416376969)) (node (lf 57729259986953) (lf 828739304632549388) (lf 57729259986953) (lf 57729259986953)) (lf 2056429) (lf 126456051843126)) (node (node (lf 12013887651) (lf 1103483073171226636) (lf 12013887651) (lf 12013887651)) (node (lf 66526426882121) (lf 8560081973902582349860) (lf 66526426882121) (lf 66526426882121)) (lf 3506477) (lf 837764097147093036)) (node (node (lf 7449468971) (lf 137999849930790) (lf 7449468971) (lf 7449468971)) (node (lf 128108474425541) (lf 1044953868188581976) (lf 128108474425541) (lf 128108474425541)) (lf 3539315) (lf 1035927978309894198))) (node (node (node (lf 112161730035853) (lf 9150548947436481200212) (lf 112161730035853) (lf 112161730035853)) (node (lf 1548461) (lf 828737103193374728) (lf 1548461) (lf 1548461)) (lf 2007267) (lf 136349911810076)) (node (node (lf 85232590831888008332066826) (lf 1080987064327864416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14832738501) (lf 6789095454835348815892) (lf 14832738501) (lf 14832738501)) (lf 1040481) (lf 16643981384)) (node (node (lf 1026915284114751620) (lf 1103500665894404116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1558297154224275530) (lf 1044926379994988582) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035) (lf 1116987274044571692)) (node (node (lf 12550840499) (lf 138000521216048) (lf 12550840499) (lf 12550840499)) (lf 135255501365474) (lf 11543085067) (lf 9150593969139103825978)))) (node (node (node (node (lf 1597603) (lf 1117010363385823304) (lf 1597603) (lf 1597603)) (node (lf 31339772698647) (lf 16845094982) (lf 31339772698647) (lf 31339772698647)) (lf 131957033582820) (lf 1026922976333217803)) (node (node (lf 14161191059) (lf 8265123247394833252438) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 1044909887723470856) (lf 5033746499) (lf 5033746499)) (lf 8121147495) (lf 981870489130188828)) (node (node (lf 990895282651873428) (lf 134699301470216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14698602707) (lf 828744799506333718) (lf 14698602707) (lf 14698602707)) (lf 3260687) (lf 128657491050586)) (node (node (lf 102266125508770) (lf 137999044657178) (lf 102266125508770) (lf 102266125508770)) (node (lf 69825498701915) (lf 882806687000985656) (lf 69825498701915) (lf 69825498701915)) (lf 3424599) (lf 8412724202890844700724))) (node (node (node (lf 11074117765) (lf 1117021358502264904) (lf 11074117765) (lf 11074117765)) (node (lf 1405189058262908980) (lf 8559919828922833928200) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 16175177933) (lf 1053958868151468043)) (node (node (lf 99516339626117) (lf 1117010363788755030) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026937276495052932) (lf 6789140486433576091660) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2039929) (lf 119858847760436)) (node (node (lf 1297089471455674384) (lf 134699301978120) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 103367511405016791359471638) (lf 1044926379994693664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244321) (lf 136354877866086)) (node (node (lf 95119232770189) (lf 16845226016) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772475619) (lf 972885277557702724) (lf 15772475619) (lf 15772475619)) (lf 3457383) (lf 8265096208204882935862))) (node (node (node (lf 614411) (lf 1008918475173527628) (lf 614411) (lf 614411)) (node (lf 1414162721943142426) (lf 6789140484234552836104) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16175177905) (lf 131949851967499)) (node (node (lf 14563844233) (lf 8634103170363527299168) (lf 14563844233) (lf 14563844233)) (node (lf 57730333745161) (lf 76973196492812) (lf 57730333745161) (lf 57730333745161)) (lf 2007261) (lf 119859250413626)) (node (node (lf 10773132750418740527108) (lf 1103500665357533196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 66526963769417) (lf 882795693226885156) (lf 66526963769417) (lf 66526963769417)) (lf 3244337) (lf 9150548925446248644652)) (node (node (lf 1450033) (lf 137999850258470) (lf 1450033) (lf 1450033)) (lf 9003074085041039229124) (lf 3449251) (lf 1008908577555415098))) (node (node (node (lf 385041) (lf 981901275455766612) (lf 385041) (lf 385041)) (node (lf 12684992669) (lf 828737105609293832) (lf 12684992669) (lf 12684992669)) (lf 2023651) (lf 774704906270769180)) (node (node (lf 119857237680274) (lf 9150666049822886068324) (lf 119857237680274) (lf 119857237680274)) (node (lf 15906480269) (lf 7969732111551181389844) (lf 15906480269) (lf 15906480269)) (lf 3187075) (lf 128656551526476)) (node (node (lf 1368103) (lf 1103472078725873686) (lf 1368103) (lf 1368103)) (node (lf 137453719216338) (lf 1044926380397887526) (lf 137453719216338) (lf 137453719216338)) (lf 3522875) (lf 837768495193604148)) (node (node (lf 12550824099) (lf 1103509464403476536) (lf 12550824099) (lf 12550824099)) (lf 135255434215590) (lf 15435874315) (lf 9150639005135377612858)))) (node (node (node (node (lf 1409359877) (lf 1035951066443415624) (lf 1409359877) (lf 1409359877)) (node (lf 105015642841255) (lf 16845226058) (lf 105015642841255) (lf 105015642841255)) (lf 61030076604459) (lf 128649974579211)) (node (node (lf 14161240211) (lf 981902374967394390) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 8559964867118130970636) (lf 1613893) (lf 1613893)) (lf 8523800663) (lf 1080949680932519964)) (node (node (lf 2214846487) (lf 1130496974085505032) (lf 2214846487) (lf 2214846487)) (node (lf 14698569875) (lf 738675003700281370) (lf 14698569875) (lf 14698569875)) (lf 3211543) (lf 125359358771296)) (node (node (lf 128655344099490) (lf 137999715434528) (lf 128655344099490) (lf 128655344099490)) (node (lf 12913288357382577635358) (lf 101160036384824) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3473755) (lf 9150593965840568942644))) (node (node (node (lf 13221798021) (lf 136347898544200) (lf 13221798021) (lf 13221798021)) (node (lf 136901614297269) (lf 675614713043927048) (lf 136901614297269) (lf 136901614297269)) (lf 15906480301) (lf 1053962166686400519)) (node (node (lf 10256777031044682629126) (lf 9150593986731289870426) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027664485213765386246) (lf 8560036924712169029644) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 136904835801273) (lf 136351522422836)) (node (node (lf 2886000675) (lf 134699302109192) (lf 2886000675) (lf 2886000675)) (node (lf 1108004270019068054) (lf 127550328717344) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162407) (lf 15704506474)) (node (node (lf 8707709976289488486540) (lf 1130507971080994852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772442787) (lf 1044942873072304196) (lf 15772442787) (lf 15772442787)) (lf 3506539) (lf 8634040096878999814198))) (node (node (node (lf 81000834017446539126980612) (lf 9150639015030982262860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9224227824150620029098) (lf 747672309900558344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 974931) (lf 100066027552796)) (node (node (lf 118757323341960) (lf 8634112177562782056544) (lf 118757323341960) (lf 118757323341960)) (node (lf 12175328511995280900106) (lf 8560262104693537964044) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1810621) (lf 12483280954)) (node (node (lf 125905692565667) (lf 137998105427980) (lf 125905692565667) (lf 125905692565667)) (node (lf 16711885015) (lf 765703200816054310) (lf 16711885015) (lf 16711885015)) (lf 3424565) (lf 8486511174787770613804)) (node (node (lf 1369155862660497424) (lf 138000118399018) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 9003074085041038983332) (lf 3416479) (lf 8265096210403906191418))) (node (node (node (lf 1140957193) (lf 8855446078252865290324) (lf 1140957193) (lf 1140957193)) (node (lf 12819325111) (lf 8560172030501967134728) (lf 12819325111) (lf 12819325111)) (lf 2056403) (lf 8486322014807327686684)) (node (node (lf 1286173) (lf 9150666050922397696102) (lf 1286173) (lf 1286173)) (node (lf 1974477) (lf 972858889681436692) (lf 1974477) (lf 1974477)) (lf 3318163) (lf 117661971955796)) (node (node (lf 88859811120685952352403462) (lf 1103489670912180246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101305051) (lf 8560118005998136262698) (lf 15101305051) (lf 15101305051)) (lf 3227975) (lf 98964502806580)) (node (node (lf 31339638464533) (lf 138001460740158) (lf 31339638464533) (lf 31339638464533)) (lf 66528037642343) (lf 918828887084204043) (lf 1008918473160097864))))))
set_option maxRecDepth 524288 in
private def p17086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f2615cc2b02f5309602089c78042012a2acc9e318e2271a292c1d513c51426269828a8013010428485a70a8a05e400480071871142602085090a4a30920bec55902f9267e4d18c71133d30fe61f85108a53307c2944c71828631c263ac143037d06d626484cd036a066a0dbc037036e31ce0a1816a98e3132426681b30339259e4b3812e8a3f050428f450f8d4e143a637c08f017931b623e847507dd31ae60b8093023513de0ba84f701b931a60208085023e04bc05e8c1f0a6d315e017804e8e4706e462b40fb801a00b408d80fa8bbf132439f8723049a31a22c5c5df0b151c8e264873f0e4631a6275873c8e47132439f846d08ea13141b384ef0e45319e0f4820298cb13c44834c6383d20802630c4cb099a024c08580fa97c707ac13d825492c7263c20f899683ff2f8c48a415982b2075c0ff4961838a071c4e444f78126305a0acc1d702b213da4a1c96312c2250c080894492c3041c081896092c7258c4c58105128d05de0bb841f135e047c4c14c0383d2300a0bbc9a3023a047c4c7817512f50566000817708fa11d41fb8158989f107c4d74c27899a13240cd81a1189d25e60228c2d02fa0fa44ee4971817a25ea4b3c5370d4f1744282401f808a007a27bc001039213ec353897109ee05d44c689a1023a033c065891d12ce01040808c3c92e31334264805300aa263461789c88d4f02244d044f789f625e400081c9099a132427b89c9033e003c00981431342305c4dc811f131a014c353804f123913de27d8979008600040e480551342022408f807d0a2213dc2998c2712e2252c0d081a3137200dc03480ff025d0306021807d18320302601c201180609522b7c5e10add317e1f488af866622ba62ec089010e246262dc9d107d22842286c5dd0a1931661e48c3588d230d42d54c57806e01a2618c5dd0a8d15662ac854083b727444988c31010e076a62ac02d00d131462e8857e989b04e40cf4c31827e05ea617cc171853004c0cf4c2780aa06940418970984b012c00280bc806300c402744ff89fe01f227ec08f09fa01f260fc5d10a41306629085598ba2145227ec4fd0a2d13fe28c81dd09fe1562507ca0f133204ac4b94a0f8246049c4c34971839230a402180471301257e0298055131d14762ed851c8d4f010c01080850a77012c03e8c270a05147e10d818089f7134c6268c4083ff134c147415989921aa435684490d4d055e26684c90055000626984cf099a1324612895f0a4600040de802b8292067a000c4cd050230940d0800112be271c0da89e3027a148c14289f9042a088c4c48043136e30bc60c80bd0a3a13dc29d81570a3e13ec27c8055005605640108c1e82b3056400583c10522287c14a82b5141d055e00d803502ae07fc4b8402b827a01541798a0f143e00ac14a800a8a4730c44af89c713ae04ec0228001184a133462889f3036a278c02a81cb0a460a0410a8c53985605e2623c51500f9148e00089b7010a311a27ec4fd0a4602f2628c95f13ae30940d084d3099e133426481d7037a067c0098c171336014c6278089136d313e0e380451851313610d828e9897048c05e401f803e012a5f6c21503b307645f681788a7f176c29f495f800230940dc84d3099a0a04012c241051d000661289b712be06842668281042a000407f81031886266a000c081185e014409785330a6a13dc27d851d0a1a01740008005004a007405e8971128203244c445278bba149a624c4d3099e133426481bf0386050c0cf4c25936e309461989e31882312411189d7039604fc10a89b7185e312c0228179025e14fc2ed8532989731244db84d309a20204042895f128200b40ba80690192045a624cc41042a26dc61789890086306405e851d09ee14cc612812f010202144af8c4792823116016804e984b03fc6218c251335310e26684cb01f131062668280987f13dc281804a987b04bc2998c3b89ee144403e4c39817a012c28e85db0a05146e29a85dd0a3530de22c81e2986b17842e44c33899a13240cd4c198116023c60c4c2b8a8a01f427f851882eb13342658c2a82db05b40078174986326dc617c4cd0996047408f899b18562622616c13f02f130ae04c80fc9853076403e85538aa6309e2ed8510984b03fc080810312e2257c01a8068806700cc0274c2382820602610c141030500ce267847d08da00c401983dc983f013c4a04c1d8022005c0b54c1b8066013a60cc99b182f133460ac4cb01f9300e601856e829b052c0a6848898270314116455d8bbe1572607c491181d304625182bd0669303e0f6820e981b12b424582430989302e0a38018981309ac0578c07891607bc125820e980b02c408b430f891e0c3c1ac838f01620ca2601c5e10ab5172e2e584688b3714ac2c6c5d70b191406280859b06dd16862d085a90ae930062c48bff8bc2166a5fec4690b3a175c2e54bfb866a16242cac5e10b29157e2eb855e97f309341444bf7868e2fd6184832097e7003400a82b2828b05140a1826297e3098c5f7c1430331076e0ed8bed8a7e176c2a94263899a098a5f5c26f09c12fa62e1852297cf099c0f7820c828f05140a38488898f122c2634be58156057400c4be392620db449c4be182d2058400c4bdf872209dc2704bdd872213825edc149032d16b62ef85ac97b30e242704bd785b60dca5eac09f01ed2f4e1ca830d06dd) (ReplayFast.packedGroup 6 0x313c4db412988ea11f41fb89e1025a04a20eac05d0bbe1324266899b131a265c4b18057036a067c4a2813900fe09f2093c5df0082049c02a807d0a2a174429081d9083e27440ea898283b301044c481d513ad049e0208127139225ec02b821900fa30644b841d5843202f2096c9e307d22722094c9e3139225ec27382190f9d03a602e84cb099213344c980e913b5049e02e84cb099213344cb89df01d330a407e40c1825204b44c38175133101760608085010e269407480c100fe021403a807700ba014c02084cd050226bc4a38215036a268c4d680010a4a160c2e885210a821a5c4d0822318de25d2074c0c101d202144d440e981d2094402e84cd09961b5a092c9cd12f2132c23e847509920fdc4fd83e9118903a60608087010a2694060807f010a13f2060c0c100ba04940ea800109f6113c07480410092132c26484cd0dae1c7438b84490316107c22281da81d3075406084fb089e0004029804103b201f409380e883b307542668281042a049406084fb089e000428a85d109ca138c02081d889cb15e44e441d581821422092c0c100ba04944f484fb139627cc265847d08ea0fa41fb8714824b03044f480c113ca0494029804113e6075403e85130bba160402e851702ae2764272894a8a2f11d423e83f7099627944e589f313de142e27383e9119113964f282d913e5113e0e8850b0a45076626484cd033e066c09c81a103b105f64b081cb139503060be80c1024a154a060c17d02ae1334060844f0502085411180530082277450d81cf00fa14542e885210ff1113e060817d02ae01741cec9dd143627ec50b82d98996133412884e70fd903061ce817d099a0a04111821502ae0174000844f01820b62225c44b00f9030623a847f06820302227c39d02fa1334140822302ae0174029804112f6073c4c1807d0a4a112e3f985128183014c26584c9011e0ccc44c889f089603021cec17d02ae014c020839d039a01f428985dd0b0205f40ab894a873b05f40ab805d00a601040e6807d0a2617742c0839d13b625e429289fc873b014c020807d00ba132c26684e50a2e170c2d2817d02ae017422784e7073a0e8c4d1494b80ba014c51389e10a4a28723fccc6f1301149614b852485b30b644f0417f824a049c4ff417d8a0a05fc000805302fa273c2668281042a01040e9857f80fa144428a85db0ba2140c2a080410ff105f60bf800100ba039c26984d1099605f44d089d1052e15fc0e789c9036a252c08c88c78206198a0bec17f02fa00023fcc04b000e05e2074c0e913c11a5e2668281042a01040bc8c2d0276267a2bfc17f1342000402e8053008201f461e8513020617744a58581036a14944e4417d82fe1334140821500a601040e983e902fa01f2282c12718f10b060e58c2c82ff05fc4ff812702fe273402e80530082132c23e8475099227f44fd83f703a225e414b83e900fa23144648515088a1744463857f08b20b041678a00873f040c282417f83a21a5c0928053008201f428b85c30b4a0174265847d08ea0fdc0bf89d313ae139c1cf88c9057a20720bfc12500a6010403e85150ba2150402e84cb099213343fc83e90fd22324128827b09ce2784626817e8ff30494029804100fa017426584cd144e113c272c25109ca1fb22bec57d0fe717742c0439f89ce0e7a34bc05d0996285c50d84e70e39169e4a881b513b5156603e8c19017d154e07384cd023a283c4d4854784460a022a2c7350e7611243a14519935e31a44c1450b8392074c4e544fd934606d44a344e38a22176c2818041099213340cf8143138e26e213ec04104f9113e28885db0a0630942ac42d9944e073c0298041099a01f428a85d10a420b644e98281042a088c637898685b3073c0298041027e09f61f48c2a80bb09f402e80851369063e4e98a2708fa11d426484cd142e0fdc1f487f280bb09f45138a1d00a6039c02084cd00ba27fc07489e1039e063c4e98281042a088c50784fd0d2d063e13e8a2701d227840e780530082133414089b5042a04743fc40e980a6010426484cd02ae274c0cf828103a604e410a81790a8a169c28c8c7900f9017613e8a2700ba055c27189e080bb09f45138053024a01040ea807d0a2617742a389d300ba278420f8251027e063a02ec27d144e014c092804103aa01f402e89ef089e07542a9405d8a26177427c85110bb6142c13e80530082132426681b50336067c4ad81a10272007402f805d05b203a400549798002280a2bcc54103a61334140821512f1017e00e805e84fb0db450f89eb13be073c0938053008209f403e8085135d09f61b68a1f13d6277c0e781270082133428a85d10a42150413e8c7713f909f628b85c30af209f450f47f5943e11f423a84cd0fe927ae1b68c3f010e01fc4f581b512a91fd61fb8c5b0fe909f60e7812704f931de140821518f631dc4e84c7b808230b261fc36d143e049c0298041099213340ab819f13a2050c0e989c100fa008461f4c79823a26d263bc22318de1a5a629c1a302b11fe609f8c5289c7094426484cd09c51a5e4c3836d130507360e689db039e280a2abc5df12c6266a292c41f05c1141626584e706da1a5a0e6c1cd0a49138e20f84e30ff1077e28285d10aae077a2a9c07d0aa6077a0e8c1d103a607544e641d193ae07445014c398996276c4ef84e706da232213ec4e704a2)) (q (ReplayFast.packedGroup 6 0x3ea2bbc29b056515b606481aa8ad707b4106456588620e722abc45709c1154e04880c68aa30a6c15b454d842e0f622a0c3b1073914f6216839c846b08d4160453983d2094a299cad307ce2b6a298c01d0095114e22984e08a5f122c2704525828a05aa291c38d09c114861ed855a846b150c21582348a2b085c28a44f789ee0f7228cc2f300d90a6e14d82990911145e353804a8a2b0b042a18be907b107fe0598be480bf014402f4001800207fa025c04100950136020804c81db014c0764179808a05e20c6c055031903be02980ee85bf015c16f42bf808e0afa161c047058505ee022817a817f010c05f42dd80ae0b72170c05705c1144e2eb85ca8a23175c2cb450b8bae16ba284c5d10ad514162bd857689fb15ec2b244fb8af6154227cc57b0a6113de2d4859889cf16a42c844e58b52161a271c5a90a5d13162e385bc8987171c2db44c18b8e1612234c5c70b610f6e2f083da889f17842dc442b8b8615b2214c5c30a71002e2ee800a884f177429e43df8b9e11a21eec5cd08d10f6e2e48468801713e400542c1808a0b021ecc08f0086312a1ebc267180d0ef624683d8842312441084261899a09821cfc48b09810ca62478328873b1324215437989960de21bdc4cb06f50dde265837686fb12341eb432f891a0f7a196c48d07b50cae24683dc85b3123c197427d891e0caa12fc48f065909462648428845f1324213420f8922083a109c49104250836248820c8437122c2614219891613120edc4cd04bd0766265837c83ab12445f341d1800225020e6c001126906d60008930831f0004495417f800224920bec001124505de000891e82af000448e41398002246a096c001123104a60008912824f000448741258002243208ac0011229044e000893c803f047400f40fb877a006200fc0870202259c00f40d188621382064c5c70a99030621d84e080fb045426f81128013085c0044075804e120423a807502ea05f203ac027188201d406080bd00f9030603a8475090203a41168c450182134c2688119099203244a1869b09d61a640688c0c8183155c01380fb0182268a07dc0fb004e134c26881190182132c463894c81f7141402b836d13a627844ad80450396040c0408c3c80eb000426984d10996245448c8075036a0464486810303fe198a03ac0750bbd03a614280268183107c2914075800201d203ec4c9099a067a03ac91f083e2502013c02700ea013c01784d309a2132c26680fa80f713ac3da40758bbe000426484cd1262250420f8c2f123d00ce0098c16804f00cc01381570aad00ce2698033051501760a0816e8067009c0ab895f0002132c264817f0066249c4fe89db135227fc1b68979039a107c31f89fb0a4a16042ee851300fa02046228950806700cc50e8a1f09ce009c0ab89df135e000449884d309a2133c1448c4500ba255408c81c11382040c0d386768067009c019815709a611f423a84cf0512017462281c103c611641f78241030d01761208c22804f009c28440338002134c268894103fe24e448c82d9123e06d408c839f1219009e013899b131a264c240847d08ea0fdc4ca83e9006608bc4b982190f9e139c4cc4033804e01ec4c940278066062403a85a718e226fc01389cd008a27f402981d1099a13240cf813913f60a5c02e897d011e048c00584f90bba144c03e808113510176000892700661334264805d033d01d626680330992067c03a80bd801e013a03dc4cd006613240cf805d00eb11d423e83f70002132c48e8941125e07fc285893880bb004c240847508fe033c11480c701a20cf2019c55700ba01d423e847507ee00cc03d89fd143a287c12884e70fe901ee03d89ff144e094420f818e80f711d423e83f706da0e7403d8125083e25e203dc4cb099a094416c87e913ae0f9c515403388b200cc20b40758002132c26484cd124e24c44a08251083e07fc3f5405d931e278c23e847513ba04b44f083f71871000600080c1099a0a0410a80748003030400084cd0502088c50780bc8003132c26484cd00ba03f4009819f00ba05d40608001017a05dc2ef40758996133407e808b188603fc0ba80bd00ea31a409589b480eb25d4090898680bb03a405e807500f6030402e8041099213344c68991024e30cc0cf81a1050204e45f640e9817a030402e848108ea13341408285045a05d44c58121133102f606080bd099a0a0410d8157024e012427b40bd8182120423a80bd025205d4074817d98820a141164129810a01744c540bd8182132c24084750992133405e8281042a07540ba8c4301fa08b407f801301160a140cf817d0251075602e898d03a6266a05ec1d50996133407e808b0026310c07f8175018201042648281033e0854094805500fa144428a85db0ba214cc290812f017a25d20eac1d500ba26444c6805d132e015c613812683ab030402e8041090211d42668281050a08541168175132e263402b857e8183030428440e9810a021c4d240c18bbe03044bc80e9083e27f2074c0e9018303040ab812702ea132c26680fd0026022c62180ff030208542ef812903aa107c28c41d5931231a44db412992f631a44d1412780ba155a060c05d0bbe132c26484cd0182286c4ca80fd0026067c4ee841f1421030602e80c103a2177c265848108ea132426681d502ea03f411780130116067c09380850252) (ReplayFast.packedGroup 6 0x18de222844911c118ce1cb839910cd0d361a6835710090c6e18d84888c630c2c2cc8c01064118be4698903107e22dc15e8395178518a647483971195108e211859e8aa7154c07146258b7610961d68449084918862518c348c3f02943fc4603854a2fda300c82d106917fe1578167065517e62fc84ed09d624122fccc65121116ee28985ba8beb13ac27887a88b7f16fc27684f10f5517ce46e84eb11b517c646e84ed11b117be2458bea8baf23ac27688e68b9f0d441a988288b8313ac34f45bf8f5213ac3d345b786a20d4c1a288168b53220427588828abf13ac3d0454f88ce080a2a4c49509361dd2227c35106a61df2005c045001510a64d689ae81db023c0764375861a0dd21d1c3850a9d09d613a87e886c309344b9435f84da1c5a174c3851229017e03f805e835f10bc2e7414d87da053203cc0af121901ce126835e8007000c216844f085e19442f8836100a2015c02a843305d2180a001c44f0bf2000c0288057087210d42f8807302da2ae2039c435087216fa001c5f1089e000a016c5b70c91000e0d7854906c20b8c036802d00de03fc039800300f2015c02a855f171629ac59c804b0a0e10a41d181308abf0b8c036800f0331153e07983788a93157c1b041af86c2015c0288055035d139602980550b5106be3298549086a193c0aa81af0a9e139417582a30c3d16fe2fa81550bdd16de27786568abf015c028843d087219442d385bf09ca0bac15186208a93194c21c860088c705540d742e982aa0ba40d7444f89da17f2174c54f09ca0ba21b0c361087617ca1b0c5f500a201541b0844f08c610dc21886530c06169c0aa85b70b81118e227805100aa18c42ff842d02aa18bc0d785d70b4d113e21c843f0c610d86231836100a201540aa81af0a92113c2d3861b0862187a285c1f504510d861b084638bde10fc2f94361880e014c02b805100aa05540d7854b0a92157c2858bff089e0f241e685a708c611941528373040a13c427a80a30c4a10c432a86370c820d8432346258c52189431583610c6506160a0818482f3085c0bc45538aa603924ebc03b0175274e5d58bb5083e2dfa4e8c2a70ab1273e1c38328905b111c222882c939b12c41d783ee9397098c0d98bf088171ba4205872e93930a9c15286e0938f050c0b743bb877600624e0c28104ca098a0a4c1490331198e042804a8cbb09cc331424b8496086a32dc65b0cce055432e414d88ee11bc23e8483029a060a4dfc39102350d06238846b068126e61858320936f0d041b443a5874a13824dacbb31752107c5be452985aa281228bc1d303962e22281c5170a6d002e02a813f00150b461d7837c800b015c0024179827605e2002c087038e30ec2948503000a012a165c2cb05a229e24d7c9af176e0b5c5dc49af85a60b545e249ad85920b3c1668bbc935325141e649a5950e0b1453f49a398a605da4d0c07503690fd620e841b075e0caa1f8c3f508ee0fc229dc01d0a75077e0ef804a85bb0a5c16e499f82aa0f324cdc43506f926661848c10932f09bc0f0828e932b12b44c9c2430435264621e84e08a431484100498f8d2e2262463c277118d26361c284e08cc710f40b28663041913de25184f71821262e0a68180931309ac5ee4987898a167a464c26511910f0e2ad84fd07b617641e184ba9307133413284e0862712cc24442b586260ad24c0c2a5078f0eac1e3493d88be118449e490d847a24324bec4dd09b600d608c8117006a01b24bdc4e50b6501c601c807092f32e7453b82c9174d25d61d583c90d2f1a5c2da497386ca08624b8c26d0419259e5a88b0f042e2d0a4b1c4a9043525861ad892692bf0d9c10c495b854e25561ee895189ce0c824a6c4e707b9252e21a84e0928f2bcc57781031531251623485609287079c101494187560f2249ec3231273080c49ac4fd0b2524c623483c6925f091c14445db8922176a495c2710511249e2558218924b137c147435f89560d7c10c49238292060a381c03900d91bce38186f305461b8a0a7c14f02a2122248fc19903c62476216822e923706cc0a18196923313c4275883c922b0c5c2e4455987560f2a294c0430ab103b609180ed0a5202fa489c03f0031243e04c80c6921b07b413a820e8a5b12b411f82188213016c176852d0211232613f81f503b5231e1c8806702352316125820e91330ea41e447f986120d1419147f5875231623f6c3670fd70e2c1d347e9815e083a38bc0b5048e083a38ac38709c11b5e256841304351a9e18b837a8c7f024c07a436186c218fa34dc42d09c10aee126821885630ac400882ba8d2f13f41004663890a0caa31fc38106220ca22f0c58b0b5a0f1c231832086eb0e6c1ba45dd848e084a211c4c508450a6624183bd06fa00fc14c82b28bb709b427045d7889e15222e8c2ad065508ae25980c50455173e1d8822e8b9b0e0c1bb45cb870a1726079837a8b8f0ed400c45c3876a0ecc00c426984d213822dec0b1065116e605281088b6f13ec0d745b183c20a2a2d7c193073916a60f482568b4f015c02a85a58756108a2ccc30b06e5165e12e82808a5b13042964591801a05aa2c3c38306f5161601c806a8b07124424681708b030edc117457f95ba0fa4569457b8af6295403f8aae8af702140408a348af300b40354541862e0dfc1bb43bf885e150204fc0f501f2027c1bb40fb877e))) (q (q (ReplayFast.packedGroup 6 0x5b45ab450193fe0d141ef8c090746152c28585e30f621d243b887bd0f6e0b6c153815507360c3428085588bc727fc1a283df18120e8c28583ab0a960434250816d0bc6079c352864f06161ffc50d464f908221a416d8b5a8bc70ac43a387810f0e26b45aa450b87561d6444b88730f861e4428584a70612226a2a5c8ab11d623043d08883061a0eac45587670f9a215c253815503ce30d44e844e9975623aa1efc34513fe09ac266839115b6175c34f83ab074627741858c090c9e0934144828f04f2075c1ef84ed0ec6229c3e48155094e0e6c5ce854b0b3a178c0d5836f083e13a21efc8ab0ece1f345d484a702aa079c2a583df036213f402c82050146046a1a2cb0f068919460aa86ac868b01cc27789ff04d61334604865116720e8c42789d910920eac44989db03ce0d12449c4ef0f76079c449484989de1cfa1a2c4ef0756224c1a2884905ce20621a2c30b075613bc2538345129a255416d89e093b313bc4ec878a909f213c3ca889f0f8a233443b82a703ce129c1a2830907562552449c4ef10e2211416d894c8ca313d4277864f0ca222d444987d503ce0eac253834506122554152883c96ab0a9c16d816d16a92ece27389b896b70e6c5ad4b8b928a15624d6c1550d711ffe15387fe92a319242ac494d894e0c345c545018a0216aa425c95113a10c964a683248a171e444d6884a829307d40a4850a9757230442b894b11052ea63e688ab17521e82031c063137d239615289548c6f18dc47288ee961f0e3c5874ba9861a2e760f384a70a252e2e5fe8bd2961f0d8423c8b0e96730e4456d49938952264a44dc1e718690e5e1cb839911352c3e058836506512b6e21b852e953305544ba49878196045a210c9870841280e1928649078d27be0aa89f292970b6c15389b90c62163c07384c51406098a487c2a7137207de32483cc821b04340fb852583de09d20b4c8c109d62a62086c16913fe1234135824d00e60a3c48781e3086a260c209810d129505a613581690a4a09344f1c1e3051d277646084ed117905a60f7824902d1276e3da82e70f5d276627789d90f4a0b9c3bf494b8436037423b80310779205618c8be084eb091c13a416997e2083205bc0b702d208422ddc34506a201cc40a45258b7610d420989ef0a4a0ef2472c44311c907de0fb8653070a09ac266894a91db028c08b482585422fda24cc43510090a6621a832e83ef20b456d8b9d03ee13cc54c8299061613bc27988e1107e0d441508b0f17160c8214cc4f313b507de5ce8adb17122ce44f187cb0b6e22fc47481e710aa0b6c41282a104d623c425084ed11da10d45d4834d093228ac402840d095e00fc14c81f702d51266471849913b92ea621a82db064218c42c780e7098a277451588050a4b00fc29249e389d6230418584eb11c21f344138b7d0caa079c24d823306aa26e421a85890b260f6c27e83ad0402278c4724b9d967216a2173c30b05b60d44150832105ce2e2e260858e9713090413f826b05112dfe007801705652df642b82a1104d22a6154832a9103220c1ab880e8f9f1f2c1a887ac8ef308cc36345bb890a0ed453c45b7917e0c2c440444f889e1df43cf83510f11113e2db844f06ae1de22dbc77b06aa1e1a28dc82511e223a445488e3057a11245e3434d8b7616dc1a6851a8b772df43e785ba96fb21a4440834f100d1f3e1a48355102116ee41283471151146e437834b1019125624a849b092e1f3a0fcc1f9003112661d685ba8263126424d87bc814f029c28d8130929712344a541f7891a13340fb83b509112d0e1b2824d098d2ce6246826b099a0e3c270843515b60c12587c86505b60b9a579c40f12c52bbe058811a95bb09fc120850a93df0df44f7832e95b7123421d89889573125424d87d08d2f118434b4aaf887209a2352c1550d492a6645f84ef11a5076e1cd8397115105260a481da94f3066413146cd84661b3252ac48f086e0e344c14a3589d619e2515c435075e10341be49dd91e227744714a2792a20f1a50fc309143b0a944c0895192a216ca50dcc350ab1285e1a882a5064126262668988942313bc412482d8abe20b22f0c2a70bc1283e235846f07dd280e0c485a4927324e41934a0186ce0e9a486c90d0b6527fe0fa88c904fe12b41218149045127f620884a913f7093410d44a583ce12941ed45c7865e0ef415785c693e7079c10049ef890a2fc24f5c4110435264e208899285d70bac4bd83ca93d30a8c40749e58d2e27424f1c15310091ffe15287fe93c30a9440149df8916260a4eec3ad089210822afc4f30abd223e275888e90a7214c277886093b72154277886493b31e142778780935f09940fa827f04c126b60aa89d092e725141024915806e01aa486c4e7064d16a62d484ef09e62252470c867121213bc474486789e620be2758728905b1eac277879e900b0ebc20683bc8fd312bc1f745b184de16c2134c4cd04d11e76201872a8e2f1c5c27684eb11211c5e44984f111291a7e34f84ed09de21fa34fc89309ea220a329c6530caf195427684eb11d9195632988ef09e223c2329c4ef09ea13cc48545d78bae194627784f5120d193e327879d09da1e82327c4ef09ea1ea2008c01102e118961d6849d0c49192627385b288cf05440a183bc8133026407b42038baa15742c5820308ce0c8a168c40f05a119062228449105d) (ReplayFast.packedGroup 6 0x45c319c01318290c6e01b806c86271234189848d063620521adc4cd086a123413583c3021a0ec4195803702d60d6c0a2462f860601b22f9c18308e5167e2cf876e862707b418945f19182220c5be89b88ba70b1c54245cb89de1b9a2e4c11101c9169621a81b908b5167e484818b0ff90c6e259831a8adb0ef4242820c8a9707c40f980188a3300e428c433b8ea21d941a8875286730cec19c848888bf29241998a868643117c19044b9873222721eec63307b9108e475885705b623021a9c42306a62202255c62f11e111ce2598c1288a702bc10944418f9e1ee2211c83f112a0d44478435386aa0d4c41343dd90d20e6c439409790fe229c1a38822812b025404b8488878b03f403e43c3871613821d1c19307620e7e219839c86b7043c27042f7886613241c58bea81e704341c582f701e50bf61c582f786860e9a175c2eb06aa0d2440942eb90120d3c435413193520802079c0f302621fac08641f582aa1aaa0b4c409080a1bb2098c363021903ce5c48525074603cc098888f157213ac3d287690fa223340aa81e704660c2c1754149896e17e2079c10d02620e2c13584cd09d605a41e181e508e607bc0fa84e107be03cc1ad81490e9a1f143ba82fd0f6905261cf830b02920bda1e1c169026213ac5c4810d04d609d41d1835b07861f144a583030f690f0e086826b073e252c185814906061e121cfc75d0f2a055411981e708460a9440e435b8f161eec3aa823303ce2a64204880e861f175425d4169826213c4275816917121f520b4c131096e1c5c27884eb021a0e2c0b4848703de1ea40a485c9061623420b4c131096e1c5c27884eb04ea0e8c3d4816911a10bde18583ab0eea0bdc3c242fd82aa152a17bc49b12b50bae100856307862eca0b4c30b02930eac1e24131821a0e2c13584cd05fa079423981ef03ea0d6c09883df09c2052407981690e7a0eac38d830b05d215b44aa81550ede12843a542e9854e0c3a0b4c7830f461dcc3c987ab054e0eac18584a112a90526086838b04d61d4c44688430f1205541d580f310ea0b6c40682a302920bac051816881e703cc4be413185fa0d6c239810d071609ac266844103de04c438b85f905d20bdc2cf830b0b4a0a94285856d02aa1daa17bc7a30f4e1e4c25c877c826307d423981e5090e04341c5826b099a138438b85c90bf209ac1d585f10ba617cc09883db0b120c8c05182f7137d0d6e086847b06890bf608683dd05fa0d6c1cf83010bf10e7e1cf83dd05fa0d6c135845312961bea229c26b073e0bf41ee835b021a0ba432783010be5110622084e0873f0f7417e870706b704341c5835b04d613342978441091612ac229839e85fb0bf408645a5907e13b441d459f8be6234a2b6c951137112e6185850a87bb15b42e5859f0b4a0f74458885f1212232c18482a707360c842c48bff06e2039c32a43dd821a0e2c13583ab0c9e09d41ee894b054e1d6c44e86490f250f76135884d108e1e0c098839b093e0f743d9827f0971193e469894b10c91696086856d04d60e2c079864e8b3f15b42e5886f111a210c1d5865501ce03cc43a813105b62f5c2ce859f098a16940c488c90f722e7413a87888cab04341c5826b0c9f29e408c800f00d919261848155109515b608685cb060617e42f88649026215b427688b28adb0eac086838b04d6127c1cd871709da1dac13a85bf02aa0f743e988c9135e09fc0c480e705160dc40eb856d0b3d0f765ce81e70b3a0f741b884e701ce23b41914649874617ce27688ce8be322dc44a890b0612142c41f45e3846208322e9c49f09421f022e5c7ed0219142e1528407144d0d161b382ba861f0a94400413186160c34437410d826204342f883450be505a602c811a82630d1447085d3061e17c409881f503ca0d140b484eb0cae1d9c3e68a5502aa08cc42b842309d30a8c413442397160802187c1690ba617c409881f508e607941a284eb0b5219543b387cd07be055411989e510ad05a609881ef068a20b20a4c15512e61562098c131068a2382098c149061e174c27583ab0be20524324816902621d9a0b4c345119226bc0c480e70cae22ac0b48a55061a215c16d842317ad04c632781550ba60eac2f881490c920d1409884eb115605a43e6830d0a150eee34b83c887730ee41dd4149868a052447044b984820a220a4c5d30c9e17c41a2826b075613a42e584eb0b5205a425c87670d3e0c2c0aa850b02921f322e5c4e90ba617c417484eb0d3d13a61d585d30c9e17c41a2826b0b9613ac2d4865702d213a41ef830b0bc61f341e2c49b0789172e1d585d30c9e17c41a280f305d226bc2e58131060e13ac2d483c50f991a7e44183491155193e32784eb0be209d43d0464f8be20d1413a879e829309fc25981488c930c442e545f189e6174e1a285d30e4d178e13f846b0291174e1a284ef0e89152e15389d10a4319244dc43c583ce08cc1ed89550786174c10083c50975142e0f382330a410526120814887bf10dc4c4434580e62c3c1a289ff021a09ac26683df11ae1f1c45088dd0be221e41848b3910a230243cb83a311720b6c1cd836f0b3a2e741d689fd11a9140625489ea87bf0d14086826b099a13bc27a88f5111223e459c885b0746230c173882a868b2c3c039834513fe04341ef8c090746152c28088530ec221f4452879b11760a9c0aa839b0562)) (q (ReplayFast.packedGroup 6 0x9cc270410b807a0aca07fc363139d03f6464827f03660a2a077c42914fa174c54840ed865e0ef41d982b281bf0c4418a80fc8197119c0cf40c383b612e445f40b9833e070205bc363074d02a60a08472811f062c0d5406d82fa01b4092407d96f22d1c0d48ac0808b100c39c4013807e0df2002c005086a004c1c58044802700140098435071e0112036cc3302b206940bb4045891a09c4045401384e2001421a848d0026022a014c1430339007e0f7820e802701b400982710051004e0368385000a004c13a80af03e60f12009c06d07220e140228013015a05ac6398017003e0acc515808f028a13cc3f888830ece108c4758b7d03162e0a009c38500da0114002807d01fa004c2c8406d87220e14268804504e2001421a848d016e0e8c0b2816703c2057c4cb81bf051608c40c4827f04b2097403e80a900da0d341a984eb00320ecc18c8489095e13bc05c406d886a078413f83a307220e14036814508b60e441c283f9081a03ba05fc4ef0e4d02e63cf88e90f96079c06f40b78a4a04341d8804504e2001400f8c73028600ec03e825d123e0a2a022c271000a10d42468045011713846358118808b09c4022824708a501161c88385086a0014138800b100a0114147808b035e023c0a280a189e61ca2047c4ef09d623a43f78765011e1e7a045c10d0762007c0ca891e808b0014022808b06a6113c21a827100160e141c88805035e13bc275833b11d21fbc047c5b710aa238c45f818b03d2030a045c005008a01b421a8385072208c440281af01160fe40a2824101dd022e1c88385086a0ef419783b317e60acc01e83c480db13bc2758726808b10d4002827100160112033c08d017d01160d7810c803f0ec421a839c801707840e1400584e200140058435091a0e3c05c84e108fe120412f80b704220ab40b2806c801700140058165006e09c421a848d003e13842408274803f0e44036400b80160014138801f04e210d424684e1011612042f1401f82221772005c525000b123400583df000a265c381835a800b10d4033800b000a0ec41d18519065500160058435091a260c08789af04e20f7c033810b050a08c4402818702220e3c1c284cd078631140868061037a116c0c4825907f20284159829b092612d419880450686034c065810d0342093c22680ff09d60014076808f162a2c0c5898a47003e2c1a076ca3915ce2ba45718ae5008202140e38053023a13fa047c139011d001602180ed025e2c8c5938b2f14a22ca408f8004825f04ac099808d017e307c29b8139163e2934042812e8267010c5788a3b15d60014576408f96162c045868a41003e2c12022c9af008a0d4c227808f0882079c27780df11c1011624983f9021a06842268133008a04d409f80cb8196051644a88f1121220fc43282e711a504fe2758139905a07f431484ef01bf16dc42a88e3117e030e16d8624808b2be457a8afb15fa2bfc02281c70242022402b84fe814309c4005848d07be10d44c1810f00ce042c14284cd078604340de825908b60644030880502220e3c1c28c450656120c1d980c301a6028400c40c387f226bc11880df0032030c1a6813901de12aa09cc34d09d613bc28d413597262a3c5988b41003e2dc2099caf714b22d345a28b33003e2c92085c43504c20a2c24281e10e060caa033c00b086a12344c1810f04e200dc0db814504c605ac243848503c2116c1ea829d03f1002e1388c45086a1234005838f09c211f4033832b0ba200e40138157027213241c78271050a05f409981350c663012033c48d086a09c4005838f09c231140338231006e265c147816b02822682033c48d086a09c4005838f09c231140bf8067050a301423f838f086a042c12f83d508b5019e246843504e20e3c01384e0801709c46228435001608c4033818507160e44087899705121c0c036832b065e003c24283b1029a067409f85c8830b10d4033800b04e21234270847d065608c44cb851880cf002c118803700ce0e440ab4067806e002c1188067132e18ba033c037001608c40338157932e01b2033c48d086a09c42708037001608c4622806702d605040ab81cd069a24ac24084731881055e240827106d211cc093cc410511002e13884350016022c1c583910222043c09380390566005c28c81af0269049e21a8c4506560cbc24283b5076204d40ce812705120534072813f86d211cc4e0413583c2067c0de4127824e067424282411381049e22c828a81df1254065c4bb0baa162c27985f0811f13ac1a9408b886a09c462280ff091a138423e817f02720cac013828502fa04b462e808b022e0454065811d0252023c09383a1026a14d4293800101dd04ce264819b1345049e23a847f01b2049a045c0270992305c3198bf300ce06744d1400b84e2311421a80ff091a06dc045838b0786063c096817f02ee28ac005810b022a047409683a1006e090409981850a6a055c3178c31039604fc0e881a1036a107c0c6408b831e022a0e2c1e108b5063e1ea85a50a31022e1388c45086a12340458111021613840bf847508fe09c406c8987024f073419f834c811709c4622800b07220c6c014c1e10516265c1208280801706dc01b8271086a113424684e1031e05fc0bb8127005219240b581a103c205f401381b5038a147c14a8157022e317460b81dd0116002c2aa464984e2) (ReplayFast.packedGroup 6 0xba44008751106e062c11d857309820bb2289c1eb094203ac1858be30ae2144c1d483ab0be100d6310883f006a28422f8c831089e20da01ac5f30c4220a441f87d90c4a091c3be8231071609c43d6827b0b6217c407380348b630a042d84625850224aa01ac3030069188627586f0885f0e2421745ff89d61eba0a7c14f033917be2f786ae8be71bb427886ee8be31f642f18c028bdf055435145e38efa05543a8442f887e043a134c269085e03ca192c801102e20c434484a307520c922f0c1cf18750c3e2f0830e8bbb10fc2f745d38752188444c43fb87f61baa2e8c80d05d220a2130c261101903461c180d08b9f0a944b345c982ca10f42b6452388760e242ed4437886e148a28fc271051d0e36184850a86bf0a941d4851e8363016c0d843598872043a194c5ab0b6a15bc27d84fd020909f615182c0847b1bbc39783fd0e6d02d612380b5047a03fc1368c0f06be0d6413e42ab84da24ba13ec09b0062037207fc0b5047a0d7c243827d007e0ca41c6824703e603fc2e4801905560c1401f899702dd17260f8835e85b30e3c16c42e785ce1ae2117c22f0a85171e06280e08817123c1a68a2283f31364147416983f205a4205872c8347068c55b45bd889202942c045b780aa014402b8ac28b5f13ac2788862863f132c244831f063a00622d2c24705191616137828e8657275c05d832a85f30be42c2445f91b222b41cc88f884b7117c54a411d823a292c08f8a3c813b096c04e4523891e148a2d0cbbf170a107c5dd412b824204ac584457d8ca21b02223c4ed116d110e223844285bb021403f8aac82b30b742be8158864b029418482a7064916461a5830d072a13da0dec3550de105ee075830b02f606f209ec7770d0a02943f1413b827a04ec5b0458797e602ea298c07f0a6102fe05f87448b0324d4102409b8136031a07ac0f506f5155606188d28a6b10bc29a40f3878203ca1f7c43f07dd01b6624806c809b01fc026400b8872002a0d5c0510355150e13780b8816f0e2c05b40fd84de03f2005c26f001514f6204879c8a7700ec6054535821a10fc4c44171887207840b8800a8a3f147c301415786c6055a15dc4a9057509a621f82688a4f11641474525891e1c5228fc9310b1d143e20789948893029419343c9879225142874447888e23fc2248904888f111422388fc8887240c48584431211146e028804100fe14ea28cc41309fd143e0f4820489ff10d41de44b984da092425ac20d08f60862217c431131106662178198815302a40c242bf82aa16b42ae82bf079112be2b284830b0d05c60b68171087231d2255c741094b13ac3a1449589da1d12249c4b70ca504c60f4813088ff0fec4c7447588ea11fc37a41a580b2069403e447f8de611d415086e888eb27243794473848e25c2233c2a7140511961378439014d024e04980f6847f08fc6074463818623c222ec431045d114e21b8bd8889f10b42c0444189921a6a211c2730a96084211ec26d0bb904e61368185007604e2115c1ed047a08aa210c1ed047a11ca189c1ed075e0c4c24c43df87be2b2c55d81a3158d10361ca88b4880b22f41cb88d087ff09941444253891a2642082c1e902aa094c0c58463020a08121f7c4cb0706043e248810e8763062c11d4229890a11dc114408981120ec21f3c27105150f7e1ef8b7b034e2d3a1efc1a9034a2d221edc26d02710f1e218858087630724623419987620caa0a1c143036606621e2c1b303c50a6e14d8912820304044a340bb807a02ea1e1c923184207021b7c4ef0ce1027604e80f4852f003c14b42db85b610841b743bb887e2f7a1dac47b090a0fba1d1c3e715110e7652d841f14c9076618b81d8870b10ec2e3438188760df21b8c0b1118d06560ea801f007606521adc2a7078d0d4e275877e8677143c02f431b891a122c20e431989d61ea218ac48b091e1c1c2478779091e1244359431189d61c22173c6a50e3d0b06176897b07990afe2328200855b041c32d429d88b2107214bc017056d0a16276889484cf0ea42524261814a1a2212ec4910916123c227848d0676055444385cf11b5095e27688fa84ab122c12b82550e1e0d543724259814a199212bc34308d611c419e4255891e1bfa129c1e90316095a0cac193032a05ba10fc3f71316087c244414b984606040a58970824710f41de40438082010c0238a44823b048c08e8a3e814f123c265838109c10236046811f014d093e1bf838b01ed09161848bfa847709ec0f58252843b0edc29e4101843a04040828b20843b041c080caab02022a920fec1fd03f1082e39781f50d7d07f60fe872d07fe1caa0fec3fb080a1cd20fcc6ef0e5e101c3a041dd84da082c147417387aa05ca0edc14f032d074625b841c838f310c08a404d803a01320e2c387016d06fe21c84370ea2016c40041bd83d609520dbc223043a0a320d5c05500a62a8a0cdc4ed0d4106460b6805d03da08ec136803b041d063e0528942831b0314071417d88ba0eea0b9c03f02e502a611e81ed015205f20c2c26d047615aa0bec23d0be505ee2d0837082bf085c1604159852e0afa0a8c19b032e05441174157871e16f20a6c309066905160f483da828310e40e2413f886616ba09cc1ed047a083a09ac43f0bfd04ce1bf86a6803f099c00f412f895a09144af40078a86141c025800702f504460528c66821f)))) (q (q (q (ReplayFast.packedGroup 6 0x2b8420f8ac4845f13d41c68450826f08bc09b42578b5a162c4a08323110a13d443c422f870a13d4117421f83c6058c61189a1046212a41dc821e84a7083c04d80dc845f1c7c1528700844305e40ffc41703fb059461b41e58dda13b4378419b842e08d20bcc26d003a08c414740f7873a297a03bc135026e0b1c07b404b8472159c215853f0a0e198c025853100ee2a9c54d8179155104de5338a81083e29ea07bca831512107c5344081823a08e42b3851d01ee066c0408136836301b4143403d807a00fc10941ad8972035c109419b945a28c42a68a2e826b2a2c536841f152d03de51f8a530a9a292a064c4291349025e5e88b8f083e2f32047c39707a101ae152890d1301007604b8157003a17cc155826d048e0a3c0ab808f019203dc1428347116e1a4c222822113f202ac059852300d6170c4238acf026a016c3ab40f7848e09b414782ab02ae023c06481d713ea0d8c5d78523075e111414286a1116e088405181350359032638b81e5068e111a047c2ab04da091c14781570d3a22cc448890b04420c241a3849f014602ac05989f506c60c8c2c7858908d203242b7808e803b025c0ab85f3012e03dc1a18157003a07941d7819b0686055c155826d048e0a3c0eb82210146035c0bf8523050a04d422381ad86120c8c2c780c9035a07540a984ed10ca06c43b741ad8646163c06484ed10ca1dbc2cf805b0359079638b81e50a16095a0f2c309088d007613682470742110c4fc8b3d03ca148c00e801f181e084200ec0b301ae03340358a77003a2c6a0f2c1fd082a2ed207bc34302ae0aac1368247051e20ec34e88b31122088418480a3015602cc06b832302fe163c2c48469019215bc485849f03fe023e07b88f7077209b4123828f1216075c09a876b03ca06140df8153011e1fea0f2c76b048e09b43e983b10ff607bc0ea8bf11846093c1f883d30bb504d6123826d0cba10f40b2813504a60be45bf81d5045d03de15280f70ab207940a9847283ff22cc41d844311fe0af45d3415784da091c097836706be12d204bc0970ca503de1d588e4812f091c07b84b9057600c40ab8637175e29dc04b845f059a2e9a0abc0f709ea091c25c82bb098e055c41e880b0c8216ec5d74157848e055c1c083d5082d055e1a8834b10d903de1238491068603dc0c283db027207b4256899501ae03341fc817f045a30841f6850f09121544183815703fe117c4bc838d888a0e320ffc82310fe287446c415789ea0e141fa40f7848e09b40ff824702ae258c254826d092203dc140438d915623741c6888287a3229c477839b080907fe1fd820f042607ce0f982d881ef13341eb81ef03aa02ac05983b9051e12244e580f7063a07fc61b4397872e1034202421f89220fdc10f8c23090e25c20abc26d02ae18dc28183d117f1140e123826d043611ec239820f01ae03341478b3d14ee2c6c391801d810a047c5678137003a140a1e8c24704da0a041eb81ef03aa02ac059828f13960f4407b445f89da209a0abc24704da101c1eb81ef03aa02ac05983fb051e272c2cb80f707a213d41fa845f02ae0c1222fc9d3136a117c1fe84ef12010f4624884bd082e05841e8831e88470a041fd4407848e1006136821087eb13bc41e43858e0a1cb450f870c81ff03fc35e436388862eba07fc0ff0bf20d0c0398c0d09720d7e01882b5848e154a07fc0ff0bf1088600f8213013a1c8c08040ff84420d9407f4221848e09b411084c706ce0a3c15a836306be156c0f14363907213bc410435f848e0884263836712c601cc1af8407080223ca110c24706c60aec25c8baf082e0f541108381973200c453882c917410d7e27a88a510fa237c1af88d686c70d9c2eb41f7854a07dc30142d98062031c06e42b591ce13bc483427389ea2082110c60110710846140828880c302c4030413584e604d40b2865d041a02cc110413582ca10fc1088135090a22a209ac1650422108c242813485530d54187427789962632110c2a90a95055e1108be1070101861c5827702360184463815706c60ad416c426987ea0cba11ec39104d1034626580d0847708ec11e4381870a08861d983808137088404d41a583ae06921a7c4eb06930d3c40c8349101d0d3e1a7835510e115c65c68bad046a2dca048c0e50122038a2adc2730b9104ce0f78133003d153e33586a900b61bda04ec09d0c7e083a29ec4eb0ee907ae0528938808b07ac022453989d61f520f5c32503d612641fc82db18460fc2289c5cb0de1130625b85a8895f07a40c444a589d613cc3e6445383d216f2220c6c109de1ae21ffc4eb0da90fee06c828887030aa41c04037806e00ec08d43ad89fa153a1bdc4b70e2d0d6626d83a6864b13c425242ed814a1e3214dc48d07f2170c14d899a85b70b6c022c4eb008a1bc216dc1eb07f2273213dc3ad05b509861388aee847714f41fd853d0dd1081662b80e282e309bc0b841eb89d61bc42048730837f09fc1ff4189861202942c08322826707fc10640358be6188441f87ad006a28443ec883f1052071434481eb04f62034289881b037e1df4130823b0ea2178c102855b0ade2f8c29c80e70312062c0998837095e0874192423b84760ba611889968477144c40d837f04de132c21c84e108e206fc3be818f0ab615bc5f180e706f506fe289881b06fe132c248826d0bb6114c1ac8441037e) (ReplayFast.packedGroup 6 0xc1200cc019011e09b4003849113c60da426484330749023e4ca82490801017e1368249051d00661368247051e001c48d801900be0aec0ff40199236001c00c805f877e107200cc91b048e001c13684bd03fe103c02f83b7073d001e1368247011e0274123801904da1244003818512e211ec0f8824b051e154c0c080f706d1001e003806b848e09b41298288800f0824055803b013a091c00c826d132e0a2400380e30aa6033403584c706020d32035c227098e07ec0e6806b0476058414d40cd84460fc2003c49104da00640ee8007013a091c4cb8289019a03de22b89a107490336104803b0922308c610805d044a28ac1818c6d0aed001e06683690a2600640ee8247013a258c610821b08ee265425b8723132e2fbc0fd80ff01260dac17f804300ee042c148800701ee04a4099813787ca0e8a099c72109de1ce2094c13514ea292412d82170f7d03de5318a6114ba299452180f707c622ba003c10f02520b3c28b82dd000e10ac11c8b3b159a2c5c08f851a800f141c003853107ca2b5a094c1290472159c215853f0a0e14c454f815f158d04a64e98ba516322ed462f8bb0821f16dc03f82cf16222cd45b68b6916be0b7408f810e80ff16dc55f8b75166e2dbc5b18b7700fe0484087c41f05c2073c22540779336043c03b84750dee19ac354805b1465043e0878475023a0b3c5c08b1d03362e5208ec5a117722efc1f48732821f043c16782d516c9043e5b382c916d503fe00c8247013a26541368289132e2fbc10489c081fb00ec0a384890a760ecc0b740b38de213ac377409d848e09b404e828e810f021c0ef409d88b2006204dc247007b09b40474019848e006413681f30062006200ec2eb116222341a388368033007400c82470a5a154a00ec01d0bf1006600c8035848e06b200cc01d0bf200d41368247003200f400e849107aa105c20e82b7002a026c0f6820905b1026e25485df0aa1006600e85f9003200d6123826d06ce265410d847b026e231200cc01d0292007400c8837106a0d9c1394019848e09b401a801907a6091c13682d103fe0a3a00cc019083a105c254802b06ce091c136809b07ae07bc09b409b84da091c20e84170952017e108802b848e0f6c0f68191019a08b200cc165082e107400c84a902c6091c1368491099a0f5c0f780ab02660ee4244828f063a2f544e5401982ca107420b8019184612a4136802b118a12141fb402b84da108a00cc3670952058c0ae81a103f6007407f824704da08541ed81ed046e03341fd85690ace08b407e828f013a1fcc286802b0e460f6c055801d008606ac18282e300320a4416f857b00be047453585e11519017e02f8ad105922b4a048c4f109d61db2047c03103e5007600e824704da07cc018801c8103091c0eb401d848e00740d6406b842a2fbc1118570806b04a4147401d803a0594010c24704da278a00ec01d008a0744089824704da124401a80e301ca082401d806b051e0aac15a82270aa2078c1368247051e01140e8811302a610bc0dd85db06fe0d3c077802080d7091c01a80e500760244071801d03a2011425b81fb069a2eb403589c700ba2e345b98235042a031a035c01d008a074425b834d048e038c0fd815d00d616942a98215036e09fc0cf857080d7007402281d1096e0d340d9804d971a2f2c20f8bce80970b8c1824035803a091c136828f03c609b412384b706d20a3c02281d102260132010c04509d6043a00ec01d046209b4025821312e212140bc808f016600d41e0855b065a15b421d8071009e08c44b8847b092212040ea8487029e08c44b881f104da15ac1da8181004100d600e8231009609b410980b3009e0074025808f04da08c42b581d5006a084c0518169056a0d0c0358706809705e400e823104da012c2ad89e28097023c0b48179003a08c413681fb0062012c040828f1842050c04d82b5042a110c5c8823516ed026e047816902f2026a040c01d046209b4147801d0462023c0bc8031069a0da40fd8c21010208540a1857080970074118826d00960a3a035c06b0e5d012e0bc808f02d20074391804b01020ad404dc1e3022609b4026c4910099020611881fc809705a40898231092207ec10a813903da12c411b81430aa210ac464850700960aac04080e30a8e0fc2040c11303da124409c84b107b609b4066822d00ba01360dd83a480970d341b48adf152210a4026402183f608e421585070a1214dc2b48427046225c40ea826d02760e84155809d01360204025853100422a845598ab50a2a2a7209dc34d06d2110c5ae8a93027600840ad41fd86d2154a0f9cc57042505e600e823102f206b60ea826d0ad6101a0bcc1ad02f1075e136828e835b023c094c1fd0839023e136801d046204a4047821b08f608341078995098e055c09bc3fb051e0c1414081e313960fbc049412984da00c40d6408f84da0074118808f042612e41fd8231022b09b42b581d50501043e407882b1006243c40e408f803a08c411084a9043209b404783fb041e08fc0f9408f83ca05e40f18163037605741e2826d003a08c412980ab044212a410c80cd0412028c391840f02a60fe40fd821f042a03f41168237013a0fb42b485670a1a1474047811507b204a2047c1a103ae055c254821906861244087855109120c1c248831f07260b8c12b85c5026e017c117808f15b2)) (q (ReplayFast.packedGroup 6 0x19c41378439001614942328579038e03ac38e4085870e123c5578324810301e403f84eb010a1bf433887090e7e02941ad8467075a16d2026c1fb054e0f342da84fd13e6028c026820680ff219c02d807f064a0bdc237891c80ff0214275805b012619c4384807f010102563bf878b0a920aa2049c48f099210cc049405b89d6028402d818500f213ac0e2809480bb061402e409585b61b0432880a9012a211405585b509fa318c5c487dc815727841e6409581521b0432882db012a130427982a702622e243f8409581521b0432882db01560afc2ea80950b6a13f4100846105fa12ea055c2db0eaa0a9c0988b890e9d02a636082db01522114346808106aa200a054c2db0ca2028c2b08469012b02541e640a398c6081c09e809b848206fa04cc2a706420c3a03cc4eb000a1cc202dc04510ce001c0028079096e02dc27586ad0e621bf436a86c10ca2016c15180b280f313ac38486ad0e621bf436a86c1054e01e44a2899e80b70f3416085b500b613f44f74095854e27a202dc67900b61e1203cc6ad0e6227bc360407786aa1c5a038c309028900e61c78260800b12dc01c8005064901ae04a832a807301ac01c403b818a026c1ae8204807301dc03881af007612dc03c843d04de078401c841b03820f0c09180cb08ee2b7203cc07103c601e40388459053101e603c80a3000e161c01d84b718360262051c32500f22dfc003858700e200ec60d818301460a0c114845909fd028e4d0848d086a0e94072407180d601dc0384039883609a401c80ec80e3219c01d80a300e20cbc25b8301083501c601d8071004b09c40124071807601c4120858480e300ec03880a389ba0092038c301035e00ec02284b709d62dfc2468bf301460674038841b07be1ab2051c983049e26ba04dc35d0b8d02660728369018a037204bc27104ed0216003805c80f3090401dc325096e00141ff803b000e08cc02e403b807601dc188403b80f20d5401d85fe8103029404b4079810200ec03c8499008a021404b80a50cfa0a8433d4097927a080c25d4085810a175425d8461092e07ac33f40858b16112432f4081800e14f401dc081000e157c0038081146a001c040849b008a021425d85d50b161ac4357882505421ad42a0803a810b001c1aa83528103011403f84eb093612ec2ea855d031e19c203fc4eb037901e6278853900ee0dec00384f1063213c42e080450936063c27e85d909760d5448c4077838a219a03ac00700db017411983fe80d71264192405d89d61b02026c0a50d0100f619d8530807726e422486b6806b034c4db402b89de1c7a010cc55004100a660d82fa803f007c2e8402189be137417d401f803e221c15082a510b1007e15182a51085002606184630aaa0e5445b4007848e00f40048079000d00260038275048e09b40f78210800f091c003826d0012258400f8481041a00ac010826d048e007c240820d0012001c4b080290136078c0d8402b82ca265c021402184da091c00f8481006a083200fc01f0012091c003835d0319007e00f83010011007e123826d051e091c004802b004209b40d981bb0bb60dfc144803b003e0a0201dc20904da00241238289000e0d740718099138100ae123826d03aa0842004c00700e601341238009000e01744cb802984da1204106809b036213341368481041a13240148177013604940e3812d020600ac01d83d502260b6c34c867503161a0a01dc47d099e11641be402b84da1204106820f007600aa02ec04d04da091c0048481041a001c0218165013608ac0f1806c806b026c01a404d84da091c0938008808710740684035804e06d40368c2300e900260038073001100ae02e84208033219c05f40098ca60bfc00380730ca6001c0398247000e02040f08009096606140c680a9062600aa004c08108b2115c248826d015e001c0f0806f048e0cc40fd82890502052c08a81ef003e0fc401d80a3016a02ac1c9803506d60c5c0ec8bef01fa039c23b804d067201ac14f810b0522006403f8043021e01dc00480c9008a1aac08486fa8013274c04b812b01de146c5588a9f010a0022077c1d303962e4203bc66b0d52042437b406b8086266c03b823b01ee03ba026c0af07260dac051845903c201bc035829f02160a4400c804d00ff198437081090d45013602080ff009a01fa07fc04505ae0b3c39e8b871782107c5e3404d81fe01341668b3f17922b54090851a809b01342a78ade81ff145c0e982cd179d006622c81e100de03fc02280190e6d03fe51b81350a9d01ae4cd806b047603bc02080f781ee01fc5b3829516dd03de23a811c81df28dc53f8a8b150e0b940ac40d182d2044a064c669080619ba057c557060901ae07784290596032200ac015056d001e003824700d609b40188212800f02bc003406b800e02bc0354007816a001a066c91518910276275873081371c8c1474093870e2faa00cc13714ba0f8c53240078136091c0038019012611cc0ea81f1085a265c0cb82508127091c216806b132e00ec01ac251035e271a00cc0190069023e192805f892a1d0200cc081011e017c00c8007048e007c0f784c904da12440ca82631192154c049836906fe138421989e280bf091c00c805f000e007c047819502ae124413681ef04c6024c0688304811f05940f14019848e09b41478019000e246c128843106b2) (ReplayFast.packedGroup 6 0x122c216809700ee104425e85f70182015422e806909060034013405580ae014402a8ac317b615fc55e40c1885a025c265806f0b6e076c241891c817f01dc0a084bf132d017e05f802d000e015c02a80c10d72193436c864709ca15cc26284250b4e17dc322850f00bd030606084ef0c31030e277860c818301dc029805109de18342f684e50aea138c1b285b90c7102fe138848b04ee02de0038002816b1964277864a8143028435c40b398ea070a058c96912d61382057c4a3094e1b3a026c04d0e1501de1268076815b0b9c277807a815709c45fc40a985e20c1203bc927181a01dc2a940a384e2149a050cc670db1027600b824302fd026e276805d8e86026c02e408b802e0c5201bc46d1886133c26984d1006600dc0dc808a813712ac3f6866d095601cc126812f068a0d9c15d870d0da211dc39a8743038a1c141848a0109be0e241bf892505121be438c8279073605ec0f186db027e1cec2a2827a803f09ac266823d003e1ba204cc0b301320d9c2894099800e1abc37880b3181a1b0c0f384a1049a01cc15d84c70dca1bac1fc81e508261ba428989970bde1fd418481c50dc5017e02f8498812b0d94380409389ea1b62048c93b010328641648a0a80ff0a84372401380260ef203dc57d0e6101e600b818080ef249c027800d005e031c0704075835200f2005c017001601fa036c347133101960b6820b138900de01b816a80c7090c0df405f875e103c2548c2307e501362778710808b29bc539836d149d00ee1d483ea802b003400a401f891a007a015c43d001e059c15780650332150a00bc01706020c940158301002d00ae02f812f002f005c41784f3002d009e1c180f4802f005c05f401f8722030200bc017046200e436b802b0e6100760f1828c802f001c01380450d7e01140138231002e265c02f4017810201140138231009a018c036803b03ea026c1e08017038a00741d58303003e0f2c2d585b50ade13ec27e807880db01141e08168809b013428f40638076017c048844f03ea026c0e28063003b00740494063928216d403d807500da018c3f0406d87560f2403b806c80eb1a4c03a868e81271fdc34c88b1095e2232048c05f03ea0f040b681c508320c0c00f82b116b102060138045017d01e603c866e80f7141427e84fb0d121d4441b81050fb101e635586dd020a1cf2038c0a50e0d01b63a980a50ce90116097804505d200e202dc4ef0e1100e603d803880b30bec1824045895a122c4ca8c0d07f20d0c0398361000e0114012809b0102078c4c98455012e0164036805b0122209a02dc05b0752226424e85ab0b66139c03c88110ef601c43eb4079854a07dc4dc889680db1f7c43d88690f0e220c403887303d20ea41ee807880b3001c02c84ef01221dfc3ed8819106607a40364091854a07dc1e68521113d016627787e311161e2c438880f00b221da022c0810136303400384ad06c201cc1a1899507f20114048868710221dec3eb84af100d024638082a5079a16cc27382a50c060c9c1768690808b303404d84ad06c201cc1a1899507f2001c2778091101e1dfc022881881231c2415281f70d2a1f9c229878e8103001c1e082e709de15f203dc4f509da1ca203cc30d09ed01de0aa807880eb0c241a38a1c80db0c242e9406383ee1f9202dc81f0f32228c3af815503ed01660f48080804f001c013404583ee1f6c257868a804f009c16d823110ce071401d84eb0089013618081e2808b1b0432886f10e1207dc388403980ba1d0a013c231132e0c9200bc44f0475002e03d806d008a002c00b8371002e011405b8039002e002c02282710926009c21b4039808a09c40058391002e02c408b8597009a00e407980f101f6159201cc04504e2002c1c880170162045c01c80df05e6097a00bc01710cd013605680628087016c5094017809a011400584b70782005c46387eb01ae107402183bb01b227da00bc04d096e005c03b8918802f013400b804d0be9005e00b85d5057e0242026c3030015005e27584bb093601d43a64011802e0042005c325008a0f04005848f071e02140f08aaf05020f9a005c867012601140058153009a0f04138838b006e05c402c862109d602542ea8099093612ec1aa827d1089026613e87b4812b16b42ae89410fa227cc35e404d8782024c21c81e1096e002c026841908b5024e1e0808582da002a040c3a90b2101ee2048620808b13ac050804506060c9203ac15502f901161e0804480bb13bc3924045800e0112026c21d02da064c2d84045808a017402685ae80bb013402e807480f30ca44a0407580f201d4026800502a601ec0f384eb12ea218203cc44f009a017403a804d000a054c03d81e708fe13ac42e4075809a13ac3c2404d808a13ac03c84eb000a0204026815309e612944f9856108d213a41e6404d800a0134192816d04de01d2026c00502a60134384408189d613cc3d08005096e05b404a85bf04de001403ac1e108720334292405d8d6208cc362400590ce0c94002809d000a01d40058231038a01744cb803b013611d427586710dbe19441a484530e11017602e807480ff1b3435d407580ea002a03cc6c104661b52014c4cf09a200a2030c48b0815016e1648a0680170114433805b000a002c030807900fe13ac37e87090e7e0d6c2d984e7037a0262005c4eb00b6020404286df064a))) (q (q (ReplayFast.packedGroup 6 0x19ca000c019060a000c17a809f000a000400585dd002e0a0400e402d96a62d440168a56800700fc001803d0609000e138828f0006078c01fc0a3003200344ca80ab132e086c23b8281123a043201ec00d003100de00c8007001a110201ac0130071008e27686768017002c022802d004500ce0258018805f0c8c49a80a080472e8c596836d173d006e0e2802f000e003400d8022805f1fb4180808e8033023c1808018805b0b2404c402586d603e2002c3790009007e15e80988037006c00f4023803619ba007c3fd0131000e0078002803713cc41783010649004662284df017a02e2007c271099a003c2658005004600041388011188a006a011c2710022006c622817518c2037411880568037134426784c9099a02e4019811880231344240827104ea00440dc8037023100462668271001f0094140828a80172e6c5cb836d1655000e00183ba80130e0c002c0050e3601dc1b3802d0e250016275871c8007000c0028c1b00150016029800301aa004404c8009068600f402780cf188a006c00289bb129200d44bb8965133a020c1d08049020e0232002c4d900a6000c06a803d09aa311426b811b0022070c004848d091612441058005007d002e246848b063605a404c800914160b1450c4009807a000c00480cf03f1002600180310132000c01e84d7091a136426a8491188a013c60d81c3001e00bc00580db0012270c4ab80231361002e26a803d09b2070c246848b0922010400b800b01161b4c397820b00f2173a020c4d5007a13640e184d7091a12444de80b1129e269c011c11b0559002600180db001100460188002801303544b740038022135c246846b0916123c23880470132008c001833d00820ac4181837710ce0022020c04305a60b34502403580aa270a001c48f091a000c029847108d6122c00882b1060600d2001c0530046011c008800300820c0c246848f08e90106029848b091e11c42358034800726ac090803d13ce01045028a0d0006307c069897f06660364033896c8047014c02380110046261402f80d31441017e04c8047059a2852011c9b3023e00f44f68a250392113402f8a090046021a02fc03d13da0724246848f05620bcc28d895880ab122c247805480930d1c12a404789ae11ac245848f08e2017c0238933067e0e9c1a64047926e017c02489110916123c1b4892d0666011a024c05f0681011e4968047007a2484008848d0916123c18180990562245c0308929024224ec149893f0006314402482c280bf014c26b848b091e034c49983a700ab0954198834c80a700f40fc404987c21062008c06b01320044246848b00a610744e28049007a27c4246848f05620bcc171807512b9014e246848b083a24ea01fc099091e014c12e40118022026418d8064802300fc01e848d09b2123c26a849102da00442c182b905e602ca01ec03d01321234245849100be106411d893b1452306c0278a0b001e060c4ea8a1907d20b1439b8a230016036c4fb403d80da015404c848d091e012415882e300de0bcc01e895c80df123424782b105c6015404c82cf05e600f44a940498092018404040658122018603085291259018616382cf1251017e0368a0e80ab0684246848b092201b40f18a0f0476019403080550916123c181845900bd015602a846f0fd201b6246848b053901ae246848b02d101a6152809880cb1234245849100c90156245808f03c21234245849102da106411d89c500aa082a029c35500a5009e03e802703462b22030c00b0109017e1b48060800b0c0c002405781d205fa009c007082609345a1801280ab13ac03d405386ae1c02028c48d00d5000e00180888027104c21a821b132e11dc28c899b0026307417f82b280970d9403b402d89de1c72013c07d034a069c5a5401f80e21afa001c00309d617f2001c0030bf600361b380768007003401680b5000e000c2778642800701dc1b28003049a01cc1a1848b00a6015c028805f0b4613e4282806909ca01bc00f86350c6216e401389890bcd007e03b836500aa0e54186824d00e601dc1b2805f0b461414272806f09f21674288858d0686014c02b80510c6216e414f801f0bee30442778622803f122c168850100da179400f804b0c3501b650b88250bd614d4316406980be1674288858d0c121814303830d072a285c03680690c1501be02f859d0a22163430986150c220c2c1ca8a1700da185c034caf30bed017e02980570b322f4c31a402d801a014c02b864b0c7a01cc31d830d005a001c35c800306e6277c2d186d90a0a1392016c0730c760c340298057000e0dcc35c85a30a0a139436c864d00c6183c01680730c7500b625084db00ee0d0c0298057061a0e6c1ba859d0b1a14441b283350c3a1c0415e8bf70c0617dc14f82d10c8900360298051016a122c03b800d000e00b435c807306ca18ec30e87010006277c04b83830bd218ac2dc859b104900b60068007091600b405b809709de17b2016c2650006277c0538383018600b402ac4ef0c7100b603b834300a6014405285b90a56163419387f9004f01cc03f8626801b001c0068093001a122c0138003012e00b406186b8805b014c02884e50aea138c2dc84ed0bd9009e03b809509ea003602f802d017e00340138995091610b404b844f030e17dc037805700a214cc55e40278b9a11e44fd400d817e) (ReplayFast.packedGroup 4 0x4c04d4001803200cc00680770686001c000800500121c043658309002e018c0174005803200040058003006e01dc1a18033000a1b1c36a86cf0cbe02bc1cc801f048a187a002c019000a018c00b8003006e0044277867102221b7a008c03300b5001600180330ac6139c008805b003200dc03b83430009004600c800d0069000600c80730d92018c000400b8032140400680388013006c001803700660964380400597ea187c03486668003006403980190002265c009800d0032001c001803700ee0d0c019804d000a13bc38086d905ce12bc3324005800600dc33886df03d2006401b80770686001c019807b03121c22000c019001a0004108828104de0072000c01900060c1400082ef001202742ee8995095a005c17980a902a2027c0f18003000e00cc00583d5079e009c02881010009002e00180070066005414b80bb02e6040401380048013306c000c019060a000c000800b051e08440048994801709bc0104009803200c41828c450052013c0f185dd087e00ac00883c7082d000600c83050002078c137843f0012084404e852e800300640008af3000e1614146816d0502005c056802c800300640008009001612b410884dd00b1002e00c800900020c1410d841708760bea004c3050006137c0048211004a005c00540058046)) (q (ReplayFast.packedGroup 2 0xdba000c019000a0004253800b000600dc03b83430b12164c2ca84fd000e063c33886690732007c0a64007803216242ca858f09860c240028001094e002c03b834309de1ce400f8337042e13d402e80130e62003c01d400580320004019800d001600dc03b83430e420024380872906120c8c2c482670e3e) (ReplayFast.packedGroup 0 0x19049a0064039800d009a00cc002805b000a000c01b80010c3e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17086 : (runProg 6 (evenMask 217) (s17086,get4 s17086 0) p17086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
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
  have good : Claims4 f s17086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5661 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6596,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2672,Z4239⟩,⟨⟨(R u7 Z336 7),Z5772,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6862 u119 119),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u121 Z2960 121),(R Z4965 u127 127)⟩,⟨⟨Z653,(R Z5867 u127 127),Z653,Z653⟩,⟨(R u104 (R u103 Z2064 103) 104),Z7174,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3341,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6208 u99 99),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u126 Z2380 126),(R Z7660 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3663,Z5366⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5689 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1379,(R Z6690 u111 111),Z1379,Z1379⟩,(R (R Z2740 u54 54) u61 61),(R Z4503 u100 100)⟩,⟨⟨Z436,Z5796,Z436,Z436⟩,⟨Z1723,Z6918,Z1723,Z1723⟩,(R u57 Z3031 57),(R Z5056 u127 127)⟩,⟨⟨(R u7 Z714 7),Z5986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7297 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3425,(R (R Z5173 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z6300 u80 80),Z1076,Z1076⟩,⟨Z2454,(R Z7750 u99 99),Z2454,Z2454⟩,Z3739,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6750,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,Z2821,Z4635⟩,⟨⟨Z519,(R Z5822 u127 127),Z519,Z519⟩,⟨(R Z1788 u39 39),Z6972,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z3118 u128 128),(R (R (R Z5087 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z6028 u119 119),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R Z7483 u80 80) u111 111),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3501,(R (R Z5190 u20 20) u84 84)⟩,⟨⟨Z1127,(R Z6380 u101 101),Z1127,Z1127⟩,⟨Z2560,(R (R Z7819 u99 99) u101 101),Z2560,Z2560⟩,Z3809,Z5479⟩⟩,⟨⟨⟨Z290,(R Z5749 u127 127),Z290,Z290⟩,⟨Z1496,(R Z6815 u111 111),Z1496,Z1496⟩,(R u57 Z2941 57),(R (R (R Z4909 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5844,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1897 u39 39),(R (R Z7035 u111 111) u119 119),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R (R u126 Z3210 126) u128 128),(R (R (R Z5127 u20 20) u84 84) u100 100)⟩,⟨⟨Z899,Z6108,Z899,Z899⟩,⟨Z2280,Z7574,Z2280,Z2280⟩,Z3568,Z5294⟩,⟨⟨(R u96 Z1223 96),(R Z6484 u111 111),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2613,Z3881,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5668 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1322,(R Z6618 u111 111),Z1322,Z1322⟩,Z2680,Z4279⟩,⟨⟨(R u7 Z342 7),(R Z5778 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z6868 u99 99) u119 119),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,(R u121 Z2964 121),(R Z5000 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5871 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u57 Z2086 57),(R Z7200 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357,(R (R (R Z5156 u20 20) u84 84) u127 127)⟩,⟨⟨Z1023,(R Z6232 u119 119),Z1023,Z1023⟩,⟨(R u126 Z2388 126),(R (R Z7672 u99 99) u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3707,Z5380⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5696 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1389,(R Z6710 u119 119),Z1389,Z1389⟩,(R (R Z2769 u101 101) u119 119),Z4523⟩,⟨⟨(R u76 Z467 76),Z5800,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1744,(R Z6933 u80 80),Z1744,Z1744⟩,(R u121 Z3046 121),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z5998,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2185,(R Z7350 u111 111),Z2185,Z2185⟩,Z3445,(R (R (R Z5177 u20 20) u84 84) u127 127)⟩,⟨⟨Z1088,(R Z6316 u80 80),Z1088,Z1088⟩,⟨(R u57 Z2509 57),(R (R Z7756 u101 101) u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763,(R Z5416 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5724 u127 127),Z141,Z141⟩,⟨(R u96 Z1433 96),Z6762,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2836,Z4663⟩,⟨⟨(R u76 Z574 76),(R Z5831 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1822,Z6982,Z1822,Z1822⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z6046,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2245,Z7510,Z2245,Z2245⟩,Z3527,Z5215⟩,⟨⟨(R u7 Z1139 7),Z6404,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7830 u99 99) u111 111),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3833,Z5491⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5754,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1535 126),(R Z6822 u99 99),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z606,Z5848,Z606,Z606⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7042,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R Z3237 u61 61),(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨Z910,Z6130,Z910,Z910⟩,⟨(R Z2289 u100 100),(R (R Z7612 u99 99) u101 101),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3582,(R Z5309 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z6508 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2632,Z4095,Z5561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5673 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1339,(R (R Z6632 u99 99) u101 101),Z1339,Z1339⟩,Z2697,(R Z4375 u100 100)⟩,⟨⟨(R u65 Z415 65),Z5786,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z6879,Z1659,Z1659⟩,(R u126 (R u121 Z2998 121) 126),Z5022⟩,⟨⟨Z696,Z5962,Z696,Z696⟩,⟨(R u121 Z2115 121),(R Z7220 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382,(R (R (R Z5164 u20 20) u84 84) u127 127)⟩,⟨⟨Z1054,Z6252,Z1054,Z1054⟩,⟨(R u126 Z2394 126),(R Z7687 u119 119),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713,Z5390⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5700 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1394,Z6718,Z1394,Z1394⟩,(R u126 Z2806 126),Z4543⟩,⟨⟨(R u76 Z479 76),Z5812,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1759 u100 100),(R Z6944 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z3059 121),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z6008 u101 101),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2189,(R Z7392 u111 111),Z2189,Z2189⟩,Z3458,(R (R (R Z5182 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6334 u80 80),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2538 121),(R Z7766 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780,Z5457⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5732,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1461,(R Z6776 u111 111),Z1461,Z1461⟩,(R (R Z2901 u40 40) u54 54),Z4683⟩,⟨⟨(R u76 Z581 76),(R Z5836 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1832,(R Z7010 u101 101),Z1832,Z1832⟩,(R u126 Z3198 126),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6068,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2253,Z7523,Z2253,Z2253⟩,Z3534,(R Z5256 u100 100)⟩,⟨⟨(R u7 Z1146 7),(R Z6428 u101 101),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2590,(R (R Z7852 u111 111) u119 119),Z2590,Z2590⟩,Z3854,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5760 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6844,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R u121 Z2952 121),(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨Z631,(R Z5852 u127 127),Z631,Z631⟩,⟨(R u104 Z1962 104),(R Z7062 u101 101),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 (R u62 Z3275 62) 64),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127)⟩,⟨⟨(R Z914 u84 84),(R Z6168 u119 119),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7627 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3593,Z5320⟩,⟨⟨(R u121 Z1270 121),Z6526,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2662 u99 99) u119 119),(R (R Z4127 u20 20) u84 84),(R Z5571 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5679 u100 100) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1358,(R Z6646 u99 99),Z1358,Z1358⟩,(R (R Z2716 u84 84) u100 100),(R Z4419 u127 127)⟩,⟨⟨(R u65 Z424 65),Z5792,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6891,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3021 57),Z5052⟩,⟨⟨(R Z702 u80 80),(R Z5972 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u121 Z2123 121),Z7255,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3388,(R (R Z5169 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6284 u111 111),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2407,Z7744,Z2407,Z2407⟩,Z3722,Z5398⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5704 u100 100) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z6731,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,(R u126 Z2813 126),(R Z4587 u127 127)⟩,⟨⟨Z485,Z5817,Z485,Z485⟩,⟨Z1763,(R Z6953 u101 101),Z1763,Z1763⟩,(R u64 Z3077 64),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨Z811,(R Z6020 u111 111),Z811,Z811⟩,⟨Z2219,(R (R Z7428 u80 80) u101 101),Z2219,Z2219⟩,Z3472,(R (R (R Z5186 u20 20) u84 84) u127 127)⟩,⟨⟨Z1114,Z6352,Z1114,Z1114⟩,⟨(R u121 Z2547 121),(R Z7801 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801,Z5471⟩⟩,⟨⟨⟨Z247,Z5741,Z247,Z247⟩,⟨Z1484,Z6802,Z1484,Z1484⟩,(R u104 Z2923 104),(R Z4731 u127 127)⟩,⟨⟨(R u76 Z588 76),Z5840,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1876,(R (R Z7024 u101 101) u111 111),Z1876,Z1876⟩,(R u126 Z3206 126),(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R Z6090 u111 111),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u76 Z2272 76),Z7544,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3550,Z5285⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z6452,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2608,Z3864,(R Z5530 u100 100)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5768,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1553,(R Z6856 u99 99),Z1553,Z1553⟩,(R u121 Z2956 121),(R Z4951 u127 127)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5861 u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1968,Z7103,Z1968,Z1968⟩,Z3319,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),Z6184,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2345 u101 101) u111 111),Z7633,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3610,(R Z5353 u100 100)⟩,⟨⟨(R u121 Z1280 121),(R Z6568 u119 119),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2666,(R (R Z4179 u20 20) u84 84),(R Z5583 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5662 u100 100) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6600 u119 119),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2674,Z4243⟩,⟨⟨(R u7 Z337 7),(R Z5773 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1634 96),(R (R Z6863 u99 99) u101 101),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u121 Z2961 121),Z4977⟩,⟨⟨Z654,(R Z5868 u127 127),Z654,Z654⟩,⟨(R u104 Z2070 104),(R Z7185 u111 111),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3351,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6212 u101 101),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u126 Z2382 126),(R Z7661 u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3665,Z5371⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5690 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1384,Z6694,Z1384,Z1384⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4511 u100 100) u127 127)⟩,⟨⟨Z440,Z5797,Z440,Z440⟩,⟨Z1724,Z6920,Z1724,Z1724⟩,(R u57 Z3032 57),(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z716 7),Z5988,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7304 u80 80) u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3427,(R (R Z5174 u20 20) u84 84)⟩,⟨⟨Z1077,(R Z6304 u80 80),Z1077,Z1077⟩,⟨(R u64 Z2464 64),(R (R Z7751 u99 99) u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3741,Z5413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1427 96),Z6751,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2826,(R Z4647 u127 127)⟩,⟨⟨(R u76 Z523 76),(R Z5827 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1791 u39 39),(R Z6976 u101 101),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z3119 u128 128),(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),Z6032,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2242,Z7493,Z2242,Z2242⟩,Z3503,(R (R (R Z5191 u20 20) u84 84) u127 127)⟩,⟨⟨Z1128,Z6386,Z1128,Z1128⟩,⟨Z2563,(R (R Z7827 u99 99) u111 111),Z2563,Z2563⟩,Z3823,Z5481⟩⟩,⟨⟨⟨Z291,(R Z5751 u127 127),Z291,Z291⟩,⟨Z1498,Z6816,Z1498,Z1498⟩,(R u57 Z2945 57),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5845,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1924,Z7037,Z1924,Z1924⟩,(R u64 Z3220 64),(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨Z907,(R Z6112 u80 80),Z907,Z907⟩,⟨(R u76 Z2281 76),Z7576,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3569,Z5295⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z6492 u119 119),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2619,Z3883,(R Z5550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5669 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1328,Z6622,Z1328,Z1328⟩,Z2683,Z4291⟩,⟨⟨Z387,(R Z5782 u127 127),Z387,Z387⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z6872 u101 101),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨Z683,(R Z5872 u127 127),Z683,Z683⟩,⟨(R u57 Z2089 57),Z7202,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372,(R (R Z5158 u20 20) u84 84)⟩,⟨⟨Z1032,(R Z6236 u80 80),Z1032,Z1032⟩,⟨(R u126 Z2390 126),(R (R Z7675 u101 101) u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5697 u100 100) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1390,(R Z6712 u119 119),Z1390,Z1390⟩,(R Z2770 u101 101),Z4527⟩,⟨⟨(R u76 Z469 76),(R Z5801 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1746,(R Z6936 u80 80),Z1746,Z1746⟩,(R u121 Z3047 121),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),Z6000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2186,Z7354,Z2186,Z2186⟩,Z3454,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6318 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2512 57),(R Z7757 u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5725,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u76 Z1436 76),(R Z6764 u80 80),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2840,Z4667⟩,⟨⟨(R u76 Z575 76),Z5833,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1826,Z6990,Z1826,Z1826⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z6052,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2247,Z7512,Z2247,Z2247⟩,Z3530,Z5220⟩,⟨⟨(R u7 Z1141 7),Z6408,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7838 u101 101),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3837,Z5492⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5757,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u126 Z1536 126),(R Z6823 u101 101),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2949 121),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨Z609,(R Z5849 u127 127),Z609,Z609⟩,⟨(R (R Z1949 u46 46) u54 54),Z7055,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 (R u62 Z3265 62) 64),(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z911 u84 84),Z6132,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2295,(R Z7616 u99 99),Z2295,Z2295⟩,Z3583,Z5310⟩,⟨⟨(R u57 Z1248 57),(R Z6512 u101 101),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2637,Z4099,Z5562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5676 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1340,(R Z6638 u99 99),Z1340,Z1340⟩,Z2703,Z4383⟩,⟨⟨(R u65 Z418 65),(R Z5787 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z6880 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3018,Z5027⟩,⟨⟨(R Z699 u80 80),Z5964,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u121 Z2117 121),(R Z7224 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384,(R (R Z5165 u20 20) u84 84)⟩,⟨⟨Z1058,Z6260,Z1058,Z1058⟩,⟨Z2396,(R Z7727 u111 111),Z2396,Z2396⟩,Z3715,Z5395⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5701 u100 100) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1398,Z6723,Z1398,Z1398⟩,(R u126 Z2807 126),Z4547⟩,⟨⟨(R u76 Z480 76),Z5814,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1760 u100 100),Z6946,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z3060 121),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z6014,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z2207,(R Z7407 u80 80),Z2207,Z2207⟩,Z3469,(R (R Z5183 u20 20) u84 84)⟩,⟨⟨Z1103,(R (R Z6338 u80 80) u111 111),Z1103,Z1103⟩,⟨(R u121 Z2541 121),(R (R Z7767 u111 111) u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782,Z5462⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5734,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6780 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u104 Z2916 104),Z4711⟩,⟨⟨(R u76 Z582 76),(R Z5837 u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1833,(R (R Z7016 u99 99) u101 101),Z1833,Z1833⟩,(R u126 Z3199 126),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6074 u99 99),Z864,Z864⟩,⟨Z2254,(R Z7524 u99 99),Z2254,Z2254⟩,Z3545,Z5275⟩,⟨⟨(R u7 Z1148 7),(R Z6440 u111 111),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2599,Z3858,Z5506⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5761,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 Z1544 126),(R Z6845 u111 111),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2953 121),Z4934⟩,⟨⟨Z635,Z5853,Z635,Z635⟩,⟨(R u104 Z1963 104),(R Z7072 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨Z915,Z6172,Z915,Z915⟩,⟨(R (R Z2320 u46 46) u61 61),Z7628,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594,Z5325⟩,⟨⟨(R u121 Z1271 121),(R Z6532 u119 119),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2663 u99 99),(R (R Z4147 u20 20) u84 84),Z5577⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5685 u100 100),Z35,Z35⟩,⟨Z1372,(R (R Z6652 u99 99) u119 119),Z1372,Z1372⟩,(R (R Z2717 u84 84) u100 100),(R Z4471 u100 100)⟩,⟨⟨(R u65 Z427 65),Z5793,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),(R Z6902 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3022 57),(R Z5053 u127 127)⟩,⟨⟨(R Z704 u80 80),Z5976,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u121 Z2125 121),(R Z7256 u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3413,(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6292 u119 119),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2413,(R Z7745 u111 111),Z2413,Z2413⟩,Z3733,Z5399⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5705 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1421 96),Z6732,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u126 Z2815 126),Z4595⟩,⟨⟨Z491,Z5819,Z491,Z491⟩,⟨(R Z1764 u100 100),Z6957,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z3095 u58 58),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6022,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2225,(R (R Z7446 u80 80) u99 99),Z2225,Z2225⟩,Z3488,(R (R Z5187 u20 20) u84 84)⟩,⟨⟨Z1115,Z6358,Z1115,Z1115⟩,⟨(R u121 Z2548 121),(R Z7806 u101 101),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805,(R Z5472 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5742 u127 127),Z267,Z267⟩,⟨Z1485,Z6806,Z1485,Z1485⟩,(R (R Z2926 u119 119) u128 128),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u76 Z592 76),Z5841,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1879,(R Z7025 u101 101),Z1879,Z1879⟩,(R u126 Z3207 126),(R (R Z5112 u20 20) u84 84)⟩,⟨⟨(R Z888 u20 20),(R Z6092 u111 111),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2274,(R (R Z7554 u101 101) u111 111),Z2274,Z2274⟩,Z3563,Z5290⟩,⟨⟨(R Z1205 u20 20),Z6460,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2610,Z3866,(R (R Z5531 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5769,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1566,(R Z6857 u101 101),Z1566,Z1566⟩,(R u121 Z2957 121),(R Z4954 u100 100)⟩,⟨⟨(R Z650 u69 69),(R Z5862 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1975 u101 101),Z7124,(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3320,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),Z6188,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2346 u101 101),Z7641,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3620,(R Z5356 u100 100)⟩,⟨⟨Z1288,(R Z6576 u99 99),Z1288,Z1288⟩,Z2668,(R (R Z4183 u20 20) u84 84),Z5584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5663 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6602 u99 99),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2677,(R Z4267 u100 100)⟩,⟨⟨(R u7 Z339 7),Z5776,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1637 96),(R Z6865 u99 99),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u121 Z2962 121),(R Z4978 u127 127)⟩,⟨⟨Z657,Z5869,Z657,Z657⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z7188 u80 80),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3353,(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6222 u111 111),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u126 Z2384 126),Z7665,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5691 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1385,(R (R Z6706 u111 111) u119 119),Z1385,Z1385⟩,(R Z2745 u61 61),Z4515⟩,⟨⟨Z459,Z5798,Z459,Z459⟩,⟨Z1726,Z6922,Z1726,Z1726⟩,(R u57 Z3033 57),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z5992,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7316,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3428,(R (R Z5175 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z6308 u80 80),Z1079,Z1079⟩,⟨(R u104 Z2491 104),(R Z7752 u99 99),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3754,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5716 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u76 Z1430 76),(R Z6757 u99 99),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2827,Z4651⟩,⟨⟨(R u76 Z529 76),Z5828,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1820,(R Z6979 u111 111),Z1820,Z1820⟩,(R Z3120 u128 128),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2243,Z7497,Z2243,Z2243⟩,Z3505,(R (R (R Z5192 u20 20) u84 84) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z6394,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2576,(R Z7828 u99 99),Z2576,Z2576⟩,Z3827,(R Z5487 u127 127)⟩⟩,⟨⟨⟨Z292,(R Z5752 u127 127),Z292,Z292⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6817 u119 119),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u57 Z2946 57),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5846 u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1931,(R Z7038 u80 80),Z1931,Z1931⟩,(R u64 Z3221 64),(R (R (R Z5129 u20 20) u84 84) u100 100)⟩,⟨⟨Z908,Z6114,Z908,Z908⟩,⟨(R u76 Z2284 76),(R Z7605 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3570,Z5296⟩,⟨⟨Z1235,Z6500,Z1235,Z1235⟩,Z2620,(R Z4075 u100 100),Z5557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5670 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1336,(R Z6626 u119 119),Z1336,Z1336⟩,Z2693,(R Z4311 u127 127)⟩,⟨⟨(R u1 Z389 1),Z5784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z6873 u101 101) u119 119),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5011 u127 127)⟩,⟨⟨Z685,Z5956,Z685,Z685⟩,⟨(R u57 Z2095 57),Z7204,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373,(R (R Z5162 u20 20) u84 84)⟩,⟨⟨Z1046,Z6244,Z1046,Z1046⟩,⟨(R u126 Z2391 126),Z7683,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710,Z5383⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5698 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1391,Z6714,Z1391,Z1391⟩,(R u126 Z2800 126),Z4531⟩,⟨⟨(R u76 Z477 76),Z5804,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1755,(R (R Z6939 u80 80) u99 99),Z1755,Z1755⟩,(R u121 Z3048 121),(R (R (R Z5072 u20 20) u84 84) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z6002 u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2187,(R Z7355 u99 99),Z2187,Z2187⟩,Z3455,(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z6324 u80 80) u99 99),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2518 57),Z7764,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776,(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5730,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6765,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,Z2878,(R Z4671 u127 127)⟩,⟨⟨(R u76 Z576 76),(R Z5834 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1827,(R Z6994 u99 99),Z1827,Z1827⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z6056,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2248,Z7518,Z2248,Z2248⟩,Z3531,(R Z5221 u127 127)⟩,⟨⟨(R u7 Z1143 7),Z6416,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7840 u101 101) u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3840,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5758,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6827,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u121 Z2950 121),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨Z620,Z5850,Z620,Z620⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7057,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u64 (R u62 Z3266 62) 64),(R (R (R Z5135 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z912 u84 84),Z6138,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2310,(R (R Z7617 u99 99) u119 119),Z2310,Z2310⟩,Z3585,(R Z5311 u127 127)⟩,⟨⟨(R u121 Z1265 121),(R Z6522 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2643,(R Z4119 u127 127),(R Z5565 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5677 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R (R Z6642 u99 99) u111 111),Z1341,Z1341⟩,(R Z2713 u100 100),Z4387⟩,⟨⟨(R u65 Z421 65),(R Z5788 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z6881 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3019 57),(R Z5028 u127 127)⟩,⟨⟨(R Z700 u80 80),Z5968,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u121 Z2119 121),(R Z7245 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385,(R (R Z5167 u20 20) u84 84)⟩,⟨⟨Z1067,(R Z6268 u99 99),Z1067,Z1067⟩,⟨Z2402,(R Z7741 u99 99),Z2402,Z2402⟩,Z3716,(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5702 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z6725 u101 101),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,(R u126 Z2809 126),Z4555⟩,⟨⟨(R u76 Z482 76),(R Z5815 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1761 u100 100),Z6947,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z3069 u127 127),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R Z782 u32 32),Z6016,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2210,(R (R Z7416 u80 80) u99 99),Z2210,Z2210⟩,Z3470,(R (R Z5184 u20 20) u84 84)⟩,⟨⟨Z1105,(R (R Z6340 u80 80) u111 111),Z1105,Z1105⟩,⟨(R u121 Z2542 121),(R Z7768 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5736,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6787 u80 80) u101 101),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2917,Z4715⟩,⟨⟨(R u76 Z586 76),Z5838,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1834,(R Z7020 u99 99),Z1834,Z1834⟩,(R u126 Z3204 126),(R (R (R Z5101 u20 20) u84 84) u127 127)⟩,⟨⟨Z882,(R Z6080 u101 101),Z882,Z882⟩,⟨Z2256,(R Z7540 u101 101),Z2256,Z2256⟩,Z3546,(R Z5276 u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6442,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2602,Z3859,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5766,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1545 126),Z6846,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2954 121),Z4935⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5859 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u104 Z1965 104),(R Z7078 u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R Z916 u84 84),(R Z6176 u80 80),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z2321 u61 61),(R Z7630 u111 111),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3595,(R Z5326 u127 127)⟩,⟨⟨(R u121 Z1274 121),Z6556,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2664 u99 99) u119 119),(R (R Z4167 u20 20) u84 84),(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5686 u100 100) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,(R (R Z6664 u101 101) u111 111),Z1375,Z1375⟩,(R (R Z2718 u84 84) u100 100),(R Z4487 u100 100)⟩,⟨⟨(R u65 Z430 65),Z5794,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1706 u99 99) u101 101),Z6903,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u57 Z3029 57),Z5054⟩,⟨⟨(R u7 Z707 7),Z5980,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 Z2126 121),(R Z7265 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422,(R (R (R Z5171 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z1074 u69 69),(R Z6294 u80 80),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2425 u39 39),(R Z7747 u119 119),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3737,Z5400⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5706 u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1423 76),Z6748,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u126 Z2816 126),Z4623⟩,⟨⟨(R Z514 u12 12),Z5820,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1773,(R Z6965 u101 101),Z1773,Z1773⟩,Z3105,(R (R Z5084 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z6024,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2236 u99 99) u111 111),(R (R Z7452 u80 80) u119 119),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3489,(R (R Z5188 u20 20) u84 84)⟩,⟨⟨Z1124,Z6362,Z1124,Z1124⟩,⟨(R u121 Z2550 121),Z7813,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806,Z5474⟩⟩,⟨⟨⟨Z268,(R Z5746 u127 127),Z268,Z268⟩,⟨Z1487,(R Z6811 u99 99),Z1487,Z1487⟩,(R u57 Z2939 57),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5842 u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1893 u39 39),(R (R Z7026 u101 101) u119 119),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3208 126),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z895,Z6094,Z895,Z895⟩,⟨(R u76 Z2275 76),(R Z7563 u119 119),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3564,(R Z5291 u127 127)⟩,⟨⟨(R Z1206 u32 32),(R Z6468 u99 99),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2611,Z3868,(R Z5541 u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5770,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1577 u32 32),Z6859,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u121 Z2958 121),Z4955⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5864,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7159 u101 101),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3324,(R (R (R Z5147 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z942 u20 20),Z6200,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7649 u111 111),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3644,(R Z5361 u100 100)⟩,⟨⟨Z1296,(R Z6580 u101 101),Z1296,Z1296⟩,Z2669,(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z5586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5665 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6614,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2678,Z4275⟩,⟨⟨(R u7 Z340 7),Z5777,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6867 u99 99),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u121 Z2963 121),(R Z4995 u100 100)⟩,⟨⟨Z663,(R Z5870 u127 127),Z663,Z663⟩,⟨Z2083,(R (R Z7199 u80 80) u111 111),Z2083,Z2083⟩,Z3355,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6224 u111 111),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u126 Z2386 126),(R Z7669 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3677,Z5375⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5692 u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1386,(R (R Z6708 u111 111) u119 119),Z1386,Z1386⟩,(R (R Z2766 u101 101) u119 119),Z4519⟩,⟨⟨(R Z462 u12 12),Z5799,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1729,(R Z6932 u80 80),Z1729,Z1729⟩,(R u57 Z3034 57),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z5996,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7329 u111 111),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3443,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z6310 u80 80),Z1082,Z1082⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R Z7753 u99 99) u119 119),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3756,Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5723,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z6761 u111 111),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,Z2830,Z4659⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5829,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1821,Z6980,Z1821,Z1821⟩,(R Z3123 u128 128),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z6044 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2244,Z7502,Z2244,Z2244⟩,Z3519,Z5201⟩,⟨⟨(R u7 Z1135 7),(R Z6400 u119 119),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7829 u99 99) u119 119),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3830,Z5488⟩⟩,⟨⟨⟨Z293,Z5753,Z293,Z293⟩,⟨(R u126 Z1533 126),Z6821,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2947 57),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z599,Z5847,Z599,Z599⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7040,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3231,(R (R (R Z5131 u20 20) u84 84) u100 100)⟩,⟨⟨Z909,Z6120,Z909,Z909⟩,⟨(R u76 Z2287 76),Z7610,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3581,(R Z5297 u127 127)⟩,⟨⟨(R u57 Z1239 57),Z6502,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2623,Z4087,(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5671 u100 100) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1337,(R Z6628 u119 119),Z1337,Z1337⟩,Z2694,Z4343⟩,⟨⟨(R u1 Z398 1),(R Z5785 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6878 u111 111),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u126 (R u121 Z2997 121) 126),Z5019⟩,⟨⟨Z687,Z5960,Z687,Z687⟩,⟨(R u121 Z2112 121),Z7207,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375,(R (R Z5163 u20 20) u84 84)⟩,⟨⟨Z1049,Z6248,Z1049,Z1049⟩,⟨(R u126 Z2393 126),(R Z7685 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5699 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z6715,Z1393,Z1393⟩,(R u126 Z2803 126),Z4539⟩,⟨⟨(R u76 Z478 76),Z5807,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1757,(R (R Z6940 u80 80) u101 101),Z1757,Z1757⟩,(R u121 Z3058 121),(R (R (R Z5076 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6004 u99 99),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z2188,(R (R Z7385 u101 101) u111 111),Z2188,Z2188⟩,Z3456,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6328 u80 80) u101 101),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2535 121),(R Z7765 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778,(R (R Z5453 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5731 u127 127),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1447,Z6769,Z1447,Z1447⟩,(R u64 Z2887 64),Z4679⟩,⟨⟨(R u76 Z580 76),Z5835,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1828,(R Z7000 u119 119),Z1828,Z1828⟩,(R u126 Z3197 126),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z6062,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2250,Z7520,Z2250,Z2250⟩,Z3533,(R Z5234 u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z6424 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2589,(R Z7851 u119 119),Z2589,Z2589⟩,Z3841,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5759,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6842 u101 101),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u121 Z2951 121),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z621,(R Z5851 u127 127),Z621,Z621⟩,⟨(R u104 Z1961 104),Z7058,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u64 (R u62 Z3267 62) 64),(R (R (R Z5136 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z913 u84 84),Z6154,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7621 u101 101),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589,(R Z5312 u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z6524 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2660 u99 99) u119 119),(R (R Z4123 u20 20) u84 84),Z5570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5678 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1349,(R (R Z6644 u99 99) u111 111),Z1349,Z1349⟩,(R (R Z2715 u84 84) u100 100),Z4399⟩,⟨⟨(R u65 Z422 65),Z5789,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z6883 u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3020 57),(R Z5035 u127 127)⟩,⟨⟨(R Z701 u80 80),(R Z5970 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u121 Z2121 121),(R Z7250 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3386,(R (R Z5168 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6272 u101 101),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2404,(R Z7742 u101 101),Z2404,Z2404⟩,Z3719,Z5397⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5703 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1417 u12 12) u32 32),Z6729,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,(R u126 Z2812 126),Z4575⟩,⟨⟨Z483,(R Z5816 u127 127),Z483,Z483⟩,⟨(R Z1762 u100 100),Z6949,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3071,(R (R Z5080 u20 20) u84 84)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z6018 u111 111),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z2213,(R Z7421 u80 80),Z2213,Z2213⟩,Z3471,(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1108,(R (R Z6348 u80 80) u119 119),Z1108,Z1108⟩,⟨(R u121 Z2544 121),(R Z7799 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789,Z5466⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5737 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6796,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u104 Z2920 104),(R Z4727 u127 127)⟩,⟨⟨(R u76 Z587 76),Z5839,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1838,(R (R Z7021 u99 99) u119 119),Z1838,Z1838⟩,(R u126 Z3205 126),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),Z6086,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2259,(R Z7543 u111 111),Z2259,Z2259⟩,Z3547,Z5283⟩,⟨⟨Z1182,(R Z6448 u119 119),Z1182,Z1182⟩,Z2607,Z3861,(R Z5525 u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5767 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1546 126),(R Z6847 u119 119),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2955 121),(R Z4936 u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5860,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u104 Z1966 104),Z7091,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3318,(R (R Z5144 u20 20) u84 84)⟩,⟨⟨Z917,Z6178,Z917,Z917⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z7632 u119 119),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3596,(R Z5339 u127 127)⟩,⟨⟨(R u121 Z1279 121),Z6562,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2665 u99 99) u119 119),(R (R Z4171 u20 20) u84 84),Z5582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5688 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1378,(R (R Z6672 u101 101) u119 119),Z1378,Z1378⟩,Z2735,(R Z4499 u100 100)⟩,⟨⟨(R u65 Z431 65),(R Z5795 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z6915,Z1712,Z1712⟩,(R u57 Z3030 57),(R Z5055 u127 127)⟩,⟨⟨(R u7 Z710 7),Z5984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z2128 121),(R Z7293 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424,(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z6296 u80 80),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2427 u39 39),(R (R Z7748 u99 99) u101 101),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3738,Z5401⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5707 u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1424,(R Z6749 u80 80),Z1424,Z1424⟩,(R u126 Z2818 126),Z4633⟩,⟨⟨(R Z515 u12 12),Z5821,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1787 u39 39),Z6969,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3117,(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6026 u119 119),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2238 u111 111),(R (R Z7472 u80 80) u99 99),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3498,(R (R (R Z5189 u20 20) u84 84) u127 127)⟩,⟨⟨Z1126,Z6368,Z1126,Z1126⟩,⟨(R u121 Z2551 121),(R Z7817 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3808,Z5477⟩⟩,⟨⟨⟨Z270,Z5748,Z270,Z270⟩,⟨Z1495,(R Z6812 u101 101),Z1495,Z1495⟩,(R u57 Z2940 57),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5843,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1894 u39 39),Z7032,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z3209 126),(R (R (R Z5114 u20 20) u84 84) u127 127)⟩,⟨⟨Z897,(R Z6100 u119 119),Z897,Z897⟩,⟨(R u76 Z2278 76),(R Z7571 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3566,Z5293⟩,⟨⟨(R (R Z1207 u20 20) u32 32),(R Z6472 u101 101),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2612,Z3875,Z5544⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5771,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1580 96),Z6861,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u121 Z2959 121),Z4961⟩,⟨⟨Z652,Z5866,Z652,Z652⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z7167 u111 111),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3326,(R (R Z5148 u20 20) u84 84)⟩,⟨⟨Z943,Z6202,Z943,Z943⟩,⟨(R u126 Z2377 126),Z7650,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨Z1302,(R Z6592 u111 111),Z1302,Z1302⟩,Z2671,Z4211,(R Z5656 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17086 ok17086)
