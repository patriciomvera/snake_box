import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 15570141288) (lf 90117)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 129206509461643) (lf 8265123235300205346880) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 8560027915313891016712) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 1116978477548273692) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 1004392885984198664) (lf 7852499029) (lf 7852499029)) (node (lf 16712130775) (lf 93467883945996) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 113260637044780) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 102260219002924) (lf 134702322573477) (lf 134702322573477)) (node (lf 139103322218653) (lf 81371108990996) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754468946140) (lf 8117477200926966628372) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10537361547) (lf 1116994973108994106) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 9298023803242437673012) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 14094426194) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 11140956198) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3195219) (lf 1098989367538319434) (lf 1204363)) (node (lf 98967120789636) (lf 7084333429808762830864) (lf 98967120789636) (lf 98967120789636)) (node (lf 12322920488879339945998) (lf 1008916274136907848) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 9002812823478508863496) (lf 8255348851) (lf 8255348851))) (node (node (lf 24740152582149) (lf 13086916643) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 8265006121918684200988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843415) (lf 945860934235734024) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 120955675049996) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182981059645553156114) (lf 819750800632234030) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107957927) (lf 117653516222508) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922204) (lf 945860936114782244) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 8560036937906308562980) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875768844) (lf 1116998271643877440) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1153027620231119008) (lf 1135006070466052148) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 108858899685446) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 909820590465564714) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 7896071233846752313360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101141137) (lf 1080977167783460942) (lf 15101141137) (lf 15101141137)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 1008895936393117712) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 8265105201110486532124) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 1004392886252634124) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 9003056020057410568204) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 1135014320159031342) (lf 1237127) (lf 1237127)) (node (lf 66524279136309) (lf 7084360467899201519662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 105014501408806) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8560118002699601379364) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 1008919572671741987) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 9150449851752004452406) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 1044956066809110620) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 108863999754296) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 32438613270539) (lf 9150593946049359642640) (lf 32438613270539) (lf 32438613270539)) (node (lf 12470512453668972429395) (lf 8855446079352376918102) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1135043461982863588) (lf 666609717912698892) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035172900632860393480) (lf 1008913529384468508) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 900818886352863276) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369947) (lf 122604942622732) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 97866467393556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319061) (lf 1008913531129298998) (lf 1319061) (lf 1319061)) (node (lf 16711622837) (lf 8264961099116549947444) (lf 16711622837) (lf 16711622837)) (node (lf 7047258149) (lf 1004411580903374904) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 990882085223497764) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826967) (lf 1135024766928781398) (lf 1826967) (lf 1826967)) (node (lf 15638012103) (lf 8265042167208377647162) (lf 15638012103) (lf 15638012103)) (node (lf 7584211051) (lf 6567707497755597504520) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 1098979471933669432) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 8117477228414757322822) (lf 155655)) (node (lf 319523) (lf 9150287701274697891856) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 9150593972437638709312) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 6789149491433807593480) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 7600869292068403839004) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 801715506838388744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 8560090967907697573900) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 117660831105068) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 105558753935404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 860285396368900132) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 8117513229723985657876) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 900825489529700416) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 9150485879449511854132) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 14967079004) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 8560280133385698639910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 1098993765584830546) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 7379508356586416799760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197967) (lf 8043744296414825070664) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 8117396129536604045320) (lf 7986896947) (lf 7986896947))) (node (node (lf 3020005381) (lf 878297594512916496) (lf 3020005381) (lf 3020005381)) (node (lf 16174817425) (lf 7896107269240841109532) (lf 16174817425) (lf 16174817425)) (node (lf 2040033) (lf 990866691188293640) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 8560181039900245147660) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537312403) (lf 878307492130979886) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 138546787287084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 990882084351082532) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 93469494558756) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 109962102210632) (lf 88521223348365) (lf 88521223348365)) (node (lf 696393) (lf 9150566944242804670516) (lf 696393) (lf 696393)) (node (lf 136905372803303) (lf 1004423676739420234) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 9002839868166017318962) (lf 3326245) (lf 3326245)))) (node (node (node (lf 738671712145571973) (lf 3490145) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3825524745) (lf 9298023783451228373008) (lf 3825524745) (lf 3825524745)) (node (lf 123159128375440) (lf 1008923970718318676) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727597867061) (lf 9002956938666584981512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956875) (lf 107212853051420) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319406406267060242) (lf 9150593952646429409308) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191345281055680184474) (lf 12818939916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 6789140490831622602772) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 107214463991860) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 864786791604420654) (lf 4362543157) (lf 4362543157)) (node (lf 1892547) (lf 11409285162) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 120957285662756) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 1117005970372755534) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 9150485880549023481910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 127558314983528) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 134152767569976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1140924423) (lf 3506545) (lf 1140924423) (lf 1140924423)) (node (lf 90068884532266470469812234) (lf 783712100156801052) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668972421138) (lf 9298167939321234718810) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1135041812513980596) (lf 6789140486433576091660) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971768328) (lf 95668450738220) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412517) (lf 1008905279020367916) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057749) (lf 747678908379611156) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 7748461254658811691028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458889) (lf 1135014320695902262) (lf 12416458889) (lf 12416458889)) (node (lf 67623924949035) (lf 837768492375031860) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 1004418177973239864) (lf 958565) (lf 958565)) (node (lf 3195139) (lf 8560054953404329705510) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 1135026965952036954) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147913) (lf 9150593969139103825978) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 7453151213295266594824) (lf 7449960527) (lf 7449960527)) (node (lf 3522881) (lf 115462277578826) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 9003056051943247773766) (lf 1138821)) (node (lf 1368227) (lf 864770297587662864) (lf 1368227) (lf 1368227)) (node (lf 614413) (lf 927851480038883400) (lf 614413) (lf 614413)) (node (lf 1657395039200706664) (lf 747672312182259720) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 9150395794262824747036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134471) (lf 9127321608) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 7453313345080875483148) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 123158389325868) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1116998268757737516) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778331) (lf 1004403882979688484) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 9003001981259928535060) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 107215269298240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 8265069185507607035956) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1826924) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 101166478721066) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73733) (lf 3539287) (lf 1099005860212736104) (lf 73733)) (node (lf 6912663591) (lf 9150395787665754980368) (lf 6912663591) (lf 6912663591)) (node (lf 8781650092016033906830) (lf 9298140907827865796680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 108860778528776) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 878304191582781456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 9150485866255372320796) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 74774039224328) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 8560199054298754662412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147990677) (lf 963877534318641198) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 1008926169741606956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843361) (lf 90167202013220) (lf 1843361) (lf 1843361)) (node (lf 2023615) (lf 6789203550022498926628) (lf 2023615) (lf 2023615))) (node (node (lf 720662262378037388) (lf 1008916274136809507) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 9150666023434607001652) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 111057922941002) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506473) (lf 127555295051826) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 7046897701) (lf 8855337954478412857360) (lf 7046897701) (lf 7046897701)) (node (lf 131956429357200) (lf 1135026961187029076) (lf 131956429357200) (lf 131956429357200)) (node (lf 112434676543674628493180980) (lf 1044909887589253128) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 810743593928343596) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 909804096918732812) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8560027921910960783380) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 1135014320561684532) (lf 10134659209) (lf 10134659209)) (node (lf 106115288719541) (lf 963865983540953134) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 14966734898) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 8560181053094384680996) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 123158389325908) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8265105215404137693238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 6272523563778688778248) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 909828287046959160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907719) (lf 3309941) (lf 9731907719) (lf 9731907719)) (node (lf 837765199679471754) (lf 864776894657429532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089988771729391762) (lf 9298276029010826690656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 8560027917512914272268) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520417976457) (lf 100066497314860) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 864791188308672556) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057693) (lf 12819005460) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 9002839851673342902292) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 828750302433935496) (lf 927848738104918074) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 138001260109995) (lf 7379562419573154644020) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 101162318291000) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 801732000385220646) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 1117015865977405536) (lf 6510092321) (lf 6510092321)) (node (lf 15638012041) (lf 8043681241621995257920) (lf 15638012041) (lf 15638012041)) (node (lf 16175194319) (lf 9002677715489687502856) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 134153975529546) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 8560280153176907939914) (lf 1138823)) (node (lf 3557138469) (lf 1008885487811002384) (lf 3557138469) (lf 3557138469)) (node (lf 892941) (lf 9150512912042392404040) (lf 892941) (lf 892941)) (node (lf 17248952553) (lf 8560054936911655288840) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 9150404801462079504412) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 891787499385962504) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 828739304498331660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 136350381572140) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1080973869248479276) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 891802892548751396) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 6272640672762163413028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 1008911880586788928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1441222253865320480) (lf 981883680853753908) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7584161895) (lf 909835982755938374) (lf 7584161895) (lf 7584161895)) (node (lf 3522845) (lf 11409391658) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 9150404794865009737744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079631) (lf 9150666034429723279432) (lf 16175079631) (lf 16175079631)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771370446980) (lf 927848735286345744) (lf 85771370446980) (lf 85771370446980)) (node (lf 32439284441139) (lf 1008892084881096732) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 666609717040283660) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018041) (lf 8560280119092047478796) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135030259721961516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13060808272824844976162) (lf 14966636582) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105473) (lf 101166076067876) (lf 2105473) (lf 2105473))) (node (node (lf 990878240020267148) (lf 1135017070347386952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664488512367419398) (lf 8264979114614571089974) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1117024664621449416) (lf 1044950569250971730) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391789) (lf 9002920932959310135346) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 1333122668064718856) (lf 1008885487811330064) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 63228026200147) (lf 1117024657037197396) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028069) (lf 81373255860236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 107212853379100) (lf 13892968591) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 1008901980485435436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 747678909252026388) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237129) (lf 107214598209590) (lf 1237129) (lf 1237129)) (node (lf 136902151184567) (lf 1135002771931168814) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 1099000916571226162) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 909817291930681380) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 981902379597906006) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 7379562422871689527354) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 8117197971152999383048) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 8560280143281303289912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490069641) (lf 3424633) (lf 13490069641) (lf 13490069641)) (node (lf 8633913991695749628042) (lf 963856087935975452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 860268901815189512) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798647) (lf 6789149493632830849036) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 105564055535660) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 1080963973643681836) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369885) (lf 1004413777510744084) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 9932996628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078634) (lf 8043645206227906461748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 13288333382) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 828753598149492774) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 1135039060579942512) (lf 15100813469) (lf 15100813469)) (node (lf 7181393995) (lf 9298059838636526469184) (lf 7181393995) (lf 7181393995)) (node (lf 16040911055) (lf 6789140484234552836104) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 134154512400466) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 134155988795496) (lf 155653)) (node (lf 15100813457) (lf 7379400270195359711248) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 9150566950839874437184) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 738665112927502344) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 1351104630041640972) (lf 1134992876326191132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6241820693) (lf 747672311309844488) (lf 6241820693) (lf 6241820693)) (node (lf 16712130743) (lf 7305676342096147333132) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 113262784528428) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573461) (lf 1080966172666970156) (lf 134702322573461) (lf 134702322573461)) (node (lf 138553499295962) (lf 122605479493652) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105000128732) (lf 8560199058696801173524) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 900818887158333492) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 14966997074) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 134151559610406) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3277139) (lf 990907373990936658) (lf 1335435)) (node (lf 125356406513826) (lf 783705505637187600) (lf 125356406513826) (lf 125356406513826)) (node (lf 12322920488879339913230) (lf 1080973869248577608) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 101164197019656) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957921293) (lf 878287698908119056) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953444497) (lf 9150449837458353291292) (lf 12953444497) (lf 12953444497)) (node (lf 1761481) (lf 945830694914506760) (lf 1761481) (lf 1761481)) (node (lf 136905775554745) (lf 127552744914956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981059645083369476) (lf 878301994572759086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 123151745450028) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348640) (lf 945846088077295652) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105535) (lf 747687705345048612) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 1116999922857476160) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 8265105214304626065460) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 122608834936902) (lf 7584161865) (lf 7584161865)) (node (lf 3178789) (lf 9003001993354556440618) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 3825524773) (lf 8043645186436697161744) (lf 3825524773) (lf 3825524773)) (node (lf 16174882961) (lf 8043744299713359953998) (lf 16174882961) (lf 16174882961)) (node (lf 68727597867123) (lf 8117477194329896861704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 1008913528579162128) (lf 3154255887) (lf 3154255887)) (node (lf 63225878437907) (lf 8265123215508996046876) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855771) (lf 860278797688422412) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 1098955282677858316) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 837768497676632116) (lf 1499287) (lf 1499287)) (node (lf 4362543159) (lf 810743596075876398) (lf 4362543159) (lf 4362543159)) (node (lf 1876131) (lf 91266713640998) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 828752498637864996) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 1008919577168183374) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 900819986669961270) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 120953527591004) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 120958627840056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 58827831877675) (lf 9298167898639304491024) (lf 58827831877675) (lf 58827831877675)) (node (lf 12470404365078758055954) (lf 9298167937122211463254) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9298276040563618513076) (lf 9002677717688710758412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224988445433233416) (lf 1080971123422527516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 98961684070444) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869853) (lf 1099000914021089292) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 7305712375291212873748) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 1080963977066709046) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 8855256909476329340980) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 909828286174543928) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 9003001990056021557284) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512009) (lf 8855337977568157040698) (lf 13490512009) (lf 13490512009)) (node (lf 7584211047) (lf 6789068426640514777096) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 111063962566726) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 990900776921169990) (lf 155659)) (node (lf 352291) (lf 783705503087034384) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 91268592222216) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 810733700471226396) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 9002812825677532119052) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 119857706909740) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 963875879145439276) (lf 134702322458773) (lf 134702322458773)) (node (lf 138553297944732) (lf 1004400584444756004) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 8560235087493820203028) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 900827140743299136) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 9298059832039456702516) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 15570821224) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 9003001991155533185062) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1044956067077619804) (lf 1089541)) (node (lf 1368103) (lf 810727103401459728) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 8265105225299742343240) (lf 16040714439) (lf 16040714439)) (node (lf 8255332403) (lf 8560117987306438590472) (lf 8255332403) (lf 8255332403))) (node (node (lf 3020136461) (lf 878300893047848976) (lf 3020136461) (lf 3020136461)) (node (lf 12886327440) (lf 8043681221830785957916) (lf 12886327440) (lf 12886327440)) (node (lf 2040009) (lf 1044940126038065160) (lf 2040009) (lf 2040009)) (node (lf 17249018101) (lf 891789699281633292) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147925139) (lf 900827139535339566) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 1008923970718318636) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 1044940127917113380) (lf 1843421) (lf 1843421)) (node (lf 2056383) (lf 7305676355290286866468) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 109964249694280) (lf 121506840682645) (lf 121506840682645)) (node (lf 827477) (lf 8855446060660679245876) (lf 827477) (lf 827477)) (node (lf 136905372803301) (lf 1044946171204460618) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375401) (lf 108863597101106) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 7046897703) (lf 900799095949033488) (lf 7046897703) (lf 7046897703)) (node (lf 131955221397648) (lf 1080981565829988436) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528305913909) (lf 8560280116893024223240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 878297595318222876) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 9298167905236374257692) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 9396019212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 90169885884436) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 1008905283517022260) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 8265006131814288850990) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892515) (lf 93465736896554) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 127554355527716) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 1135020368882270286) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 9298059833138968330294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764498567338) (lf 134155384815724) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473717) (lf 8560181064089500958776) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1140924421) (lf 3539313) (lf 1140924421) (lf 1140924421)) (node (lf 90068884532267569981440010) (lf 810733698323677212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361344659) (lf 9298276025712291807322) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982748852) (lf 90169349013516) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 79724190736521) (lf 107214061027372) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 1080962874132037676) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767837) (lf 801722103908155412) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 8117396136133673811988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319049) (lf 864793393975787578) (lf 1319049) (lf 1319049)) (node (lf 11585104751532957909018) (lf 8264979113515059462196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 990893079467360312) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 1080987066810892384) (lf 6509830173) (lf 6509830173)) (node (lf 1908937) (lf 7600959383852160712768) (lf 1908937) (lf 1908937)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 120959835799626) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 8117513259410799607882) (lf 1204357)) (node (lf 1400995) (lf 900799095143497744) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 7896134315027861192776) (lf 7315480589) (lf 7315480589)) (node (lf 16175194345) (lf 9002758780282980319240) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 11745452199) (lf 9297969746852769595420) (lf 11745452199) (lf 11745452199)) (node (lf 16577650899) (lf 12818907144) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 7748461250260765179916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 131952334995500) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 927851479636181036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778327) (lf 12819136548) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1044916484659019796) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669792) (lf 8855364995867386429492) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15503777959) (lf 16376127604) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 828755797172748330) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 9297969740255699828752) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101190345) (lf 8855446071655795523656) (lf 15101190345) (lf 15101190345)) (node (lf 16443662547) (lf 111059801817096) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 864780748316999696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 9298059818845317169180) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 122604674187272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 909804097791148044) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147925125) (lf 981891932828155950) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 1080983764853276716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 122606553235492) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 97867541135396) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 1008916280780783688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 9298239976024551850036) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 122609103372362) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522857) (lf 11946262578) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 7046733833) (lf 9150485859658302554128) (lf 7046733833) (lf 7046733833)) (node (lf 1728595) (lf 1080987063388209236) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 9003056017858387312648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 878307490923020316) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 864786790262095916) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817045) (lf 945832893937762316) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 9002749779680795328532) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376981) (lf 837769597188259894) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 1008901980485746734) (lf 12416639157) (lf 12416639157)) (node (lf 1990851) (lf 990889780932476978) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 891802893421166628) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 131954482479188) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 6789032397843495747592) (lf 8389533805) (lf 8389533805)) (node (lf 3506487) (lf 8560235107285029503032) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 1053944579064422562) (lf 900805692213264412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970752647314) (lf 9298276037806919712880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 738667311950757900) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 107214597963820) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 900819985864507436) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 14966489108) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 111060607123476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 107214866645050) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 7600923348458071916596) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 122607895412792) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 9002812839971183280166) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1135030262339436640) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 6125057697579801018376) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 120960372670546) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 990902975944425546) (lf 1204359)) (node (lf 3020201989) (lf 1080943082922672144) (lf 3020201989) (lf 3020201989)) (node (lf 7315628045) (lf 9298086864632337252424) (lf 7315628045) (lf 7315628045)) (node (lf 1974505) (lf 765686710691774472) (lf 1974505) (lf 1974505))) (node (node (lf 24740152582155) (lf 3473791) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 909832137216704520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 108861046964236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801122323) (lf 136352529055788) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 1117002666804314156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 1004411579561197604) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 6789149506826970382372) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875818004) (lf 1008913531800387648) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953526433) (lf 1008905279020630068) (lf 12953526433) (lf 12953526433)) (node (lf 8121032807) (lf 945864779774967878) (lf 8121032807) (lf 8121032807)) (node (lf 3359007) (lf 134151828045866) (lf 3359007) (lf 3359007)))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 1035927981531652258) (lf 7084387473004291375120) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101190289) (lf 9298239987019668127816) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 9127690248) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771571798148) (lf 107212048072720) (lf 85771571798148) (lf 85771571798148)) (node (lf 32439150206995) (lf 1080949679992766492) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003542139083) (lf 1004384090159480844) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712016057) (lf 990868891083964428) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691175955) (lf 1116988376039227438) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 1117024657037197356) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 909818390569893926) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 7453313358275015016484) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489035404) (lf 113262784577614) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736546106405347334) (lf 7379562420672666271798) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 115455969452114) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 9003001997752602951730) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 1333122668064702472) (lf 1080943082922999824) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 50033483997203) (lf 1135039055815114836) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028021) (lf 7453151215494289850380) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 819754091852234796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869909) (lf 1044912086343999500) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 9002758786880050085908) (lf 16846250203) (lf 16846250203))) (node (node (lf 1515671) (lf 963877534855512118) (lf 1515671) (lf 1515671)) (node (lf 16711622839) (lf 7084369478396991160372) (lf 16711622839) (lf 16711622839)) (node (lf 7315726437) (lf 12819300408) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 8560235096289913225252) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 1008923977362178134) (lf 1826971) (lf 1826971)) (node (lf 7047028745) (lf 8265006138411358617658) (lf 7047028745) (lf 7047028745)) (node (lf 7315693613) (lf 8559919828922833928200) (lf 7315693613) (lf 7315693613)) (node (lf 3440955) (lf 990893080339775544) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 981870486713892892) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852433491) (lf 666607518017028104) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 91268860657676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187977) (lf 107215269134380) (lf 1187977) (lf 1187977)) (node (lf 101716973740181) (lf 1116992771199516716) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 945837291984273428) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 134150351650836) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644171) (lf 1008913531397734458) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998078618) (lf 8265006135112823734324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 14966898758) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 9002839861568947552294) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 1135043458626453624) (lf 1319057) (lf 1319057)) (node (lf 12175328519692063694858) (lf 8265069192104676802624) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040911023) (lf 90169080578056) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 127558113624156) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3539273) (lf 16375513196) (lf 286725)) (node (lf 15101075617) (lf 702640712344371216) (lf 15101075617) (lf 15101075617)) (node (lf 981897982089117834) (lf 9298140903429819285568) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 9002749773083725561864) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 7084360458003596869660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327672045589) (lf 860280996443275272) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 8560054939110678544396) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 13086916652) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 900825483422728236) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160135155868) (lf 1099000914557960212) (lf 123160135155868) (lf 123160135155868)) (node (lf 140754468896988) (lf 909808495837659156) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 8265042163909842763828) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 14765514844) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 909818391442309158) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3342675) (lf 9003002015344788996178) (lf 1597579)) (node (lf 125355399856260) (lf 6715425569931664982032) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 1117002666804412488) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 7305739390291907379208) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 89619861700624) (lf 1946296333) (lf 1946296333)) (node (lf 16174817455) (lf 7600959364060951412764) (lf 16174817455) (lf 16174817455)) (node (lf 2040023) (lf 1004418174752014344) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 9396125708) (lf 16712130793) (lf 16712130793))) (node (node (lf 83418980840616371454885892) (lf 837765199141748782) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 131948912214060) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 1004418176631062564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 9002758795676143108132) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1135014321366990912) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 9150548929844295155764) (lf 1663171) (lf 1663171)) (node (lf 8121032777) (lf 945866978798223434) (lf 8121032777) (lf 8121032777)) (node (lf 3260709) (lf 1044928579286925354) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 2617548809) (lf 8265006115321614434320) (lf 2617548809) (lf 2617548809)) (node (lf 16175079569) (lf 8265105228598277226574) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867109) (lf 909801898767892488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 9298140883638609985564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407790235) (lf 828739303625916428) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 6272631656766815633428) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 864790095440904244) (lf 1761431) (lf 1761431)) (node (lf 66524816023607) (lf 8264952088618760306734) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 122606687453222) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 9002839860469435924516) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 1008919579315667022) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 8265042165009354391606) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 122610311331932) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 127555697705016) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 9150666003643397701648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12470512451469814947858) (lf 9150666042126304673878) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1135043461982863540) (lf 6125057699778824273932) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971784716) (lf 1116999920441557020) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 963869282075574316) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605853) (lf 738671709124853780) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 101165002326036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220745) (lf 1080971125167358006) (lf 1220745) (lf 1220745)) (node (lf 1116998273120780468) (lf 9150404814656219037748) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 893029) (lf 1004413779926663224) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 1044925280752042020) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 1080983770423492698) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 1080966172667183162) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 81372987424776) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 127556637229126) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 9518673074317735018500) (lf 3293515) (lf 9003002008747719229510) (lf 9518673074317735018500)) (node (lf 417827) (lf 810727101253910544) (lf 417827) (lf 417827)) (node (lf 761931) (lf 9150666030031676768320) (lf 761931) (lf 761931)) (node (lf 1657395039200723052) (lf 8117315064743311228936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 8264952078723155656732) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 828737104602660872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 101164465455116) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 119859854393388) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 1008911876090232876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138553499295900) (lf 860288694903832612) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056863) (lf 9002956945263654748180) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 927847087293972544) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 927840484922605620) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 15570108511) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 1044926380263669798) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 9003056064037875679324) (lf 1409359877)) (node (lf 3691372583) (lf 8264952072126085890064) (lf 3691372583) (lf 3691372583)) (node (lf 13893165199) (lf 8265123239698251857992) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 828737105475076104) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 878301992559493136) (lf 86321394720907) (lf 86321394720907)) (node (lf 16107700398) (lf 8265042150715703230492) (lf 16107700398) (lf 16107700398)) (node (lf 136354475983048) (lf 1044909887320743944) (lf 136354475983048) (lf 136354475983048)) (node (lf 141303956283577) (lf 7748542315054057996300) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626131) (lf 927848737299611694) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 1080981565829988396) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 1044925280483532836) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 8560054952304818077732) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 963880284506996808) (lf 121506840682637) (lf 121506840682637)) (node (lf 696325) (lf 9150593965840568942644) (lf 696325) (lf 696325)) (node (lf 136905372803273) (lf 1044957722653294666) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 115460666966066) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 7046750217) (lf 7896107262643771342864) (lf 7046750217) (lf 7046750217)) (node (lf 131956429406352) (lf 1008926169741606996) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329169461) (lf 990866692060708872) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745239183) (lf 878300893853155356) (lf 11745239183) (lf 11745239183)) (node (lf 100617462112403) (lf 9150666010240467468316) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 14966423564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 7305649324896429572116) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 1008913530995081268) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 900815588623450158) (lf 8120639541) (lf 8120639541)) (node (lf 1990891) (lf 122606955888682) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 11006738468) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 117660831105108) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 1080963973643927606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 6051162634893771505672) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506485) (lf 891813888537444408) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899020805) (lf 3178869) (lf 4899020805) (lf 4899020805)) (node (lf 102816082649227) (lf 819740897712635932) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 9150666047623862812768) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 98966985670700) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1116991671687872556) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 828743701672427540) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227619436) (lf 8560117993903508357140) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1515681) (lf 878307492936286266) (lf 1515681) (lf 1515681)) (node (lf 11585104751532957843482) (lf 8855274923874838855732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 827429) (lf 1044940129259290680) (lf 827429) (lf 827429)) (node (lf 3260675) (lf 8117369124431514189862) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 1080987068958376032) (lf 4362346513) (lf 4362346513)) (node (lf 1646729) (lf 900825484228100160) (lf 1646729) (lf 1646729)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 127556905664586) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 945866979670638666) (lf 1335429)) (node (lf 1466531) (lf 927820693310373904) (lf 1466531) (lf 1466531)) (node (lf 893021) (lf 8043708267617806041160) (lf 893021) (lf 893021)) (node (lf 1974511) (lf 93467615510536) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 7084369465202851627036) (lf 11745452175) (lf 11745452175)) (node (lf 14430134423) (lf 14966390792) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 8117396131735627300876) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161240211) (lf 131954482479148) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 109956800512044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778319) (lf 14966620196) (lf 778319) (lf 778319)) (node (lf 974959) (lf 9003056024455457079316) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 981891934036115520) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253865320504) (lf 9150512901047276126260) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9076870068535266164902) (lf 16375513183) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 120957688315946) (lf 3473693) (lf 3473693)))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 127005875364007) (lf 7084369458605781860368) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932169) (lf 9150593976835685220424) (lf 16174932169) (lf 16174932169)) (node (lf 16443662515) (lf 115457848393736) (lf 16443662515) (lf 16443662515))) (node (node (lf 79174300680324) (lf 878307490117713936) (lf 79174300680324) (lf 79174300680324)) (node (lf 16107700368) (lf 8265069172313467502620) (lf 16107700368) (lf 16107700368)) (node (lf 104576584825608357357895706) (lf 1098983321566609416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018089) (lf 9002920912068589207564) (lf 17249018089) (lf 17249018089))) (node (node (lf 99516339626117) (lf 1008913530592428078) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1080987063388209196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 1099000915631702052) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 7305712384087305895972) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084564) (lf 1080973874818842696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687899719) (lf 9298276004821570879540) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 1099000918181838922) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162411) (lf 134152364916786) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 9298059812248247402512) (lf 7046897673) (lf 7046897673)) (node (lf 50033618231379) (lf 1117015860944044116) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 6124985642184786214924) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 900827138327379996) (lf 11745222791) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 900815587817930796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510321755) (lf 1004418175020449804) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 91269397528596) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237141) (lf 878307492667850806) (lf 1237141) (lf 1237141)) (node (lf 136901614297269) (lf 1080959575597416494) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990819) (lf 97863783407666) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 9002902910864219226148) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 136352529055828) (lf 1269911) (lf 1269911)) (node (lf 7047028807) (lf 9150593966940080570422) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 945857084065988664) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (node (lf 1053937981793255562) (lf 927827290380140572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 630578720997998600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 6272640659568023879692) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 102265520603180) (lf 9731940489) (lf 9731940489)) (node (lf 11363716797751741530148) (lf 100061195714604) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241820701) (lf 891794096455729172) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025498824900700) (lf 120956211920916) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 864790090139303988) (lf 138001260044443) (lf 138001260044443)) (node (lf 134155989721252) (lf 1099000916973879352) (lf 134155989721252) (lf 134155989721252)) (node (lf 3326211) (lf 101166210285606) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 1135030264486920288) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 8855337980866691924032) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 6272631650169745866760) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 127557442535506) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 9003002010946742485066) (lf 1335431)) (node (lf 6778363941) (lf 1116971880478507024) (lf 6778363941) (lf 6778363941)) (node (lf 1495254456089526284) (lf 963880277192114248) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2105585) (lf 97865662087176) (lf 2105585) (lf 2105585))) (node (node (lf 1140957195) (lf 3506559) (lf 1140957195) (lf 1140957195)) (node (lf 96218744414351) (lf 8264979100320919928860) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101255881) (lf 909801897895477256) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259417144) (lf 111060070252556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46732801187861) (lf 138549404860460) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 1135017065582231596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 909832139095752740) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 91270471270436) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875817996) (lf 1080969474624847936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17248559289) (lf 1080962874132299828) (lf 17248559289) (lf 17248559289)) (node (lf 7584161893) (lf 990900776048754758) (lf 7584161893) (lf 7584161893)) (node (lf 3473695) (lf 8560181056392919564330) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 7379562399781945344016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932113) (lf 9298276015816687157320) (lf 16174932113) (lf 16174932113)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 63225878454323) (lf 1116978477548601372) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733373595) (lf 860277698176778252) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 9003001976861882023948) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 1135039055815114796) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 990883183862710310) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7748461263454904713252) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 963883583041880142) (lf 270363) (lf 270363)) (node (lf 12027736550504451858438) (lf 864791189650931766) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315742763) (lf 122609640243282) (lf 7315742763) (lf 7315742763)) (node (lf 3506477) (lf 9003056040948131495986) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 8265105194513416765456) (lf 1400875) (lf 1400875)) (node (lf 63227623530515) (lf 1135043453861691476) (lf 63227623530515) (lf 63227623530515)) (node (lf 136905641205941) (lf 8117234002149041668108) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 837768490630152236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 1044957718492545036) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 93468420816916) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805747849) (lf 981891933365026870) (lf 10805747849) (lf 10805747849)) (node (lf 12953526453) (lf 7379517383576880857140) (lf 12953526453) (lf 12953526453)) (node (lf 7852597349) (lf 14966784056) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 9002956954059747770404) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 1080981571400237142) (lf 1237135) (lf 1237135)) (node (lf 1477237857281687560) (lf 7600959380553625829434) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8389500973) (lf 630578721870413832) (lf 8389500973) (lf 8389500973)) (node (lf 3350935) (lf 1044936275868319800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 1008892084880769052) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933397) (lf 1004384089891045384) (lf 5704933397) (lf 5704933397)) (node (lf 16712130803) (lf 8560036924712169029644) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319057) (lf 109962102112300) (lf 1319057) (lf 1319057)) (node (lf 134702591025331) (lf 1135007169977434156) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709890977949) (lf 990873288258060308) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468946164) (lf 8560181044298291658772) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998013082) (lf 8855301945472603127860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449927751) (lf 13557555274) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 108862791794726) (lf 3408145) (lf 3408145))) (node (node (lf 1581217) (lf 702640709660016656) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 1080969471202066496) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 7305649318299359805448) (lf 16040714415) (lf 16040714415)) (node (lf 3260743) (lf 14764834908) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 7748542346939895201862) (lf 90119)) (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 8855446067257749012544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 6272640657369000624136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 1351139264859242508) (lf 7379508363183486566428) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 7852433429) (lf 860285394489851912) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 97865930522636) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 117658683621420) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 927847081589604396) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232520860) (lf 860280998322323492) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 9002920916466635718676) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 900825483422728227) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 8855337974269622157364) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 14764728412) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 9002956955159259398182) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3424597) (lf 9003056058540317540434) (lf 1597587)) (node (lf 1026919682161262724) (lf 7084360451406527102992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714443) (lf 1135017065582329928) (lf 16040714443) (lf 16040714443)) (node (lf 7986896979) (lf 7748461248061741924360) (lf 7986896979) (lf 7986896979))) (node (node (lf 3020038157) (lf 107212047745040) (lf 3020038157) (lf 3020038157)) (node (lf 16174669969) (lf 900805693018800156) (lf 16174669969) (lf 16174669969)) (node (lf 1843401) (lf 990896930509520904) (lf 1843401) (lf 1843401)) (node (lf 136905775456441) (lf 134149814779916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981059645553156100) (lf 878304193596047406) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 136347495596076) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 990896932388569124) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 6789167521225479897124) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 927851487487967304) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 8265123228703135580212) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 990902975072010314) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 101167015591986) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 9150449830861283524624) (lf 7046750245) (lf 7046750245)) (node (lf 131956429406408) (lf 8265123242996786741326) (lf 131956429406408) (lf 131956429406408)) (node (lf 68727597867093) (lf 8117513223126915891208) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 89620667007004) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 8855446047466539712540) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 1004403881369075724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 6567779561946705330196) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 878307492533633076) (lf 12282159251) (lf 12282159251)) (node (lf 8120639543) (lf 9150395804158429397038) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 1099000915765919782) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 115459727441956) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 1080977173353726030) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 8855337975369133785142) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 127550597431391) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 12348915768) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 9298275985030361579536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668838203410) (lf 8855446081551400173658) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1117027414004498612) (lf 6272631652368769122316) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784712) (lf 1135014318951071772) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 29140480991253) (lf 981883680853491756) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321749) (lf 1004392886789505044) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 7453313349478921994260) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1515669) (lf 1135007172595253302) (lf 1515669) (lf 1515669)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 945857083193573432) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 93469628776486) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 13490512009) (lf 8855446063959214129210) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 7305577260705321746440) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 13288439878) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1044943972449714246) (lf 1106053)) (node (lf 1351843) (lf 819734300642869264) (lf 1351843) (lf 1351843)) (node (lf 893003) (lf 9298276011418640646208) (lf 893003) (lf 893003)) (node (lf 1657395039200723048) (lf 8560036922513145774088) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 8855247889082935050268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 1004403881100640264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 7305739392490930634764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 123156241842220) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 1080969471201902636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 794719) (lf 828752497765449764) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 8560280123490093989908) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 8043708256622689763380) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1564780) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 97867943788586) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 1098999263142969436) (lf 2483101701)) (node (lf 3691307015) (lf 8855247882485865283600) (lf 3691307015) (lf 3691307015)) (node (lf 16040714383) (lf 8855419050058031251528) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 9002839845076273135624) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 837759150552727568) (lf 86321394720901) (lf 86321394720901)) (node (lf 16107552912) (lf 8855337961075482624028) (lf 16107552912) (lf 16107552912)) (node (lf 1794139) (lf 105012488142856) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 8117477196528920117260) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312389) (lf 107214061338670) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418967) (lf 1117010363385823276) (lf 135801968418967) (lf 135801968418967)) (node (lf 2105569) (lf 105014367191076) (lf 2105569) (lf 2105569)) (node (lf 2023647) (lf 9002776810074652622884) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 981894683016511560) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221260487163908) (lf 9298167918430513791028) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 9150666052579048063176) (lf 111063493083210) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457321) (lf 120958225186866) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 3825508361) (lf 8265042144118633463824) (lf 3825508361) (lf 3825508361)) (node (lf 1080987069697294480) (lf 1080983764853276756) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 112434528969722038816768052) (lf 9003001974662858768392) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 13892722831) (lf 13892722831)) (node (lf 133602945179827) (lf 9298275991627431346204) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 891789698409218060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 7748371182666264117268) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1080971125033140276) (lf 14429905047) (lf 14429905047)) (node (lf 8120705081) (lf 927837186387722286) (lf 8120705081) (lf 8120705081)) (node (lf 1925315) (lf 12819251250) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 134151425392676) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 119859854393428) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 1116992771199762486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501035) (lf 6124949611188743929864) (lf 8389501035) (lf 8389501035)) (node (lf 3359031) (lf 8117477220718175928376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899086345) (lf 3277173) (lf 4899086345) (lf 4899086345)) (node (lf 129204361715851) (lf 837755296490553372) (lf 129204361715851) (lf 129204361715851)) (node (lf 981902380672499858) (lf 9298240000213807661152) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 7453223273088327909388) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187983) (lf 107214463729708) (lf 1187983) (lf 1187983)) (node (lf 64325255864357) (lf 1135006070465789996) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321693) (lf 1004403881905946644) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227619420) (lf 828743702544842772) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1515657) (lf 900827140340645946) (lf 1515657) (lf 1515657)) (node (lf 102816351084699) (lf 9150422829054728552500) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 1044936275599810616) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 8560090982201348735014) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 1117015863829921888) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 7896107289032050409536) (lf 15638012041) (lf 15638012041)) (node (lf 16175194343) (lf 666607518889443336) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 13556875338) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 9002956974950468698186) (lf 1597573)) (node (lf 1351717) (lf 79170474704912) (lf 1351717) (lf 1351717)) (node (lf 761869) (lf 8265069196502723313736) (lf 761869) (lf 761869)) (node (lf 17248952553) (lf 7305676339897124077576) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 8264961085922410414108) (lf 16040452267) (lf 16040452267)) (node (lf 16577650887) (lf 891817738707189768) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 8560117989505461846028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 136347495268387) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296204436) (lf 1008916274136809516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843423) (lf 891817740586237988) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 1098959680724369428) (lf 909407) (lf 909407))) (node (node (lf 10477894764999764770828) (lf 1008911876090232867) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11806492703664705568800) (lf 9298086853637220974644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 16376389748) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 127554758180906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427527) (lf 8264961079325340647440) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893181585) (lf 9298167929425630068808) (lf 13893181585) (lf 13893181585)) (node (lf 16577880275) (lf 120955406614536) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571798154) (lf 900827137522073616) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 860268902083624972) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 8117513225325939146764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 810733704834072708) (lf 1080959579020197934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1117015860944044076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 801731999512805414) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 9002812838871671652388) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084556) (lf 1117002671837872200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504854519879) (lf 7084387493895012302902) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1117024664621465800) (lf 990907373118521426) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326251) (lf 9002902918560800620594) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 1333122668064718884) (lf 8265069165716397735952) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 63227757764691) (lf 1135030259721961556) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104664576181) (lf 6789068428839538032652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706439) (lf 927848736091652124) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 95663149137964) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 7748380189865518874644) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376969) (lf 927848737836482614) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 1116988373153251374) (lf 12953526455) (lf 12953526455)) (node (lf 8929278100447367282850) (lf 122607492759602) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 8117477209723059650596) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 138551552344148) (lf 1269903) (lf 1269903)) (node (lf 4899528713) (lf 9150666024534118629430) (lf 4899528713) (lf 4899528713)) (node (lf 7584194605) (lf 7305541231908302716936) (lf 7584194605) (lf 7584194605)) (node (lf 3359035) (lf 9002956965054864048184) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 3408249) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578863022218) (lf 85767544471580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820755) (lf 1004379691844468744) (lf 6241820755) (lf 6241820755)) (node (lf 7986896983) (lf 6567788564747913576460) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715085) (lf 107214866432044) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 1008906378532012076) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 68725718556701) (lf 909808494965243924) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 127553281785876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 855786745484361882) (lf 7896071253637961613364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 13289119814) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023))) (node (node (lf 12953329821) (lf 1117024662070427760) (lf 12953329821) (lf 12953329821)) (node (lf 7181295691) (lf 9150485886046581620800) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 6567779555349635563528) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 14093746258) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1044946171472969802) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 1134986279256424464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 981894675970031688) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8560090965708674318344) (lf 1990771) (lf 1990771))) (node (node (lf 1946263563) (lf 107214597963811) (lf 1946263563) (lf 1946263563)) (node (lf 131403384938639) (lf 7379562406379015110684) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950551) (lf 1004413776705437704) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710125199416) (lf 115458116829196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182836931262867980292) (lf 810743601377476654) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 1008919572671741996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 909817291058266148) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 8117315080136474017828) (lf 2105583) (lf 2105583))) (node (node (lf 10478164980977407000588) (lf 1080971125838446656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559265) (lf 1116991671688134708) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642313) (lf 1044943972181205062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 891806191956049962) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 7600923328666862616592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079625) (lf 1008919572671791182) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 891787500258377736) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 981891930814890000) (lf 1140973579) (lf 1140973579)) (node (lf 32439284424723) (lf 1134992876326518812) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 738667311078342668) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1044912086612508684) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 1135002774548742190) (lf 1237139) (lf 1237139)) (node (lf 3825655861) (lf 1135043453861691436) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 1044926379995160614) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 8117396144929766834212) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 981897981551394894) (lf 270359) (lf 270359)) (node (lf 12027736550504854511622) (lf 8265006136212335362102) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7181262891) (lf 1099000918718709842) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 1098976173398786098) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 8855446040869469945872) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026183699) (lf 8265123247394833252438) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664461493) (lf 8559955859918876213260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035172900632860393480) (lf 1008892084880695324) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1482805) (lf 864790088797028396) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 76973062479884) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 6789203541226405904404) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458901) (lf 1008906383028650038) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184565) (lf 819754093865517108) (lf 136902151184565) (lf 136902151184565)) (node (lf 860261) (lf 891813887665029176) (lf 860261) (lf 860261)) (node (lf 17248952513) (lf 8560280132286187012132) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 1646791) (lf 900822185693216826) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 9003056044246666379320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 1080949679992438812) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 738665112055087112) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 6789167508031340363788) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 109964249595948) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 900822184887795756) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103053766813) (lf 1044916484390510612) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 9002902902068126203924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 1080971125435793466) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 9150449850652492824628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927719) (lf 13556768842) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 127554489745446) (lf 3440913) (lf 3440913))) (node (node (lf 1843361) (lf 6641530507245635469328) (lf 1843361) (lf 1843361)) (node (lf 120410416439435) (lf 1116998268757901376) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 8117306057544056471560) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 134155183489116) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p29391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ee108823a848308441204277842609da16ac21505a90b6610a82d888eb0e9c23a446f874e11ba11cc21104710f3e1d183ce8937146c24d4331871a0cc219ac38d06690b7610a82dc85af085416b42db842a0b6a13cc21304f10f461d183d0879b0e8c1e643c987460f221e5c3a30795101e1d2840688130e942044473874e11ca267c519099d132e28c84ca8993146426444cd8a321332822c3a5208945261d19148a2830d6c8a05105874e4412877c21321dd43062b990c0a11708548455077871a41da092c101058a431c092423d8b2608f28acc039075d445e88b8124a2af151c33147ad90f61eb2417c84b105d1f4643d87d0a2ab060c0d84227847208ec007853b044d454e32783af22a31fcc4384f878202446276bced71f0d453e14a808d04e945363c58870a29716442c486bc853f1cdc14f81e2a293018c2c983d08d9f085436a86cf05b9451e06a80d10051451600b85410449450e2a4801f215d45061c6868302860cd289fc50f0e9a1492238c3a708e13b5e23d84871dad44f62759130a27707a40ba819aa273063406481e2a26f1d14289912f08aa20cc41a8895111221044158525037e123289ac74509d64474899c1eb109a066c3ccc7eb0f3144c60f89114a25f05f43668455096544b603c912b83f605c2894c6d506f114a62878528a24f146c28b84aca24b16242da51238bde17b42ab5121871a050c198511f908a21e643d8878a23b143c0f584eb0a49184e14d861305593ad620784191d69446e788847d2049446601c8123222f43841d744718c7e11c27c3cedb08fa3e1a682cd0508fa36fa7fccefb08fa3fe2238c11708e13a7e74f847d1cb14456287874d0a4a426c3bc437b87160dea889c1cb03aa05c23dbc7dd0f6d44460e981e102e1443e880910d83e607540da510b821a11ca884d103220f015c11f51058a32146c23651038b22163439b42c5841a0b12880c1f302e143fe1d3810d08e143f636a837aa11f1d4484743a18eaa0e8287dc3a708e143e60a18336a1ef08442c4823a900f0e240fe83a08f7f201c3df50f581860a421bec38b06f943ce1c586d506f943c60c181b6a1df172404a8276a1db140422850eb8e7619243774229841e15cc1808228a1d317ec2fb855684d3082c03f82689d5f3abc874840f1d7543a62068eaea1cf0f6c2af83ae9d5f3acc20a8eaea1cb0e2c318863506f11fce41f87f28f4b1e94091478b907e1e2a30cc6190c261cda110c0450441438e0228228a1c31fd43c6c7dd0f19391e723847b1c9d437e20a84171bb943762a285470dc1436e29e853f0dc141362c9904ca1b304740cd42378e561c9c11b82a0a1af0e243b08205074143562f3838701860a3a869c73d0d8a174c27086f121a31834867c887111221821ccc73f070207c41cc50cd8bce175430650cb8e820e5a293c50f0e92149a860c20f0616430283dc5670b7a082c03f907b04ce43263da87a2a18f1f0c3c346b781761d3c39b46a78d4e1adc39b50c58106099a3e1c8830f85430e10783052183011c11350bf822e11d218ec385063940ce1c09032847b0844031829b047942f60458404a17706140c08404a173146c0a4802902fe078a85bc7df216b22543df50b38a1e149c0cc90b190861e46444879081771b443678556816f02dc00880baa15f084411e50ad8116101a826c211209942ae1c483a0a15315bc35885b0a14f071407250a58da613fc38050a382ee12d2850c5e70c1d427e2f3822d052142760458408a1371f9c424c84b109142662b89097808a089284ac385068640ca849c6cd02fa0daa848c38b0dba423e2f68736a11b14641c586df0e6d422e31f811705b106ee31785570cfe199a0dcc1b9039606ea844c2eb090e040409250878b0201441de5085807a03d4059508381f202d2840c6d50e6d41fe3a886faa0fb1d9c3f644858dd21214328507b840e00cc140821ea0f300f407a80b48edf1dbc4378650a0ef1a340a78334a0eb03ec03d50738032004403d50718c7a1b7c16d506f88fe040c092506d8ad60bcc10f47a58f4a1e2642e8788a0d715c41115069811202c2833c6a50d6a1cda832c3a50b920254203410981120a4c13a41078212041c0f147058a3a17f421847038e061c6c3825049842a0c0c824506382860d4c0b847ff907e1ffa404c7190c1e224c403c89510bd1fde44188068ecf1d9c3fb47b591061ed2002c7f91011000600280010b7a099a830c14503c5208e3b7882290b715e41dd476b8ed6216a3e2c76f0f891fe63b587f8a0bf083c1828220a0bb15c4112505b8c3616ca82cc20f0441203608581368ee71dcc4064225841e089282bc20f045141560748781908e052e4338780829305240a68028828f052c0a38028a0a7050409f8028a0a31b4c0c284caa09f1774053841ca09b018c11f504b8fae2254442477987020e623bbc5e70e92144406181ef0a4e210442387790eee20cc3c08865096a0394209860c8cd7028c06f46658cd614fc3324bc186920d3419f8bc0a093042c31a82d8a08f105c2088fcea08b06040c28408a087104420c8fd0a0831c8c39081a50356078a81fc1cf03ae06da81ed03d1d4a105c7fe503d883210547505039a07240f47a782e11f6940f617282ef1e6540ee1d28ff1081a3ffa81ccf391f4e0ba47e4503780b6017c0f15035808604da819c1f1072d) (ReplayFast.packedGroup 6 0x47d61fa91f38bd6108231cc6390e6d47c62f5828ea3df09fc30651ed808e415a8f3d045086146c636e837ca25f44bc0db517f94622a440f380a523ce45fc30e8615087e10e45c48b95018a03940a587e523da2d1c1528b7f016e46b40378bb5236237548518e6aa3db079c05280c501ca1dec40a90b50bd6220c1479183884610841d983f5174a460c5d451eb8da613ec380518395da08b412f8b6516de1a34846517f952245fc8f58bb523ce28c454880a5016e460a8b9c5a300de182c8669172a307460c75051eb9762174c5188a91014a02dc75251e98186179c87351e794622a4405281e7175a13bc8f38bb10c3a18548f4911516fd47a60f38389054a2d1c57680c301ca1dec0a590b5108e42548ae8bb50e160a3c441825d04be08b45b78b650daa43cc1bc81cb03b60e841928736a3cf13bc05281e72066210c42387910296429a8e0c1e7238242528f2c0c301c9478e39682a0a3c31cfc8ae51df908e21940a58841216a030c2f390a11106093407350618a3641828eec74123b71de437891d990de1f828ebc42107e60fd45d486d3099947560f680a7237120064008846a3a704bc0948028a3a3110421d8b89230a2e528bed17d0c19473e0e291b88feb1ea43fa51cd8f0214a28e5d0b50ef547260ee8170a38f1b341fa84b4a38b1b7c26751c38cf604f424751c182ea13c40f588430f2202940ce51bf82860cd28c8c5e5232146f629f82d8a377010c05951b98ef2467c07251b7a30218328d3c5d30e7a13e40bb86c507ea1bc48d384b48f1f20cc3c748918f3222428b2c19d22ca03928dac17d096946ce02b90aea2c345848ae51b18eba145c222843f087228c45c48b9500de07b406280e70ef6052c85a88150fca0e4c3bc834304861c2c5b288830842108c1c68b4707ea0ecc2f98ba9174a1b4c3468736a35f162485751ad8e821de2266c185099946ae2f28420a353164c1e751a79006223a8d2c1c522f309ec1b646118d8e22642f3825f10be42d43eb9179051d182e308870b0c152e7e1d48b9ea34707a48d0c74b0ef1467e3c187e6a33b139c5cf519b83e21d343bc91998fce212429451978e9a1de28cac04120ad464e0a18364a3230314210518f8ade16d28c6c8650c1d462e0ba819ca313022c05c5187833a42c48ae51858bca0ecc211518383ce13ec5d480a502ee06743ca814b23062e2403780e8a30710cc8a980e4a3031fa4435517f89ea2e7a8bed16d0a5145ee1d983dca2f307141b65177a21201ea8bac1770d8a11542595173814a03a28b8c44508762ec45ca85a30bca183a8b7d15d22db2124434516b902a1dea8b4c5eb0521459e0ce80e922cb052c3ca516390461fc28b0c6f122bf21bc4215153818a2e5289cc7b70f4144de023857120ad44be0c28ba8a0ab07bc053905522b94426029805503c51dc63b8879ea14f429c0ce50f9823205c287ad0552065439e072860d219b1e1443550cb8ad2454a862c6c5109542ce06280e6a147010482c50958e7e13c48ae508f822e18fc16d5089801e006c09b429f871e0a7a3bbc4d50eed41ee3399136a0db0e3487c489d8422442244dc1eb216514963a2852491331cf486644858ac61212335c1e70cd5225e28c9138912b144489748898062439a443c6d1211d220e1c390f490f70e048654873850241ea433c5bf2189212e28890a2907f00dc836483b8e9a42523f5c039211104261098108851f0e1c147426584160992135c20b04d5099e1058266863f0e1418f4291870e0a4218dc3850635087e103821e8593083416442c7841a0b1a1cbc381072d0e561c0839487270e041c944b58a2212d2210c51508411e6e3f5879a8fd31fac3f447d58fd61f523d9c7eb0f651e163f587848393212c0e4479790961e5a40dc84b1035200e425883a8f07212c3c147dd9096200a006c7dd00191ea63ee87a88ee320fc3b8486590ce219240cc8671031200643388008f77219c3dd47af90ce1eba413c87b104d1f2643d87c8905b21ec416486f9112221a41ac8891069204644488108fb322243ec47b991121ee2429c89510a51dd644a8774906722544194829912a20a240ac89510291f5e44a87d68f9f22543e7485d90ba21ba405c8731015213e441884e8ecb220c3b2481f9106207a38cc89b0e31224e44b871890af227438c485591321c62429c8930e3114e6429853890a3214429c484f909e14e23d0c8570a711e7e42a853883931e7c0e4479d8f3a07223cdc7a103911dd63cd81c8801b1dd400647718ee200323b6c76d00191da63b4800c8ecb1d94006436b87060daa1b6c38306d912ce28884b2891b144c246448f8a26123a211c5150845457628785248a43143c29045238a1e148a8a7c213229d44fe0f8913ea2530e2c89443a187120e82883c211220d43f61c590fca2170e9c885515b86ba201a871c20f21c508861078220a06707bc29342378e9a40ca06ac0d5046d42ee1d290baa17b0e9485e50bf8c7e42fa84ec3a5213941c610a9070a1270e0c849506b841e41aa856c3a52159414627f9050a0bf011c82f42a1871e0a82111c20f044510c628e843084e3084c1384275842609d2139c21304e5131e28c84c688170e942054405874a1012201c3a508050cce1c68332866f0e3419b4339871a0ce2236c3a708d90dfe1c5837e86f30e2c1bc437787160dda11fc211047d)) (q (ReplayFast.packedGroup 6 0x12dc2364c97890e3e1a643c4ab0405216e1c5838d071e325c11c404b87160e341c7804b1b16216c6438c9780360b742a3823a990f0e341c7823890b70e341c78d090472015c1298c868097012c6c548518a561142025ccbd0096499c657404b881e216c951804b0b7a341a025c40f10b6012c316885090b7499c64d4851871a0e3c11c823b24ce00642a28ca1081212dc20a8ca68097103c68b820d10a21fe494d838d071e08e411d9267009600642a28c971936101c1ea841f10b5345e94d838d071e15dc2bc824100ae325a683d267190932f6106929b07160e341c78253047208ec68b8d2f009600642a285470aee0f6c13c8d070b7a103c68e8407083e216c3fc88510c5a34841c6838f082a10646938cbd096e022c23984090036151412052a387160e3c2e4809504f14a8629d823aa53f16f4427529d8a8a101a3b4c7f90ed14a6e1c6838f0b26018c1205299871a0e3c87b52978a8a00641204b47803202ca0cdcb470335416e2b7905aa52b04c42825293884a4192948c579076d4a3e25190fea51b12dc84e528b89224a2602c83cea50f12dc28152858a561432941c6330cc14a061c5838d24ff045c31f82dca4fb15cc112527787160e3c93b527b84e609c46a0c53d00220892661d27b198610646a0527b871e0e2407c82aa8f8f189408087c7068e49e6091914d0c9d40d60d79034a4ef0224138527587b215e402783bca4e7161c1e744658c5a041423247c7858a1f1c3c58122a4e30e2c1c6926f85ae0b54936c53f24d7004c82b52698c4a193a933c38d071e499602b8238a4c7179c306526187061b1c42951b983da46e292fc3a7131e264c4ca899124bb11541fa84db202518e631e86388de31b1c378525b814a079c0ce51f3818e47ca901c18f0dbe132a064c73f240501d606480cb005101c60c0817f00ea01c40145259a33e0e5a92bc17524ab1b1c1b5525383de2bb2928c1ef0a51493e33d813d063d49362b683aea4972114423887910ca1a7438a8606a493051c01482cd0669491e2f2860ca48b1c4430352438ce648f443f8849105e14a40df848ca48343bc10984cf0122062413b854f005148fe0a7849aa47b19cc34c523b9d5e104420c901a8223045408881e2a473175c2e98b3ea46f10c42235235836e43c40c08276a4670fbc2db523189da13bc2738abea45f0e2c0c181e2a45b060c1be51d7827a475a8f6c2ff23d948ae16f921320711f663ec87e0a32f07c48cb52298d9a46d2913c18321f9489619e8a38a44718d4333519d82ee137c86c4a9183ce1cf40528a908b73214c8ce45b78b6e14ec2dc50a783ce1e0c3cb90a6a44302940f39095a12a487e3c080e4a43b208c233479d8f3a039290dc03d016148660e1836ca42f07ac84a52158d8a1bc2838c72520e20cd2909c10b05a9480e8ae9201a2be1bba8b0c73f22c147ee1d383a5099147a60c181b4a3af19ec18e51d18c9a047478851838e7a079c2ea80a321cd2246448819c82f305e41b5517f8e561c028b8ce3b1f0209147a651538a7a15343334bb58ae6088a5d8d059044600445d6c53d04e92ea64168844974b09741be4b9f8ade199a5cac78123c92e260f981b696ff20d44214b6f8ef22d960ce8b478f2e1f9a576c0c501c91fd63fa83ae9523174c8f44813828a126a101c81304060aa45bf8813040611148cd8bac90d715c42da420390262ec454884411712080c5bf874b10d62d1c40a885f22e121ae4098bb104062dfc3a58a9108762e542f28aed0bae183443587e923412d1e0e08bb110262a448e891fa8407204c548843b172a11045c482030a2e2ec41c482a301de2d1c5768387018e168c2eb860b10d2217c40d90b523a247d484f91f1174a2ea45b2825f029e2dbc0c781e295232ec45d6874910262e7c0f281eb03e22a445bf80f905462ed45a38aed0bce175c897c60d10d221242904b9f97622eb43a48813173e2a440fa80f9176a4574423886515da175c306860b0bca2e5421b9212a22b05fc0c08028973f2e7c5bf84ef22292e7e3a4881304022e7c54880f905462d1c57685e70bae1834434884922ba2ed626884d5225d2e7e3a484ef22ba211c43282a3168e2bb42f38a318bae1832409ca3122fe454c5cf861d0c2a10fc21c8b89172a031440981ed16fe460c576877b00de029c0714813818a204c57680a701ca1dec40a918316fe480c5da91d70e1647528c1c815216a0a945a385eb23e2460c1484813818a2bb4053920101ca1e1440948058f0a2012909c5a317112e7e8a9921308662e7c5c45213a2a64846253844aa41f168c037860b219a03a2906c1e306560a823cec14b0f39482641a8816a33b217c3065153a2fe28c45d681ef233a187457680a7241248345a382a516fe1d348ae9055108e01bc0a58b8901ca10d48a9520d83de030c072877b029642d4423915d0e161cfc1478bb504ba097c5b7920b830643ca904c4ed09aa2ed48528ba8a33b2eb42268451055e03642fe8aed176246742eb8a31014e1d240f79033108a210c423882d1022052c432841d01ca18341f981c70e2a10c41d883c1091e2e928f7c5e70186210442390b50296219486a91ef01c91dde0be86cd0eed481e38e87250e0148160f990f0a4071d048ea520189a213f42808ba9176a0fd482751ff8ea647f636a8700a3f712845d251f9902a10828fbc6850e6d) (ReplayFast.packedGroup 6 0x32546638d509ab3040c1719118994b35746ac82531949356667c8d149a8f0b7c1114d05a59e360a67cc5731b7d33562b98d7a994b05bc64a457b85da35721fbc3f719aa15ec967847d04a632922bdc3f7259e335423e816f04a235a21fbccd50ac2085c10381190af6146c28c851d090e34146a383a7217e11bc8828d5901fe008400d85470c3e1534173840b1b6a0fdc1628319047d0fde3e28539062a0fda66accd519f2121c69a4cf98232146c28c8dbd090e34146a3846f220a004c00d85470a7e33e482b4dbd8232078428d872f0a32121c6828d47074e42fc8829111066a151c8834cd588fa4b3c6928573212e36f420c8cd49b7f0c1c1114d8b8ae60c1c6c54da38ae6355a6c4c6fd0a0d35ee18390569ae70c841b24d6587da01ea6abc041044934e63e1820d109e0b1c2dd92be9a4f00f494b4d0386420b6400d92a68af715e42bd8cba99f30d4c11f4ce382324442663c5730602465265dcd7b0a3614748a48d3885c335741708d50980b30146814b8f86420b5a1fbc5190a3a0fe41fb8b8e980b1fbc65d840f20de33e223ccc051a664b9c23c4cb388f23014635c1af25bd301623c87ef19764b9c6598cc7180a3372628c1ef21e9301612a816518ed1a4e105855b253d11e639487210e0233cc23c80471a4e365c6c486e91b2111e667987ef08f23622258c10b05fe46f48f644798e421cbc0238d2720be1af466e851719c630149658c5108f236fc63884d318b911e62588cdd08f241bc6da44798d2611e462e4c519ad241bc2588d64980b074c82f87212156011c693851918d630149658dbf069e35d423c8c5099c7145c0e981db0a32338c66381b70d2631c463584d9159d353608582ff05b614fc82b4d4581f241a2699c04524f91fbe20c87ee996715cc86147ef996633746818d330fde15746b947ef99ba4bcc6818cb31a664b2c6de92e31a9a1fbc6a285190a3a100c2dd853d006a355c3f683af08f635ce8608dca9aaf082c427862d23da355a659ccdd083232cc6814d458a3614742bd85791a8932ce12982511966058c6b947ef87a64b6c6d183d902ca32ca3b5c76b0fdd4bce20c84111b6535166d191491a8936fe6df86931ad14bc607d8448a13707c43a68397213644fa22fc76508be213a977c0c503de47368e680e6a5db042c16d52eb8e92148c8b6860c8ed71dac2d352e98c6a042c18182da9aef15b46bb506f8a32147485e485590f221523cdc79b109a148a6e4c623229a41ba3b6c8230ed936b688f869c99bb33746d6840f1b914b9e39487210a2e146437e8502a43b040c90e476f8ede1fc2966c51703a6076c28c92cc88eb153423a52e586ae42aa971c5190a3a02542e4840aa5c318d416d52df8a2e146428252dd8a2e146428152c98a36146496452db8a36146428e83c90796151400c840aa29b453432851f1818e47c296cc1eb25aa457266ec5190a3a42f466e84191b9146368c68396a5af1d2481992d5a2da183a969c74b072946368c687e4a5a307c43a686c509ae21ec8ecd1d90ddd4b2e28d851925953356243847d19c63354967c63322094b360d88504a597043423752c9874e42fa8e7c05907952dbe27c80a503ce1cf48e78b6e957f2afc26b8ab6a58f1b7c0c7837ca3b71d0436291daa353018c8d452c58a1e13a432385252587447c34c50818ea24202863c1010c4a0bac09190c7058d4b0608890faa57f0d9c13b4e1b8d7616d26fbc439080d378613d8e1a9bbf378417482eb1bbd37866f082f31bed4af62c383cca5771b4c26352b984ea4ade2a290aea56b172420452b38a56111a958c16d02b6078a957c503030a1432956c185099d4aae0f981b084d316f413f8268a54f0c8411f52a38daa1bf2940c52b205d48fe19082d8a44714ac28150878e4a1c746c7c65f0df93616346923e9b0314f429d8425079a35f600c84069aef00ec10f4d4f8606488a689c633096e442a678c0210169098e16287c30f4509861318261045f082411782310ee133260f48b6e990b03e405b479390f21e4a3d2cd130f4a353c6788cc9007615b41738101190a1e9c3c5812319e2121c6c9847d1b0218cc2418d851b1e00ec2b68d4f05ce32143d187670096103c6be83a9096e42f423684250916421c6bb527187d616d2642c38f0712087c64282aa9b171acc3334d5b8d661992683c7e9110132de3a3869911021fa41cb4cb58e8e0e5a655c53d0a9a19823d2c7a51956344a657c425089532ae93882f91ab632ac66490991b1532ae125804a8f4b15b43d28d069943006405a4c8b8a8e14fc2da4c798026008405947a58096090c95392a3009609143d28cb701e631e23d2ccc90096091464582f30f49322e079838d0712322c65a8cab0d620bf41b247a58096091401d9281190a087c07987a51941321693b804b048a03cc642827d195d1e9623f81030f494a9e0b2838d0716484c17d92a6a553186c22852a78096090c1228c8aa54b174c87352a3848e012a950c6930c9d4a6607a852b07da114294bc0f500f53e1e07c80b29a5f1f443bf4cc38c6643ea025ccc32532012a690c1af0165012e6618d2100951ffe3ff879e9a4f15cc18590569a430e341c792a1071a0e3c11c8d1d801e089268bc38b071a0e3c684c273252e09c2025c04b0abe15b4695404b8096330a683c38f07120aaa65ec10b05b9329e1a18bce9937))) (q (q (ReplayFast.packedGroup 6 0x4fb600a8023017145f62eb917ca7d7167c3074f0988f63c229f4c74b072d0c6e33a831aa7cf1d2c30653e59dc645b68b6860a9d530f5c75453e38e3e1cb49f0c65b0d794e3e894938f21f94f7e393871f0dfa363c32b90e8a64f1d149934d598e8a4c3c6ac53dd85b2154c829409783aa077404b9052a7b717042138402a7b34b9c9ebc1c306d54f460f793d0a7ab191c27480c89d5f3abc20b923aa7a7457c87553d1814a13bc8c353cf9a0e1a6a9e6d08f1b094f2e2e986f0a793195c18a4c0b8e8e302a9c1c4db270521ee324873b03da0d2c43d93c79a0e48f27d3cee51f4e0b9c79c53c583e214a29e1c86f0dd50386070915ca6671d143398daca44b045c2394a25944a4ccc5234a25a44a0d2c1a28a24a44b489410153c180ba126a9dfc13122014e76165939d06f54d060289340a77b07bc99753bb878e01921e1c3c300c94ee609681b0a6bf1c9c396935ea76f05d46c14c0b8e76302a758c40d082e3ac29dacfdd08323a5a400c80107b92d9e5bb8b6716f222545ba53b38c6a0b629d8c7472651032e065806497a719cc33a8bd28b87170c13c44d989b213ac60f53af8b160f222ffc53b0bfd4eb67e48ee505d63e9a9d5c34b17914ea63a3874b187117fe29e85fea74f170420353a5810e02140f1405d80ba0f329d1c5c304e94e8615c91d6a73f02440f15397a0a64e5c014539d83aa0cd29cdc01907994e6609c8338a61b14ac7fe42d185a24c329cbc12b02e10b3e1a982cea72b07a443d8d0727014e4e2a3854d0bfd4e0e28a91c70d9a4e0a9c8cd4f066924261d383a31b0a24229c7c18b04e94d8e39d81eb26c543660ba90d8a71b060c9c5c2cb06f54e26108821506654e1e88f869aa6c713c4324936322b94e16393871f0df94e0e41a8892a20f160c2d845f98bf2441a9c0c73b0c8e1a62983d3071fdd4dfe00b802501714df6325811d014a398a9bdc3070df94de610a83a70c7e155a9bbc9191236155a488c90f1222155a9bac1a701713d461a29312859f0b3c8df47098d9a05f4259469f87ae3d4234dc69f0e121a6a9b9c6730d394dc60c28472a6df1c7c396865d06c21af29b2c73f26c94db60c281b2a6d71b1c32386eea6d3036c0f1536783d62802961c7450c96139c961536589da14829b1c845108621e443786990e1e43aa6dac1eb1b69360e6c185229b6b148c42180ab0f2236d29b0d0fb099d48268e3920923e94d7e26781d509354d763268202a5874b0c29044cd89fe13329adc7450a514d660528a72a6af008400d80daa6ab0b2c83b5353829e0ce29a8c4eb0a454cae09e848ca26744cc8ae4d83a162360a0d0c1a126554d3e39f84e922b94d36278909aa68f02ac2779346a697075419c5349856e4b9a9a3c1eb23154d163a485289dc71d242904ecd9dc63b329a1c4ed1651410e8218e99081e3a429a0c581077d4cfe0c7818708e54cf60a78336a6773afc1ea8eaaa01f39441eb900e81c31e0407053398f9e0c7a99bc1e910f54c7635d931ca66b05dc44892149bbf1aec2db41a1842e377c6f882e71c41067e0cf81bd0341363e393871f1b1d44d608e9134a66728d41a08a269eab017c11f4f3586c616da766cf551d9a0bac79a4e739ce610447ac533180aa126a997c7451b593d860c7837e9eaf3d5c7ac840d1ec14cb603190aea637017c98d532b9bbe3812994c3971a0e1a72993c649258614a2992c67524cd390672083d51ca54c8e0308499079d4c8677f8f14a63f1cec3248698a63b1acc2ba4b47801e2d1a98cd31915f60cf4588531b864e08fa8ccc1f1233120064008528a6330d041a58af09d13174c5774e5f9d82397c1758e88a62f042c16c51998e9a466411b531595c62ca43248b269b5b36b429453138cea1a727abc40f082a3d5a988c3e900b24af2987d11f0a514c360c1837a90ab215434e530b90ca181a984c40f1d3939be20c840f1cdd4c1e2088ea4a60b022405a53038c9a192c59f4ec3a04210447615301821e0b6297fc03d01694bf60fa81b0a5f7109c85652c580b20f32163c62502020b1a162c10105894b0600c82749b9311fc6e452a1a59e4b023e3c2f10f8d15762ae92a0a4cf1cec96251d189ee474244ed26711394afe08992bea37b07ac8de510583de44126dac4d91b6934162af8d04a1030e2c84051f5818e47d28e3c17d238d4be60f691e4a2eb137c8ba4227841e089a292c50f0a49427e1c3909ea35b07a48d648678416219a41fc207107d4bde020905c99670464659515b8eaa456a828c51920a14bd60838136a5e715bc35783f1224916162c185850e6d4bc631a82fd0ccd4b9e33a831ca5c7008400980f7035a02ca96fc5490a8216ba96dc06107954b5e2e0840a9f6f162c1e64f0f80ba078a77fc481090e3c3a771cee305d20b9c77f4ee39dc60bcc7db4d6d8096091c1218d6ca57f076c0ec929f8c720b6a94bc51d019e078a8f6c2110746164c05d51bd89b245728cac415081e3faa883c5f50aad4416061921f206543d62ea873d0c19108e06285e5084542fe31a8660a0df024c25e8408a0d3022413b4dcb89aa40ca6dfc1f7215536f62f292d69b6b05dc6c1c1eb033935ee0f4918a9ab31d1491e42c58c4a0b12682c3d522b1331e28b851d01f2113a65dc2fd05b1329628b851d25e12afe55f8ab887ef341465282511a2a095465d83d50abe165c23c83f71ab2) (ReplayFast.packedGroup 6 0x4a22a44c5430aaa1982a43c56f0cc152160c48028a907077424d548183ae133aa3fc6d3099d47160c791c4a8fb1b5c36d8556a2c715a48b1528b87ce4a2a041c5150a22020c2df83faa8f712446d25479811651de02180b4a8eb064c05b516388f60ebc8b194738a22144c3118460a8e3022c01452918a2a144c948546fa2c651b628885130206118aa35c04f077151a62f284eb25b12ea69a28ba9091d46de06391b6a273082c89c54678082015c03d5465871a1a0c39b52b5812a4ad2864c0632191518e2d585a90aad518634086bc99e3004c6785359802a008c05a5037a06e09026fec0a726b11a7e6fe83db0d3d43262c983cc9c03432410f4dfd9c020f546fe545f8a8a14f42da535d8c720b5a3c7d1c70f1e496a4a8d35d13ae27ec3258950a6bb18ec4ea8649129118ee323935c8c6f18ec31b87368d0b1a1439b863b093551762c4823ea097412c1b6545b8c6218bc39b545983da4f1e3a393c7072d48060f380a30339193639f84e90c9a1b1c9008520a2d3031c8b448838bd608b444154578cfe19f42ab435f8eb60d7c6df545183da5142a2ac3610b6d514e1ad906ca8a34964073544f808e4162a26c74924a1427e3a786fa8f7f16843a180c321421efc84f544b87c650aaa24c74324a22114423887910ca1a54a23c7150c1d511610c828688d711ac267514d8ad21fac312914ca887192c3238b8aa8830f249d7943f8b1e1cdaa1ec12f02520e3c8a381e30302474aa1dc211054150e687782a0a3c7478c19c54378b423f123bcc1ed0ef14fae3a193eaa36f17ac8f991b7052150d692c80e4a867050c0b854319fea0f6c71a473583da1cd247fc5470b5d23f647e88ff005150be31a82dca7bb085409f814327b950b60eb81b4a857016403d533583ce028c99a54298b8a100aa13c35d1b7d4f5e3f187df0fa21f5c9eb831ca84b07f41d054238b5616a405d5421a3e247cc8dbc81b0f810fde1fb8cdc824f1d2c8db83948243049c00181209e6b3cd415a52d98e924b62303c3f50bca1cf42e984e10d8a181c4348803103612d40e28420a83f120c23e8eb6a5fb4abc97e850ca83b109c83253f7890e1fd283dc4d320f5302e3a28c0a859f1a1c16742d18db20b42266c6d309994cf6346933ca65b164c99652fb8b824bea92fc3a524bd48361c7920c8b071c9c38f858327ee1bf2a0dce9707aa3a3a998c059266150662fe85f105594fde32f93f697932f241a3834f17752f265e4834317ed3ede2158fb69e4f0a047934f999d023e62a0bcaf5045a2b5aa0ac9dd13ca11544e94de19eca378475f4e81a82a39ac13e8e80a82b0a04a0c54139f023d341239000a8233d2c751827b1f2d502e02b93fea7c7138c2778c4ca04f024c26081909ca303ec7284f5da04e11f478a4ecf9d9e3d747694ecf88f6121c7674e518c2a39429efcfa528014deea088343069e2f528d0c18f0a0944be3a4912e9e3f502c78f8253048a3e222c6c58d047544e62df913910cd441e2c185710b653e966e88fa5282a3c627b4cb0521362c5a728d15b1ca20ab42fe92b327e5394607c937b1ca246847b493df27c6441ca0984191b9f376c1258dcea827095412484191cf94f7e9bd8f692342394407c93e3220e4f7c20c8dd2a7bf106473c824d1d2d3946a09820f228a4deca0393df05593846a0b8e5104963842a0bc25504923e32883c571220d4f8e1f593e29c07506c7a194171c05506ea0d941704863842a0dce2d048a3de2a0bc24f04923c8a7c9cf431d3209ec7c94fa585023e929bdd1a10e4e1c7c9bd51a187d6504ca0b91a0a83309fc7945417852e0a2407c82df1ed2505ca0c84191b995066a0288731c0d505e78c94170832500aa0bc24504a621cc73e541584fe500aa09c3eb1ed250026e8d4131ba13e961228fa4a82709fc1408df4a80350047c68f65048a3942a00d4011c06091c708540184a650028d0d15b055946068c091a0a82330241a38bbea81f17f49594dd79bae0f546ed501187b60f5c808540d8b4a168c62c53e79612426c5915181a3024f9a8b7c74922de1822a05ce0d1bfe091c72554099ce2091473e540784020e827bdc24f048a3dea792c2491e4901460288770a80b373c1238ddaa80739c41268e649e3f3d7c1268f1e9ed316347b4829b04020ab2797d05322551fd66bb856d00761fd2762cf2f090e3b12a00cf23049a3d92774cef108f63ba2865c34f068e2bc2790c10308fa446278dc31706420c526fcc47b219537ce78d8e091c0237cc1258df89c13382412882431c1d38267048e2a9e373c6c12a8249049e3c8278dcf771e3609347a04f7784a609147bb4f5b88fa3d6a9ffc58d215d38261238e08a7fb00c48654fd7890e11f47eb4e4980a2082404187709bd739246f5847b1be13926243847d1c913d7623e8f5c9c0f38641238e06a7f7188c32853f9a7f238e46fd82471c154fe69fc8f4b049a3c729fcc24504a63dfa9fbc65b0b69360e0f58d829027204c2564d8f8e4e1c7c37e8d8f0cae448a7b4c29b055a08ec1a883a09e333da412682531e313da679682451ed137466e8827d1b993e9613e8e749bc309ec7d24ddd9bba378470152258c7e48929fac34521354fce393871f0e014fc60ba8cc8a79f05c40a284aca2fb1d248be4f999d4a3e6413d8f4c8e6b1d1c9e783968e671cd439993ef822211ba9d8c6732761)) (q (ReplayFast.packedGroup 6 0x500470186bb29491e6e3cd950d054a14ac6de54cda99a532aa9dd53b0361553e0a5884722b95536194823eaa9707bc975554983fa0d5c1d05547854a11324b7c3a5074e25bc8e289aea8130d7486b5403a806094ca04554592c236144ed48bd8baa1bc2456c8ad1b0a22f2aa1c1cb215555063a28520aa7f54fc4f8874913ed54fe3a1874513d954f61c782992636078aa9dc18305b9236e0fb83a0919f233c6c288daaa731e0c073553786ae201a95dc3a5074e4aea628cc5109ee13c44e84c5191b213a4470479b8f3617cc628479baa1a1e6c295899aaa6b10fca99c9912a5b0ea44c5552b814a462a3cdd52b09a222d40f7879b134a1cfc8ae884310de0e9c1d2952d132a47144b686f12a63177447d552f87460e9c33a867312aa36144c9479b874e0e94a968995238a25b41c185192a56134445a81ef2a3a263c62880c50a2a0e3c3a890510da6234c39b81750f36268c3a2918711f51e6ea32868112aa264c09e879aaa5b54744c783f5116a009400b83a511f602d40538e9caa57009400b80b52a1154961d183d72015497e1d4899089fb13f48fd4c51aa3a263c45a952518a2497c4cf89a50e7a0e942e98e45248e1044a94c8692a4f1e0c071525f916a01bc4c584a71b7b54742264c51aa3a0e941d38c51132a1b4c26384fb089931464cf88b52a3a263c628806f1316129c4cd84ab1322268c26985a11b793146257899f2a3a263c0628c5113360fd48d5881d0f0a039c0f388d30a02128492f5525803e005c6b24c5198a226540f780e70296211c81984d3132131461d283a7099a1b4c46984c709a213ec4cd80a518a1548e2e9860caa3b17f4a8e552192da1b14a8fd1c5132954761d183a501b210c2a8dc3a3074a17c42184e47aa36154c2a0866107460e9c6c2802703e6391c0dc911b036a25440c182dd212e0c52723c5530a8219841d183a702ca04c4723895107ae4032a8dd1fb2a33139c26d89e2aa2f1c9440955158d5e2e7a902d2052a21544e1d283a7134e26bc26d83f52026115425089aca3f706148fd5511874a4c42a87c4f309b627a2a86d3d72a11542e1d183a50bbe179421889baaa130e9475753d7804a005c84151cba4a6472c8f8503b894e01ea4a4d03b139a2522902c025002e111405a470581b21c124e6c1f3026206d24acc9591b0a273281dc55305be1504902866927ae2744254895120754f5e90289d723f6273c1d284d7232a3ff2902c2df0aa6150490286670e05481616f91fb139e154c013920512b20b6491389730d9a0ae4a4784a5132212a44e6833d13a219ec9eb8236a40b0b7c2a98027003e450416d86d5245a48140749452aa0f05fc09681b4aa0b174c9754e7383e648ba737ce6f1ce54db60f9936c897f1cdc25f94deaa073bb423e8fd2aa03142475752898b1e1a3494454ff86ae44826d4c6751b51461e0ba84ef0156461aa7ec5a5100153ee2828eae956f135427784e7156d36be20c84111b5d4da69d29368a9f32aec5fe8c53269a316aa7bc63308e553d632986590aad53ce1c780d10126078aa78c755254553be25b8508a17f42fc1864ed19ce2065476854ed8b1253aa9adc34716b5433e0f7935a8c131bac8678608a9d7050c7aa53538d1a4d4aa74c1fd2865538e183830120ed533e08884b727de533c24a854d29c5430e2b890c29bfb37f450954e7884a4b6aa72c6a10959538e83781e28977171425d8408a9c3109486454df8c6e11caa6ec08f085210122d7c5470a7e16baa6dc4bb2851536625e81a50a09535e30d85b6a9ab003c008929d0799534e21283cca9a318cca67c4b708e5533617482f31dc1532e77d82e71f6953262438ffea8a71a0ca2954c789d6426a8cfd19f01c5523e3ad948ea79b4f3483b54c58a7a153433454c38a9a11ca8fbc51b23ed4ade31c82dca54b1cf495250d989ea436241cc0ab199120661fa86cd02fa471c25a88390382206421052798c46040c93c4109853242ba074c293256e0422071c0e3038203a2a23c7430fc61f9443c8865288e1a72a60c1d506f552fe3a0817709ca3322a5ec4d507ea12d68ae8b7f096952ee1ef8430a7971cf49e554b98156177414342018eb6080485554b78a76151c33452c1847608e42a292c0a96b1d6c6df54b3a2da40caa58d00504fe3e6aa57c185099a13fc0da9479036d4e7e138808d273d486690c831ea95b0d3c11b4fd78e924b54a264ee99fae3ba2a05c72d28160cdaa55c725093552a6a44830ea94f15942af8569206148e62eb85dd18b531ce91c8b3b0bba31caa52c5490a8216c2a51c54b0a8616c2a1dc21328754ce688a81b0a62314ac75752bf884a4c426d6c143071a1cdc6d6906c9b8b050c1c6868d267a1cdc6d6c33906a60dcc95f4da98e8a16941a3822d262636b443a81bf26710826045907880a308240284cd999b2146428e90bd1b52103c6e24cd999b210646e24467820611fc3118466a7b30a94225531f86820ae433a86c727b221d498f53d98f9e1f5c9ec40c989e207ac0645245a48a1bb2a50c18503f213f40da549f89ba2252415c835105517ee1c785fb0e6d461e0f59186a93b161c1e45485831a5212a38c03d28e1526e0478406a9330c041bd489191221bbaa4bc87927014e561a29394a92b0d4486b5491831e47142389490a927063ca48c6df06f5523e1b18806a91b11f46dd548b8b0e) (ReplayFast.packedGroup 6 0x402c9c189d0918b1c442f289ed13ca07c40be94bc913754fc1c181c1137627144e389bf0a1e41ec26986cd1f0a148433a884910ae179c49693f50c0d149e1d183a7086e390c39688128383070447289828383226c4ef83a5074e47140e08503234d07061d383a5238a279c4ef89f1113627dc4ea84e71dc6210440a898b0a4e231442589c907ea46ac0e0917d1235212e28e8e43019e394442548e593be27c444d89f713aa139c77188411066262ca9f8527118a46f428783a3074a0e9c47289fb099a279c8e386cd1392214c21b866d102523964ef89f1113627dc4ea84e71dc6211c432898b2a7e548a44dc8c50886277c1d18527074e226c4f383a52a2e4ab244dc9df13e2231421e89c913aa139c1548079227e210440a91f52309149e46289d50a4e0ea422189b68a4f23948f989e702ee2a4449e89df13e207ac4ea84e713ee54fc293889b109a04743f4820322b6468c03c51f3874a0e9c8e289831522277c4f888e503d6275427393b6952323942a985410a9e15240559376927b277c4f888e503d623144ea84e70aa615042a78549074a0e9c4fd850d0e7e4d3c8d38841087a20cc4e48a9113ce47144c1918726ed231646291f313be27c44ea84e703de148c423814b014e479449e951d24a627228f9c5530a82153c2a49376a3bf0e941d384cf255e131a8e5c1ef23bd46f61c083870c0e24f24efc9d513be10fc1d489b6a34f154c2a091bc93bf27542a98541234e10cc4e4852b093a277c8e589e7257646f633091bca3970e941d3925ca37b27dc4ea83a713f613cc2e99023a04611ec81751a7936e0ea44ea5185854e24f28bac5a5068e4ef24d1c3a3074a0e9c3928727134545be05e80e4a2c3179c96c4e4387460e9472150d98c0e232a45ac3a3074e19cc45a50d385960c32868c2a7126943161a782a900f1406e3af8dbea0170e8c1d386730cea55125bfc0c501862dfa7d0c3a526fe4c427c2c3a3074e255c6c289bc915b0e8c1d388ac916b19d445a492387460e9c4918d851261233e1d183a70ce619d44674f5986ee0de40e5871b215527664ec8d8512b93ace9e188429c8b0d2484d4e43819e10c2690c5e50bce2dfe4e2951d1269066e0cd877895230fd486249a58e820e523cec1e7018602943ce47d98fb2495a4cdc0a3199126560ed873686671a0c199499383060dda234c5130a2211a2006c00d101e0fea4c8c025002e34824c7c2cb06660cc439294c09317179c2f289c92a3a24f24b6c50d1d5d2556a478078928f1d24a2685e525a924a639286fc91a7029c07148b592d236144f04079a4be01e2425c1f5004a005c91393dd245d205e26a92088f3700942a78275241501e645a898b086e01e23bac4d30a4901e6548899b0a1e22d43cd89a50c0e24a41c383a5074e263c2f580c7102e26548e29051257623ec4b688d309a226440b981cb03d6148c4208843102a1dd43c8842121b2251c2518993027a255403c9063023210440cc48179522263c4cd879b134a181c49484d507ea47d49048817102a25b441a88411096234c905825d2841212e425870723792a4645a925f0882262a4d1d483086122d630382b3116a263c21a953291f70e941d3947e916b54d44cd88b503de181c49483a5074e23ec05391e523961dec12f881512da47d4a8f499f83de03923cdd5310f3522f60f7921f22b91e6e4d1899b09da22f44c891611346266c3cd899f03de22d4221952c8f37268c4cd879b09a2181c49485e7225d1e6e4d1899b0f36234c8fd899509ae2a4407c95089523181c49485e72a9622d24d1c52b2a6a267c2e9950901321e6c46984fd132a13843038929074a406c1fa898f087210ec219899f116a262c39e92632a4a54a245ec3a5074e1b1ca90488f89e207ac39f917516fe45723cdc79b117a268c447843d133d268e4cd81eb0e7e13e43038929074a0e9c4c7915d1082210c40a879110de47d48f98995238a25b48c584130de122f63cd899b03d61cfc27c81930dc6009400b83a5074e22d40598eaf22ba142442191c50f2254ac4b6488f8f36266c0f5873f09f2064c371860712520e8c1d283a70bce2a442e98527116a45bc421843710de262c378896d238a14241ea900a8f371e6c4cf8193004a005c1d2844501664c423cdc60712522a4445a879b0876263a3cdc60712522a4445a85e70e7a13e41d283a70a2a031c8d38995238a25b49e5888f110a206c930952f134611044c59185093e264a303d51d0f36181c45e82a3131e234c4d28e43133e179439e8e4512da13e42e990d12795391645e879b0c0e0a8c4d28e43133e0e9c1d291c5132a234ca8e91a7131d390e153879a917b1e6c151860711a654744c7879b117a36f44ca83f509c614ac1d183a52a12402407a84411c860f5c4c54dbd89f64aea45ec60711a654744c7879b133607ac47d84ef117a110c4cf85e50bae4baa45ed51d0f360a9c22346078f360a9c3cd82a311f639144d2899f2a3a263c0fa83a5074e451445e91c5030626546de85d50a920e941fa86071b663d6412882932a7a03e47c948bd91f626944cf873d0bca25b487a90d310c2265443791fb09a222f2722c79b05460e94266899511f654744c782a7133e451472282930bae0fd47ac8fa101f209ec7594e45874a13344ca80fb0bae0fd47c28f59048a39126ded145133e23ec4d285d501f6)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc323873b26d6222c43c9381068a2574250845512b51bae22086eb0f3a47ec1d486ef094e23523cec52b0dd60e8c1d38d850e3213cc0e086470e76066c013850d23be1e7403c878f26d6276c4458879069e48f23cec71b0f390ede1d183a5203a40341fa83f907560ea43ff83b68dd71c6427981c10c8e154c2a0819b0cc20e94375901d081e40ba375c3a70e32070432385530a82066c330850b0a0654440d78ff888ab13cc36383a5074e1154a4f90171066103c44286ea8ddf11040e0871911c223643238c510e761b1c41b93d50dde06f482548378882070438c88e111b21e3c30388cb04be23223cec143284e0d5c838478f8d8e07c49ea471983360e8c1d387191b0a27840e089d70f3a27a483d878f13e91e760cd89d70882239c40483a3074e1c646c289e10a261e740e088b5070613f445389f513961d14454480989a247eca8747198882066c47389d70e3227d427e950f03361104473871913ea13f44f481c10706275c3ce89691012272c45a91c7106e20b441e48098a2222d4a8e8439128227e4451874311351c660cd844111ce1e740e088b513ae0e0c287851f0e8a22ac4f484d320f62784aa0884110a6177c40489cb1c86140c38c8e47086a26e2404c4d32a82202442048ab83821d14287819b0882239c3ce88b5070647ec45384d1139622a62908841109a214c3f485eb128252b430348a78336110447391fb038213f44fa87450a1e13441d283a7255a1e7445a83832a3a268c4a08521108212b442984350bce27e2451c5eb0bce272c21c89f89137215c417883d906a12844f048099066471a3cec3a5074e1afc36692ad13d11e3e4eb84a7075226e2220c78f08811e6627c84f513ad1e3e0c98fa08eef46547f7840d1ff911060cd81930a1a4dfca84419b838211046de88fb02e64aec268819b0eee1e3c1b38527074e41449bf86d3003e005c92091451f3207042a985410a9e15244828911122a240c2d094688f1f154c2a0854f0a920aa403c8747199244c405589108eef066c22092bb09a20e9c8288dbd038223843a288cf0a422114423887910ca1ddc471844311aa1694862869c8eef233c2d0869d21420d3c86c419b88824aec26883a720a236f40e0819b11c22364451874503de457442687e9119e1ddc466834d25851dde8ad94ad00f1066e3bb8441074e41446de83670382154c0138541004a153c2a4801703361d143a3860700f209e449a915b1222415c12f8667026e253410c8ec48337110495d84d111f605cc6de878f00f207a43cc81192266066c46147998eee00942208017074e414405992bb09a236f40e087991236230a3ccc3a7014a3a7a3c7c777004a110400b83a720a202cc47d81731b7a07042a980270a82456c33381370f1e230c89a88aa8f1f456c9be894d230e23ba3bbc44111f605cc6de81c113a222ec3a293d088831ddc404878f0882009400b819301665442220c4410876269c1d489ba8f1f1e3c44d880909c61ddc20f83f52422110496f921108820e8c1d2852b201240641ea951313551e3e0128367004e20240c981911136138c0be85110eee145c1c1801f087211143c78389054a081406d81e302721e748e39209107a22a43cc925a8f3b22e43ce892c8f1f111421f843900f21e3c45383a9134d229e27183f5238e20f43cc913b023214ac453478f89c605f44dd878f1175202640484d12a19202644d86cd0a221ddc1c181c1118a22b430388b7119e232c90488d7087210cc47188d50e86167c2f38808918b236445bc5012a1922b644d8777115a14044628785116d23163bb889b107a471c44a88c509420ea44d648c5886612744de48b7874a0e9c25084a70752544c4d6951d0876115449588b72026104497c48ad8eee129c1d488d4914f0e941d3901308fa3c0240cc1c107460e9c40c489b8eee273c25383a9135d1dde0e087771136273c4f1890d0e8a139c45388bf03de25642948933109a231430348a7855244c403c489b8eee226c49c80790552226c0e087770e8a135449c860700f224f483d817d0d9a22b43a28027003e009400b88eb114e24240f788f3297a36a4481843511f922b68a1802506ce153c13c88ad1262248c454867522ea128c49548ad84be25644568983845a3d9a4acc1ef219e029c5ca493d804a0d9c2a78279002e24bc482825f055222ec05a9145228641540538e67048a39d249cc4d50382246e89f884d0fd252b244dc77713a2136c44d891b087a271490490d0923707043a389d109b6230c48d843513662dfc0e0874707460e9c2568d8512c20d1403794509237230c4e291c7107a23163f4877891372744303893509b648244e2843511270ea44d9483588aa4caa40cc6730cea25623bbc8190e33070438c89d313da279483d89dd0946114238cc8c511365474a9f83830382246c28886cd0eee402c4e88d210e32224c26d8865106a4fac44a89b30946276a3bbc6cd0a225474a9f83830382135429088490eee215c2f3892f08a241ec25189308eef19cc33a89230eee22b248dc9cf13c624cc45f84e70bce07bc882841925d5231620f844c9033149c44d88c5103217942f58938903354fc40c89cf13c627942738ee3108e2194518890c91cb0e8c1d386730cea2762462c6070a4e226ca9f88c51032278c4f281f122fa243240cc8e509aa2062472c3830382) (ReplayFast.packedGroup 6 0x52c1d6444189ce426a1d6c7e507250eae71283d51c550e9e1eb83db1f950e9633d883487470df416e431da336255400b41c18956005a0cdc74f27c101e60e690aa804f37446ee402587b63e7200fc64b0696516200bc3ad004a007c00b83a51fd6005c1d283a7004e405420c93d71d59009e1d68017074a11f40138f0508324f5c72d4027802e0e947f78017074a10643388e9c804b481418e401783360eb400b801f89a2546495d85be802f0c741d6801f03820e941d38017095e47144bd87450a42211c0a583ab12e20ea4208896f0886494c4584017863a01e421a83ad11260c7403c951b03ae02f421a83a3087a007c0e08025002e0e9c3a28521108e052c2208503102612b43928d8508aa02640598027133e22c2013c553004e19141bd4455874a48ea220c31d2a36075ca8e80250a9e0eac13a90f287570c7421e951d003e0704458892712b223da03cc31d003e07042a9854108aa1d14290884510f201e44b889bf0756141428184410daa12243208667271a255c27ec675068a1a62244c75125450eae0e08745075a12244e586470d8a0eaa244c01f12e20c742a985410daa1d4424486670dfd12264818db511ae060c4e6407983821d14290884510f20c7400f85530a820fd447289770a4e25742a484fd11ba122436a87510dfe1904333869922b60d1403c44898382239418e83ad13d24e5403c82a9091113f600f8977075a154c2a0890d0c0e19844f485dd09f9181e0c18553004e1914913454992ba007c4bb81c10a0a140c9fa84408a4f0fd4293848983821d142908847029622fc244890c8a4f0e8c1d38d85063a110c2564489814e494a22ac9e307ea271218ec3ad08aa0e9c1d2801f12fe471418e848928290c7622a831d13ba0eb4244c3a9094626d218ec4550a9227b4a9f8527075a0e9c1d2801f12fe47144f284db038219cc18e85212486211419d882d104e123424481390752046488083ed13690c7633983a7074a47144f286470c9627e44a786d5244e4e3415b8965027a20d441888290faa210418e913f0a4a0cec03c81e50741152622a85490c0e271a2a4c455074e0e9400f897f238a27941d683f50c1a505424e85488c1b0eb422a83a7074a007c4bf91c513ca136c29590128a4f11541d383a5003e25fc8e289e50746149c4f6860d138e0fd4250941513ba401c1d984a71369183622a852713da181e1d684330a930ea44da452788aa0e9c1d2801f12fe47144f288e3075a136c1d383a5238a27946da891488ab007c1d283a72a1a134433793d72622115428291c50dd6175c47b4455874a4f5c988950d09a2007c30685492a3a11544bd8527124e22c420c910488ab19bc2a4951d0a82212c15992270daa1d5422a88da8a9318342eb83a527ae4c44337950d09a207043a1801f0aa61504012854f0a92113448888f70a42482c42682750fd2181c151823700f20d3c0e0460d874a19bc26693d72622543426881c10c1a4acc1f586ef074a27144f183f50b42407a306c3a5262207043a1801f2a3a1bc4897860d12f624d442f920b109642d412e90d511851bc61d2931103823484377c5a127c91bae1d183a5074e471447d897b03ae44bc2ef85e5086225c2337d50d075a07042a98541074a0e9c330866f0c8e174c1db902908fa3c5c338c0f9132119bea86801f074a0e9c4c291c5244519164e682d88b7f1e64279880911cd16e68238e948afb11ec7f944fd874e408a1d6c1c109fa274c3a183ad13ae007c4b9857d2416543428089d10b7224bc303829503e22414a85917c8b73543428089d109a214844208815074e0e948e289cf23ea472c4dd884b117515f61d383a5003e25cc8e2857d0a0a4dfc757457d875a275c3a9801f12e61b54295870089fb24140e084fd0e8e0eb44eb83a7074a007c4b991c5139e15f446c818312921344280891b13a115f60bb84e3107113f61d689d70ea2007c4b986d5038215042a7860700f224bc15488bb271e24144ac89d121ae115697886fc8883181c3cd43ad8336007c4b986e3074e0e948e285032a19066e295950c803f1c6400f84550e32007c220819b1032070439d88d909fa273c27086c7075a46d4419888524290eb646c84fd139e1444363838307ea26eca8e8439125e274c2f385b88337007c40c844111b2070438c873b0aa615040cd866113a213b41d689510c8a190c2be85bf00f2543428191df0e36509a2bec4ed0a1e236445086c707060e8c1d283a70b9e103c20c9365108254347f48fe31d3a20cc42981af236a15f4779921d0a7116fe378915f227d0eb64e886c707560eb422ac5dd12090eb61d29020875713b42078eb326c9007e38c85530a82066c33083670382009c00f80250a9e15241d183a5074e191c27986eb05ba0eb42df860704f209041d581c10e321bac1d68367004e154c16e86470a82066c330850d0cde11522dfc78f201616fa337c541074a0edc84b81af062916fe39d878f26d625844458345292d11560cd87190382191c2a985410cc20e9433783b79d6a3b0a1d6c1c103361c643758fa109fa0d9c013855305ba13cc32385410cc2007c012854f0a920e8c1d283a7076e11543038279048214ac1d5d01d204a40347dd8fa31f1618b408283ab075a16042df8e488cdf009c1d390351ff10ede27986470ce619bc338867511ca227c29583b688ab)) (q (ReplayFast.packedGroup 6 0xe1c10a82110e9a465c3f387df039215544294367845a049a147c163121e231c0f5828f06ce08449f68e7b08323e021b3c1270f3208541089353120e0d9c3e3826886cf0aa447c8243048e0d9c9d88918851f058c14781270f32049c14487c705550a3e00a8023016222944638211014a39ea0b1c0e10426083c0118015051e09f441a8162851f049c12f8023002a3e1c10a820f042600cc89488d1015639aa070c37f06ee049c20d82a9118e243c45280c30faa20243e0828f0e160382404c2a9114a1f5409380c3118e07aca9c441b86fe0ddc109812704223d9c20d8799845a23c21bfc377024e0a2447c890f05560ab43a6837f0fbe42d440443778f32084c10783768bbf091c2ef8f968f33005401180b1110916b614482aa806700cc1078213089f3e6407c935886ef1f5470a80f31f3100ce1bb8033089e049c14488f9123a23d44878741232e1f7c85a8269055616b48b487988b5b42d409385ad101347c43ccc43d120116b610a8211024e08b4478890f0a1e0a34930866d0ad7050c19c45558cda4e621bfc21504220e548cb882a86ef113c093828904d211141554367824e0844116945311e109a60938289055900ce48e812704d208b40194269912623c2019c211041e3c7410a8f6b04263d9c1bb818306f21afc1bf8367089e23e448588c7068613940f494bf0b7e476c01982e90ad63804134444f842a084c2d6844f06f21c6c2aa444f8b5a049c227822d042a084447a82b98f3223b415c8f6a8b5b113c093820f0422084c1168808889f113c2d687c712ce23c42ea88348837083c2a182110a96084c7b38f29048e090c7cb841b1f2120d6107821104263e647c08f4d01e6091471d444f8b5a0aa4093820f0426244c41a822d12c6224c4be825f1e521f547cc824301e6113a449c2150422084c1bc83770e4a4d2a41ac20f0422084c404cf671e3a09f47c045ad824e0a24157875f0aaa16b43af880903fa05bc8554809841e084c3f2ce151bf609f471d47c7842a0844a7f45ad8f8e1d7c2aa80670ebe049c10a820f0046084c00a889b0b5a3e6405889931b7e1f5412f889f06ae198a3eac20f0422084c7b382451e51198e093820f0422250c4a98219045a3c722aac1270aaa150c108891d03fa523c44f90ab1232198c47683570c9223c41168f828f8f005400e807b0a86152ca4785b511351e66a47889e889f150c2a5889b1c46106e1ac85b082c702c47cc4127841e084410981630f8e202420d89c3024e266415289eb0bca0a8c460890f089e27cc2ea90f51f323d347c0886901320914a93444f8836202409389990faa50940b187c71012106c0938999054a0a8c22783ef121e27ac107836306ba27bc3cc894a8fab202420d81271332058c15285430a96226c2efd48f0b61049e0b18127054e4d643ea8809083608440b18127054e23040f687c71386031430d85df041e084c7d2806721661dec2078815106a47523eac809083608440b18127054e23040f6861b0bbe1f1c4e1820f00461544109940100ce42cc0a5840726b21f947378de104a20e4a093c5df1012058c3e3841b1386085410889eb0bca1f54093882b86760d0c890895e8fab106c40485d713d5177e404890f0837058c44980cd2876177c15180f901f60a9c3ea891311f21d240f89197226246043f288650c1e165c20d882a8fab466c0b18893054603ec153899d0bae1f52449c893291e22842cb861b2336058c3e388b3131a251c4ce48a19126523c10a820f042222846f9833b06c246644a288b302ce1acc25581a100de2622449c8930a86152c93848939126058c3e3820f042222846f9833b233222cc4c689a1219e211c0a59253014e23e2450c01d002a359244fc215041e0d748ad94a89137083c10893f89127058c3e388092a8d1e6610c8798910b083c1098f9890971d043bc483d818a514241ccf791fba091c7a148379d0a09f4738483183da4fa2293c34f0b42149a404c1630f8e202441848358e161082418d3590aa2008c20393109057083c1088829a80650146e648279cd209146e94819803a005481d48098aa21f1c011840701f24c423eac20f0a8608442a594011c061aec2d847c781b217f4a1d479d905622520b1c1630556083c10988e901f23e6237fc6d30dfd058e10a821102c653fc4904163a91e07f40b1893b068e1e6c49b94a3286d1e6e3af90aa82c7058c4928215041e0d7448f82b911d2086479947998b423d2a0b1c2150426058c1bb81cb06f21c6c1ae90aa82c7085410985550a86247c894837706f224fc0e5871b21561e640b18669042a083ca658f4e82c724fc3cc8555041e150c1088163291e198c7c18f4f048a38f23ccc91f0c920d8c49d437f831e0dfa3c7c5f705411d2e1b1835d0cc91bd63a394508de71bd438386f28e331c9438e954306f51bc63a293128dd712448d446dd807215a43e346d985260ab2362c6a10d561cda338cc37155a1394616466fa51241b2322c5f32815183633f85948c0f073ca1645bf8e8247641ca4581849a3b5a2a9c0170db21b74a3140518b02014226fc4df09ee13ac634454f83d607a40f38a4486ff085410986df06fd152606780d906c60aaa070c1eb09de02940704541899e1324369850c8a4f1d2c8c6445587ae0f5471c431d8ad20eba0e0c36311b5005e00b84a9063a27440e08892875b) (ReplayFast.packedGroup 6 0xbc884429f805e0a7a394c02f110d1c8601791028d6300bc44e46a7805e1a9a1e1c02f078514760179090820f00bc083451b805e1cda0f1c02f03c5145e0c284ff171111e60ba86c711210b860178061079907862c3928a83b7186ca2a41d3845a46da017c02f07da329401741638a8e14fc2d9402f992a00bc127802f067607840e990f908f21a440ed8c8105c2339c28d816319ba23643578d1b1a6a235c23d83d727f911e60ed85170e5e11e466e88d90a3a339c96586b08a3b00bc19d8ce288f300bc19d81e103a605c40b1c1db0b2e04643f788cb198100be23c81db0a3a3304640802f05c2058c34886bb0d6633743f78d3507b6235c24393fc82c7076c28e8c81005e1c840b18cdc8e43059c3908ce68a3b00bc394851d02c61aec28e472988f21ca408c88f28e5300bc0b38c7c88f3325423c87289197232c6358cd88e53337401781db02ce3014129872185c2157c1ed8f211a4a4b3c9648d350a32342a23cc3eb08f116c629f85b08a3734949658ce688f3186c663402f83c2074c87c81db1a22323c28b851b005e12b41298478805f33bc9658d69005e0b84348851d0d5e23646ba8d610c460f5c6fc451d84a6337228cc56911c50fde2b4911883b7076c1fb91371965076e0ed81e103a605c44658cd90a2e146494a43f7a222076e394872103b6011466a88f083b723741fb8c770822327c0ed85190a3a33546c580110a9a102a1fbc8ef19ba0fdc47648f391964b3466c48f18dfa232c96e8cd891df4264835830711db23740ed48eb87d616da0edc1d303b606c44658cd90e521c8428b85191b1123a62b483d711c5239e2a3866688f30fac66e42e185c205bc64a847919ba0fdc473447988f2239e6cb88e705c23454179816719e50fde12683f691cf239c66682df0441239e20c8d9085c30b846ae48e5804209da358c3eb102511e61708d5d05be1ac42b78b9f0a8e49c2170c2df05c241ac23c457b801e42ba23cc2e108f20bc42bd83f71b2d15ee170847905e2365c170847905c60b7c115833b1aa215cc39781e1066e18d493582d887e31abc6a742e191ca15ec19d81e10e5e0fdc2b786af07e24e44170457b867615ec19d872f03c208ac19b82e111cb239468a4137807e04da472c2ef1b2d0b8619d904905c23452471c2eb192d15ee68a857b19e523862c485b291bb430c659447588ea102a46cc51b0a3a0f94a4e48d78c46189469292c91a152356175914c8bd70d3c65343f183c2074c357912707e205c20b1c3eb224d031e06385eb02c5234607988cf807a328403d48cb881a232c20a8db2919b003c65048cb8a32147485e8415082e338215ccd6d05711c6633d932a80f30d4438c939d066a1c6c03c48c98cba19541bb48c79a9e514c82448c5a58e0b72461c18f0dbe4b1c1bd88ab1183422c8e244e189da13845d348bf8146425245dc2f31dbd22e63c89200916f15bc334406180c23c3a272c4e5266922d605290a69167063c36f938a9163063c36f920308e20dea457c0a3237122b633181b2915702542e482748e17039438591f90ef522a620485c50e01229e0f981b4914b07cc88981b091470b6c81c48a1887210ec15a489f9e9e0bac799489b81ae00a2449c18509fe2732442c1ef27a920d60f981d5036220ae05680af06fd1ffe3ff83ba9033076c6e248178da61bf2404c72d0e3e1af23eac4ed2a091f1e2c5943e8f3b1e741d24017802e53d23e0c01728e11efe00b947c8f33005ca4246b7802e4ce2331c017222917e600b94228bbf005ca2b45ad802e50f22abc01728c5155600b8f2e8aa3005c6c74097802e025a2a5c017272d150e00b85f880e3005c0384075802e01d2266c017249111ae00b91d2889f005c874441b802e448a1e1c0170d6d0e1e00b90b88377005c0dd40bb802e02ea0a3c017028d0dfe00b90528293005c0a44029802e00a21bbc0170aad0cce10a821106aa0cca1b4c5a1288d0d9e78c8e071be90ae60258d2b04963432158ce79048e3a5a0ecc1d913290a4633a917483f307e4704428f8e9a4f12146c35729d106260c4846a84d3005c1448127228d097e31992a083f3093c7bb40e189ea4f8a019c17f2771008e06b83c2803b1d1c7a8401584260054107844e802b097c011843d003a083c10880150c3610d403d93f8804700cc07085510046101c266825f051a049c480890b102e243c0fc8501088a4d64148425f84d20a34093821104260a3c158825f13050ac6147828d024e0854108822d05710a3e3e3828d024e083c2a182110a96084c478825f1ece177c794428d824e0a241b3828f05620a3c1b3828c851f0854109803322520384147875111ea509c3e38662851f0a3c1b3c215042600cc894836712fa23d42eb883486cf08541098033225203840118551088a10f41548979080e25ac266897509aa44c2148c1b7208a3aba147c5ad024d0a360938215042600cc89488af12fa1f1c4a987bf291e2602145d48f04050386070828f118d0386070828b051e0a3421d8900851f4fb4442428d842a084c019912911ea049c0e4890b09c64822145c12705120abc145861b11350a2e40c80e083931d4c8f54163a32e42dc14840e182c6243c46381eb042a084c019912911ea05d4070828f042a084c019912911ea083c7998369024e084478e828b051a0d9c47881c90f8e23e20e4c50f024e))) (q (q (ReplayFast.packedGroup 6 0x2a621e8443088a03e407d861b0552187417086851462417c1b2830705be317463e84911d5e0edc97e86e30dfa1b4c2828193286205a405485db9c760f6c80040a98152176c2098dc91de531f61e483cb0a763472635cf811c7609348004a3181f603e4635822320b214ec29e800f00220f342038c5d146131ae07d80f918d631de7468fc704fe3e42635cbc918ba31ac895814525b531ae0238c51044a36047574c5d938e009413f897c98a343040988c058a0a205c2864bc58446416429e8bbb8022101a5cac4031a821012342c2e101fa187407780fb054e03e42228443087a419493d838b17621a14183830522aa23dc1ba818f0dfa5402342d27b07164f3c0238963044a02445d642e181fa187430a80ef088610f4170838d12621a148648819172a23ba342c443088a03bc30a861d01fa0b8449884ad0987050c1c6868d1b0a1a1428d811509852e5639288d697130e3416784ad0d1a4cf428d90c909850b8607e861d0c3603ec15380f9088a110c21e82e127be08ac864823b0472164402585470e42006c02f84ad0987075424d84c308e52dfe101834f26b520de5bf8dd108320f6c41b4b7f9bba0f6c6f049fb9f2627ec13f8f2693f739a413e8e7e85c303f430e86150c3603bc07d82a705c227ec55ecd1727f127ee4fd8abd0a8a09d40c588f6957b08ec9fc4a9189de426a4fdc2730a8a171c548851a85c310f422180f9054e03ec077861b0552185430e80fd20ca27ec4f9838b05c215143e3827506ea00644fcd06107950b861c583c905c20dd424b81d8857337cc15c89f91a120dd44ea4a9184e623d42a681450d1d27ee4fd8a3093f337cc15c89f894632f2482149fb8d3e25f414089c693f31c8411d49f783f603c489549f580ca198a4f9c27304e215149cd49f18ea21bf24f7c8d90c720c524f6c63d061d27ae4ca91be83a307440ef817093d3024413b49e78b0a42a24c9c7430d39152e045843083433b341eb81a081e304cc2a540eb8e4a279a038c0eb01e200f403880ad1325279e2e5899493cb043c4a449e38dbe3d824f0d41f1cb9277e31b90fa93bb05b40b381b293b746a491b49d9805e0f3a4ebc8d90cce14ec34749d580be08e20fac1f50365232e39088ca93a7132c75749d189461a3a495c1cf1256418a4e7c9950a35272e1aa88c90d7927267a28f3105d63b224e3cdd707b63aa24e2c74f112125e682c8223001e25e24e1c14100c926fe1a991be937b1c8411f49bb8652146a484c483121126e6484848722351a268fb868906ed254e4a98c08936f19d41a09326936b153413b488583de221438792669367011498249af957a31549a68c5c935b15144c549ab9e260f6c6f749a78c6e268e08890fa93431044782499d9cc2103c72d4999933237b41eb8efc93330f6c1ea8de6932b1a2c343837693270dfc0f1499184ee153416e498d8b8a146a4c5c54d0d1d262635186ad0a352616347851a93071aa435c851a93032eec1a08bf682d305a475145f7839e0774495817085a317dc22782d104ed25fe21290ba92fb403c1ed83d51c7d00964be80251c2d25f61ea83d71c31245648a8fc692f70f547e645df8bbe1af24b8c0ab014e280a4b1c15502c2078a22ac45512c5066e4b88725033502c604380b092f314ec11f49778b2255324bac08726e9245648a900092e7150428249718cb625be3a786fc92d708fc331814703c525a6392871b0d79259e0d681a703c525963f7908d0a05258e7f283db1c6125860f9906092bf3f241798ee482d30f6c6ea415782d2055c46e495d82b205ac0f1495b85e23d3a4acc8dd01690906390824092af022c05a49558cc6078a4a2c7bf1289254e1a08bbe92a34c6456d8adf068a080a4a7ca11141e0d1450e494d8126078a4a5cbf3068a2f124a4c63905b1251e2628944927724ec4a38eab04f63e7a4a3c27d05023a0a4a2c5c50815250e26181d8926b24d4506494186ea09da13cc37504f124fe36981908aa70e2c2a9851a927b062c014493b9cda3d4c13f8f2a927313c426b8aaa9247061c014415d808605440ae88dd124602cc0d1872e926f024c204493595d22b6c1488ae09267073c8e44931871a050c0f1492fa58e4892496c74503de01bca7e492b825604cc13440cd83f603340f1489fa99a227c765492787fa1b6ca408430924b0d4c9df4079859601e2491c01511ba010c23580b29243191c27b86f2923f09a4150491d852622aa48cc3df0dd5017e02f805b03c5045e08b863f247d245612a8e3a92270fbc30d80fb1e692446359853b0ccd243e2b49158858b0bac162490d890e1fac870831c9217221c0d181e29213242423b84811e1924267848f10920f02440f148ff8d8e0322317c1f722a9186617993f68997101c20285c50995018633080610c5e18c430c406191fe1982017c02f00c11f1e01787c68d8b00bc3624905805e4d72481c02f29e524060179368897f00bc25f48fd805e537a47dc02f1ce523e6017906691ef00bc95848f5805e4e7a479c02f256d23c601794ce8bf700bc2fd48ef805e36b2476c02f27dd1a16017868491c700bc94f45ad805e16b246ec02f274918de017863691b300bca2d48d7805e5102465c02f206d22760179176912300bca324887805e4bd22c2c02f0b09186601786188fdf00bc8404639805e18e2088c02f02211cde017920c8e5f) (ReplayFast.packedGroup 6 0x30c6610909b17d90ce626984e91861051e19c8146935f26bc2d094f881c3038455c4e038f321112700c471121137b66f683c28673008419c81e29bf335947a54df5a1ba1f1a6a6c1d51a9937be3cc84ce81d71cb40754d158a76455a4dcc039222d043e0878d14921324244dc47598eb21d4c33245b9a08e16e42068e9093432c6c2d08b18933b267420c89a09bdb08d430643398672062c97044038b82100a683c63f1b09250e4a18d069bcf4ecc31a8b7f8226043c5bf82d69bc3080c2d285a1170d37762e084089baf1d3c35e4017802e141a09ac755026926369c988d88b8317044c64dd19736426c5ba4dc98b8217144c145fb896e11ba14fc5fb26360a7a6e2c891137936f673b84191ee136d62d285a3181936ce9908eff090640b26d6c71123b9365e20b841526753646212929d2589273e1c689ce9b1f524c95a4d89a74e101c20286db13111a2e34591b28b67151429e85b29b0313ac2748ab29aeb168459345b18a8e16c26b6c5a30b4a2b326b4cfc107aa3f126b2cfb105ce3bda3b5c55f0ed60eba6a6c1cd0361154e3ab85528d6f005435b45ad83e616b2686c5d71d1127962778d0c83bf077c4f2490d8072243227ec74709f9231631a88c4906b005441a46dd890e1b7246ac48711a9249e0238d4c8beb17d44934cbb8c6a32ea066c38f019924960a18924994300ec92646d78c7a32821f4c3e92915062636b81888e4308ac3904d618e86492a6aec47f24f113369c484cc8aa300542a84d5189e62b2a6a0d2311a1a2ae269ad077046a4de2695c0db03c534963c187b08bd717ac5de834717fd303e605873f181d348600a846b255534762a28d1b803242ba31fc63f267e423a4c0c981067a4eaa68bc40f1f9d345608981e280eb005403a4aa38eae1af254acaa3068e2a52688c4191c59343627a84f918ad342e38188170a09342640b81908bf317e44f84d07822223f2679cb1b160a0d1457946898d12146a677c7510daa27c438082fd234243f2673c7510e013336021813101712eb602382ff20b12e262f9858c8af70d340b48b10888b024c202444380be42ba21eccb316450d561168ada85531d14325938722390a9e46c8b9e82d30d241a78202826b1b4c28d412da3322cda063c12d026a00a2054c61b03f603ec0638ccd015200541548cdd02d23324a19804720b20bfc09591bf00ea1c743968931087a110c2228b8882d3333407d82a90152388c7e283db0886111466340c78c361d5c66682a9054e02a422180fb19ba111421e80f90c2a05a45d680c70af60d544484cdd99ba33847a58ce3849e38e2670c25104aa37ea66ecfc51e72094c7114bad975a336666c8e3904923dfa66cc2550496382a5d6cfc5175a388a66ac7470729333619d82a9054e02a4221844501f603e430d8b3102d311549968c6b083205a2063cb0515aa2bcc58b80c7162533268658b1106862bea663cb0523362c5a660c5ed0bde232440449e3a40611c44f1472180961c82598cb0523322c5a347d353265a361228ec5450a9a1a3c28e49f395b22bdc58f89f3166132ce2739342994f3bdc80185191f6113263cc84c8994b3d2471b82531ff532861b9811305b91b861be818712920de213dcf951d4209ec7a4418d831a062c3704147871a051c01481e302260ce249bc799126d327e2398d84992b54ec18a4c7d89e22a9a628ce291fb2094c79f42cb859626fa330c8d90cc12f0604584ba935f26bc5ff42b1856239a2063c22d018d2dfe1c581e292732f045bf46719e9609f47cb44d98ce224e426c8ab2958b134c5624bad849a3dd25cacf911e7209f47e349f7841e44ac4fb944e957b003c00c8bad044928c61268f6693f337ec13e8e148af7088c82c853b0af51a1629d85470cc10ae62e38272809b013c0268f7c846f171c28d40f1846e341c37840a981f20ae430d80a901e21a0c3ab861511223e641aa82230ae60d6c35e435586aa25a41809140857302a40788757054e185444885c704e60dc48a040f181f203c415c822320b214fc00982d9087a004429e8407008e15cc3428c9693e70fd40e940f181520d84078467d98d6066e20c930881e30ae430d80fb01521d5c2228443087a0a9c07780fd033603c4860865b25fa40f2078c96928c21af463e87310cfa19fc11d80f102e2444c188810f074503c6107815512c627cc032809301e1066e832819b13e64bf475749f398a23aba342c2b90c3603ec0548757088610f415380ef0c2a03f43428c5d094a31f2342c68508a90ae621e82b9054e03ec30d802727be08ec11c85450032101c73782532821235e12a824f1bc239c413f8f2c857302a43ab82a701f6186c30a80fd05721aa446b8abd0a35235e2e393f904ea006411c468593e60e2c170837511ae1b144c1946085c300bc4fc40a9888a110c21e80f9054e03ec077861b0c2a187407e82e101521a141119059176214ec29e8573001e004402383cd215e101c62e8931286623bc1db832519291a1607e80ef01f6418c82f838d020e2e2449840a985c21874154861b01f603e42228443087a1a14518905f06ca0be418380a9172a327c62e881719021774647cc8f2009327e6c094d5044902a621e8443088a03e430d82a90c3a0b843428a3120be0d9417c83070152325e1db8c95991e106474385191339323e77c85191f65320661b919b17f1)) (q (ReplayFast.packedGroup 6 0x3a1630d8f7e826b0e2409a40d181a23a124a3c093128d25ae108896a93af1c744eb4d3583ce45924e5c68313950b4616893a29217010c48540618ade0182454c08b11512afe69a933c855b2afc1568f92a04f53ac0b84b9997322e6a812c95b262e40e2811c663036d3b965778a6b09e22ba2746cee51f860654746502199e202dc90582dc91cb239428d4ecf9c023b3c1298deaa03f2b8c56f8ae9298e29aa7f9cae31fe62baa80ec3df0e092b9e16c82d7022643ca37fc75309f61bfa572c0a713fd2b769769317028623ea3cecadd15ca2b8c573879d15b53bee23d93fa981b31b48cc8c0c92bf3d241778ffe92b7257c77d895b1d953d8638e8f60a03307bc513501783de4d9a77dc2ed05de3bea770cee1275940561a783471469404e0238886a023043c16a44e389f2138a807c1e7014a439a64ad04d0e0a325214ec29d04714036009923f0a8e4a9a3b1c52f0ec539d624a84931ce9402e9638408a0130e2c16a5007984616846124c69802a31e43e044e389c631a2460c8c105ad3c7678e80289fe716847004fef832a3bda7f5c1f70d6d3fa60f585288d331d1434c4aa79fd2307c2718aa69fd3136c27a8aaa9f4713d42738aac9f2b3e8c6134d21a55e348428640e1956e3e540704fe3819e4aca7edcb7523322e6a695c05f064e34aa7ddd4bb08993dde0eb81cf03610c8e191832506e607640f147f58fea3d2a64ad32d0472163402d8430806700cc64a489b81a6226a632cf77086115ae2b5836497af3eec5cd4bd397a62f5c33d8c649e0b41bc7824fd9895211427e8c50d255e3f3e0b392aa8313062416a4fcb835606940f14fc1a09a08f44e74fbb973237427dac63d24590dce0f1837315891e7626d879c9f4b38dc1ed8ffa8afb15f47ff4b999742135c5cc40e1956e03827d1c4d7183d3e160f98f849f43532477a4f9f8b42182a7ceceb9082240627cac4db09ea2b0a7c9cacb09ba2b0a7bec5a12665216e42d8f7c9f234cb411d89d50b1a16440ea81d71286126a7c2c1b921e24bb2270c4e109ce2eba7c0d23113ca2a327bfc3eb1bbd3df611d89d50dae1c827bbc115204d3dd605280e29ee317949524f67814a467a7b0c7250e5a1cc43444b7f96fe0b627afcdcf209a1c12497c92f24fd37366e682551ce13d7653080a515913d4e11981430b5a44027a8c5c521593cfe23591009e173d241768ef49c8306a44ac493f835a069c480404b84761c8436a822b009608ec11c89d50e42006400d893e9c1b093c12a8f5e9c033d74243847b1e1534468088e40979f02444a048e58b8e0dc447288f296bf380418845f78496095470643418c3633641a0434b8f7e133a1a0c61b1a220d04054879b136617dc11043418c3637ca19ec34116be0d2c19e8bce977b277c484434196be2ef41a08bfe9dfb3b7c77e4a99a182444ca4c4a95952a0d3c1a18a989dfb3bf479cca19014a29f279ac42512d922fe0f788be9e6302a42244f2f871e258a4fac2ab0c2a0a822fbc2ab0c2a17da265c1e313be023c265495393ea06da1a2c95304062dec1a28b609e5b1d1498787450d292d7e1018b75068a2d7a770cf2d05e20b947704f2d9df60b8c7da4f2b8bba1942794cb0d166e0d1457b43fd87fa1412793c1ff28652f5605d86fc92a7254c19e834b17a93c761bf8064932b26548364f19826222925aec37f220126064c08b5c920f02344834b5d96ba080a2fbc5f705412d765ae834516e13c4e73f8203068e2b6a787d33d09593c360aa88dd237537f64be8419138d35f61e483cb075715146be43a7874e0eaa4b8c9711bf912fe24984be93eb40fc4fa4f098a1a274a13ec97d004a09f434f4f058852078a780d04f07e61c1265ec757002a154c471414d8b82427206bc14d01ad27b64f68cbc8a9702142a540d781ae4eea11bd277046e41a277fca112332286277ed19b1db93ba6774841708323f6a774ce99082a3a52771c4191ddd3b7e05380ab140e466c5004edd94e202945084ecd9dd24f9a761d22d258e50a268bcec3082a345a762c7250b293b0e7ed840d1fa13ad60eb80649c5b38b47bc824d1fb93ace46e80b28c6f18dc2364cbd861e32f418b4e6b803639aa756c5a316753aae16d889e940b02ac0538a049d53175461344438e42110a74ecedd1cb209fc77c4e9193ae146a3cdc1fd0f3520ae00a882a9d132f244fd4e838b0e27620b4c16917ee0d345b84dd39d06374a2bdc1690af62b7a742c26f05413a0e74b82531cd139fe1a6833f15f539de2fe870501b250e2688d3b51a3a344420c824d1ef139d64a181e29ce716141bb4dcf8bfa373a730c0a9016d373e06c82a09a3b39846e78255049239f2139c2931cda0aac03c82731a3a09c246bc8d713f52316462830c9cdb0a4c9604e6b8032064402f4e678abe15947ee4e619d2e374c1268e789cb7043c16e4e4986de0642721c2b51c860aaa723d2c7245a1412721c0ef054113962ea873d09c938fe152932c9c57236c15a4e2981120a5c9d14e25a2da5132711cf7b1e89235e46b8026871f0e241c782aa9c3317543054e178eb61d5c15a495f92be3ce2562c10f05b5080610094b5016d248e30d82b489bf3a3479c82811f8d0de61bc837b04da248a156c4df09d22b12155c2ab01520ab2585cd59161537b6341844f1bd938265fb85a117e937d66fa83ce9c0f2fe45f984d717e1) (ReplayFast.packedGroup 6 0x33401283671cda3a1433e43798122043c1b7899086cf43bc0c792b4804b051c01282f9060e40f40ad835d055603340b3836707a610dc8258c9686cf051c1ae8e8506c20cec75642b99d3a121c7fc4025a07a13440a3835d05563a141a9836105be0e3c0b3833b01523e649f382b905fa009425192fd1ca24f2437c86f71c861c844c240259f3213449f38289095a3da44d08025209a12441b38829280221cc7ad8eca85730c544978ece828f0e3c0ad81fb028e0d5c15182b90ad62ed41bc86311f310de61c78147073a02a42b582b906c6199437b89e703f60a8c1ab8d15176a134400a8167067603bc1bc88f70bfe10dc25685050092035c25c84bd1bdd17fe33286f7131a199c2ff851b13ae125c25184551342413c58d8b1505522c5a2b5c2b9028e0a8c1ab838f02b607ec2b5863191ea230c282456b8572051c1ce838f02ce03bc47b856b20b2004400992fd29e234222b5c0ef0572051c0b384d105460d8c1ab838f03f602a47cc8379113e411c8084379840629ac5758ad115d216848b042b9828e0e7415183630ad6199438086d5057215ac0a383630cca0e741c782a30e0218c439382a706ae059c57380ef11ee19940fd8d15176a02a43808f9906f210dc4a38eae86f30de44d0904f1aca3b4478f456b828e0e74151836306ae0e3c0b381fb015215ac87b82271cda08ec11c885b1f22151c00d889f21f63e647f982028ad7051c1518687176215aa343c14705460d8c1ab81670ad64164111906b001e0044009853b0a7a14fc16c8687086e1b5e2038eae8d0f1c0c05486871342413c7fd8fef1cbe3b12343cf9b18ba0f342128eae8ad73a149fc43799b6a080a0a3c15b02ce0cec05482ab1d0a03340a3905904462ed400780130a7614f429f8379094a0d6c25583cf21f625e42b5906f0d3d15ae381890929f240bc22a8ea918d50de60a382230a7a056c15580cd06f241bc0cd437986ca051c111853f20b2004c0088bb502b60aac06681fb1d0a03bc1c78167067602a438187630ad60de414b881913be24244d7903a8ad702a4381876306ca056c0668e8501de059c19d81fb1ae60a6c19489431212419c4d783df194d0de61508dcf23c62b1496392d70cf9051e0ad82ab019a3a140b380a9028e0de41ad84ab281e1acc1c7833b13061b5c44f9037203d0de60a382ab0512049c0ad80cd03f603bc1c7816706ca15ac33286f90dee1b6c343829701221e3c40c88d9095a199c1ef853d0092032c1bc82768db70a6c4dd468783f6478c0878e4725c115ae1b2814709a2056c15580cd03f63a14077838f02ce0cec05486db0db21e3c44f93530ad6080c7ed8e490d0e16844d18e008f1f02441b789b515891b6e1b280ef05560cec36d8d73113e3e6480f46db8512049c054878f0542373c8f1906f0e4e18fc95983df00923ad4282414782b60aac06681fb01de02a43cc86b30cca0d940a386d90db6481c2b541478f321acc1b282ab0512049c0ad80cd03f603bc0b39071086e0f7c02481470466380c75741478512049c15080cb0e5a051a838c7990d660aac7428167067602a48388d731f3226846fc901ea0e3373c22347998f320d6c35c86a902b60aac06681fb1d0a03bc1c7816706764fe414d898312861b5c484889f1fb51b6e04886db0c7e131a3ccc167015207ec19d8e8502b60aac066836500920a2409380ef071e41c425193f91ae608cc44f87991fb623b4767507186764fe46b9889f1bc236cc7ed5067902653847574f619ec2126a756c0a9181a40ea4c0c2eb20051a7e05482ab0e0a4aca013c9fb004e2602012c9c70d3e0094439897c927737e43fa47238e4645fa013c02707ae24ea4d0c9a10b4a3ab2829c3a707b23c4a688c3a70d3e0bbc688504f94d229cc53e8a811b5229b2825c4bd0889411ea7888c30a1140fe8d482a11b9e4eba0cdc19b260d28c65188e149d7f1c14223476f8ad21dba653c455194d3ae68158ebf082a3ae2815c419082e40aa7cdcc8f1d3a2c0413f8f9b0a323e3a81dcea30832400223ac11508e9345611d804b1a293b167728fa515c111d604984c108e91b6e1c68931021e1b6a1ecd411004e0f6449d4e4996fa426c5d546db81223922263d20321de09dc36d84c69b6b2b4456d8ae91b522b82606cc0d233236d2704c59f288d36d66da8e08981b40ec7628c0ca07716942d08c32a06f3e6473693f8a06b1cac37e4ed99fda40042098ea29d8b168c61a4147871a051a4d6c181208a26b46ee4eb5899e3ad46f74a438e7e14a226bca43148a135c5244bd58dfa3b145ea4bbb8a7615145dd822496032c047514e559db2106472a5009816e06b44ac4949a01225227b5ced505d63daa659ccb309e62ce2720c0b70086390273dc41b055d2ca656f909b15d12c066ea824d1cf52bd657a8b2716522b8c98f8b009bd7021406d4acf81462b3a2c0cdeb0b023802817cb0923322c8a622c50f0a26145462250298be64ffa80cc4ab0cc93f4680c8b7a89c71a14941834a855b138c1564f9383da496406f4f7f82be010c0a981311d65165628d85950f7d3b0e0b38fd10371383677b82531d9537fe85f83169733383472582511bfd257e4af8fc293973b0c8129039071618e2270c4e117310cce19989ca85a3084c1684ec3a456256a634cb4718d1138e27784e29b23419476143e387c6364214ec05b0539))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c151839d1f22035c35b85eb004a4aac0c081b90dfa12ec0cd45cb804a06e429585af015212b4955833b06ca172c6068ed88bd72ed402445cb830a05fc822897f0a9a327a2d9c82b0b9516be01281fb0b5e04c42f5882b0b6517ae21b85af01de00940fd815503c63f2c85d8eae8b730aac7a989390b7116be2d7802503f620d40b845cb80ea242a2d9c0ed121516be07c80ef004a10dc47b90bb03350ede1db848713391506387869681a30a24093860d01a22322198c3310d1646fa267c9e9054111ee3e383ce887b16bc5cf43ffa23e264a1ecc2f11ab90dd67588f9c8573109c13cc09307b2076212fcc3117860d0c5f642498d721aa4218898301262062048c09103b2171c13c420f9ada2ac42d08aae83a302a42db8eac83235034803402581f600920c5c63b26062bba012c0f90049033606681d8820f1be437b81d8819b0dd411b40cb8422018c0144027950e2dc45c2913d1705009605480cb07d6009425485b6804b032c1f5802701de02a401280cd0d4a1ad4a4780e1871e0aac2d98963052e02444a0851a819b02a42db402581960fac013821301de00940fd80a9286605c488981d1279e051474186af0d4a1ad406684470092155404a948f283210c2066d10720d6239418840cb804e032c21d90652621032e1c78027042600940fd80a9019612942558107291e0aac36c80cd052e43042b986ab176a49f4362817111b2196c00885c706ee09dc30686df29ce5402066c0cb004a25a44b7850d2079032e1c7802701de00940fd81070196430407040cb820e0e3c01380ef004a02a40668293031605544b1809113ee032c1ef84ad01ae111a0c6c9a119923f4c7ef847b27cd062e01380cd052e0a8c083838f004a07ec054943302e2444c9e7813f028a10dc832818b0ec617ac2868bbc83171c0c28286d3099e4d84238853f0622088a066c107071e009c077802503f60aac5d88abd04e6456c0c580470199062e0fd81710622051423882490a1a2422070c17122264f3c0a2843704be41940704107804e009408382931be5041e01388ab004a17dc4b640cd82aa084c0838963127a23d2064c4a5095620244ed40978126101a013c0cd0152009c04b83eb0d5e16da04bc027071e03bc01281fb012e10dc25584a304be03248608bb524fa50cc0b891130022062c78481fb0742250c66494eb1776410a0c5d0c1222607ec0b8895129d62eec070c54129f503260128cdc812f009c1c780ef004a025c860896311ae0324070850d02c6051e659843c81c3430401281fb1bfa2c547d181630df25364855869e819343040648f35219237ca064d0c1019212948d48df2819343042568df3209a41dc0c592e8812f009c320838f004a07ec054943302e24f3c0a38097041e2ed42b9948f0caa196c155844f0d8a1afc0648455198d032662e8c81122a17fc06485d51865025e01281fb02e2012400a8555012e225c1ff80e10a0a058e5cc8c50828f051482692db0856239a013c38f01de051c0aa8963004e10dc0b192af031a011c112853d0cfa1b5a0c6c027004a0fac66e41638f321c0a013c38f01de051c4b180a90572009c2db81630b6612948d48191291e0aac30988f9031a225c38283d9898a10220c8c0a90b6e12948d4838f01de258c0fd810702aa0094a0382ab0c2623e436986d50322240c75f4027871e03bc0a38963004e4abc81e402785720e3c077814712c600940fd8897004e011c1128bad289e0e843819087055653648df8f5e804f0844013874f12d2172a013c4ad004e0f643438d851ca24d5463243d9a9c2066a013c0a9209a009c64a8837138e53644d0902a804f009c8ad83d90c61009e84482390546009c0b48b3087b30f6474442b981520ae42db88971b9e24dea4782aa912f02a422342b9804a0ae41c780ef028e258c0548447255e37cc1078047044a513c29e8897095a035c49b8eae92a3336463b4897a6de239a2efd33d28a612b215cc025284a0ae22e5c8090aea1beca6c85cb0bbd0ae60a38943289e00940548e430e4e25bc15c457d86920cfc57842b98b6e37ca0a3c38f004a07eca198171222604fc0a2814707d612ac44b94eb13aa151c15190fb0572143448485ea857307ec2a3857d28660ae244bc1fb02e2051444b89430a1a2d7c12445eb8a1a17ac77449438152456c7288e42912f07ec0b88145071e03bc44b850d049224244d1853f044637ca124c50d1a820924774489781de17dc9c282a08bef509415543a3912e2c52124c5f71c9609247c44147828e00940fd93cf02e20504a1980a9074651744a1910711cd250e0128317028d0e8e0fd93cf02e204fc889943312d2250ca75854707460c424a1c0a903f64f3c40488e7a91e390a44bcb4d17be308c3088c26828f00940fd93cf0152523c0b88141027e444ca19889712de0df416a8ee1028e3e6463b906b12f2336244bc72712d2517472148298a76239a40cc4c51bb9062e96390f32252062c2828d4f0a7a1024757457d83f644b4a199113062204fc87982dc867b1e3c659857c85731c0c2688505033612dc15c89511d990ae663b82b906791e66a6c819a8f1f2c8c8cd8b088bff17fc55646879a0e41da33ec1fb03c6225c04995008c6333cc59845ffa3362a7a2b5c50d2405051e5748ee522622b7a012c025019b14ac81e4025828e0d4c1ae815b0556) (ReplayFast.packedGroup 6 0xe3c4558131044103260648b1a9227481c9f983c28dd3009415946d98cfe36fc80d871f0db119fe4fa82b485873f247e186e91f8d05e636482c302f118e6012844a8a9341a44f481b08893060c1c5889d007a45520a0c2950555034e254802509560054069812903060e2c4b1812f11361122069c4a90956060c1c5844701a6152447b40d38716060c25584a9088e05044ae80d320f24aaa0a0c4ab0952009422883412202050425484ab088e009422885f103e650cc11f87570cfe25948f4432b95460ad2191c6390645043e108810f06562534014490f847e151c72d48e78c3615c4470449d8e4a1c74390849c91cb1e6c15748d78e8e0d3c99448cb8e8a01bc8e6426d80420044136891e919300940b081551d6522b6243890e912b16dc89283409107186c33e85b69077015c6934837915a3ef441b883b1226388241dc8ad112a3ef241bc8371c4220ec79b824f1f5120de4418e8b106e3efa455c161115522b641d8f37115a094c71048ad82de20ec79b82511f5122ae0128f0c912b20ec79b824f1d0a3ea241dc83b0442225244bc04120e920ee7df889701f202dc41d8131062120ee44a883b0441225e20c8e8a907720ec44ace8b110710647df43e58ae2161c1f28e1a907703e484b853b21323ef40b78e2106a609347b988cd047d20de207907901163ee241ac09312b906ee28d86c522a606ea415cfbb08a12066764847d1e79202611982dc8b87113c2e147d98c6a0c0c56e47c78e063f2c82090348f331c744944779804a11423b1c6f90dee236473947539e76103c7a147239a56275235cc3ed113906ce0d987768a031c8c35c87530a02528445487768e471ae428081b88dbf0054009801b19e222b236cc91f055d1b5e05781e28d731ae429885010dae10ec85d80f9036d1b5e35c85310ea61404a5787230e02481c0a686d1208a06da1bacde106e91ae62808723004a05547209310836742f422281b28d6b28340378ae08d4b009415744cf83ae060c267469f89f213bc59c415182a216b2191c32316fd1a2e29f853b1a0519f60128fd8897f2b1416d8021097d111e79884468bfb009415a40ef94ee03bc53e83a9094e29ca1face0910610cfe1fa919081df00944fe81ef0d1629fc19f8a831486210442390b5029603bc2fe802513fa29a40618a6d1106039c53a806f086a29ca2fec68b14fe17f41528a708bfb03bc536802513fa07bc19f8a83148621343f4883a81df147c077868b14fe07f43af92e4867f1a2c53f8751067e17f4a9b8a708bfb0cfc147919910820d3c41985fd15010cfe536833f22b629c41a19198867f29b4535833f233229c4a47867d15011a2e3458a81004a27f40f79345109a1fa4a56867d14e11a2e01289fd03de4d1442687e90e92523c01289fd0ef229c22fec5fd138a1b543698a7714de29ec2698895094a29e2343c73d0ba6491a2fec6870c2a009422585fd004a185415746878d0e129c53e46878d0e12ac540468794ee139c33e891b14e119f601281fd13fa07bc33e8a7f0ebe1a1c54190ab06760d5c536932514ed19f6012867d15061a1e8ad8a6b069a50941ab8a6d0cea4b0c53b467d93fa13b439f81ef22ba211c43285d31f3e523c540435586aa2b4232ac611174117fe3ec91ac8bef1e0407143258a360c9448245eb84260dfc2dcc27704ea09a447d45b38a563cc495940618d5e0fac03045af8c3623aa163c2eb058d15561498273176101ee009801b00f512fe02980da839f1c1421881d7039e0774a5588ca893b0ca411d43d1a09a325425f849a8333079c0528198879b017c4bb433d98d62c0413f8a311f2d0a8e2078e3283f738f41ed9002831b171c13a412d879a12741e840ef94fa466c53840e1825a2c42067c52b121103265708b1d15e64c7c57f40af892a268a056c4191c7501d69c28bd480e314ac6024025871e00940fd80cf015e01c409880c880e301d401280cf015a02bc00a80710aa901d603a818d0152377a067c0fb01de02a403a818d0b6e523c01286bb094a12a435286b5114a258c0c081850556038481f80ce83a32e742e98ba0831b0fac03a40d78b622e7a03ac0fb00e9032609485b280eb03e401281d1025e04a403a80ef0192059c4b18181019643046f940cf9bba3afa03ac0c9004a0744094812f026216bc0fd80a902ce055403a90c101de258c0c08185002a254c06780150cca236c15586d91ea6414c49c80d7094227ec31840d7830a12b429789ad2621033e35586a11bba3aba03ac0751f9503260e8815502ce009409885af03f602a42f580c9094a128422380cf252e23ec0c08185002a3cfc1e380d7279a325482292b50a8a1534381944f0476442c81284e111ae0a8c0c640c9804a16bc0e881550bd603bc4b180c912fe3aba064c02503a204bc0fd813101de00540aa89630b5e17ac0b38953019212a421d90d7217616e2064c0250b5e07440aa85eb03f604bc09880ef002a254ca278963030a23b40b380a9095a03244b494b506ce235c84f833c8bd702a47f18fca8193032425645cb9716174c5c341d183a216bc01280a9114a06e4955948f0556060c0c281810d721aa41ad84a91d864acc6ee94191ebe260c36889e883a316bc01281fb03a2444c9e7852b03e9074601285cb06ba06e429585af067607422e5c5af004a06e429584ad03f602a49598ec30b96)) (q (ReplayFast.packedGroup 6 0x106c25483330b82016c21884468c87051c6524617871e1a0c1ad85fd0eae450416582cf002a4ba409886bd0aae1cac2e0819a8bb71a0c1ad8025056a186c55145cf871e23e22bfc02512450dde32b865f06ed15de1c781f312a9158e0ff906285c31904a7841d9871e0f7c97d84250a32111c7a882e1092e14bc0ec4519884a35f2284c825086112be1c7802502d61ae2245c1f30d6d12163198d8a86ff00b43459056862b3e144064311862a00b41884247890a15141c7848b1bca091c02b8ef9002a105420784191dea3bcc72c803d01161f04856837f25c63c12242c38f091637941238057004a3be400a805b081e3bcc20a84191dea396401e808b0f8231a4971896a848f091c77c840f083212ba123ced51d9612141238ef689173be44f3848b1d9627f477c44af93f63962245c485042e3832153c38f054d12160128ef9082a3bd4232c52b0c360fac2284157871e055a1c4c02512e10c1e7538f4f0502401213ac38f04e90c162d288d685f3150437642c7907e3d92162c02d0441097e01284ab08a101fe03f8768820f14ac1ef898d0b6610ac216825f29ca12b48d481070d6619f41a0816500b2257444b8daf0f49097e295898d09220f7c2d9842b092e041c4b9842d004a129422881f312c224c41c4929b04be0d040b38fcf01321e94183836484bf00940b2896d2555041e08392ae841b1cb429585b30856204a0fdc52b095a16cc33e85f10d89049637b86f90e41048e2488cc2813f268c11c407d805a41aa038c75507360a4c025404da14600b6016830702de3a140fd90050aca364c4fa825f02020c1416f8419082a103c7538fff1fe2011404580f90166064c0888ff9137100b60268419009a0be412f816f13ea0b7c016890d00e2176a016c099082e3ff43128101041a064c04f819b005a26343718fe707ae1942016cffd005a4c344c694ef0a123f9c7fb84af009e1db4233404d809a097c4fa816f14e2013417c825f13ea1464038c3d707ca3f9a026c2c7024a064c12f862513ea0be40168101060e0c1416f80710d76190c3e182c5063200b4080820d00fa013405488ea80e31e1c4368123090a3e8403886bb0c2e23aa03ec8e91d35013602280b3168e01f4a2e804d0ec90b1e12f89f505f205bc16384150a320f6c7d2898d107d0b1e22a8518824b04942de82c6876b109485642c78ac6097c31289f505f2083416f8487082a1fac48687870f160f4c1ed83d7109e21c42bb92690d2221ac7fd883f131a3f92092c25f0c4a27d417c802d05be0cec243890d024a0f5c1c2840f058e35246bf92931af10b1e2b18625005a083424388d50fd6243409286e70dca1e1c3c4878b07b6173c3e1853910e20b1c33c926910aa1a742bf88750f9e1f5c90c42f982de0be43b583b5083237544fb82a2876b1dac0b78e150b7a1a4c1838e3d13ea097c20a8e370ad20be420c840f1baa38cc022808b0ede38d47c38e3d090e1894649820d032606b40d38a690fd61e1c40f884f08ca15dc24583b513b238c23b7c16f0ed6105471b8c9302211dae0b78e3a8d270c1c0b78e3d04be0f4c28c89f48ca300e4243876e8c9f01146a246438ae2161c1f085b484bf3a1417c8307106e05bc4fa8fb31f62387412f864f004a166c321848707b600b47d98563075e1fb43498f8f136628c40cd464f85be121c1ed802d0ac60ebc3f8885d0c9e14d42e9876a84bf27d40b782f91c3a00b418388371f66158c7d88a7309a20b7c243865107b60ebc30f86230fda3eb43b3852b04be0f7c7d59275091643ec07f911894e70be47d984151f5d29c62ed851884bf0d741a9825e94df07b433a88d694db07a465a4a6b82fe1304a61904494d338f44868e1c8edf1dbc18e49f5860a27d477c4a31a56a524c87749f5860a27d44fec40f13f725fc77949f78b92363c83449f5860a279e20c8e588ca319448a8888882af055c83c4327864e275205cc0450171276e27780ee8e0f19d457c438d871a1a3439445418e0e1502485c08f1136101a1b9c10b101a4bb46c8889b06e520fe2078fec904b185422847a985e6158c311847f08ce209440f87a910da3cac41f463d8e5a18f2398c38f12151cae1c788aa8b87084c2e1467d895619f21e6c73107990dce0988adc82bb1cac1b94109871e057202dc05b0211275e0f88025202d26ee1c68dec8dc308447e0438b87161b8231ec73113ad0dce31e837287ef0bc41fb49b5838a4f4213ac90704e926be00a81f32045268e1ac82aa9223151c488499d933a1d143a38bf2933b30d43a68bf692a3080c1a38b6082234a3425b854d29ba11cc9718110927b3c5c49e8419081e10547318f071e224a646f889511e2a0fac4c8c02510a125464bf8950931b0f7c4c2c4250b6525fe02280f912ad258e25291a892a3094c769493d92c625446f882531da63c5c20c893d1cc525be01e944a92db00f4a154951929a3c544a88ed304a205bc77849658116005401e8c6906fe259a4b1c61b1e29233e1f688ce92a70a941ab926492a30fb44a8894d1e2a03ec15a90a328ce0d7476d824b1de125460208f17015210642078e6312ae3c1a4a6c3ef0c3619f49194943807a255a4a0c0f907da519a49ec04501f2255c783840f1e2d230602290828313422c46091c503111da6027876924e924a69af92ad08621c94a414195a05a3b040ca8f149237) (ReplayFast.packedGroup 6 0x940f984a1094e14bc1fa842f0a561a4c03284a90a021b7c39988bb0cca033c31b889d0f1647a416a8af50caa1c141d181a12472438c2b8897c8cab42742a286548f1705643c5489d82860a343c5c5ab20f11cce45081b28cab42744c5814c8c6f019429581b8836714ac1fa806503e606ca217c5ff0c6e10bc22585f30e650fd603294a0834319941fa83a303422da432a8b9c8e671ccc9ab846e8d2714ac03281f3036a129c29784a10a02060c0c2878b00ca06e42f6c0251199019625384a10bda01940d181a50a323aba032c5ed0346069475781550bda061401284a9094205940b390d70a5e04bc00a866303ae019444e90bb1ea610e415945ed8a5607cc25084a711f204bc0948f2f04d2009400a889b02ce05940aa844b0a5e0d042f6805f09961a4a47cc025002a04a40978f2f121609a444d84a702ce05940aa81f308960d0402f86938d263aba47ace4f04a63d8a465c1ed286922ee3b09426900b11aca2f46dd807a069c2bf45b78a0219921fac3f5094e2d4c5ab8b550b42009451181ef07ea16dc5a1834d2666128c5a845b796aa456c5ac84ed16ae16840128a230ba652ca1fac02514460fd45a780c5169a2d5c2db8b53004a288c0f788ca8b6f12845a88b4d004a288c1fa8b4f16ae2b5c03785a5014e45ec40280e2860b07b418243f587ea2d4c0128a2316ae1d149288847029600945118b4d00de234c56b43f587ea10e45aa43f5969a0fd45a486010b6e2d5c2cf90d7169a0094511806f02de38e21fac02514462d345ab834f07e9100e1b886d30805142602f86e4854f19247ef40d781ae1d4415342e99392532c17488ba881305d41b542b191ea0ac2125c16f071e0104079824b1dd2410c9da80fb07da225c257944b02ca05ac029906f0c2614f482b82df1cce10247718e568813102420c8e8f11f23a4a204cfd511f23f32125c38f01e601040b780fb07da225c257944b20e605940b5805311fa14f429f85731202092c72a85091d5e10248228407098213149018ed70dba12a421c81908dbb11442ef907f11e235047b686dd1f15142629585b320de1422480c53d1d7241bc76c48fd9aae0e3a47cc3d51e4123de47c88f6871f05bc1c780f381e6233a47cc24304a23e3247ac8f50486094473e48f3810a021c373438f91e60e3c47a841911ef3d941258f2291eb39c41258e6491e720e420c82b0871f090c1288e7d08323e320fdc38f03f50c9e1c7832682230e3c08848f1871e396a476c38f121d043e1c7810e91d30e3c4b248e3871e244a464c38f119120d61c7883491bb0e3c48341bb871e06ea3b1c38f0ec51c8e1c78722897f0e3c25f4061871e0182192c38f064911ee1c7847a86470e3c19143d1871e0f420e7c38f039d23661c78f7e84930e3c12448d7871e3a421bcc38f06f102be1c780ae91ab0e3c80946db871e1b6a45bc38f202122ae1c79008913b0e3c4d64595871e1652448c38f1ce9221e1c78eb290e30e3c7c8486b871e3f2a406c38f1e091fae1c78cbc8c6f0e3c31b414d871e0532265c38f09951f0e1c7893e8f830e3c4b347a5871e2562221c38f08851e2e1c78df48f130e3c4ef476f871e2b123b5c38f1cd51da61c78ddc8ecb0e3c6e445c1871e1702201c38f08051cbe1c78d888e530e3c6e24689871e1a22330c38f0cc11bb61c789ee8dcf0e3c4ae46e5871e26f2370c38f13111b5e1c789828d8b0e3c4ea46b9871e258202fc38f00bd1ade1c7896a805f0e3c01746ab871e1b12353c38f12091a4e1c789008cf30e3c47e4651871e23da321c38f11e9185e1c788f28c270e3c47845ff871e23b22edc38f11c516ae1c788dc8b0b0e3c46c457f871e22722abc38f110d154e1c790608a370e3c39744d9871e1ca2235c38f0d4d0f0e1c783c2870f0e3c1c34371871e146a0f1c38f03c50d2e1c789a6866747b4370432b871e1b5a16bc38f0ea21b4c2c242d3989e316c5fe94bf15750b46181880c8427009405b82130cca531406990688427022401280b70426034c35586a10cba0b4411b42138112084c65582768427009404480b5007a233410980b708d607cca198685047e0d048f48851004a022405a8077199a26cc169856f1bfd0b4e1398df2848313c40f592172162462a114d44f005a42aa0aec1dd2781044e5739128804f0e3c16b93b30daa006c28d844f0481005e00b835b0d06009c6eb8659228218d400a84ab28a612948d489bb126d005e199914102ba18d445b838f02ba450400b833325c2004c114811300360084a4784a5056e050ca29835b004a005425591a9296e531413b805b12ba15dc48a845518f23a0457f80ef160a17fc58e415da91e176a013d48f0afd005e00b948f06b61a0c012832b28a6523c3418025002a184c1a54017a2820b4c19986690a76154c00b948f0666050ca299141004a0ad48d98757053222440b5815c802f0e3c2a9856f0ae614f429d8333291e034c254945322820d6c3418025002a0ad43ab84ab112242342528371002e46a43218455172a3e6401384d911563c2a2a9d48f28a60a6c155434b8aa60ad2199d48f071e1a0c16784a928a645041ad8025002a17f43ab84ab0c2e0ccca338301124a444c35e914b094a16ac2ab909908e21ca42e0834b2a010ccea298333046a0aaa199c38f094a1a0c2fe84ab28a646a430b8f1b0d5e1d5c00a82cf0cba))) (q (q (ReplayFast.packedGroup 6 0x53e03f81210a2a14442878c4703f610640a784b7187e5234680414f888e14542878511188e061403f812103ea119a03fc12100fe053a18ac51318be128c1d48c2c83f704840a7c411083236c203fc07f090104160329088811f144c287814f185501fe29594d900fe10a4797407f805e344c0478121006a1454289850f20ca057c2958447138210641f683eb1b4236ec6aa8d4b1b8e32c4082807e829f144c28783a91891023e090802f0a22144c2878215209218d418192e903f6023c6898373002212ec0a78315084e109421984371b0a317c52e80a5158213fc3558664862b412c20390652361053e2d9802f1a261444289850f085210946c28c29185612f42968930811f00bc82492e903f60c0c2888513062a0044205808f2406053c23a8c28811f023c017440b805e412431a92e906060c54008928f0815120609084190f8d102e28885130a1e480c0a784250866102a0fdc481005e07ec97483030c6a412418a800f002200fc24386830aba19a436a874f138a170421384068abb00bc2b78dc707b632c2243c3d3060618d45cf882929a625f218ac3030c6a0c52240c4190241102e6c28c5e829f00bc28a85110a26143c2058c471886127c8a9408f829e004404782d18fb20b420a7c3030c6a412487f863f0d1a053c240842902c2078a240c447080e1d642e04475884a36120fdc3030c6a412410a8d1306e6004425d810707a636140fd44678b0611321f2c0a701dd03b694880ed19590f862c383e120b600ba090c121197200bc2338c7502ce331412783e488d318b4082846888cf04840b28cb887cb430465f41218dba048423e8cd30a5600bc3198cdf081e3344a6884b71936008428184930df21da2090c039024231d40af8ccf07ca337a206c3d507d31ccc68243e58aca103c66883e507a60fbc1d7873319b50f96288850f0a5616cc6268429097a1b9a090c121199e057e083802e8243143c1eb83b90ece1fb42958d0518420fac66d410d8166054c0af85aa81db1454289946a805f00bc2438d950902361a017c0ed090e1ea40178121082a51e40864121890e1ea4076802f0086370c20789571b4d00be243802f1b2a0764090889d103e0fa4a3983e5082a36ec3b6810c87cb370c6db840f0eda369a090c487005e00c43d48d950ad2019c07687870fda22241d783d307ae04840f083e9081a370c6e0840f11ce0f942338da6881b00bc03380ed082a10346e38e851b62239c233c341195d0fa66ce831d882a36820f0cd29082a34c2090c2f328ea04820ecc31d19f900be2438d95005e120441a8692805f11d4243802f1952121c6e180ed081e250c6d3402f88ea076420a8cb11b2a1054076802f1b8e0fbc41d8d43007a14440f08da107961ff441184671b7610346d884af14d631a20f0c015090e144428792bf03c201641f484c909423132017cd95007210543b18da107da05bc6b882f10aba36ec017810c863b105468041d9882a34040b28cb0821b10346d840ed81da03e4086878a81db121c0868d95114203b424080f919ad03b60188d950f52103c07b80ed082a369c0ec8d9d07ae0ee483e831c9143043407c8cde913b0f5c1dc907d11591ea608686dd99be105466b462399521054658448788ea121c24ac043035e2322243c4750c461b7444e808b131a12ec2438c7b07ae33d2243d2fb07a614ac6ca8511090e125445083d507ae32b46588ca30b9e119c3d4882118fe1fe42b883cb224a320a450c98d1af1227623a86dd0c4614ac6ca8511113a103c64e8cf707ae0f6c2438d991b5622846d287a92132347a450c5130a1e1244624489d8dba188c1e985b319620f5c1ed8da11b8e10b42c393230f82321236ec62307a600f407a815902d61b7444346238a563654287862307da17ec61084871175188e2958d950a26143c4369163114222741ef898d1856188c24888e9881e36ea450cd9510da458c29588a111d2044467d48e9890e22b424a88e90fd922866ca886d0a5622ec24388a091d31d9c1dc8ca2917734042078cf691433654287876318420fac41f8dc6913b14ac6ca8cf51b3636842438495081e3662436c031007231ea2fdc0f518d223a40328429088d1256288850f096e313223acccb021b1064086441781f6519a1e5c5150a264d02017c491084a0f2c62284750a6200ba086c10d1b4210446d8898d0f8d043608685fb1b8e12541eb8cb101f6105c6e1852b2551125601a8d95021a10448b18db11b7612543e3c4171b851256288850f092917ee01a8d95021a144428783d50ec610448b184811b6236ec6e184958a5612dc616410d913a0f7c4368d95082200d420c8db11b421d8c24384811a02370c08684b70a5617eca6e85030a0a12543e3489d87d610646e3486d87a6365401a9163083236ea25cc4b90655160e28a850f0152160c21a843f014e295a41ac16519511e2e07d8c748c47144c287916328f630aa2aed4730c46207c436855c8edb0f7c24885188ec70f5418e8733a0fa4a4236fc6df18fe095469646df84a2093c65646938902121c67e465587aa4a4231bd46d02061db22c1c5150a1e10fc21a8b1e87731454289804f07ae0ee2217c08f10690fd6a2f8c8b002a521c2b78b9f0b061d8a0e7cd85039d0e8e1488b0c8367092c01283ef00ca4aa20d0cd0d15d617745d940cf88323d0a032c1b30872) (ReplayFast.packedGroup 6 0x15ec05980170af903b602f823e81672b7c2bd8343002e2b6a04ed433028600f4455408f828615da041c42d03c501864b48728806b00d461b8aad09ee308201acd8118fa309a017c6b3006a1bdc36a86d10152005432c80bb0e4a1d5c329841b046e018401e816511e6486c30380170dce05fc36c802f24c9018600a8659006a02ec329841b0682164c37b8e610a0212ac05484470a9651dc8874055972a2cc201ac659002a194c20d86aa805f12ac01e8d2720e601ec02a80d50b722d1a005c90917ad0016191889e8007000c1f080048007000c002802f0d5e0fac00583f51b39002e001831c800b000c0028d9f010601841298d18800b0014041806700c2002c36f8d6e8017002c12980828017057c1ef808f0106018401a85150a22144c6968d231a520f6c005847719ca010c60889a9183a307c1e384250991023e002808300c2023c69682551a1d023e0418067000a24640fc400582be00146e084151b8d0016017816702be1acc04183db011e02740058cfd08ee001204ec08300c2094c691408f87be00d401785150a2612440918c13095a004c010843b00ca02ca041c08302de023a041c003006a020c64680091abd020e041808f800632640af86228107020c0308003011e094468c408f801200d2041c003006a367c0048cac80c300bc6998034801711f4a378888801303d44b74005805e144428988890fda207c231846901fe33ac65d83210011000e017800507a6000c041856f0d5e01841eb800b0c4603cc01a400b805e18cc29585b30dee1be425680150015020e0028411000a020c1ea883e8107000c0028083011e0f541eb8cac811f009401780610c661abc5cf803519e202dc44984728107082401a4003800a000c01a83d7194600f407a8dbb081e255c6d2407f87da17ea002c003000a01fc4748da480ff000c0028035011601fc83c8ca280ff000c002803512fe348c129824f1b723a146b3404f8d5e16ba005c54306e5001601a80f3005e0014005804f25061454288850f00fe0fac82d88eb05ae30b421c8c1480ff002c6c6404f806a00bc35986af1ade425c36f400b800a00bc3198597001601fc333804f0d661b7c6878253191901fe041802f011e01fc63f830904a23232047c0830caa1d9c3f680351112094c0478ce5090634a40888d1f081e34c2047c253010600d424a81e0810719543b387ed0abe00bc242830b001621b403f83af010609546764083806a09542418d6b0222358c2078d7080ff00d463d840d090632a40888c9d081e32c2005c0350b2e0fb4005404fa1c600d2002c07f0caa0014027407f805e15bc01a8dc7107e10540888dc0809f00bc2b9853d0c6600d432a87670fda01fc6988ca1010636c4045909d215a013c260842909060cac68080f7035246ea041c0350106352c044825320f232c203fc40f082a35fc027c02f0ae614f401a8111213a42b469484c108521b9c1298622801720ec1254009849a33a2001c00308ee11f4229800908d220843fc809c80130ec401a800907ae002c0278ceb19fa085403f804504a6339203fc52b07ae0ec401a807f01da048404784a30b650486288850f094630b2076c035231222ea047c5f5035a24a4406808b029101fe29580350a22144c287808f188a317c21a843718c2340445d85d30116318c82880b2809f00d401785150a22144c02184951aa60854824810b25d20b446c292031136310a005c035001612540178dc11aa615bc1f8400b805e14442878cff19d633f41f580610ade1abc10a852b0b661bdc37c820d011e30b42fa86888013002c1d880350a1e02743b388590012157c1ea857902ca33f407a83ed0a5621440b7808f0c0233b43cd8d851296169a005c03518f612546544009805e0024115800b18f63224656856f118d002e01a816519fa0fb42fd88ba801300bc00480ed0ade4bcc67488c71a6d0026656807f1905000e00187ed0ece207ca36809c800700bc28a85110a26013ca36846908c611840058003001214dc29985350c3e0ebc1df83d307aa0f5c3fd880b07f6048463d8c89195a0c0ca8a4121806a059467b85fb03b1013e41087f9009e027632a83cb005e027407692f302ca33a2076c16519fd02761e583b9190601fc65683d501d901fe03f802e809f20843fc83cb077200bc206804f195a320c03fc56f07d61abc892404f881a20843fc83cb006a0fb4027883b1a7d013e1f683cb006a20ec6a1840f082a34ec2fd804e806b00d42958480809f00bc1dc83cb19524bcc69e4035809e00d4288850f0629013e288850f189a00d60908035014a1064240807f0a1e00940fd8d01096e523452c4035829e14542878ab5006a281c21b81f4806b0484287814f0832145455a88df0a262b04240807f006a037404e840b08a207ec1e983c1096e34046dd8da1291a18dc1f4804f1b8e0fbc658440b829e143c28a8ab5086a07d21b9c49306e107d655683a91571053e03f81b9029e07d41b984ff081510461ea8dc6881701fc090802f0a1e104420c8db11a02109425b8da1291a30841ea80611b8d0dce288850f185a0ea462641f5829e01fc090802f0a22144c28781f518be10640fd8d01084e140c37b86f9189a0dc4249948c83eb07ec27f814f086a0f4c2688121084a12dc20c807f005e190438b87130e1a143c6808da1291a0fa4629860918ad)) (q (ReplayFast.packedGroup 6 0x37a4212844680c3068c03041a58346088475341a385d6091a0a3c63511e104c612389811f6104be00d866482531d5485240f7804a113206bc129025e05540b380d711f609a423040d782aa07cc094812f01ae078c134816708c1035e0b3812f03e600543318147079242ac38e80d7046641b206bc0d70262051ca47866502ce0694a279213207203dc78981fa828f069406b81670262019407b80b3028e3f0a07bc1850346069406b816702aa04c4a278129025e01947cc80f70a9a531419584e10785035e0b381550262513c094812f004a005446d82ab056a09a42d685f307de1d4443580190e06481c06a80d7081619fc02b8cdc88c30f2415541f183e207bc52343cd864e09546ea43278152011405a80851cc223349828221005a406c84b82ab0cfe14ec4a08211047d0a7e3a68c0e84f315c403e889483eb0f3414f41dd8e3a07d20eac1d5064d054e2e08278811b162c0a94073811a01ca0e5c1d7039502be0ee80ae87ab02a41ea433587d60cd2124c1d70491113ea4484e2853f0a7c221437991ee20e215cc5c105710cc60a18330869722441a5421184223d4a178c02511b1072e0e58378815f073405742e585ca0bc4763443b83ce483a171c93d106e0b8c174442b91e20c421c0c42b070110de1da8a1d01562822215c3b50156283220dc5d309e636b48c04411917e485c0e288b9108510368b5925288170a5c13b86d106e10fd65da870287e32ed49c243efa44e02a400d848887d302a467784890036489a140cdd51bf60a0471d4123856a1d5490393f30372181c09182a087cb27946a88d4087c307a40f689fe81f703ec03d43d78be617bc2f88d1b274d0f562f985f126ad0f4658780a914210cf65d88227044201f419e43cba6ca174c6b0418b83164c521e4c02511c90f1e83285c910190f0e7fe8f4905023a82176c2471f4e0bb41718f32877f009486b879b08a109be02c826e8243206c09043b982864c021dac0a507c90e1630590cd1ee90e0e01290ec87032b94077437b93ae153c550437389f252e445a87bc866f07b4062870b23710cd62e785b4865f00546f792ad168d045608a9370865b0b547da82d8800b0b7c002895a86570b7c4514309a02a0c2218ec38507020e0c5db43158ed608fa184ca47068628e207cceef062a378c07c8eed04a63b2418484191cae022c2078ee6861310644608e5681f30c2420c8e5701f2119218ac41901e6395a184ceeb082a3bba17cc1f723d10b5e16b87991bad0b5e00a85f885a3035438142c38dee1be41b84271a336300a11bc73d046e21e417c8697111a1c5498542378e7a218c44592448353029446540d1814a031446540bb8e360dea04fcb3523362c3a03ac5f7219d0186647840f1fe100be7678dd0801302a405b8065095602ec110802f0152002498e86a90d761acc05b88cd0eae005422388250a9602d402180610e0a10c404f86070b2a01d428140618d521d5c3b2827908521942017c0a901e623341a090290c36018401780bb296e02a40798341119a005c11f40bb8c3602a405b8065095602a400a8361198201843508009016e0d7c15580bb04e61974699875719e22334223854b0e0a031c11b8769046a231205dc01519820d04068907880c302a4466875700c203cc1a04083888e41cc032921a80171d1c465400987be02a40048109001606a40d18167068246a486484990105002e3958009815233c4161822105860b441ef8fb70eae09c400482d706120dc49fc86b30676005411091a90b2638fc95386eb263a127c05d87bf0a06227c005430987be00244b1834085af1d5c13885a9257a1aec3f5927326460d0483b83d08587186c1ef875705a209c416183610d7a041c3bb42d181522332166c61506e10b0e2e083b484e31c94340847a84df014c218423786e21efc3b4421598161a72086c043021908360f993ce83f70b0c577415d893610b40ae41e1888e17d428241bb9cee0aba0a7c721215d01ce14a8270803718d400d865f00e60b6c0bf92e919e24aaa039c1832416006c32f853d03e6453c4988de6803703540a78d4f1eee353447d80d50c6a06ec3a8814f03c2199c10a841b0dee0dc49788d4f03ea006c16e8073139d07e61f685de80e7236c7bb850105560a8413781f900520d0403985de83f335349df80770bbd006e009801b091507d61968591047e006c30b41e1a3fa4ba40dc414f829e18d410a81bb08361d4406a86f7035a4bc4333837103c20cbc166832d0f8216ac1a08053007a00a20f0c1ad034e1d442848341007a4c1481041d98f0251320a7c0d50c6a199c31a82fd029d06ee06a92f11c55054e21583c88293005420d41278512049c22740d581a61d3c32986590cb6052446d815301aa06e46a686f71eee005401281f3255622943b781810d4206ec19a85c302bf1ac433f40d582a6052400a86530cb21d3c3508025025e035437b8371089e39ea06ac1f311b600543a7870111c626bc0db86d113d20354155415182a20aaa0a9c14911b603e401782b4829307040f986a3002a194c32c874f02a619f4155841b09b20dc41e186f7037248d406a814882a700bc33e414f826207cc903910d0c0e47a488785ab11e200f42668057066d05260a985ac824747f411b400380062152090c00310ad03fe001885281ef07cc46e85ea81eb11bc936846c8167) (ReplayFast.packedGroup 6 0x1b4c11d86f713e606e455b8f1e842b227c101879d15c6283456d8ae9102e07bc9928aee832b45541c588c30daa03bc28582ad0cca062c47a819483f7190c28e827483e32c241a78b2683b70e6c191413781ae04da0dec1bd0d4d070e2788410837f0d3c62a41bd85aa0f5445b41b58b8e2f3a0bec33124c90516251847081bb3734128824f1bb50336016837f001e403204fc6c70b7d027601282b5013e03bc0668b2d291e2cec33980251436019459a81ef01ae2c9406e8b3d013a499c88680f103720cec880818125fd027e5928025143603345968193076a05f459a809f028a2cf404e888f04822ccc4588b0282fb2c9425383a9163105160128a1b03ce2c940668b3509d6148c4228879013e07f48ad8aeb2a920e84a478bd30676051459d417b89f222d209dc06700e90456aa78f74819b03342508b34819b2c9409d80ef019a44f458740cd822a03340128a1b0946552458c829115f10516325869882772c9406685fd01bb456c0e088db15d62cec19d83570e0e4b0a066cb3d019a13a459240cd967a03740778025019a286a06ec025143607bc06e833b21362c3c1b1835716762be49928b2481bb035c0128a1b03de05148808b25094a128c033934f16762c6403a88470132052c07380bd11f62c0c326829101ba2be208ac4a51675037606e8aeb022a2cd4a4a82b4822b2bac5928d4d1eee07cc1678017126223ec59d8185022a2c0c599907b165a128c6c28b19076224b204ecb3d0a3e1434957809d291e2cea04ec0d703de03740fb813b15d60d74955809d15f20d1c992413b81ae07dc4db864d15f22c0c1ab809d0c5d048e12a824d063d047e17482e305de0b92086d23107c903c606b88a681bf07dc0c280d70369033639f89b524410286012810c80e742ec3bb406d89f22d9499b401da1be0072028cdcf0d4900ce1ef842d089500766ec84191c99000e1a9836106ba0cec0328025000609a400e8033143228740788a0e8067466459b8a6f15ed00765088af107462c42001c35306c20d7419d80d700ca07cc012800323d2134400e8033148a28d452385a50de221fc42495408067007406b81f3000647a42689155013200941a9836106ba01940198051177e19d403785a50676038c3bf8879132608541f48c0680a301bc03a4033981201bc0f885f70a45007606b81f3000647a426891550132060c1a9836106ba0cec032802521360074019806f00a202f47c9874118e2050490540518006060c328403383da035c0f991e909a2426c8aa80990306019465a87e70f0600cc037830501be19cc05e855317a100ce0f68cb50fc621e43e8874709fa190418882b725ce071c465401d94c228dc3a385a5003a21d444087cf0fd226941cb8a63037e4d2487e400386a60cec032802504e2000c3a38033072a1f8c43c9199146e169400e4033800609c41a9833b00ca00cc33a8304806707b465a87df0fae1f9c3c187e30f5a46645dc85a500de0c1437a825b01c61c3c8d2400384e20d4c1ae833b004a000c019806f146900ce012806501ae19d40378a45147616946d4806d0e8a4cbc9898a21037e06f443f887510ee21243e787d70f72148409d831f25ce13441158245058200cc52484d70d8e4db41b6809904c21764143403381ae009409187510aa2273490386070372033433f400384e20d4c016835d0676035c03281f3004a07ec5228bbf0b4a19d400182590f621eac3d787830f9e21f4071831b0d36085404c82b70c824f24019400384e20d74032835303f62efc2d28bdb004a291419d80d703e608ac00182bf027605f433f81db0385000e03281fb06ba0d4c5df8997004a2914001805100e608c419d82710b4a02840bd82df01ae064c10d85bb0f421e3408f8246843727a432841c387a6070a0edc8f10a9a1522028c06503f60d741a98bbf045a2d2c13885a517b6009452283d30676035c0f9861f0582014447881c383b605bc70f405181b20142001c06503f60d741a98bbf045a2d2c115833b004a291413885a5014205ec5ed80d71b9e19fc001805180a22fea050c0a10436038c692825a82fb1f4c3c1817c82f7169410e825b0f5e21f42b4869a80a30b04364805102f605f607180991eed05ee3bd87d706d501460e181bd25ce34bc859400380ca07ec1ae822b06a62efc1168b4b1b9e2fec13886750b4a2f6c18e833b00a205ec0be822f18021b2c2f488931816000a028c06506ba07ec1a98bbf17b60094115867f03ae09c42d28675148a00b419d80d703e601444c993130d36085460387390c8215440d886ed0622026e67882dc80a321fc44088790fba1e0c3d983dd01c6096c04d80510d960baa0fdc27106a60d7419d80250e8a0a7c51d8a350b4a19d46d49313265e288443f8875110206fc42487dd0f9e1ecc973831f2a820f7409d825b058208ac11884d10ada00ec1d88e77147e0ecc520814503f619fc06b860683f70f4c1b082df03e6064c46e82771a72517c3c3811f03f50a7e053807484e30d841ae8065004a0cac523806f04e2234c523427180ca30240128a4703e2052c42392510a460a7c449827109a62ffa195c33b065601bc8cc8a6086570cec8cc8a6103da0e4c3f3878311a50bae3bf87db22f2038a09dc2bf02764b9a134c5a501c107ee0b780d7135626641e9806503f6111c212840f1e0507ee1e983db081e)))) (q (q (q (ReplayFast.packedGroup 6 0x20c0b28065153e2fb43c485b309ea278208cc0a9147a019454f80a508722fac1678aed0efa1e44250875d03fe050c2b1811902561cac5f683410b664c4427a83d7033205cc26542d5815228f45f981ef133a2fdc16a8529108e052c4218791108a20b45f78bc902d20b5c54f892500ce01d40538b0485af19cc0f780a509de3dd40728255038a071c7968199091a040c23f83f685ab2f240b4833b26aa2f645f9899d015228f45f684e705aa2a7c492806720aa2c1216ad187160906760ce8c2485a746a41e7858f20d90b461a78a52859f079c0f68a9e841b019406b820c80b30f9c1b8849700b10b06167843512120a64160904b0ca10b3e484852b05320b3c4c682d11026194439289f1255d0b460b782d0859f242430e82990a560b3c38285b285a30d6c1b089791d9d0b3e4848593263630143e0819a858305bc767802d04420eda121c2431c25025e15c8096857f00c41d7429f89d201aa143c4b908e506361858664811302240c642798ace087a0c6ce29055606341ce837084eb0c841cd839d10b509c673c84191ef103f607e852d08a1037606e8dd284d3523c47542618ad6141a12dcf251c4509660d7830c8493033c73442418ba613b4a5942318e8a1a5c88f915c83832c2c58840d18bca03420cecc3517ee44f45584177a40e1362068c7430c1d02d63e08702815f0d44215406b80d62e7406880af1576009452d809d016a08641b98c5a81a303440128a5b015e2aec5fe806b173a0d240f38f67072503460128a5b00de308c25380af1576314c2778bfd18a601ac7228b9c80d702bc55d802514b605dc62c80d118b61cec1208675068e0924625813d033a2ff48d687e30fce08c43e888790f2e475c59280a303824fc40cf806b0246431c34b419da81203440ce8c5a849309040bb8c59004a296c2508c530522128c6114241979a090403c8be501a2316c0578abb004a296ca0491c118a509065e6817718b2034462d873b015e2aec5fe823104824fc416988b317c909060578abb004a029452d4231815e13e455d40d182ee456c5fe8c59015e2aec1a780d11522314a068c34f0e8e02bc55d802514b608c4611843301a23102118c0af15760d3c53687e70f06009452d822f80de3dd20bbc4a918a602bc55d84ef291e44c45fe40b5815e2aec0128177016e02d20e0c02514b62ff442587e70f0602bc55d81e70cd60714117419d815e2aec04e802514b6070c62940af80ca314c057919b17f905de268809d004a296c05181e702ee314c0ce81c501ca052ca4788470a4a31620cec02514b602740518d8282ef13440128a5b014a13ec6278177004a296c0f3819d0f2a052c69a80e3018a3104219806f184502d68ad8b9d038202d462941c1804a296c05284ef1d4102be0578b24816b009452d8065094e12a455d8c2303223164037834d1eea1dfc3d6825b04322c92057c0af0a02314c3aa90a5189e13540128a5b0a02314c0f788db067607041ab8c59179a1d14148915d20aa308c42284a30fa2312c999824d249d02be0578b9d004a296c0538c5b247251143de884900ca314c0f78a42815f456c0128a5b014e48e475281f7004a08c448d8045212e00b43d280b50a7e36fc86b910d015e022c38d832f0a0508c601281f7048248e41188f4c84834bfc0ac85aa84630094466923918b608c40328c5284630d7c62c873b004a296c2769055049e0914129835d124a3de4a2e8fdc845f0294036422d81ae4402113c0d71149028606b80a080b3016423d421b832a0aaa06ac0d521da0b4206ac0d50e0607cc30d80d50e9e4a8c28084470436089c30a8009045a164c1248fce845b1514306842d0382035c2a4867e844f089c0e082aa844f1d3c280822701aa4a8c26c81f3088e18541168017192a3d54406422d81b239dc267932303c5089e06a87988437035416b4215832a435a0d2c1d723cd06560b38061834a086c032835d032a416403082a50ebe0d5c1b181fd02de356c414804b0429086e1b18061095a05bc1b1835706ba01840d2819520b20a943af81fd10e220a410ad18f27f1069610d81fd06ba1d7c1ab819520b200941b18061042a069444f82a510b605bca6b93f88437056c030816f04360d740ca905906ae0d8c15281fd1f3239b413a945f27f1086e0ca81fd004a056c3d24215804a019405b816f042a089c1ae819520b20d5c81b421586ba065482c8061054a1d7c1ab836303fa009410a821b113e216c9fc822780c208761b194d68437080c57083550d6a169470590f71c710856032835d032a416403082a50ebe0d5c1b181fd004a254c2bf81d729ae1854002820315c20d541c085a51cf906560b78194834b24d41014195854a0d5c030875f06ba0d8c012819519f2417c19e81a483f752c475341a58026088c29f82d904f2003c11c81fb034a062c0d1881708e608542c08b26842b192c58a94170b4a3dba0d2c837034a106480241fb84062b841aa86b50b4a383a0cac2a506ae01841b194d7001e08e49fc4061804a018405b82a5119a10d46f5815b0ca21f0c039406182ce05bc1e982a50ebe0d741ab861b0c2a10d40ca822320b233e4113853d0a7e004400984a321f6101c4a4833d0b022b8ca0b80611b79065621a86150c3605bc21f82a50ebe0d741ab836303fa0cec01284a302b607ec7cc8195037a08543a5882911ae) (ReplayFast.packedGroup 6 0x6640ae415f9c0e4f4c8f0415d97e622145f6408f811e30b461084dd186d05460ae84a902a105760a8948f02a20a7c5fa415182ba2abc0a881a917e905460a890d700d630e40ae8aaf1866057c0b58b8722b630ec32388ff17c601e40be416b98720d340afc15102be509461d415f82a2435c61c806b0c8e05745578c3303d6499c9b188ff264a19b45c38be305962f1a0aecc3902a201ac012806501ae07cc5288c33279e07bc0b5815d11b6057c61d9325178d05760ae8c3282d730e40b5817d868e2f1a0b5c15101ae07cc03293cf02bf01940a885df082e009458c81e110763e620a8c15106760d741b08bf502be06a4557415f80d601942208c3282a305445578b87067601ac012806503e6294461981ef02be523c1ab8c39178e192c992867518761a6443f94af10921dd4617415f82a22abc0328c3306760576035844117e905465c3806b023a059c123414f867602f606b910e81370d44362408f86723e5203fd001083201de7518025029e3f1403b9479048e40042b28415058a3fec7a5811100fe26347fa8e39013611f415f87f110ba02f480182f3011e177477d40bd804a053c7e2807728f2091c80084151ff604447fa847d131a026c03f852b011612ec1628f4b017a391c33887f512760b7c31a8b8f27f1053e8008419082a20fc7518ffb011623047a5807f19c504261e994e108a9040e0b2833b19ba246c81d40e980be03a2044c293093a022205ec025260a010c12380bd016e064c2b68217020e1acc22a81091fea040c23e89b905be37e400d8d5a8213009405b81ad034e33c43198111050e53dc8a784ff0a7a113a05ece39049e3f12047c08f0c323d2a047c08f1d45026e1e985fb08a9023e4bf8077907e4002020c1f301ae01040c1851b07da349c8aa40418f36010430d824a8083020c1f68447015201dc41d8ee909a2105c2f8807b0072035c020861d0bb60bb45944077813601dc1f681f301ae02a4224407783e6010405481b300ee05f48d9854705b612fc21a807a80ef06cc02b8041002a0a9449c80bd00ee023a05ec2a5008200e405940418212026c020901b0106053c1f680bd0bbe3ca205ec0830136406c0208109029e0fb459b8b0d0e8e02a450c806705aa51440ac80bd0186233c47d8ad920863ba44c28e76829f02a4084809b029e180480d83d10082020c8cc81f9129d053e084809b20360fb40a78cc90136020c0208f0e829f020c04d810903de010480d806701c246640a78745219e19bc4c792ef108e2c1c0a58e7701ce030c569414f8c6203848cc829115e104261f6803881370fb406d4041802a015c80d82ab053205642bb8041007a1b9c0a8808303720604054830d062e006c690401982ca05ac20b80410152368c85190750afe014c04d879b0031026e054809b0f3619fa04dc1cb062100e60af80830bbe00e200cc8971aae428c00c80530a7a263c13b867e8073186c01c809b021201047cc879b05560a5401f814f04a21b9a084c1650c3600e404d81091f321e6c0a78251095d04260b28da30f36057c05488972146014c188867f039612ba04dc09b02be020c2ef409b8152026c839921a81371e6c13d83270152042404c814f0106019c04d815d05da00241a28a2500ea080a0aec0a919e20cb204dc27b064e02a4084830d062e18d40ae8725245a026a0aec009015204241938317061a09ec04180a9003607cc01e80150d0a24bc0ac88f3095a4cc40ae838684f700f4054930484a324e40e5830c82bf015c69380a902be078602b829320e64ae20afc4171f31053e4688c7709be010482c8da3015241cc112853d04ee0594257836f0621036e30d80398f36020c3ab800901522094223869102ca05640b580db08521b9c0a7834b05723ba439286a1294e242437d878f02be3b7c0868e5d1d7a3adc01c83d882bf005c3ab80a901a643bc0af414f888e10a42128613101a078406a92ae81b700241378ed92086225c1288e6e8107435c3ae80a9087210fc29584a90942473c16c80db0be61e24041907313a63ba498881d70332419420382e328be01046cb827b075207c206dc4390152053c02980db1bd610bc988414f88721d7486b80a90dce0b8c007803d262241944a3814f0cfd0b8e373843902b2019429890d701520054443931120ca380c02b867e85b302a403d42d5961a286441e8b1e811f0a6404742d185be062a14fc02518660b4455780d518760a7c89842d1986644c4275806a8353009452893a918720d3c16881c503510b460128a5100d613d44cd809c85930294576411b83aa02440f1409f86c6435a01ac353288607b419d8cb50fc221bc3f188790f920c644d88b85006a43ac379809f0a821b0c360855b0b3614e43e2811b04322c5a08dc2f705ea046c164403586a62e143a3833b09a200d416880d703e606149b68931013202f446542d185a2308426e8c2c85a3192444292d1183d06762fe8199833206741a78065233630d20cec19905a212841a7819c85a312b40cc8bc902d2019421c82d505a2158c39585b3003a535c12a8eb885ab0d3c55842d181520b440338f750efa1e44052833b0872020c0a1864500f641cc3ae87890b6605949889065080a278c16a84f5069e309216aceb71cba35ec23e8bde83332f240a1816901520cec51e82d500ca10e43ae8a9f014a128408c807b0c8a)) (q (ReplayFast.packedGroup 6 0xec162803b000e00546fd93f900020b7c050824705e60b9c71e8e1d0d5a1a8c31a83210d16009c3344059804a114486b82b48077002410085fc800f0fac0034037815a3752003ce3b0c36009420a88511c6d00060128dfb19ba4fe471d8007000200dc14482931c2a38ec4398dd500fe158401d8d77081e1e9c71984150fe651e40848e37075e091c23e81111c6900de71d8025093a00dc6ea84131c660abc30e861502a60aac1cd809a806f009401b835d056500de24e8e3b0c3a18541b88415081e38dc5e08e32800f0a0404489f88003000403f8dfb27f233840128007055e4fe46fd807f19c23374000821b000f38ec0128289052638544398dd5013a00241528203141a2b7c8cf8cd48003337471d807f1bf615849fc80250c0216642d080590fca385403b86a505120a6c003820300f6020401b8000810338ec30286030ac2324407f86bf0dc238f4310800080f700943bd80e3141900de31486271c3a045c71a400799ba01fc67093f91bf6158430085a31c76180c30285990b421a94144802500b238543f28007006e00062de8207109e1e843d187b7000209e201bc07b006e387203dc2fb05fa091c30c8e3c806f18943598e3c800f0a240128e3b0c02016403b8dd51c2a32441ae800706320c8470e807b006e18ac31480fe806f44e47199479048e00dc0808263043d01ee012877b0fbe038c9698a46800f38ec2de820719224134718807b0f461ed43b3884f04ce0994433800701021b241de83bb0cee0484210407b9c7609e401b82f1048d01661498059093a0acc101839b0eb60d64362858d012101de70a82af051221ca02cc293093a0acc1a8839b073a0a742c6811a8027004c02c87510e0600ac2958f191a1501660b2831707da0062009c55100da1d44054865f009e0aac009807701060fb40b284ad02b200e403d830d01561bdc16180590d1a33246b4863081571d4400a8ce702ee1b3c4ca8333157e3d8203bc013009e3372009c751009e01b401590c11b4649f41a0800f00261b9437b81b900ee03bc6648e8c80ef0d04139806d005602a463b8309152a028c03b40138cae02a400a804f1b460d04139927d0026430403682ab0c8200ac11a94e306ee43ec26c81770cda14ac81388a503ca038463b8077015610da03bc3cd00ed02ae1da80ab069e2802070c06d020e038465b81c11619041e036802b015207c477e8e9e81d31d4421a840280573984015803582ae0102015c035032a00ac0d38327006a0aac065861b27f1032e14c8650806b00ac0548cf1119a0c9c3a890a50a02069c0d781ad07de134446d82ab0be60d0433c80e90c36002401a81f9204e1b9449c812513d900d607c8b9527ce11f4a81881904a6389a015cce702ee1b4c84e8776803f06541b24017804a007c00b8439042a28f45f5802b06a6020c08c402b842a05ac0328a9f014a2bb43be879116e22fb427a811d033d005e015833b002e1e6c0cc402b803e041c0128a3d02d62fcc01a81f9002e0d4c5fb8b7100562fbc6ac864b17d900ae00f8107160a00d40fc835316e2005c0ae8bd917ee26740128a3d02d62fcc0bd86b9030a2fc4366802b02be2fe2015c01f030a2fc4366818102fe05cc34681f906a62dc410c8025147a05ac4c38751071a185447784c304560ccc06585590056029c26a9055117a457425a8069017e211442083f90f5a1f5c12b836b0b360af415d877082f70aac06c844682bb0fbc0ae4107806a06540fc4035806a01b60ca879a806b007c0128bf3153e0dec01a814b108e007c9a88bec806b007c54f802517e628f4052899f038a005c4ce93d0803f007c036833b004a0d6c1a98035020e280c5298a2903d212845258a4d0c964f1a083c035087201b41ad801f067607b408384a103961d1c1d681b2820f07b401a843900da0d4c1ad801f067600941c987e70f0606cc3a381a9020e128443d81e0820f05ec543403580da0d6c8cd8353170a30848cd801f004a293c61a806d06762ab453687e70f060a443f187c90c96047417b82530e69007e036833b233600941ad835300ca035c61a8b85149e07b465a87e70fbe200c3eb824b0be200d461b875107de186c5f08c21003e30ac34683710da630b426d909324521c2415b83f308a64d4c0e7868f0582041c0b78cf9194900d6032835b186a009452786e3006a3082125c065088d01b60fc839104961a440cc874704f6466c01291bf050e0adc0f68cb50fbe1f5c1288aad00da305c06288af162d01b60f685f1014a232c0e2806d186e1d443f7837117c21afc204425188720942148cf751559092e0fc919b0722005c0cc824b18690a1e0fc824b149d09ee0fc86830d1a09ec21c84ac83f3050c0fc427b8d0609461c88199088e092e0418f270e56085e2958ee883f3010411641a9835229520e5c06503da0e440cc83970fce1e0c0d981cb03c3304c1648aa8839707b41cb87e728b2190437f8489154e200c3c181cb154a2aac8e38a9a839707b416480a527e22f720d9cab1059230620d4c1a903660cec1a4834301b62e2c5e584a9124a04348988c36836707b41cb87e70f0606cc21c806518360b2455941a983520e440cc80650367466461b41a9956606a427a8c26835307b41c88199072e1f9c45a8ab2832715842ad8f4c82fb454c4f8416b83de0b3c0328bf282bb2fe45fb80a9147a) (ReplayFast.packedGroup 6 0x39a474b8105002e18741298ee90002060425d86b0820b264477440fda9da186c470853d1d32105474a80fd020905de4bd8fdc82d3253400041638d4a01b4155413b87da0062086c14300c205c200ec01d04aa3ba2063c10d0a1a058a02fc05f018d0416837880d011b526c0f1406182ce00ce2548077006601840bb821680c305942508033068246a409d810503fe4c446fe945f0b1246bca7589031bed00ce09d84a900ee00cc2958ee921ae05a2019c077095204ec0b2803303c20232019c0610276041429784a9094207fc03282d300650236030813b095205940ff806521ae18e4046804711d63442046c55701b21ba2030c52b00ee04ec08284a90942023403041e1887a37f2046d2730a320dd2030c07709520594a6b8dfc80670f3c04680331052235403041dd848a09c4a76814984a64ed209dc52b0952535c0a484a9027650240ce4177842a06620a4c07702ca37f403b84a10a324c4209dc0771dd104e62218509125624c2097c16f010502d62f0954a8133026409d841f03ba03da04ccb7501322a140ee8b7d016a04bc5c0866509ee18ec2e99280825f04ec20f81dd039204e205ac13b083e077405a8b81024e1bfc09c40b5825e026454281e7027607745be80a5016904ee5b9813b03d610cc0ee8b7d16f607840bb8b410bce1f540a4417782ee02645424177804a2dec0ee8b7d025e2e0490b84f1108620442e980a5083a0fcc0bb870483d704bc04c8a8503ce2dc40128b8103ba2df42e99172827707ac09d8b73045e128c5bb422f81322a14101843307a607745be812f16f65134423814b10861e44422882d05ad08ae2d0822e82772dcc0978099150a079c0f5820303ba2df4115813b045f3f5c9a2871507fd08ae0ee85a116f90266032809883bb094404c8a8516f607745c0873f04562dc4117921683bb09445bd8099150a097c5b881dd0455097e5bd812f004a080c867822f908e052c117812e84a310fc0f5422b8a3e0264542812f086a2dcc05284ef018a22f20f5cb7107522dd209dc43316f504e60978b7d16f22dcc19f881510be04e43438b80827304bc5bc8b7d16e60cfc40a88411b962dec40e87850a02025c54240b5818a3dc204ccb7b03d62dc40f0812f0956128c1018b7716ea1d143398529108a210442388791066052c09c833b02b64e0491e8b810c82026428b813b09a62de204cc09922de02d209dc0d703e6145c8aa8b66827307ac5b8813907da089a09cc09903d62dc4255820316f604bc09d8b7b03d62dc425582030e8a078429488470296210c4088845105a2dd4273809909462ddc33980d703e604bc0b8943302722d6c246848f074a114c1d88adf16f24794929905116822dcc7808b8083d704bc0378b7b03ba07840978529108e052c071812f014e2b7a0bbc12f014a07ac5b883b116f62df409781e104562dcc1e08b7702ee321a115c40d084505de3398ba9038e05da0f5cb7d0b462dec0978b7d07621d240f0806f100107763a2873f040605265c080258956049c3a784a9004a342a093c4a904be00ac81e948f0ca619640ee8149024d077637b86aa83ab0e3c9fc409783ce0b22031c5c1012d00ee031803a839b1cb40ee41bd839a07520bec0d72555034e813834080c30b7c4e5401f81ae08aa001c01f09a2035c030833b00ca07cc001835b01a61d5c1b08025037a00249558f77030a186c0b786b3094a17fc01786150dae436c111402f913e00ba001c065003e035c0308003034e111c15580d90ca1000e0be800301ae01940168353003e1344030833b0c363da40b7903682fb035c030919302fa019422381eb003e10b43e041eb82fa019422384250335069603f83db000105f606b806106ca019422385f1003e035c0f592ab1eee069421885c502fa4aba0f5c14300ca111c00f80d700c21f0406c82aa803f035c0dc802b00ca007a047c61d0599007e30d801f000600b4078818502de023c652401f82de035c0dc807f00020f6c004801e8227439408941d983d6079c08b417783b2267a044c17713ae02241284127824e1ba2044c1ed0111035636d86e4803f005c00f4025804a0352019c0250065005600a837684c7005478e425b804a0f8212bc025086d0946012837a849700941c041bb804a06ea00dc0250035090e0128f38846b009470b422b802a2d72063c015018d087e012867e83e3009439141e9804a20aa0f0c0251fa1073e00a85948397005444d41c1804a3d720d9c0251db906be0128efe835300945024181804a41ca075c01501d505fe00a894482f700544f540b1804a02c20bbc0250a9d05ae01293d882bf0094678415d804a2d1a0acc0251455055e0128a32825f0094513412d804a28a2092c025145900a600a80288243009450b411b804a287a08cc0251419045e0128a18822300945084107804a2872080c025141d03fe0128a0a81c3009450a40b7804a2982056c025142502ae0128a5e81530094517409b804a294a04ac02513fd02460128a66811300945034081804a299203dc02514c5016603f8255000100ee8a490c9078a04b201bcdf3009e00dc71782431c0900de7bd825a804f025426392b4803305bc00c816f00b1001e16f8bb4800300dc01d8dfb004e009400082df016e001c03bc02501ae02da003c24705e60b9c71e812f1c3900060038001007738ec4bf82a2804f))) (q (q (ReplayFast.packedGroup 6 0x435c0b3816f07ea1c0c0e48829051a0c549fc403f8b420a9a010c021014600fa074d01901cf0074073801501d1039e3aa8799270a039c0a9817c81d3481c9f981290eaa07dc4548153036d039e3aa81290f320532070c02d12f1037606d85d50005036e00e80d5800603541b18c3d0b42087403f40d5819e435c61b40d38ec236fa067c51f0015026e2d0809a8007000c0a840cb800609a2035c00300d502be0018c72813b000c04e40ab8006172a054c0030341028600181d08127000c33e4091800607a2047c00324710236001820e8113000c0c8408380062682040c0031bc101d600185b080e7000c547406d80062d8a02fc00316d901760018b9280af000c630405580062b1a029c00318cd014600180aa809b000c054404180062eaa01fc003010100e60018bb2806b000c5f34033800631b2010c003159900660018c6e802b14ac00185fd000603dc2148425002a006437c9425073600841918a3100a1008600182fd037628c4894401580061be437b87210042005400c85850586049c019801b0706140407b8401006a00e4186832913a100e6a6c81ab00bd00d6001802d1b7e17f2019c0210df21bdc39080150a56000c1fe80f680431be409386f722a641bc00e942503fa07d200ec0030bf90066001842727b613ec07b4017967e2b3c0484013a9e21d541ab86a68017000c3bc400981ee000e004819b0c36002c001843500320d04084806d001610d421c80391662002c21a8439000600640048199044e0094286801c8007002c21c84350072005c58b80130006276a00bc00b086a186c21280190012271c0058435087200e419d801680270cec0094017832a000c1da81ae802706547b4400b802600d401c8009002e10fc0ca800b0066134427780ef21762772005c3610676045c58f8b37161a0314010800a80670d8419d909b160e044458880c50e8a22f4010c3b5217605f200bc013006a00e41f98017015a038401080ff03a60d4c0804017807200cc00b8b128067008410d8012804300640099065001217cc01084070a8a171402e88051bf900862f9801920ca00240088021123e186c8648dfc802f111c01c83f3002e2bcc0e98ad502d62c1419b80650711004e019804d0026186c1a083d7087e00d4832801d0c3a536c8258139007e058402080c6809b0fb40194041861a43cc0e680e88067111c25480190682432422390d70eba186c004810d03fe00cc88985091bfa0674026403580a6010422390d7007202cc0208053002600d2020c3ed008200e403680b2808312ac009803900a6010430d80550cda000421f800901de076406e824304ae1d14294884510f21a74129824880ab014c004808f009b536c77440418c36014c02680410681013601c801300a6010400480dd009a0a940598001019e0774116404d80a607e4026405380a6004c30d81d480a70f5c029875f07360a9424e81bd0b82054c046405387ae004c01c805306ca1d5c02a8093088a12f426290bb0e5e12a484f846b0d6203bc34f8ca480ab032c155405385560a64194808f128e1942009c013005a2f12026c23b075608e2009c01325ee41742b8834100220f5c2c4817f0669004e00985b3001240f2009c04d00260076004801d1d71004e026861d087e2f14a6d803f0a1a0094009403f86821c8406b81f301a500e601c803f001231dc30d8059009b0fb400c403f807200247cc806d00720024026802d00fa088c82c853d0022101c21a84250852317400b8979043d00e6832843521de4ad40c78429123a194400c8340806b006400480010492186c0a440198012019c0c0801902de00d48218ee902d20f8c25d8105083205dc00b83790c3a1ac201ac06d02de020c06d803900e600d45868067162204440d98074806b01cc0b7803901b600d41a7874d0106022403380ef020e13bc08a403582de020c06d937b069201cc0448035007e0064033834f04062b2405b81c121a62fa40ba916709ea06fa01ec0c101cd00d60369075025e111c01a8053007a0d9c373403da0ea014c02b821e806b17c41374009801200f402a81811f0e00d400440738006010202ac3ed001100ee37680ae8013186c004402f81aa0a82004c02f07a600ec004802d00fe064c050824700020d4c16f93f904a62e2430e84a31e423d1c0af8788805f00ec0018c8480570004129807e8013321401d815b000610d400486510f8201ca004c02b0076059c0ad8003086a065425181e100ca05b42d580550676181c2688009250e4e9c8568f510a7a438c30e8325005d002601d800300ca00ac0b386070a06056c0ca800906ca05b42d5805503ae0f7c21a82c50c2a18740a0857501d6073c14c81f083c3019447d8d910c0e5244281405580560024332403b8012321480d8341190a0aac108803b0bda10d41a086150c3a3214193802b047e1b9429d8f5100aa24e406b8661062d0156000861b064e1d4c12981e080770d0430d861d190a0c9c02a90d7087214ac01d82ab0bda0a4c0f58199002e1b947a88d1683d70e9c13e821480ab321480d83410c36321419382ab052601540cc821503d609f210ac1f9199107ae1a082ab03d6321202ac34105560a4c30d8c85064e01541d381eb84224132086c1ff0219078641f82c7049e3f7202ed0c900ba0a8207ed043129a209c13883eb01f90416a0d82b12086) (ReplayFast.packedGroup 6 0xe6c017403b803a07f40b18299003a007c84b853f0a7634cc11080451236010c01d80870162541c18888090d6d00ee48d822102c60a6414d90970a7634cc2aa803b01d9010e0b182990536425c29d8d330442011448d85550bda25d411f803b8e6e0c42017c00500760032008c3110019003e008891d003a058c14d8299001e33e41ce8f99011632142f68977005e01743b4400f8086058c14c801d002224740268bb50ae649f4180800f284a1a14655817b047d01367cc8209190a01dc00f803903ee0c3449281468087010c00e8011123a1acc1008f988087007411a80112182017a008c04300224164016801d100e010c00e801120b200b44bf82250a7a14ec026816305321c741cf80630466043c8df4063803a0e7c076906f01ed004602181630532007409d891d001e00440238063073e01a44bc823f0622151480588ec80d30a3400e40638086011c00e805f82760a340fe80e121550136021813b044e00740fb816305360b141ce80e10652417c0a981b08087010c026405d8976037a026c91d1f31010e026808b2106010c2f68c8500824434303801d073a0e6c4bb806303c501360459083008632140d384bb035a010400e839d03e900e646d8077296a0884026401f80ee00e484b8045044214ec03c801f02ba193c05c80b1047e0df404287270542058a00fc03904420b1403c90970a76011409d81f7030636fc076871f02c609b400f4039990a0be42958039190a060c02e8650807332140c18039008236fc38d821306f901760b180d900110136332804192b60c5c00640398daa1d5437e8c850036489a018c09f0a56129c0b385af00de027c0758665001a03548e8808900fd0036018806b001a0174219804d0132027c10180390e7600c402080eb01422e3406285e5201e0194545405d801a013404c809f040600c45c1859f008203ac0378065151602841c2403980da00c600684a7007200340268099013e00c431d80eb0cca535c04080ab206100e6018800d009a026404f82030072167c31d80eb0cca010403794d71ca614ac07d81371b6500c6018800d0072010407580db1526079c12580a9241d00e60068065001a013404c809f01d600e431d866500e613dc02e84a7001a013404c809f0b5e0204816405d801a013404c90d7001a01cc075803909ee01040f3804d0132027c31d82030e7608143b0835700ba11e402f850b258e524c0c483c7283a077a02ec073014a0102026c05d009a080a02ec03100d2010400680eb014e00e40398433235a01743f38783012d029e034804103da003407580b30866029c5cb40b3806201a4020800d16de02cc2198a88816701040f680a78bca149a04ac673270101b600680eb174101a602694d7010201fa026c4a9001901060068041013e026402680eb02ae041420d81588083080c00680eb02ae013408c85d500ca0254020812d0b3e3864430886f12420562020c4a7001900c6032800d806200345714031806200340208069023240cc42687e900da0264059883080db0034020811903de00c4a4782030b42512403680fd031501a62738040807b01a401e406d80620034020822b0231019e33a83470b42264a018c09d001b0074145800d009a029c02081ef0e8a00c403981c309de00e48ae88bd20aa50944228843038e0cec1ab87d10f2201b49a386750246017c170823080631d1402681ef01ae433c42288470fa221e40a580e301ca019c0e3828d00da19d41a381230d3900362eb800d09a200c47c080f1030a1382018c0bf0c1621a4424886310f2003426887030c820094101803100821d24a24869b1fd20fb40a78094817f00942d08202806300342688041006200943818641017e020409686410406512402040bf804a080c2cf860b10c621a443c88490d364d14147833b03ca0e8404c4031818601040ab80db0126080c2cf8e24801b0104061800d02ae00943778202801b1d240f790332a9652cc05390551082210c8f787110bca178c2f088bd0fae20cc3dc8811038a02fc0608031083a0f6c2af810d021212cc1fd800d101e1dcc06881790f3d042608483fb001a1fdc3b987ed0f3e11741d7410d840e082c142410988be1fb41d7845b08b21dc2068c7b704d6094c14240c3808217549b28847109a21943f4839901323e7c1454041803a01045a2948f021901060848baf15d2034419d8041024a179c06188990c22460c42f8b6b151a42d46df818321aa1c6c5d2410d84062ba40208109175e1754068833b024a25447cf885f03fa050c3eb90ab0e3a41b48df829905260adc0f1817324aa2dac47d92c7151a13945d3410981a203f619d942481a32ba400e80410bae03441b1820300821d0c2d0835716c23e7c43188792625034607e810d01a203e40008041024a01bc5c2828d0956128c5b0820317462e6c3a185a126e621fc417847d0e3103f608680010082049404c883100de0da46438b8481a3049402080d1013220c4084836904050346020810904061d0c06b8a8d022204940fe84a3174619cc2d081550d3a21f443280d121422e445a280d90e6223549da80a501f90446092810d000201bc5c2410d87da002a084c109004a2eba084c12501ae2a34020948f16de0262082c06504b503fe323830681d714ac07540f7990a40f2075c0eb28120072075d1ff003a140401285af0a62)) (q (ReplayFast.packedGroup 6 0x4062010c21102c500364df800c8037456c006401585fe0032009c02b1e81003e0158f44800305bc00080410039000600e80010042004c162800f002a009400b82df01ae0d5c317926f176a020c0984015801e000400b801d00420b7c011401380020074010800f002a005c01280d70026020c00d8df8802b003c000801d00420b7c00a802386ae0d8c01b80c8802b00ac06e8f4c80270b7c9c28013113d003e00780010015003e00e80010042027c16f8030801335d404e400187da002467c8015001e008416f802f003a00241628f770c5e0b7c017839b06ae22dc000401580420b7c00e804700134fe401082df005e002400e800f0066227c488805b26361f0401580e91ead002601082df005e00741cd800f1a9a005401a86b30b6e0024011803a806b3ddc31782df113e0d5c45b401585be00bc0dc8033113e1acc6ad85b7002a01b2007c04519f20cec010800f0946129c25582df005e00d400081450b02012603580ef164e2c8459181d91ef9011601a93f8800304c4000824d1ed63e0a01ac02105be0114017801d006600d4023889e806b0e740b686b30cca1bdc1ab86b30096128c01a4045803a008416f8045008f0d5c4bc404580420b7c017801d0066227c359802105be00bc00e8033113e128c022403384ea0a6414d8032808b0d5c1cd863d0e962444038811327e604d418a403b80923faa010c021001900ae015888307d600ae01d802a80830d8c016403b803a05bc1f683be8073003c00b403781ae018a014c02f01f1000e06d8003002e2c6c04180ad162a00a458b4031800601fc000808d0062026a017c02f00c2002a01ac29b11ad00be1f5816502ce513c66e402d805a009c0328257005a009c03280eb07a6005c017810701de02bc21d402f87a6005c04e402d8b4a0f4ca6b807e8053191ca24401980320102013c3d3001500861ae801c803f16742e8860a803350bc026400f803a0016251802d003e07f42558021001e3e6426f839d02c60d740b38357052a0a5c0068651000a06d446b400f804207f4016801f001e0fb401a835d18ee42ac00c8155175a011c09588dd017600a40eb83df13850066016803506ba0fb40fe90ab0e362a648ad80190a3e00bc0088027028a098201ac4ab005a128c01a875529e21b54aa483f111ad00d6010802d003e0064251802f2032147c918850d116203d477481671212023c0d48eba804300b419d81fd001e0fb485580370072009c0aa803b1eb2008405d88dd008e075c0c380348077009c01780190a3e00b4a1284a311620ab400781fd21561c74836801f021612c47cc895f06de0034797813303960022013c02d03fa42ac38f871b0032147c1f68011222624cc0a2837d004e024201cc33b284a00bc942403787da013c02c403587be098a019c39d03b500b60b180690032147c0044019894e006401684ab006500b61f6802d0baa014c02283eb007500b600c8039094e00b40518163001e0fb401a83eb27f100d6007805f01962c02016c0b7004a01ea00cc0190072129c0b184a3001e0fb401a800d005a01ac028835d0c8e028c01b805f01963472016c5d500a600b4065803a80a7003c8b84035869a192401a85d50b4208da01ac06b00ae014427b811d012a028c3c9819e803300e425384a300aa01ac00c805122b6028c0f3800d04320d3408e864b05ee1f343e587970f76065c8ce819f050605d402984d104ba278c01a40558b420fac03f4039894e128c017800f07da2b042558ac9157200e419d834d068e003454b915b051a01e48908acb00ee0c0c49380fe807300bc02a85a10e864dcc43f8875105e1f3c01c805d284a2b2a02ec5d50c8e00ec0278fe080730d741ab800d152e4e848eb83a5153a0adca498ac2805f005c01c802f07da0d74113402f807201bc00b805d1f32058c14a829701ae4064031802e80bb00e400681f7176a088ca27853d0a7e018c7bb85490ede01740fd4039807200340b1801707da007c02f8077001e057c9fc804f291e01d4755403982c6005c1f6805f06ba01dc01c804080df005c07380eb00db058c80e800880d3005c0078dcf21de407202fc01712fe4074162801d21ae002200bc05f002e1a44a6b85a500fd010e1ae800c80233b840084017803a523c00b801c80430c3c81c800c802f005c44181a500bd005e0b7800f02c6005c46d802101ae018c106813b030203ec2238dcf1cee09dc337854d05ba32ac021402181a6005e86b816329ae003ca128021007637cc2238dcf0c9e005c68e4021a9ae003c09d818106f2421415880178042175400b4063803e18ba02fc0630016007404f805f01d60374a6b803a80c7002c02f801d013e03ac06e800f0276535c1bc405f801603ac06e805f0276011202fc883001e504a022c00f00fa31aa01dc00f1c2238b2007c00f007601147cc400f801e007410287610452155401d90d719f2033401681fb001a01760d1805d1f6609fc7c7405d83463a1a022c29302c5003e022859300b608f40078090808b003c004870502c500ee01d801d06ba00ec0b18299008a007414d800f00ba0d8c02f815d105208fa02fc0650121017601d83570039013618682ed001900ee00e8045007603cc01ccc8503ee01dc00f8933017a0a3401c814704b1011601d801d02c601dc00f829b053200ba021c313023e0032017c041073a) (q (ReplayFast.packedGroup 4 0x435c001c009003a002c08b809d0006001c08d88db01de0034083834d0b420aa4090400d8016001c012811a8017002400e80930016003404e8003005e0fb4251828d1cfe00a4007944d108a21e400888db01de04740244011803e0272007c01d16722c8c46d811d01dd00064418000801b0024003c01d000e0fb4001802f01261b8c00681fd004605c46a380110a7e00aa003c093013a000c01694d701062c6c000834d007e001c009400d803a000c01783ed00460a341688e7f001d000e00e80430005002674280008007007486b80390006024c2d74003803a006c00a809d0032024c001811b020e16840068101068e0f2a001c027013a51344228879001a000c2518009003f2cfc0338afc80130274120809d289a211c432801f03de052c01e88450fa220b43a485a10b32002448b8afb165e13a409e8719238619ec091845725de1ffc2e680b4803300540188df3018e00741168021006e035c09f801880630fb40674015803a006c04e8b390e7a00540498027166e2c5c2d084a316462cac32386730d2a21fc417800d15ee0d1c38c8fdf08a60634a81400d803a07f409d800d051a1c741144015803a02740498027166e2c5c2d083ed00260d1c57b81030519003609d828d002a0032017c2df005d00a616f802880570b7c1dc402385be) (ReplayFast.packedGroup 0 0xe8001000a005c000c003000e129c0004007803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29391 : (runProg 6 (evenMask 217) (s29391,get4 s29391 0) p29391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h34 h38 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R (R (R Z7730 u30 30) u94 94) u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1913,Z5743,Z1913,Z1913⟩,⟨Z2859,Z6761,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1095,(R Z5086 u86 86),Z1095,Z1095⟩,⟨(R u34 Z2153 34),Z5964,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3050 127),(R (R Z6935 u30 30) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,(R (R Z5356 u86 86) u106 106),Z1323,Z1323⟩,⟨Z2390,(R Z6163 u118 118),Z2390,Z2390⟩,⟨(R (R Z3227 u94 94) u118 118),Z7148,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4506,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5541,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6510 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R (R Z7351 u30 30) u94 94) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,(R Z7817 u118 118),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4802,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2001 u40 40),(R Z5770 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),Z6817,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z259,(R Z3946 u106 106),Z259,Z259⟩,⟨Z1181,Z5144,Z1181,Z1181⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6006,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3100 108),(R (R Z6988 u30 30) u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z482 u12 12),Z4318,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1369,(R (R Z5397 u86 86) u106 106),Z1369,Z1369⟩,⟨(R (R Z2475 u40 40) u44 44),Z6210,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z7185,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4546,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1655 u94 94),(R Z5571 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u20 Z2665 20),(R Z6595 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3467,(R Z7466 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z4853,Z969,Z969⟩,⟨(R u104 Z2074 104),(R Z5820 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z4034,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,Z5179,Z1248,Z1248⟩,⟨Z2339,Z6036,Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z7035,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4368,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,Z5420,Z1398,Z1398⟩,⟨(R u113 Z2528 113),(R Z6286 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7235,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4633,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,Z5606,Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z6691,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R Z7634 u30 30) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1031,Z4899,Z1031,Z1031⟩,⟨(R Z2104 u33 33),Z5857,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3012 u106 106),(R Z6899 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4176,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1290,(R Z5330 u86 86),Z1290,Z1290⟩,⟨(R u38 Z2356 38),(R Z6096 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,(R (R Z7096 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4456,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u76 Z1436 76),Z5517,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2545 49),Z6460,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z7288 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4692,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1850 104),Z5668,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2808 63),Z6735,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,(R Z7687 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,Z7772,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4766,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z5748,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),Z6767,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5107,Z1129,Z1129⟩,⟨(R Z2159 u44 44),Z5979,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),Z6968,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4292 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R (R Z5366 u86 86) u106 106),Z1330,Z1330⟩,⟨(R Z2398 u102 102),Z6182,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),Z7159,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4514,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5549,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z6520 u30 30) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z7392,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7842 u118 118),(R u65 Z34 65)⟩,⟨(R Z915 u86 86),Z4816,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z2007 104),Z5774,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6825,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u38 Z266 38),Z3992,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u88 Z1228 88),Z5151,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6015,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u108 Z3107 108),Z7006,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4328,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1376,(R (R Z5402 u86 86) u106 106),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u44 44),Z6219,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7191 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,(R Z4562 u106 106),Z708,Z708⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5579,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2678,Z6616,Z2678,Z2678⟩,⟨Z3496,Z7577,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3762,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u20 Z978 20),Z4858,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5839 u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2978,Z6873,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z328 79),(R Z4128 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1261,Z5188,Z1261,Z1261⟩,⟨Z2343,(R (R Z6058 u30 30) u94 94),Z2343,Z2343⟩,⟨(R u63 Z3137 63),Z7041,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4396 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u20 Z1405 20),(R Z5457 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2532 113),(R (R Z6307 u30 30) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z7244 u30 30) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4644,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,Z5615,Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6704 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,(R (R Z7642 u30 30) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3831,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1048,(R Z5073 u86 86),Z1048,Z1048⟩,⟨(R Z2109 u33 33),Z5865,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z3016 u106 106),Z6905,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4254 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1297,(R Z5336 u86 86),Z1297,Z1297⟩,⟨Z2360,Z6107,Z2360,Z2360⟩,⟨Z3194,Z7112,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z608 76),Z4468,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1465,(R Z5525 u106 106),Z1465,Z1465⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6472,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3319,Z7304,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),Z4708,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1854,Z5703,Z1854,Z1854⟩,⟨(R u63 Z2820 63),Z6740,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3619,(R (R Z7706 u30 30) u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7795,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4788 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5761 u106 106),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6777 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z5113,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2217 108),(R (R Z5985 u30 30) u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z6974,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1337 u94 94),(R Z5371 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6188,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7169,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R Z4528 u106 106),Z669,Z669⟩,⟨Z1606,Z5562,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R (R Z7423 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3724,(R Z7852 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u20 Z926 20),Z4824,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2029,Z5782,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4004,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5155,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2300,(R Z6023 u118 118),Z2300,Z2300⟩,⟨Z3112,Z7013,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z497 76),Z4348,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1388,(R Z5408 u86 86),Z1388,Z1388⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6227 u118 118),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3259 127),Z7215,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4573,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R Z2695 u84 84),(R Z6623 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3514,(R (R Z7585 u30 30) u94 94),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z985 20),Z4865,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5846 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2990,(R Z6881 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,(R Z5313 u86 86),Z1268,Z1268⟩,⟨Z2348,Z6071,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7050,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4420,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1421,(R Z5488 u106 106),Z1421,Z1421⟩,⟨(R u113 Z2536 113),(R (R Z6408 u30 30) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z7262,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4660 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5639,Z1817,Z1817⟩,⟨Z2764,Z6716,Z2764,Z2764⟩,⟨Z3575,(R Z7665 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3848,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1070 u86 86),(R Z5077 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2133 u106 106),Z5871,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),Z6914,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z390,(R Z4262 u86 86),Z390,Z390⟩,⟨Z1304,(R Z5341 u86 86),Z1304,Z1304⟩,⟨Z2364,(R (R Z6126 u30 30) u94 94),Z2364,Z2364⟩,⟨(R Z3201 u30 30),Z7117,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z612 76),Z4484,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1491,Z5532,Z1491,Z1491⟩,⟨(R u113 Z2571 113),(R Z6487 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3325,(R Z7330 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),Z4716,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z1864 108),Z5712,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2840 127),Z6747,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R (R Z7711 u30 30) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7812,(R u65 Z24 65)⟩,⟨(R u20 Z875 20),(R Z4795 u86 86),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5766,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u88 Z2903 88),Z6790,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u88 Z1161 88),Z5125,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2224 108),Z5995,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6980 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R Z4306 u86 86),Z459,Z459⟩,⟨Z1341,(R Z5379 u86 86),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6199,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7173,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,Z4538,Z693,Z693⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5567 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u20 Z2654 20),Z6571,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3458,(R (R (R Z7442 u30 30) u94 94) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3738,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z964 u84 84),Z4836,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2064 104),Z5786,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2953 113),(R (R Z6836 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4020,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1236,(R Z5174 u106 106),Z1236,Z1236⟩,⟨Z2328,Z6031,Z2328,Z2328⟩,⟨(R u108 Z3116 108),Z7031,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z512,Z4360,Z512,Z512⟩,⟨Z1393,(R Z5414 u86 86),Z1393,Z1393⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z6252 u30 30) u94 94),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3264,(R (R Z7227 u30 30) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z722 u94 94),Z4588,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1787 u33 33),Z5594,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2699 u84 84),Z6663,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3528,Z7611,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4885 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2089,(R Z5850 u106 106),Z2089,Z2089⟩,⟨Z3002,(R (R Z6890 u30 30) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1285,(R Z5323 u86 86),Z1285,Z1285⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z7066 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4444 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1427,(R Z5493 u106 106),Z1427,Z1427⟩,⟨Z2541,Z6448,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z7270 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4676,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,Z5653,Z1828,Z1828⟩,⟨Z2771,Z6727,Z2771,Z2771⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3860,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1075,(R Z5082 u86 86),Z1075,Z1075⟩,⟨Z2142,Z5958,Z2142,Z2142⟩,⟨(R u63 Z3036 63),Z6920,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4270 u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1316,(R Z5349 u86 86),Z1316,Z1316⟩,⟨(R u38 Z2368 38),Z6140,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3215,(R (R (R Z7126 u30 30) u94 94) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1495 u94 94),Z5537,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),(R (R Z6499 u30 30) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3341,(R Z7341 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z788 79),Z4728,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1879 38),Z5716,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2849 127),Z6752,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R (R Z7722 u30 30) u94 94),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R (R Z7731 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4758,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),Z5745,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,(R Z6762 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5087 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u34 Z2154 34),Z5967,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3051 127),Z6937,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4284 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,(R Z5360 u86 86),Z1324,Z1324⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6164 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7149,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5544 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6512 u30 30) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R (R Z7352 u30 30) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7838 u118 118),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4806 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2002 u40 40),(R Z5771 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6818 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z261,Z3980,Z261,Z261⟩,⟨(R u88 Z1216 88),Z5146,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6007,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3101,(R (R Z6989 u30 30) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z483 u12 12),Z4320,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1370,(R (R Z5399 u86 86) u106 106),Z1370,Z1370⟩,⟨(R (R Z2476 u40 40) u44 44),Z6211,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R Z7186 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4548,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5573,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2666 20),(R Z6596 u118 118),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3488,Z7485,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z972 20),Z4854,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z2075 104),Z5823,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2966,Z6859,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z4036,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1254,Z5183,Z1254,Z1254⟩,⟨Z2340,Z6038,Z2340,Z2340⟩,⟨(R u63 Z3126 63),(R Z7036 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4374,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1399 20),(R Z5424 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2529 113),(R Z6287 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7236 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4634,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R Z5610 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z6695 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R (R Z7639 u30 30) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1032,Z4900,Z1032,Z1032⟩,⟨(R Z2105 u33 33),Z5859,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3013,Z6900,Z3013,Z3013⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4180,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5333 u86 86) u106 106),Z1291,Z1291⟩,⟨(R u38 Z2357 38),Z6100,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,Z7098,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z605 76),Z4458,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1439 76),Z5518,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2546 49),Z6463,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,Z7289,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1851 104),Z5669,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2811 63),Z6736,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,(R (R Z7697 u30 30) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7792 u118 118),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4784 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6768 u30 30) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R Z5108 u106 106),Z1141,Z1141⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6970,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4294 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1334,(R Z5367 u86 86),Z1334,Z1334⟩,⟨(R (R Z2399 u102 102) u106 106),Z6184,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z7160,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4516,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5550,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6522 u30 30) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7394,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R Z7849 u118 118),Z35⟩,⟨Z917,(R Z4819 u106 106),Z917,Z917⟩,⟨(R u104 Z2009 104),Z5775,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2930 49),Z6826,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3996,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6018,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u108 Z3109 108),(R Z7007 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u76 Z488 76),Z4332,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1381,(R Z5404 u86 86),Z1381,Z1381⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6222,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3256 127),Z7193,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,(R Z4564 u106 106),Z710,Z710⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5581,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2684,Z6619,Z2684,Z2684⟩,⟨Z3508,(R (R Z7579 u30 30) u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u20 Z979 20),(R Z4861 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5840 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2981,Z6878,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z331 79),Z4132,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,Z5189,Z1262,Z1262⟩,⟨Z2344,(R (R Z6059 u30 30) u94 94),Z2344,Z2344⟩,⟨(R u63 Z3139 63),(R (R Z7042 u30 30) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4406,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,Z5460,Z1407,Z1407⟩,⟨(R u113 Z2533 113),(R Z6343 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7245 u30 30) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4648,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R Z2750 u118 118),(R Z6712 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3568,Z7657,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3832,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1049,(R Z5074 u86 86),Z1049,Z1049⟩,⟨Z2128,Z5868,Z2128,Z2128⟩,⟨(R Z3017 u106 106),(R (R Z6906 u30 30) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z380,(R Z4256 u86 86),Z380,Z380⟩,⟨Z1298,(R Z5337 u86 86),Z1298,Z1298⟩,⟨Z2361,Z6119,Z2361,Z2361⟩,⟨Z3198,Z7114,Z3198,Z3198⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4470,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R Z1470 u30 30),Z5528,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2550 49),Z6479,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R (R Z7321 u30 30) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4710,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5709,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,(R (R Z7708 u30 30) u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,Z7804,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4789 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),Z5762,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2892 88),Z6778,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z5114,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2218 108),(R (R Z5986 u30 30) u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z6976,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R Z4302 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,(R Z5374 u86 86),Z1338,Z1338⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6190 u30 30) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7170 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R (R Z1627 u24 24) u30 30),Z5563,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),(R (R Z6530 u30 30) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,(R Z7432 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4825,Z960,Z960⟩,⟨(R u104 Z2061 104),Z5783,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2946 113),(R (R Z6831 u30 30) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4006,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5156,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2318,(R Z6024 u118 118),Z2318,Z2318⟩,⟨(R u108 Z3113 108),(R Z7014 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z499 76),Z4352,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1389,(R Z5409 u86 86),Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R Z6228 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R (R Z7216 u30 30) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,Z4576,Z719,Z719⟩,⟨Z1770,Z5585,Z1770,Z1770⟩,⟨(R Z2696 u84 84),(R Z6624 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3515,(R (R (R Z7586 u30 30) u94 94) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z986 20),Z4866,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2083,(R Z5847 u106 106),Z2083,Z2083⟩,⟨Z2992,Z6882,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z4148,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,(R Z5316 u86 86),Z1274,Z1274⟩,⟨Z2349,Z6079,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z7052,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4422,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1423 76),(R Z5490 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2537 113),Z6435,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z7263 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4664 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,Z5640,Z1818,Z1818⟩,⟨(R u38 Z2767 38),Z6719,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3578,Z7675,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3854,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1071 u86 86),(R Z5078 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2134 u106 106),Z5872,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6915 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4264 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1308,(R Z5342 u86 86),Z1308,Z1308⟩,⟨(R u38 Z2365 38),(R (R Z6128 u30 30) u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3202 u30 30),(R (R Z7120 u30 30) u94 94),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z618,(R Z4488 u106 106),Z618,Z618⟩,⟨Z1492,Z5534,Z1492,Z1492⟩,⟨(R u113 Z2576 113),(R Z6488 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3326,Z7331,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4718,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,Z5713,Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6748,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R (R Z7719 u30 30) u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7813 u118 118),(R u65 Z25 65)⟩,⟨(R u20 Z876 20),(R Z4796 u86 86),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u38 Z1944 38),Z5767,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6791 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z250,Z3884,Z250,Z250⟩,⟨(R u88 Z1162 88),Z5128,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R (R Z6983 u30 30) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z469,(R Z4308 u86 86),Z469,Z469⟩,⟨Z1363,(R Z5380 u86 86),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6200,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7176,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4540,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u88 Z1649 88),(R Z5568 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u20 Z2656 20),Z6579,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3460,(R (R Z7443 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3739,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z965 u84 84),Z4838,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2065 104),Z5787,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),(R (R (R Z6837 u30 30) u94 94) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4024 u106 106),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1241,(R Z5175 u106 106),Z1241,Z1241⟩,⟨Z2329,Z6032,Z2329,Z2329⟩,⟨(R u108 Z3117 108),(R Z7032 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4362,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,(R Z5415 u86 86),Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6263,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7230,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4624 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1788 u33 33),Z5598,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2700,(R Z6667 u118 118),Z2700,Z2700⟩,⟨Z3531,Z7629,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4886 u106 106),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2090,(R Z5851 u106 106),Z2090,Z2090⟩,⟨Z3004,Z6893,Z3004,Z3004⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨Z1286,(R Z5327 u86 86),Z1286,Z1286⟩,⟨(R u38 Z2353 38),Z6091,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),Z7067,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4448,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1430 76),Z5510,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2542 49),(R (R Z6450 u30 30) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z7280,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4680,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1834 34),Z5659,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u38 Z2772 38),Z6728,(R u38 Z2772 38),(R u38 Z2772 38)⟩,⟨Z3593,(R Z7683 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z5083 u86 86),Z1082,Z1082⟩,⟨(R u34 Z2144 34),Z5959,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3037 63),(R (R Z6921 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4272 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1317,(R Z5350 u86 86),Z1317,Z1317⟩,⟨Z2377,Z6147,Z2377,Z2377⟩,⟨(R Z3224 u118 118),(R (R Z7127 u30 30) u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z632 15),Z4500,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1496 u94 94),Z5538,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z7342,Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4732,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1897 u33 33),Z5728,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2850 127),(R (R Z6753 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3645,(R (R Z7727 u30 30) u94 94),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3660,(R (R (R Z7732 u30 30) u94 94) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z794 79),(R Z4761 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1919 u102 102),Z5746,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,Z6763,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1099 u24 24),Z5104,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2155,Z5970,Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z6943,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4288 u86 86) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1328,(R Z5363 u86 86),Z1328,Z1328⟩,⟨(R (R Z2396 u102 102) u106 106),Z6168,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7150 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5547,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6518 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z7375 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7839,(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4813,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z2004 104),(R Z5772 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6820,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3986 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1217 88),Z5149,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6008,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3105 108),(R (R (R Z6990 u30 30) u94 94) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z484,Z4322,Z484,Z484⟩,⟨Z1371,(R (R Z5400 u86 86) u106 106),Z1371,Z1371⟩,⟨(R Z2477 u44 44),Z6212,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z7187,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4552,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2667 20),Z6607,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3493,(R Z7486 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),Z4855,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z2076 104),Z5824,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2976,(R Z6861 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z309 15),Z4044,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,Z5186,Z1259,Z1259⟩,⟨Z2341,Z6055,Z2341,Z2341⟩,⟨(R u63 Z3127 63),Z7038,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4378,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z5427,Z1401,Z1401⟩,⟨(R u113 Z2530 113),(R Z6288 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7237,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4636,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,Z5613,Z1799,Z1799⟩,⟨(R u113 Z2743 113),(R Z6696 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R (R Z7640 u30 30) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1045,Z4901,Z1045,Z1045⟩,⟨(R Z2107 u33 33),Z5860,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3014 u106 106),Z6901,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4184,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R Z5334 u86 86),Z1292,Z1292⟩,⟨Z2358,Z6103,Z2358,Z2358⟩,⟨Z3182,(R (R Z7107 u30 30) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4460,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1442 u84 84),Z5519,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6464,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3317,(R Z7290 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨(R u108 Z1852 108),(R Z5690 u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2814 63),(R (R Z6737 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,(R (R Z7702 u30 30) u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3668,Z7793,(R (R u1 Z18 1) u33 33)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4785 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5750,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6775,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z5111,Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z5983,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R (R Z6971 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4296 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1335 u94 94),(R Z5369 u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6186,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z7162,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4522,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5559 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6523 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7395 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7850,(R u1 Z37 1)⟩,⟨(R u20 Z922 20),Z4822,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2010 104),Z5779,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R Z6827 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z4000,Z275,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5153,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6019,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3110,Z7010,Z3110,Z3110⟩⟩,⟨⟨Z491,Z4340,Z491,Z491⟩,⟨Z1382,(R Z5405 u86 86),Z1382,Z1382⟩,⟨(R u104 Z2495 104),Z6223,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3257 127),Z7199,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4568,Z712,Z712⟩,⟨(R u38 (R u34 Z1730 34) 38),Z5582,(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨Z2690,Z6620,Z2690,Z2690⟩,⟨Z3510,(R (R Z7582 u30 30) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z980 20),Z4862,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5843 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2984,(R Z6879 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z334 79),Z4136,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1264,Z5190,Z1264,Z1264⟩,⟨Z2345,(R (R Z6060 u30 30) u94 94),Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z7044,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4408,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1409 20),(R Z5466 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2534 113),(R Z6344 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7246 u30 30) u94 94) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4652 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R Z5635 u106 106),Z1814,Z1814⟩,⟨Z2755,Z6714,Z2755,Z2755⟩,⟨Z3569,(R Z7658 u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3842,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1063,(R Z5075 u86 86),Z1063,Z1063⟩,⟨(R Z2130 u106 106),Z5869,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6908,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z383 104),(R Z4258 u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1302,(R Z5338 u86 86),Z1302,Z1302⟩,⟨(R u38 Z2362 38),Z6123,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3199 u30 30),Z7115,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4472,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1471 u30 30),Z5529,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6482,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3323,Z7328,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),Z4712,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5710 u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2834 127),Z6745,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,(R (R Z7709 u30 30) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7806 u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4791 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5763,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6782 u30 30) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z5116,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2219 108),(R (R Z5988 u30 30) u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),Z6978,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4304 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1339 u94 94),(R (R Z5375 u86 86) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6192 u30 30) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z7171,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4536,Z689,Z689⟩,⟨(R (R Z1628 u24 24) u30 30),Z5564,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2645,(R (R Z6531 u30 30) u94 94),Z2645,Z2645⟩,⟨Z3455,(R (R Z7440 u30 30) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3735,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z961,Z4827,Z961,Z961⟩,⟨(R u104 Z2062 104),Z5784,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2947 113),(R (R Z6833 u30 30) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4008,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5168,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2319,Z6026,Z2319,Z2319⟩,⟨(R u108 Z3114 108),Z7015,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z502,Z4356,Z502,Z502⟩,⟨Z1390,(R Z5412 u86 86),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6232,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7218,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4580,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1773,Z5586,Z1773,Z1773⟩,⟨(R Z2697 u84 84),Z6628,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3517,(R (R Z7587 u30 30) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),Z4867,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2084,(R Z5848 u106 106),Z2084,Z2084⟩,⟨Z2995,Z6885,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),Z4152,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1282,(R Z5317 u86 86),Z1282,Z1282⟩,⟨(R u38 Z2350 38),Z6080,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),(R (R Z7057 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4428,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1424,(R Z5491 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2538 113),(R Z6443 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),Z7264,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4668 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1821 34),Z5648,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2768,(R (R Z6720 u30 30) u94 94),Z2768,Z2768⟩,⟨Z3579,(R Z7676 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3858,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1072 u86 86),(R Z5080 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z5955,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6917,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4266 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1310 u30 30),(R (R Z5345 u86 86) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u38 Z2366 38),Z6135,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3203 u30 30),(R (R Z7124 u30 30) u94 94),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R Z5535 u106 106),Z1493,Z1493⟩,⟨(R (R Z2593 u98 98) u118 118),Z6492,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3327,(R (R Z7332 u30 30) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),Z4720,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z5714,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),Z6749,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,(R (R Z7720 u30 30) u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z7814,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R Z4797 u86 86),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5768 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6807 u30 30) u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u38 Z251 38),Z3885,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1167,Z5134,Z1167,Z1167⟩,⟨(R u108 Z2273 108),Z5999,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3096 u44 44),(R (R Z6984 u30 30) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z478,(R Z4310 u86 86),Z478,Z478⟩,⟨Z1364,(R Z5381 u86 86),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6202,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7177 u30 30) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4542,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u88 Z1650 88),(R Z5569 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u20 Z2660 20),Z6587,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3464,Z7458,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4849,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2066 104),Z5788,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2956 113),(R (R Z6838 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨Z1242,(R Z5176 u106 106),Z1242,Z1242⟩,⟨Z2330,Z6034,Z2330,Z2330⟩,⟨Z3119,Z7033,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R Z5416 u86 86),Z1395,Z1395⟩,⟨(R u113 Z2526 113),Z6279,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7232,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4628,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u33 33),(R Z5601 u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2707 49),(R Z6668 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3533,Z7631,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z4890,Z1023,Z1023⟩,⟨Z2093,(R Z5852 u106 106),Z2093,Z2093⟩,⟨Z3006,Z6897,Z3006,Z3006⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨Z1287,(R Z5328 u86 86),Z1287,Z1287⟩,⟨Z2354,Z6092,Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R (R Z7071 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4452,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1432 76),Z5511,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2543 49),(R (R Z6452 u30 30) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z7282,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4684,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5664,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u38 Z2773 38),(R Z6729 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3613,(R Z7685 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨Z1083,(R Z5084 u86 86),Z1083,Z1083⟩,⟨(R u34 Z2145 34),Z5960,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3045 127),Z6929,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4274 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1318,(R Z5351 u86 86),Z1318,Z1318⟩,⟨Z2378,Z6155,Z2378,Z2378⟩,⟨(R (R Z3225 u94 94) u118 118),Z7142,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),Z5539,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2606 49),(R (R Z6502 u30 30) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3393,(R (R Z7344 u30 30) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4752 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,(R Z5735 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6755,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3647,(R (R (R Z7728 u30 30) u94 94) u118 118),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,Z7770,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),Z5747,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u40 40),Z6764,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5105,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u34 Z2156 34),Z5978,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3057 127),(R (R Z6960 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z5365 u86 86),Z1329,Z1329⟩,⟨(R Z2397 u106 106),Z6174,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3232 63),Z7151,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4513,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6519 u30 30) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z7387,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7841,(R u65 Z32 65)⟩,⟨(R Z914 u84 84),Z4815,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2006 104),(R Z5773 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2926 49),Z6823,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3988 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 Z1218 88),(R Z5150 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6014,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3106,(R (R Z6991 u30 30) u94 94),Z3106,Z3106⟩⟩,⟨⟨(R Z485 u12 12),Z4324,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1375,(R (R Z5401 u86 86) u106 106),Z1375,Z1375⟩,⟨(R Z2478 u40 40),Z6218,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z7190,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4560,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5577,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z6615,Z2668,Z2668⟩,⟨Z3495,(R (R Z7567 u30 30) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z974 20),Z4857,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5828,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2977,Z6870,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),(R Z4126 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,Z5187,Z1260,Z1260⟩,⟨Z2342,Z6056,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z7040,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4380,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1403 20),Z5429,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2531 113),Z6292,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z7242 u30 30) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4640,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z5614,Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6703 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R (R (R Z7641 u30 30) u94 94) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1046,Z4903,Z1046,Z1046⟩,⟨(R Z2108 u33 33),Z5863,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3015 u106 106),Z6902,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4188,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1296,(R Z5335 u86 86),Z1296,Z1296⟩,⟨(R u38 Z2359 38),Z6104,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3188,Z7110,Z3188,Z3188⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4466,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R u49 Z2548 49),Z6471,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z7296 u30 30) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1853 108),Z5702,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2815 63),Z6739,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,(R (R (R Z7703 u30 30) u94 94) u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R Z7794 u118 118),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5752,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6776,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z5112,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),Z5984,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,Z6973,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R Z4298 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1336 u94 94),(R Z5370 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6187,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7167,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4524,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5561,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R (R Z6526 u30 30) u94 94) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R Z7412 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7851 u118 118),(R u1 Z38 1)⟩,⟨(R u20 Z925 20),Z4823,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 Z2013 104),Z5780,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),Z6828,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5154,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2295,(R Z6022 u118 118),Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z7012,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4344 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1383,(R Z5406 u86 86),Z1383,Z1383⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6226 u118 118),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3258 127),Z7201,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4572,Z715,Z715⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5583,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2694,(R Z6622 u118 118),Z2694,Z2694⟩,⟨Z3512,(R (R Z7584 u30 30) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z984 20),Z4864,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z2081 104),(R Z5844 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2989,Z6880,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1265,Z5192,Z1265,Z1265⟩,⟨Z2347,Z6067,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7047,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4412,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1412 20),(R Z5481 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2535 113),(R (R Z6406 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R (R Z7247 u30 30) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4656 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z5636 u106 106),Z1815,Z1815⟩,⟨(R u38 Z2761 38),Z6715,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3847,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1065,(R Z5076 u86 86),Z1065,Z1065⟩,⟨(R Z2131 u106 106),Z5870,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),Z6909,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4260 u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1303,(R Z5339 u86 86),Z1303,Z1303⟩,⟨(R u38 Z2363 38),Z6124,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3200 u30 30),(R Z7116 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4476,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1490,Z5530,Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z6483,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7329,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),Z4714,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),Z5711,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2837 127),(R Z6746 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,(R (R (R Z7710 u30 30) u94 94) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7807,(R u65 Z23 65)⟩,⟨Z864,(R (R Z4792 u86 86) u106 106),Z864,Z864⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5764,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u104 Z2902 104),Z6784,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R u88 Z1159 88),Z5123,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2223 108),Z5994,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,Z6979,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),(R Z4305 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1340 u94 94),(R Z5378 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6198,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7172 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4537,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1629 u30 30),Z5565,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2647,(R (R Z6532 u30 30) u94 94),Z2647,Z2647⟩,⟨Z3456,(R (R Z7441 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z4834,Z962,Z962⟩,⟨(R u104 Z2063 104),Z5785,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2952 113),(R (R Z6835 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4012,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,(R Z5173 u106 106),Z1235,Z1235⟩,⟨Z2326,Z6030,Z2326,Z2326⟩,⟨Z3115,Z7023,Z3115,Z3115⟩⟩,⟨⟨(R Z510 u106 106),Z4358,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1392,(R Z5413 u86 86),Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6243,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7226,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4584,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1786 u33 33),Z5587,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2698 u84 84),Z6659,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3525,Z7604,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4879,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2086,(R Z5849 u106 106),Z2086,Z2086⟩,⟨Z2998,Z6889,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z344 79),Z4160,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1283,(R (R Z5320 u86 86) u106 106),Z1283,Z1283⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7062,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4440,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1426 76),(R Z5492 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2540 113),(R Z6444 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),Z7268,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4672 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1822 34),Z5650,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u38 Z2769 38),Z6722,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3589,Z7677,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3859,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1074 u86 86),(R (R Z5081 u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z2141 34),Z5956,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3030 63),Z6919,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4268 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1314 u30 30),(R Z5348 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2367,Z6139,Z2367,Z2367⟩,⟨Z3209,(R (R Z7125 u30 30) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),Z5536,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,(R (R Z6498 u30 30) u94 94),Z2594,Z2594⟩,⟨Z3335,Z7340,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z787 79),Z4724,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1874 38),Z5715,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),Z6751,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,(R (R (R Z7721 u30 30) u94 94) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7815 u118 118),(R u65 Z27 65)⟩,⟨Z889,(R Z4798 u86 86),Z889,Z889⟩,⟨Z1977,(R Z5769 u106 106),Z1977,Z1977⟩,⟨Z2912,Z6815,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z256 38),Z3922,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1174,Z5138,Z1174,Z1174⟩,⟨(R u108 Z2274 108),Z6000,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3097 u44 44),(R (R Z6986 u30 30) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z480 u12 12),Z4314,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1366,(R Z5393 u86 86),Z1366,Z1366⟩,⟨Z2454,Z6203,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7184,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4544,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u88 Z1652 88),(R Z5570 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2664,Z6591,Z2664,Z2664⟩,⟨Z3465,(R Z7459 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z4851,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2073 104),(R Z5819 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2958 113),(R Z6854 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4032,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1247,(R Z5177 u106 106),Z1247,Z1247⟩,⟨Z2338,Z6035,Z2338,Z2338⟩,⟨Z3124,(R Z7034 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4366,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u20 Z1396 20),(R Z5417 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2527 113),Z6283,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7234,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4632,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1791 u33 33),Z5604,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2719 49),Z6672,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R Z7632 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z4898,Z1025,Z1025⟩,⟨Z2102,Z5853,Z2102,Z2102⟩,⟨Z3009,Z6898,Z3009,Z3009⟩⟩,⟨⟨(R Z374 u24 24),Z4173,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1288,(R Z5329 u86 86),Z1288,Z1288⟩,⟨Z2355,(R Z6095 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z7095,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4454,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1433,(R Z5514 u106 106),Z1433,Z1433⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6459,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3299 127),Z7287,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4688,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5665 u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2806,Z6731,Z2806,Z2806⟩,⟨Z3614,Z7686,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,(R Z5085 u86 86),Z1086,Z1086⟩,⟨Z2146,Z5963,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6934,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4276 u86 86),Z406,Z406⟩,⟨Z1322,(R Z5353 u86 86),Z1322,Z1322⟩,⟨Z2384,Z6159,Z2384,Z2384⟩,⟨(R Z3226 u94 94),Z7144,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4504,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,Z5540,Z1499,Z1499⟩,⟨(R u49 Z2607 49),(R (R Z6503 u30 30) u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3394,(R (R Z7350 u30 30) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4754,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1912,(R Z5736 u106 106),Z1912,Z1912⟩,⟨Z2855,Z6760,Z2855,Z2855⟩,⟨Z3649,(R (R Z7729 u30 30) u94 94),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29391 ok29391)
