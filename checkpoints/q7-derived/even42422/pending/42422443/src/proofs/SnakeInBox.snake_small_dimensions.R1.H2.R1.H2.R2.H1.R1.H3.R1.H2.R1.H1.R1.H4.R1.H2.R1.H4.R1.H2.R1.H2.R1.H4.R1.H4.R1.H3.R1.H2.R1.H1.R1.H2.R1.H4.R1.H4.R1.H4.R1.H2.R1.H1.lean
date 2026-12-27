import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s28176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886881576763476) (lf 57349) (lf 57349)) (node (lf 1941693) (lf 9150593969139103825978) (lf 1941693) (lf 1941693)) (node (lf 5704818709) (lf 107758515617860) (lf 5704818709) (lf 5704818709)) (node (lf 70926889558125) (lf 846767993437683750) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85771571798154) (lf 8265105194513416765456) (lf 85771571798154) (lf 85771571798154)) (node (lf 93694038668630720082395158) (lf 9298167939321234718810) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 6936642379230459625480) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 127550328897584) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 9150593952646429409308) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 1044957718492545036) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 1062924286098636808) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 1062957271447470148) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 6863008546213539004462) (lf 1564815) (lf 1564815)) (node (lf 6241738821) (lf 107758515421232) (lf 6241738821) (lf 6241738821)) (node (lf 68727597867093) (lf 7305676346494193844244) (lf 68727597867093) (lf 68727597867093)) (lf 3506545))) (node (node (node (lf 872488965) (lf 6420169578360718196752) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 8043744292016778559552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 1044943972181205062) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910140) (lf 1062940778773053478) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1187857) (lf 927827290380107804) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 122604673695752) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 6936741458422261956616) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1062947375842820146) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 927841584031383592) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 882786897200971796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 138554573168874) (lf 9002677717688710758412) (lf 138554573168874) (lf 138554573168874)) (lf 3359055)) (node (node (lf 12953329809) (lf 9150449847353957941294) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339913230) (lf 860290894866645042) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114389) (lf 1098959680723877908) (lf 16712114389) (lf 16712114389)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 1080943082922639376) (lf 11208417415) (lf 11208417415)) (node (lf 12550856883) (lf 8265096221399022469198) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1044950569250971730) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 1098976173398310960) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 7084369465202851627036) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150620029098) (lf 1044957718224109576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040927463) (lf 6789203534629336137736) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 909828285973217336) (lf 3162407) (lf 3162407))) (node (node (lf 85835946946058649289785356) (lf 981890277923356712) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 1004403883113906214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 9002812825677532119052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440987)) (node (node (lf 126456052433063) (lf 8855446057362144362542) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033618231379) (lf 945860937456959544) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 9002839851673342902292) (lf 2039929) (lf 2039929)) (lf 963877533110681628))) (node (node (node (lf 9597722763) (lf 7822257235954015617040) (lf 9597722763) (lf 9597722763)) (node (lf 2007219) (lf 9150593983432754987092) (lf 2007219) (lf 2007219)) (node (lf 6241869909) (lf 5460866824533992112136) (lf 6241869909) (lf 6241869909)) (node (lf 8658034785) (lf 1062952873400696880) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946329107) (lf 9298023790048298139676) (lf 1946329107) (lf 1946329107)) (node (lf 12685107357) (lf 860288693293219852) (lf 12685107357) (lf 12685107357)) (node (lf 13282196226605860044840) (lf 7231970428395444469768) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506487) (lf 891816086486958140) (lf 3506487) (lf 3506487))) (node (node (lf 778267) (lf 1135023662652096552) (lf 778267) (lf 778267)) (node (lf 15637979273) (lf 860290894329774122) (lf 15637979273) (lf 15637979273)) (node (lf 1990771) (lf 8560181039900245147660) (lf 1990771) (lf 1990771)) (lf 3260771)) (node (node (lf 10994736874783047434250) (lf 9150539923744552026166) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 122608163717180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410180968632) (lf 8707754996888236507156) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1008913531397734458)))) (node (node (node (node (lf 155655) (lf 1117009268907638868) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 7822347334334842257472) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1062957277017636932) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 801731999311478822) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154255887) (lf 8265123208911926280208) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 9298240000213807661152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 666607517815701512) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 1099005860212703280) (lf 3293443) (lf 3293443))) (node (node (lf 3825377289) (lf 9298275991627431346204) (lf 3825377289) (lf 3825377289)) (node (lf 1564847) (lf 1098983321835044876) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 6272559594774731063308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 9003074065242245660740) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 9297978763947629002798) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 122609103093808) (lf 6241738765) (lf 6241738765)) (node (lf 13724936103172250681428) (lf 8560054943508725055508) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3228021))) (node (node (node (lf 4630618117) (lf 8855139796094808195088) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688745) (lf 9298122889031309770816) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 1099000917913403462) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 882798990016774186) (lf 1056879) (lf 1056879))) (node (node (lf 10035172900632860393480) (lf 1008892084880736284) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120705081) (lf 860290892048072712) (lf 8120705081) (lf 8120705081)) (node (lf 1990851) (lf 8707628889501600137224) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 7231970454783723536440) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 1116992771199516712) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 81370236551188) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 801717702841729036) (lf 7584211023) (lf 7584211023)) (lf 3539279)) (node (node (lf 319523) (lf 9150512897748741242926) (lf 319523) (lf 319523)) (node (lf 13893165199) (lf 1004411580500721714) (lf 13893165199) (lf 13893165199)) (node (lf 8121147447) (lf 801722103706828820) (lf 8121147447) (lf 8121147447)) (lf 3359103))) (node (node (node (lf 1122313) (lf 7084333429808762830864) (lf 1122313) (lf 1122313)) (node (lf 16308986035) (lf 9150548944137946316878) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 127550328922204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 909828284765110320) (lf 2023647) (lf 2023647))) (node (node (lf 5570256915) (lf 7822257242551085383708) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 1099000913752653832) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 8560090965708674318344) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 9002956965054864048184) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 1135012667535654952) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503843527) (lf 1004411579695415334) (lf 15503843527) (lf 15503843527)) (node (lf 13577312605488510992432) (lf 7453313345080875483148) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178845)) (node (node (lf 31339370061863) (lf 9298239972726016966702) (lf 31339370061863) (lf 31339370061863)) (node (lf 102158438002440724053245970) (lf 1044936275599810616) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121032761) (lf 7748479269057321205780) (lf 8121032761) (lf 8121032761)) (lf 1135014318951071772))) (node (node (node (lf 13624369291) (lf 9297996761853464100880) (lf 13624369291) (lf 13624369291)) (node (lf 1515669) (lf 9298276022413756923988) (lf 1515669) (lf 1515669)) (node (lf 68725718605853) (lf 6567671468958578475016) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 945863679390810160) (lf 8657838145) (lf 8657838145))) (node (node (lf 46731190509573) (lf 8043735265026314502172) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559197) (lf 1004406080392364044) (lf 12953559197) (lf 12953559197)) (node (lf 16712016103) (lf 8707709954294892953608) (lf 16712016103) (lf 16712016103)) (node (lf 3522875) (lf 945859282015502396) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 1117010363385823272) (lf 1319067) (lf 1319067)) (node (lf 6107553867) (lf 1004413778987139114) (lf 6107553867) (lf 6107553867)) (node (lf 16577896691) (lf 9002956940865608237068) (lf 16577896691) (lf 16577896691)) (lf 3211625)) (node (node (lf 15772016811) (lf 7600923351756606799930) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1062972120223285308) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 8707773011286746021908) (lf 8255135803) (lf 8255135803)) (lf 963877535526600768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135026965952036954) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060967) (lf 8855365002464456196160) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470204565) (lf 1098986069003329604) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 7453313359374526644262) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956871) (lf 9298167898639304491024) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 860264503768612872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8657838173) (lf 747672308155727880) (lf 8657838173) (lf 8657838173)) (node (lf 3227913) (lf 846774592655032370) (lf 3227913) (lf 3227913))) (node (node (lf 466953) (lf 954858784151683112) (lf 466953) (lf 466953)) (node (lf 96718788228421268288241712) (lf 860280997248581652) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930661) (lf 6936642381429482881036) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 1062960569982353482) (lf 3260743) (lf 3260743))) (node (node (lf 532513) (lf 8855274920576303972398) (lf 532513) (lf 532513)) (node (lf 7315431437) (lf 127556167467056) (lf 7315431437) (lf 7315431437)) (node (lf 139104933028083) (lf 828743699055116308) (lf 139104933028083) (lf 139104933028083)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 819734300642836496) (lf 4764803079) (lf 4764803079)) (node (lf 35737416572945) (lf 9298140903429819285568) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120967255) (lf 122609103241290) (lf 8120967255) (lf 8120967255)) (node (lf 974959) (lf 1062942977796309034) (lf 974959) (lf 974959))) (node (node (lf 10035244966473436856328) (lf 6862972507520915324956) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 136902151184567) (lf 891787499385962504) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258181) (lf 846751500763267080) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 8560136028093227171896) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 954865381221548072) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1062954525352886292) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 891789696731316236) (lf 16175194343) (lf 16175194343)) (lf 3293523)) (node (node (lf 30239724216359) (lf 9150539919346505515054) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695889) (lf 860290895269298232) (lf 1695889) (lf 1695889)) (node (lf 16712130775) (lf 6936804515414115024916) (lf 16712130775) (lf 16712130775)) (lf 3506559))) (node (node (node (lf 9740061023700435124228) (lf 8043564121643404345360) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213598867) (lf 9150593980134220103758) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126021967331868874) (lf 134148203995228) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1827007) (lf 1062950674377408560) (lf 1827007) (lf 1827007))) (node (node (lf 12013707411) (lf 9297996768450533867548) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311901) (lf 860278797688422412) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 8707908139066776682552) (lf 3359023) (lf 3359023))) (node (node (lf 720662262378037388) (lf 1080977167783411752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 1062954526560845862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107241) (lf 846753701934104588) (lf 132507192107241) (lf 132507192107241)) (lf 3408225)) (node (node (lf 57728185999399) (lf 9297996782744185028662) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 1062972119954849848) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303956283625) (lf 9002857866071852417044) (lf 141303956283625) (lf 141303956283625)) (lf 107215269134376))) (node (node (node (lf 1140957189) (lf 8043645186436697161744) (lf 1140957189) (lf 1140957189)) (node (lf 2007229) (lf 8855446079352376918102) (lf 2007229) (lf 2007229)) (node (lf 6510321693) (lf 7305541231908302716936) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 1098986069003108400) (lf 17249050817) (lf 17249050817))) (node (node (lf 14295408787) (lf 8043744272225569259548) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472861) (lf 891789698409218060) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742795) (lf 882780299929878536) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 8707908141265799938108) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 1117012562409111592) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1062954526829281322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 9003056020057410568204) (lf 16577880275) (lf 16577880275)) (lf 3342697)) (node (node (lf 129205167055019) (lf 9150449853951027707962) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933397) (lf 891820491177246788) (lf 5704933397) (lf 5704933397)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971)) (lf 1080969471201927232)))) (node (node (node (node (lf 1204363) (lf 1135030264486920288) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 8265096213702441074752) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098995421161226388) (lf 945864779774967878) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664527037) (lf 7305757421183091310630) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13892706443) (lf 783712100156768284) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558569) (lf 860278797419986952) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 891810588928819250) (lf 3244301) (lf 3244301))) (node (node (lf 6107144219) (lf 1116988373152940072) (lf 6107144219) (lf 6107144219)) (node (lf 141300197728441) (lf 860288693830090772) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314408036) (lf 7748299120674179547148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 1062977062656868444) (lf 3244363) (lf 3244363))) (node (node (lf 6510092321) (lf 7896071250339426730030) (lf 6510092321) (lf 6510092321)) (node (lf 1495254456089526284) (lf 134153237332016) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16980549875) (lf 945837291111579668) (lf 16980549875) (lf 16980549875)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 954842291477217296) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333678120) (lf 9150666030031676768320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 794709) (lf 1098989367538212938) (lf 794709) (lf 794709)) (node (lf 2105583) (lf 909824986230177840) (lf 2105583) (lf 2105583))) (node (node (lf 88520417976457) (lf 8264925057125391384604) (lf 88520417976457) (lf 88520417976457)) (node (lf 67623924949035) (lf 1004418174752014344) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 74772965097480) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7748515317645549535288) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 1135009369000722472) (lf 33537050976269) (lf 33537050976269)) (node (lf 14228693186) (lf 105014500917286) (lf 14228693186) (lf 14228693186)) (node (lf 16040943791) (lf 1044912086343614476) (lf 16040943791) (lf 16040943791)) (lf 3277145)) (node (node (lf 127005875364007) (lf 8855401021365870575662) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843345) (lf 891817741928415288) (lf 1843345) (lf 1843345)) (node (lf 16577781975) (lf 7748461254658811691028) (lf 16577781975) (lf 16577781975)) (lf 1080971122617221136))) (node (node (node (lf 1812045835) (lf 9297942718657935556624) (lf 1812045835) (lf 1812045835)) (node (lf 12416606357) (lf 9150548947436481200212) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956382669815962) (lf 1099005860212703327) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 909830483788398640) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161240211) (lf 8043645193033766928412) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 76972189679628) (lf 12953559227) (lf 12953559227)) (node (lf 13282196226605860044900) (lf 828737104401334280) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 8560172059089269456956) (lf 3227955) (lf 3227955))) (node (node (lf 846764701413179532) (lf 981901273039798312) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1908935) (lf 105014769352746) (lf 1908935) (lf 1908935)) (node (lf 16175177961) (lf 882782498953134092) (lf 16175177961) (lf 16175177961)) (lf 3514795)) (node (node (lf 57727649128457) (lf 8855301946572114755638) (lf 57727649128457) (lf 57727649128457)) (node (lf 133604958691475) (lf 1004411581171810364) (lf 133604958691475) (lf 133604958691475)) (node (lf 9445854497302812360888) (lf 8707745989688981749780) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 878307492130979886))) (node (node (node (lf 86321394720907) (lf 9298023783451228373008) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 9298239994716249522262) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 8707493781512778776584) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 1062960569982206000) (lf 17248952545) (lf 17248952545))) (node (node (lf 450583) (lf 8855419025868775440412) (lf 450583) (lf 450583)) (node (lf 1564735) (lf 1004418175020449804) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 8560199052099731406856) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 8707773037675025088580) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 1135030259721961512) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 105015708942384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 765693303735009300) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 1941675) (lf 8855392020763685584954) (lf 1941675) (lf 1941675)) (node (lf 6241820741) (lf 909834883244310596) (lf 6241820741) (lf 6241820741)) (node (lf 16846250171) (lf 8707908119275567382548) (lf 16846250171) (lf 16846250171)) (lf 1116999922857476160))))) (node (node (node (node (node (lf 90117) (lf 981901280086278228) (lf 90117) (lf 90117)) (node (lf 1941645) (lf 9298167921729048674362) (lf 1941645) (lf 1941645)) (node (lf 7852433429) (lf 122608700588100) (lf 7852433429) (lf 7852433429)) (node (lf 68727329366109) (lf 882796790993518630) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171471) (lf 8855401004873196158992) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 9298239996915272777818) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 7231790284410349322248) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 129749620588592) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 9298167905236374257692) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1062954524816015372) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 1098953083654471688) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 1098986069003305028) (lf 3195205) (lf 3195205))) (node (node (lf 1826959) (lf 7084369475098456277038) (lf 1826959) (lf 1826959)) (node (lf 7315480645) (lf 108858027065392) (lf 7315480645) (lf 7315480645)) (node (lf 68727329300565) (lf 7453250299084138692628) (lf 68727329300565) (lf 68727329300565)) (lf 3539313))) (node (node (node (lf 1409359877) (lf 6862891436130552741904) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 8265105220901695832128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 1062958370959122502) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1139548161054703804) (lf 1098969576328888358) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26939175854093) (lf 954848888546983964) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639543) (lf 1004400582565707784) (lf 8120639543) (lf 8120639543)) (node (lf 1892547) (lf 7231889363602151653384) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1098976173398655026) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 954863182198259752) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 891794096455729172) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 6789149493632830849036) (lf 1957999) (lf 1957999)) (lf 3408207)) (node (node (lf 15100813457) (lf 9298023799943902789678) (lf 15100813457) (lf 15100813457)) (node (lf 13893198023) (lf 882810542271004722) (lf 13893198023) (lf 13893198023)) (node (lf 16980549845) (lf 6936777493816350752788) (lf 16980549845) (lf 16980549845)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 1116971880478474256) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 8855392031758801862734) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 1044957723190165586) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 846777889042399280) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 8264961085922410414108) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1062924286098661384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577798375) (lf 6936777487219280986120) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 8560199078488010473528) (lf 3211559) (lf 3211559))) (node (node (lf 85837127537679366701088780) (lf 1008911876090232872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 860290894061338662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 6936804511016068513804) (lf 1974385) (lf 1974385)) (lf 3473755)) (node (node (lf 126455515504774) (lf 9150593962542034059310) (lf 126455515504774) (lf 126455515504774)) (node (lf 50033618214931) (lf 945857083193573432) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131113) (lf 7231970434992514236436) (lf 8121131113) (lf 8121131113)) (lf 981891931620196380))) (node (node (node (lf 10403029131) (lf 7896044212248988041232) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 9298167936022699835476) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294557) (lf 6124949611188743929864) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 1098981670956531760) (lf 8658034753) (lf 8658034753))) (node (node (lf 46731190509587) (lf 7822347314543632957468) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091067) (lf 828739303625916428) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860028456) (lf 7453331357280361742344) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359035) (lf 909830484996472892) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 981902372551442472) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 882810541734133802) (lf 1908873) (lf 1908873)) (node (lf 7852679251) (lf 909804096717406220) (lf 7852679251) (lf 7852679251)) (lf 3309923)) (node (node (lf 10994736881380117200906) (lf 8855401025763917086774) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929188018558074372242) (lf 1044940129527726140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 9002902902068126203924) (lf 2056315) (lf 2056315)) (lf 927848738507571264)))) (node (node (node (node (lf 286727) (lf 1008923977362178134) (lf 286727) (lf 286727)) (node (lf 26941189349415) (lf 7896134310629814681664) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319301) (lf 1062957271447494724) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419804) (lf 9002812839971183280166) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301739535) (lf 8855419019271705673744) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 9298276029010826690656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 8559955857719852957704) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 1099008059235991600) (lf 3326211) (lf 3326211))) (node (node (lf 172041) (lf 819750793317302312) (lf 172041) (lf 172041)) (node (lf 1581121) (lf 1098955282677751820) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 666609713886167052) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 1044943972181180486) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 7084387489496965791790) (lf 4362346525) (lf 4362346525)) (node (lf 7315480589) (lf 115461539381296) (lf 7315480589) (lf 7315480589)) (node (lf 13724918087124272316500) (lf 8707628896098669903892) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 9150287701274697891856) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622097) (lf 8265123235300205346880) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 945866978798223434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 93464662769706) (lf 1056863) (lf 1056863))) (node (node (lf 10035244958226898321416) (lf 1080949679992406044) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8120639529) (lf 882810539452432392) (lf 8120639529) (lf 8120639529)) (node (lf 133056612319426) (lf 9002776794681489833992) (lf 133056612319426) (lf 133056612319426)) (node (lf 3375389) (lf 7453331383668640809016) (lf 3375389) (lf 3375389))) (node (node (lf 14698111115) (lf 1135007169977434152) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 122605479362580) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 828739301008605196) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 352291) (lf 7896161322331974303790) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 122607492628530) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 8560090972305744085012) (lf 7986667575) (lf 7986667575)) (lf 3383707))) (node (node (node (lf 22541129293831) (lf 7600842263873569800208) (lf 22541129293831) (lf 22541129293831)) (node (lf 16308920467) (lf 8265123242996786741326) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 127558314950748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 945857082320945200) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 8264979100320919928860) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 860268902083624972) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 8707664918298619166728) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 1044936275599786040) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 954876376337989672) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 1004413778718703654) (lf 13893165191) (lf 13893165191)) (node (lf 13577380161132323242032) (lf 828739303424589836) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3293533)) (node (node (lf 26940786663433) (lf 9298276001523035996206) (lf 26940786663433) (lf 26940786663433)) (node (lf 102158438020455122562727954) (lf 1044957721445335096) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950943288) (lf 846758099980615700) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107214061027368))) (node (node (node (lf 13624500363) (lf 7600923328666862616592) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 8265123247394833252438) (lf 2007225) (lf 2007225)) (node (lf 6510321749) (lf 6789032397843495747592) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 107758314094640) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182981046450943836164) (lf 8265096193911231774748) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123837) (lf 882810539720867852) (lf 16980123837) (lf 16980123837)) (node (lf 16712081641) (lf 9002857859474782650376) (lf 16712081641) (lf 16712081641)) (node (lf 3178813) (lf 1044938474623041596) (lf 3178813) (lf 3178813))) (node (node (lf 1319063) (lf 1135024762163740712) (lf 1319063) (lf 1319063)) (node (lf 7181295691) (lf 945849386612178986) (lf 7181295691) (lf 7181295691)) (node (lf 16846332147) (lf 1044912086343974924) (lf 16846332147) (lf 16846332147)) (lf 3228009)) (node (node (lf 12550758539) (lf 7822284280641524072506) (lf 12550758539) (lf 12550758539)) (node (lf 6241820755) (lf 1098983325056270396) (lf 6241820755) (lf 6241820755)) (node (lf 16980599027) (lf 9002920916466635718676) (lf 16980599027) (lf 16980599027)) (lf 981891934036115520)))) (node (node (node (node (lf 1138823) (lf 1080987063388209187) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 9150512907644345892928) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154714497220) (lf 1099000917779185732) (lf 134154714497220) (lf 134154714497220)) (node (lf 114852675792886373586534460) (lf 828753597075750950) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745239183) (lf 9150666003643397701648) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 630578720997998600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 6789149491433807593480) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 9002857882564526833714) (lf 3260681) (lf 3260681))) (node (node (lf 10330428900450144256008) (lf 963865983540641832) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 96718788228421268288241696) (lf 105013292957716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584194661) (lf 7231790286609372577804) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 8707908148962381332554) (lf 3293511) (lf 3293511))) (node (node (lf 794657) (lf 9297996778346138517550) (lf 794657) (lf 794657)) (node (lf 7315628045) (lf 127558314950704) (lf 7315628045) (lf 7315628045)) (node (lf 136905641320661) (lf 846758097833033748) (lf 136905641320661) (lf 136905641320661)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 837748699420753936) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 8855446067257749012544) (lf 62126769446953) (lf 62126769446953)) (node (lf 794711) (lf 1044957722653294666) (lf 794711) (lf 794711)) (node (lf 115457138689183988937637950) (lf 828760191729549360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 79724190736521) (lf 7084333436405832597532) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711688377) (lf 1004411577682149384) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 882780298319101960) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 8707709980683172020280) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 1008908577555300392) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1062930883168428052) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 909804095509233676) (lf 16175194319) (lf 16175194319)) (lf 3342675)) (node (node (lf 88859811084653856798556166) (lf 9298113871936450363438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079631) (lf 882810542673657912) (lf 16175079631) (lf 16175079631)) (node (lf 16712130743) (lf 7231952420594004721684) (lf 16712130743) (lf 16712130743)) (lf 878297594512916496))) (node (node (node (lf 9731907719) (lf 8264925050528321617936) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376620322962) (lf 9298167932724164952142) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999919527894007962) (lf 134155384815708) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445859000902036996286) (lf 1098979471933243440) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 7600923335263932383260) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656064114716) (lf 1004393985764278284) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9076870068535266164902) (lf 7305739390291907379208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 9003074058645175894072) (lf 3506479) (lf 3506479))) (node (node (lf 846764701413228692) (lf 1117005965339246632) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630405) (lf 1062972118746890278) (lf 1630405) (lf 1630405)) (node (lf 16175194349) (lf 8560136003903971360780) (lf 16175194349) (lf 16175194349)) (lf 3440993)) (node (node (lf 57727112241161) (lf 7822284278442500816950) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 1098983324787834936) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641238713) (lf 7453367392674450538516) (lf 136905641238713) (lf 136905641238713)) (lf 123158389325864))) (node (node (node (lf 1946296333) (lf 8265006115321614434320) (lf 1946296333) (lf 1946296333)) (node (lf 16443220117) (lf 9150593984532266614870) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057693) (lf 7453115184498247565320) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018097) (lf 108857825738800) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295474325) (lf 8265105201110486532124) (lf 14295474325) (lf 14295474325)) (node (lf 1548445) (lf 1004411577950584844) (lf 1548445) (lf 1548445)) (node (lf 7315742763) (lf 8707745983091911983112) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 9003056046445689634876) (lf 3375425) (lf 3375425))) (node (node (lf 1269911) (lf 1135026961187029032) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 1062972119015325738) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 747678905225494548) (lf 16577880243) (lf 16577880243)) (lf 3244397)) (node (node (lf 1053944579064422538) (lf 9298023806540972556346) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158341) (lf 891820484734795844) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315739) (lf 1044916484390486036) (lf 16846315739) (lf 16846315739)) (lf 1080971125838446656)))) (node (node (node (node (lf 1597579) (lf 1117024662070427760) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 8855392024062220468288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154714382484) (lf 1004418178912763974) (lf 134154714382484) (lf 134154714382484)) (node (lf 1153060609606975724) (lf 846767995585265702) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11745222791) (lf 819740897712603164) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 1004393985495842824) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 765686706665242632) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 9002920932959310135346) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 1135002771930857512) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 828743701672427540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177963) (lf 666609716838957068) (lf 16175177963) (lf 16175177963)) (node (lf 3342667) (lf 1099005860212703324) (lf 3342667) (lf 3342667))) (node (node (lf 10805813393) (lf 8043645202929371578414) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 134148203995184) (lf 1695823) (lf 1695823)) (node (lf 16443662549) (lf 81370034864148) (lf 16443662549) (lf 16443662549)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 963849490866176016) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 9298239982621621616704) (lf 1466419) (lf 1466419)) (node (lf 991317) (lf 1099000918181838922) (lf 991317) (lf 991317)) (node (lf 2105567) (lf 97862709297200) (lf 2105567) (lf 2105567))) (node (node (lf 9731940489) (lf 8855220867485170778140) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550665754) (lf 74773166784520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 1044909887320358920) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 882806688208945208) (lf 3473695) (lf 3473695))) (node (node (lf 51129237020685) (lf 927847081589604392) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 860285396503117862) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 1062926485121531916) (lf 16040911055) (lf 16040911055)) (lf 3293529)) (node (node (lf 127005338427527) (lf 9150548926545760272430) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974417) (lf 891813887665029176) (lf 1974417) (lf 1974417)) (node (lf 16577781943) (lf 828743701471100948) (lf 16577781943) (lf 16577781943)) (lf 1116999919636250640))) (node (node (node (lf 2885787659) (lf 7084369458605781860368) (lf 2885787659) (lf 2885787659)) (node (lf 16443187379) (lf 8265123246295321624660) (lf 16443187379) (lf 16443187379)) (node (lf 6510321755) (lf 1099008064269221996) (lf 6510321755) (lf 6510321755)) (node (lf 8658067553) (lf 945859281344233520) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161436819) (lf 8265006121918684200988) (lf 14161436819) (lf 14161436819)) (node (lf 1548475) (lf 122604942131212) (lf 1548475) (lf 1548475)) (node (lf 108807751488355205487820840) (lf 8560117987306438590472) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309875) (lf 8707746011679214305340) (lf 3309875) (lf 3309875))) (node (node (lf 270351) (lf 1008922871206674472) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 93464864096298) (lf 1630345) (lf 1630345)) (node (lf 17248952557) (lf 8560172032700990390284) (lf 17248952557) (lf 17248952557)) (lf 3539297)) (node (node (lf 57728185999369) (lf 9150449851752004452406) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361377491) (lf 1004413780195098684) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284664) (lf 9002893894868871446548) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954870335063883822))) (node (node (node (lf 9731940491) (lf 8855391997673941401616) (lf 9731940491) (lf 9731940491)) (node (lf 31339772796967) (lf 9298276023513268551766) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 9002641686692668473352) (lf 8389369885) (lf 8389369885)) (node (lf 17248952513) (lf 1098989367538040880) (lf 17248952513) (lf 17248952513))) (node (node (lf 712727) (lf 9150566931048665137180) (lf 712727) (lf 712727)) (node (lf 532543) (lf 76972190040076) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 8707773004689676255240) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 945863680062013508) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 1117024657037197352) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 105015977410608) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 6567806583544469602324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408241)) (node (node (lf 12684976269) (lf 9298113878533520130106) (lf 12684976269) (lf 12684976269)) (node (lf 7852499029) (lf 1004413780731969604) (lf 7852499029) (lf 7852499029)) (node (lf 16846119099) (lf 9003056024455457079316) (lf 16846119099) (lf 16846119099)) (lf 1135014321366990912))))) (node (node (node (node (node (lf 155653) (lf 1008922877850550356) (lf 155653) (lf 155653)) (node (lf 15906349197) (lf 9298239979323086733370) (lf 15906349197) (lf 15906349197)) (node (lf 51132995510293) (lf 1044942872669577284) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 1044926379994775590) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973579) (lf 9150548910053085855760) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 9298276025712291807322) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 7305577260705321746440) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 134148203970608) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 9150666010240467468316) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 1062926485121916940) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 8707908112678497615880) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 8707908145663846449220) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627507527822) (lf 7822239238048180518958) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5033730061) (lf 122608834625584) (lf 5033730061) (lf 5033730061)) (node (lf 112434676557187077582389332) (lf 7748398204264028389396) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3178869))) (node (node (node (lf 4630585349) (lf 7084252365015470014480) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622121) (lf 8855401031261475225664) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 1062972120894373958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609204256956) (lf 828755793683021866) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 26939175854089) (lf 963856087935942684) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543145) (lf 860288693024784392) (lf 4362543145) (lf 4362543145)) (node (lf 1990891) (lf 7453250292487068925960) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 9003056040948131495986) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 1008906378532012072) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 1004413777510744084) (lf 565315) (lf 565315)) (node (lf 7584211051) (lf 747674510131773452) (lf 7584211051) (lf 7584211051)) (lf 3457359)) (node (node (lf 15101075617) (lf 7822347324439237607470) (lf 15101075617) (lf 15101075617)) (node (lf 16040714443) (lf 882803389875388466) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982863572) (lf 7231925398996240449556) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1134986279256391696) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 9298113889528636407886) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961290) (lf 1062964968028889170) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056383) (lf 882806686598234160) (lf 2056383) (lf 2056383))) (node (node (lf 3422724115) (lf 9150404801462079504412) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 1062972116733624328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257863) (lf 7231925392399170682888) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 8707773031077955321912) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280084) (lf 1080969471201902632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 882796792805621798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722695729) (lf 7231952416195958210572) (lf 62129722695729) (lf 62129722695729)) (lf 3490139)) (node (node (lf 126456052375686) (lf 9298167915131978907694) (lf 126456052375686) (lf 126456052375686)) (node (lf 102158438020456222141603906) (lf 105015709237304) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 7305757411287486660628) (lf 66528306077753) (lf 66528306077753)) (lf 1008913529384468508))) (node (node (node (lf 11476770955) (lf 8855274904083629555728) (lf 11476770955) (lf 11476770955)) (node (lf 1548473) (lf 9150666041026793046100) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 6272523563778688778248) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 891820483057057840) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946329093) (lf 8265069172313467502620) (lf 1946329093) (lf 1946329093)) (node (lf 139100906021021) (lf 1004403881369075724) (lf 139100906021021) (lf 139100906021021)) (node (lf 136905372803303) (lf 846751502910849032) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 8560199080687033729084) (lf 3391803) (lf 3391803))) (node (node (lf 778255) (lf 1008923970718318632) (lf 778255) (lf 778255)) (node (lf 127556637982856) (lf 882798991828877354) (lf 127556637982856) (lf 127556637982856)) (node (lf 7852679219) (lf 8707773006888699510796) (lf 7852679219) (lf 7852679219)) (lf 3342691)) (node (node (lf 12550791339) (lf 9150666024534118629430) (lf 12550791339) (lf 12550791339)) (node (lf 8929206032956583854226) (lf 1044957721713770556) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 909808494763917332) (lf 8389615707) (lf 8389615707)) (lf 954870336271843392)))) (node (node (node (node (lf 155659) (lf 1117010368419266646) (lf 155659) (lf 155659)) (node (lf 26941189349391) (lf 8043708263219759530048) (lf 26941189349391) (lf 26941189349391)) (node (lf 117112149942421) (lf 1062972120760156228) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419772) (lf 6936804525309719674918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301985295) (lf 8855446040869469945872) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 9298276037806919712880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 8707529810309797806088) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 6936804531906789441586) (lf 3178761) (lf 3178761))) (node (node (lf 466965) (lf 837765192095219752) (lf 466965) (lf 466965)) (node (lf 35738222010417) (lf 1099000914021089292) (lf 35738222010417) (lf 35738222010417)) (node (lf 68727060930667) (lf 6567707499954620760076) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 945866978596896842) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 7822257252446690033710) (lf 6509830173) (lf 6509830173)) (node (lf 7315628101) (lf 12818546736) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101522781798484) (lf 9002776801278559600660) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3309941))) (node (node (node (lf 1105927) (lf 9297861653864642740240) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 8855419045659984740416) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272597) (lf 1004418179181199434) (lf 6510272597) (lf 6510272597)) (node (lf 1007727) (lf 9002812842170206535722) (lf 1007727) (lf 1007727))) (node (node (lf 10035244966473436872716) (lf 1116978477548240924) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12953526455) (lf 882780300131205128) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 801715503818473480) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 7748479288848530505784) (lf 3391773) (lf 3391773))) (node (node (lf 14698373275) (lf 864793387331960872) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1044916484390510612) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 846753699786522636) (lf 7449731119) (lf 7449731119)) (lf 3195219)) (node (node (lf 417827) (lf 8265096203806836424750) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 1062954527366152242) (lf 1843407) (lf 1843407)) (node (lf 16712130803) (lf 8707664924895688933396) (lf 16712130803) (lf 16712130803)) (lf 3408255))) (node (node (node (lf 2751537159) (lf 7822203192758487072784) (lf 2751537159) (lf 2751537159)) (node (lf 102816619585683) (lf 9150566958536455831630) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 129749620613212) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 101161244229680) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 8855274910680699322396) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 666609717040283660) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 9002812823478508863496) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 1062950674377703480) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 981897974504865832) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503909063) (lf 1004418176765280294) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323209264) (lf 8560117989505461846028) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3318163)) (node (node (lf 57727649128487) (lf 7084387493895012302902) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222074355730) (lf 1062954527768805432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554793) (lf 8560136008302017871892) (lf 136905775554793) (lf 136905775554793)) (lf 105557411561507))) (node (node (node (lf 7453250302387237781643) (lf 7822284257551779889168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187349) (lf 9150566962934502342742) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057749) (lf 6936606350433440595976) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 1044942872669356080) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537312403) (lf 8855392004271011168284) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 882782499154460684) (lf 12953559197) (lf 12953559197)) (node (lf 136355549880550) (lf 7453367386077380771848) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309885) (lf 1062952873400959036) (lf 3309885) (lf 3309885))) (node (node (lf 1319055) (lf 1008926169741606952) (lf 1319055) (lf 1319055)) (node (lf 7181393995) (lf 105014769713194) (lf 7181393995) (lf 7181393995)) (node (lf 16443662547) (lf 1062926485121892364) (lf 16443662547) (lf 16443662547)) (lf 3260777)) (node (node (lf 15772115115) (lf 8265006138411358617658) (lf 15772115115) (lf 15772115115)) (node (lf 5704933445) (lf 1098981670956818492) (lf 5704933445) (lf 5704933445)) (node (lf 16980599019) (lf 945837291782946836) (lf 16980599019) (lf 16980599019)) (lf 1008913531800387648)))) (node (node (node (node (lf 1204359) (lf 1080987063388209219) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 9298086860234290741312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112082825364) (lf 909835982755938374) (lf 117112082825364) (lf 117112082825364)) (node (lf 139105067245805) (lf 8560118003799113007142) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892722831) (lf 9298239956233342550032) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 1004379691844468744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668512) (lf 6936723444023752441864) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 882803389674061874) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1008901980485435432) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288176160) (lf 81370236190740) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8389533805) (lf 7305577262904345001996) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 1044950569250947154) (lf 3342663) (lf 3342663))) (node (node (lf 4362346513) (lf 7600923345159537033262) (lf 4362346513) (lf 4362346513)) (node (lf 1495254456089526340) (lf 129755190755376) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16712114419) (lf 882786895388868628) (lf 16712114419) (lf 16712114419)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 864770297587630096) (lf 9597689991) (lf 9597689991)) (node (lf 62125695639569) (lf 9150593972437638709312) (lf 62125695639569) (lf 62125695639569)) (node (lf 991319) (lf 1062960575552520266) (lf 991319) (lf 991319)) (node (lf 2105595) (lf 846774590507466800) (lf 2105595) (lf 2105595))) (node (node (lf 9731956877) (lf 7600842270470639566876) (lf 9731956877) (lf 9731956877)) (node (lf 136352328261814) (lf 1004413776705437704) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693637) (lf 891787497708060680) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 9002857885863061717048) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569883) (lf 1080966172666970152) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 1062972117538930708) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 945832893065068556) (lf 16175194287) (lf 16175194287)) (lf 3178841)) (node (node (lf 88859811120682653817520134) (lf 8043744282121173909550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174932113) (lf 882806688410271800) (lf 16174932113) (lf 16174932113)) (node (lf 16577880279) (lf 7305739396888977145876) (lf 16577880279) (lf 16577880279)) (lf 878307490117713936))) (node (node (node (lf 9664798854) (lf 8855220860888101011472) (lf 9664798854) (lf 9664798854)) (node (lf 12685090995) (lf 8265105231896812109908) (lf 12685090995) (lf 12685090995)) (node (lf 1126021967331868826) (lf 1062977062656868447) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105473) (lf 882808885621522480) (lf 2105473) (lf 2105473))) (node (node (lf 14161207443) (lf 7822284264148849655836) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656265465884) (lf 860280996711710732) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1908841) (lf 7453313342881852227592) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 7453367414664683094076) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413228684) (lf 1135020364117164072) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15637995717) (lf 1098983323579875366) (lf 15637995717) (lf 15637995717)) (node (lf 16175194345) (lf 7453367388276404027404) (lf 16175194345) (lf 16175194345)) (lf 3473761)) (node (node (lf 31339370061833) (lf 8043645207327418089526) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605361361107) (lf 882810542942093372) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956185273) (lf 7748515297854340235284) (lf 141303956185273) (lf 141303956185273)) (lf 131954482479144))) (node (node (node (lf 1946263557) (lf 8855301925681393827856) (lf 1946263557) (lf 1946263557)) (node (lf 2007189) (lf 9298167937122211463254) (lf 2007189) (lf 2007189)) (node (lf 8389369941) (lf 630578720796672008) (lf 8389369941) (lf 8389369941)) (node (lf 17249018081) (lf 111056849027120) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558702747794) (lf 8855401011470265925660) (lf 116558702747794) (lf 116558702747794)) (node (lf 2072765) (lf 909832137485139980) (lf 2072765) (lf 2072765)) (node (lf 7181262891) (lf 9002893888271801679880) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 909834883042984004) (lf 3408193) (lf 3408193))) (node (node (lf 1269903) (lf 1080987063388209192) (lf 1269903) (lf 1269903)) (node (lf 129207314768011) (lf 1098983323848310826) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315731) (lf 747678908178284564) (lf 16846315731) (lf 16846315731)) (lf 3260781)) (node (node (lf 1548459) (lf 8265069188806141919290) (lf 1548459) (lf 1548459)) (node (lf 46734814781461) (lf 1004411581708681284) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 1062930883168403476) (lf 16846315707) (lf 16846315707)) (lf 1116998268757737507)))) (node (node (node (node (lf 1597587) (lf 1135043458626453624) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 9150539929242110165056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 108858027245638) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 882796792604295206) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892706439) (lf 837755296490520604) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 1004396184519131144) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 6567806576947399835656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 945853784457363506) (lf 3408145) (lf 3408145))) (node (node (lf 10537361555) (lf 837769590141796392) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 860290892853379092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484331) (lf 8559955859918876213260) (lf 16980484331) (lf 16980484331)) (node (lf 3391821) (lf 1099008059235991644) (lf 3391821) (lf 3391821))) (node (node (lf 12953329821) (lf 8265006131814288850990) (lf 12953329821) (lf 12953329821)) (node (lf 12322848423038629232654) (lf 860288695843356722) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028053) (lf 1044916484390125588) (lf 139104933028053) (lf 139104933028053)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 981863889644093456) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 9298276011418640646208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 991329) (lf 115455097012306) (lf 991329) (lf 991329)) (node (lf 2105535) (lf 1044932977064558640) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 9150368772665060474908) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 122604674056200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 1062924286098276360) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 8707746009480191049784) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 954868679756480552) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504854511682) (lf 1004400584578973734) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 1098955282677366796) (lf 16040911023) (lf 16040911023)) (lf 3359067)) (node (node (lf 127005875298439) (lf 9298122879135705120814) (lf 127005875298439) (lf 127005875298439)) (node (lf 131956429406352) (lf 1004411580903374904) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577650871) (lf 8560117993903508357140) (lf 16577650871) (lf 16577650871)) (lf 878307490923020316))) (node (node (node (lf 5033271307) (lf 9150404794865009737744) (lf 5033271307) (lf 5033271307)) (node (lf 1548467) (lf 8855419056655101018196) (lf 1548467) (lf 1548467)) (node (lf 68725987057755) (lf 1099008059235991647) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 103360267518000) (lf 8658067521) (lf 8658067521))) (node (node (lf 7748434236364146507923) (lf 8855301932278463594524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 860285394758287372) (lf 12685107357) (lf 12685107357)) (node (lf 13282160193960349040680) (lf 8707691939896383438856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326259) (lf 9002893916859104002108) (lf 3326259) (lf 3326259))) (node (node (lf 778273) (lf 1080980466318344232) (lf 778273) (lf 778273)) (node (lf 1908933) (lf 860285396771553322) (lf 1908933) (lf 1908933)) (node (lf 17248952553) (lf 8707745985290935238668) (lf 17248952553) (lf 17248952553)) (lf 3162467)) (node (node (lf 10920940896786848227366) (lf 9298023804341949300790) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 133605092909203) (lf 105015977672764) (lf 133605092909203) (lf 133605092909203)) (node (lf 1121531563521933496) (lf 7453376399873705295892) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1080971124630487086))) (node (node (node (lf 10537246859) (lf 9150539902853831098384) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796951) (lf 8855446081551400173658) (lf 31339772796951) (lf 31339772796951)) (node (lf 105181121531399715726983196) (lf 666607514862911496) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17248821441) (lf 115454895603760) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 9298140883638609985564) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 122604942491660) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 9002956938666584981512) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 9002956971651933814852) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 1135039055815114792) (lf 1564823) (lf 1564823)) (node (lf 1053962173196812426) (lf 103360468844592) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 6936741465019331723284) (lf 2007157) (lf 2007157)) (lf 3457393)) (node (node (lf 15906201741) (lf 9298140900131284402234) (lf 15906201741) (lf 15906201741)) (node (lf 6241820693) (lf 945863680263340100) (lf 6241820693) (lf 6241820693)) (node (lf 9298289549712696230074) (lf 9003074038853966594068) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 954876383787122766))))) (node (node (node (node (node (lf 286725) (lf 1080980471888609364) (lf 286725) (lf 286725)) (node (lf 129754989936780) (lf 9298276008120105762874) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045589) (lf 1044957722250641476) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 1098969576328527910) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140973575) (lf 9298122862643030704144) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 9150666047623862812768) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 7748299118475156291592) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 1062977062656868400) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 9298239962830412316700) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1062972117002059788) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 9003056050843736145988) (lf 3293509) (lf 3293509))) (node (node (lf 270365) (lf 8264961095818015064110) (lf 270365) (lf 270365)) (node (lf 7315628107) (lf 111057050353712) (lf 7315628107) (lf 7315628107)) (node (lf 13724936103172250681444) (lf 765693306687799316) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195253))) (node (node (node (lf 1409392645) (lf 7895909104260166680592) (lf 1409392645) (lf 1409392645)) (node (lf 26941189333009) (lf 9150548936441364922432) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553951382) (lf 1098987168514957382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 846770192460939306) (lf 1056891) (lf 1056891))) (node (node (lf 26939175837705) (lf 981870486713860124) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023593) (lf 828737104602660872) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925315) (lf 765686709618032648) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 9003074055346641010738) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1080963973643681832) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 945837291984273428) (lf 581699) (lf 581699)) (node (lf 7584211047) (lf 8560036924712169029644) (lf 7584211047) (lf 7584211047)) (lf 3490127)) (node (node (lf 1008911880453062800) (lf 8265069182209072152622) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16040714439) (lf 1004410480989077554) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 7453286327881157722132) (lf 8121147479) (lf 8121147479)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 6862972500923845558288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550824083) (lf 8265105228598277226574) (lf 12550824083) (lf 12550824083)) (node (lf 104575551798932480008470554) (lf 1062972121699680338) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 891813885987192880) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 7084387479601361141788) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 1098953083654496264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 801715506637062152) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 9002920936257845018680) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280076) (lf 1116998268757737512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430101703) (lf 1004410480183771174) (lf 14430101703) (lf 14430101703)) (node (lf 13577380161132323242088) (lf 7305739392490930634764) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539291)) (node (node (lf 1035927981531652230) (lf 9150666020136072118318) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102157552558725185994768402) (lf 101161445851192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131065) (lf 7453331363877431509012) (lf 8121131065) (lf 8121131065)) (lf 1116999920441557020))) (node (node (node (lf 13624254603) (lf 9150422809263519252496) (lf 13624254603) (lf 13624254603)) (node (lf 12685090965) (lf 9298239993616737894484) (lf 12685090965) (lf 12685090965)) (node (lf 6241869853) (lf 630578717843881992) (lf 6241869853) (lf 6241869853)) (node (lf 8657969217) (lf 909834881834975280) (lf 8657969217) (lf 8657969217))) (node (node (lf 5704491029) (lf 9150512887853136592924) (lf 5704491029) (lf 5704491029)) (node (lf 1581245) (lf 860290892316508172) (lf 1581245) (lf 1581245)) (node (lf 16175145191) (lf 8560136001704948105224) (lf 16175145191) (lf 16175145191)) (node (lf 3506491) (lf 8707773033276978577468) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 1080981565829988392) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1004411579963850794) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 8560235083095773691916) (lf 7718199347) (lf 7718199347)) (lf 3178857)) (node (node (lf 11745452171) (lf 9298276005921082507318) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056095482002) (lf 1062954528037240892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 8560199058696801173524) (lf 8389615675) (lf 8389615675)) (lf 963875879145439267)))) (node (node (node (node (lf 286739) (lf 1008926176385433690) (lf 286739) (lf 286739)) (node (lf 61026184060971) (lf 8265069192104676802624) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470319253) (lf 1098986074036666436) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658288700) (lf 7231952430489609371686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956875) (lf 9150593946049359642640) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 105014501302310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 9002677715489687502856) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 9002839868166017318962) (lf 3211529) (lf 3211529))) (node (node (lf 270345) (lf 864786790262095912) (lf 270345) (lf 270345)) (node (lf 96716463925156082222497824) (lf 860278798225293332) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7584194667) (lf 6789068428839538032652) (lf 7584194667) (lf 7584194667)) (node (lf 3227975) (lf 1044946171204436042) (lf 3227975) (lf 3227975))) (node (node (lf 270353) (lf 8264979110216524578862) (lf 270353) (lf 270353)) (node (lf 6241689613) (lf 14966030384) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250566740) (lf 801722100888240148) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3342709))) (node (node (node (lf 2617319431) (lf 783705503087001616) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688721) (lf 9150566950839874437184) (lf 62125695688721) (lf 62125695688721)) (node (lf 712789) (lf 111057050501194) (lf 712789) (lf 712789)) (node (lf 1007711) (lf 846770194608521258) (lf 1007711) (lf 1007711))) (node (node (lf 10035244966473436872712) (lf 1134992876326158364) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16711622839) (lf 1004410478170505224) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 828737101985349640) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 846777891189915704) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 927843783054671912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1044957719029415956) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 882782497342357516) (lf 16175194347) (lf 16175194347)) (lf 3277139)) (node (node (lf 1368103) (lf 8855392014166615818286) (lf 1368103) (lf 1368103)) (node (lf 1974479) (lf 1062972119552196658) (lf 1974479) (lf 1974479)) (node (lf 16712130791) (lf 9002812830075578630164) (lf 16712130791) (lf 16712130791)) (lf 3441023))) (node (node (node (lf 2751602697) (lf 7895990169053459496976) (lf 2751602697) (lf 2751602697)) (node (lf 133602945163411) (lf 8855446074954330406990) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 129757338239068) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 1044936275599491120) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 9150422815860589019164) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 1004384090159480844) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 6936804508817045258248) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1098979471933538360) (lf 3326251) (lf 3326251))) (node (node (lf 6936696433977169445004) (lf 1008919572671741992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430036103) (lf 122606687322150) (lf 14430036103) (lf 14430036103)) (node (lf 13577380161132188991536) (lf 8707691942095406694412) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3375457)) (node (node (lf 31338833174537) (lf 9150422830154240180278) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 1062950674377728056) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775456441) (lf 8707709960891962720276) (lf 136905775456441) (lf 136905775456441)) (lf 105557613084712))) (node (node (node (lf 1155085) (lf 7896071233846752313360) (lf 1155085) (lf 1155085)) (node (lf 1548437) (lf 9298140915524447191126) (lf 1548437) (lf 1548437)) (node (lf 8389402717) (lf 7231754255613330292744) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 1062957271447273520) (lf 17249050849) (lf 17249050849))) (node (node (lf 117108525670547) (lf 9298113862040845713436) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 1004410478438940684) (lf 16980123837) (lf 16980123837)) (node (lf 1925227) (lf 7748515291257270468616) (lf 1925227) (lf 1925227)) (node (lf 3326269) (lf 1098981670956793916) (lf 3326269) (lf 3326269))) (node (node (lf 1564833) (lf 1080983764853276712) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 122606955757610) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 8707908114877520871436) (lf 16443662515) (lf 16443662515)) (lf 3309929)) (node (node (lf 15771984011) (lf 8855301948771138011194) (lf 15771984011) (lf 15771984011)) (node (lf 7852433491) (lf 1099000917242314812) (lf 7852433491) (lf 7852433491)) (node (lf 16980599003) (lf 8560235087493820203028) (lf 16980599003) (lf 16980599003)) (lf 1080969471201902627)))) (node (node (node (node (lf 1597575) (lf 1117015865977405536) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 7896161332227578953792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134154714497172) (lf 1004413780866187334) (lf 134154714497172) (lf 134154714497172)) (node (lf 141304224719085) (lf 8707691956389057855526) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745222795) (lf 9298275985030361579536) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 666607518017028104) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 747672311108517896) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 9002893911361545863218) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 1080959575597105192) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268019740704) (lf 801722103908155412) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8389501029) (lf 7453151215494289850380) (lf 8389501029) (lf 8389501029)) (node (lf 3195211) (lf 1098993765584699474) (lf 3195211) (lf 3195211))) (node (node (lf 6509830161) (lf 7822284274044454305838) (lf 6509830161) (lf 6509830161)) (node (lf 1495245658788495372) (lf 129757338239024) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 139104664576213) (lf 909808493555744788) (lf 139104664576213) (lf 139104664576213)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 927820693310341136) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446929) (lf 9298167925027583557696) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120967253) (lf 1062972121162809418) (lf 8120967253) (lf 8120967253)) (node (lf 2105591) (lf 882803388063301680) (lf 2105591) (lf 2105591))) (node (node (lf 9731956873) (lf 7822203199355556839452) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487979) (lf 945830694914506760) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 909801896485978120) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 7453367412465659838520) (lf 3408159) (lf 3408159))) (node (node (lf 18143888187405) (lf 1116994970222805032) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 860280998456541222) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 76971988353036) (lf 16040943823) (lf 16040943823)) (lf 3211609)) (node (node (lf 100617059360903) (lf 8265105211006091182126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974497) (lf 1004410481391730744) (lf 1974497) (lf 1974497)) (node (lf 16577880247) (lf 7453313349478921994260) (lf 16577880247) (lf 16577880247)) (lf 954870333050617872))) (node (node (node (lf 1138699) (lf 9150368766067990708240) (lf 1138699) (lf 1138699)) (node (lf 1515699) (lf 8855401042256591503444) (lf 1515699) (lf 1515699)) (node (lf 1126021967331803290) (lf 1062977070374420584) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067577) (lf 891816085010481200) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 7896071240443822080028) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 105012756086796) (lf 12953559227) (lf 12953559227)) (node (lf 66528037642281) (lf 7748461248061741924360) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 882808887232200764) (lf 3162419) (lf 3162419))) (node (node (lf 846763051944411276) (lf 963886874261880872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277897) (lf 1099000915765919782) (lf 13356277897) (lf 13356277897)) (node (lf 141303419347177) (lf 7748515293456293724172) (lf 141303419347177) (lf 141303419347177)) (lf 3490145)) (node (node (lf 57728186064937) (lf 8265006136212335362102) (lf 57728186064937) (lf 57728186064937)) (node (lf 120410819158163) (lf 882808887433527356) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315284712) (lf 882786896999645204) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 136352529055784))) (node (node (node (lf 9887580933094851559428) (lf 9150449830861283524624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1098981675520901268) (lf 9150666042126304673878) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241820701) (lf 8559919828922833928200) (lf 6241820701) (lf 6241820701)) (node (lf 17249018049) (lf 1044946171204288560) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 1004413776973873164) (lf 16980091037) (lf 16980091037)) (node (lf 16040960235) (lf 909801897694150664) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 8560199085085080240196) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 1117015860944044072) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 105015306240048) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 8707610881700160389140) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 1400973) (lf 8265096210403906191418) (lf 1400973) (lf 1400973)) (node (lf 64327135158293) (lf 909834889686761540) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 1098959680724238356) (lf 16846250203) (lf 16846250203)) (lf 1116998268757762112)))) (node (node (node (node (lf 106662426919046) (lf 702640709391581200) (lf 106662426919046) (lf 106662426919046)) (node (lf 1071961176664260750) (lf 9298113881832055013440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151175) (lf 122608834805830) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609606975676) (lf 1044926379995136038) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13892968591) (lf 864776894657396764) (lf 13892968591) (lf 13892968591)) (node (lf 3825655849) (lf 105012487651336) (lf 3825655849) (lf 3825655849)) (node (lf 1925351) (lf 6789167505832317108232) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 1044932977064902706) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 864791188308672552) (lf 10537361547) (lf 10537361547)) (node (lf 9445602264933595545760) (lf 882810540257738772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980517101) (lf 8707529812508821061644) (lf 16980517101) (lf 16980517101)) (node (lf 3457357) (lf 9003074085033454960744) (lf 3457357) (lf 3457357))) (node (node (lf 15100813469) (lf 8855301942174068244526) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 1004403883919212594) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 1062930883168043028) (lf 16980582645) (lf 16980582645)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1008885487810969616) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 8043735292514105196622) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549304248956272724) (lf 122609640112210) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056439) (lf 1062947375842476080) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 9297942725255005323292) (lf 10805715081) (lf 10805715081)) (node (lf 7010609527555859234970) (lf 1044909887320743944) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 1098953083654111240) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 9002893914660080746552) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569869) (lf 963875879145439272) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027664488512300269574) (lf 860288695038050342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 8560090967907697573900) (lf 16040714415) (lf 16040714415)) (lf 3391835)) (node (node (lf 100067236438150) (lf 9298140893534214635566) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 1004413779926663224) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 8707691946493453205524) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 954870333855924252))) (node (node (node (lf 5033517067) (lf 7084387473004291375120) (lf 5033517067) (lf 5033517067)) (node (lf 1466517) (lf 8855446078252865290324) (lf 1466517) (lf 1466517)) (node (lf 53332555816989) (lf 1099008066416705644) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 1044938474622779440) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220629) (lf 9150449837458353291292) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 1004400582834143244) (lf 16980091067) (lf 16980091067)) (node (lf 13282196222757368004648) (lf 9002839845076273135624) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424567) (lf 7453376421863937851452) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 1117009263874179112) (lf 221199) (lf 221199)) (node (lf 1613961) (lf 860288695306485802) (lf 1613961) (lf 1613961)) (node (lf 1153054011731837160) (lf 9002893890470824935436) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3195235)) (node (node (lf 1400875) (lf 8265069186607118663734) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 103360469106748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153058410315186360) (lf 7748524305053594992660) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 878307492936286266))) (node (node (node (lf 10537279629) (lf 9298113855443775946768) (lf 10537279629) (lf 10537279629)) (node (lf 65424767508531) (lf 9150593986731289870426) (lf 65424767508531) (lf 65424767508531)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 9482761497348356702400) (lf 1098993765584617520) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12282159251) (lf 8855446047466539712540) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 1044912086343999500) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 1044909887320719368) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1044942872669552708) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 1135043453861691432) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 107764957872176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415253) (lf 7231889370199221420052) (lf 68727329415253) (lf 68727329415253)) (lf 3482023)) (node (node (lf 1548429) (lf 8855446063959214129210) (lf 1548429) (lf 1548429)) (node (lf 7852433477) (lf 1004418178778546244) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 828753594659766310) (lf 2072701) (lf 2072701)) (lf 1008919579315667022))))))
set_option maxRecDepth 524288 in
private def p28176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4a7b5c3271ed53e062448f809ebb0c247ae4f4f860a3d3a10ec3090439088e1848222875712341d5433986620ce2228c48908a14116196833886ff0cc41bf437986620de21bbc33106ed0a3e183828e85270c1c1494295860e0a521efc33307bd0b1e18282c685830c1416042bf860a0afa1f3c33307cd0f8619983e08857122c2154429891610a2213c48b084d0a36183828c85230c1c148437b86620dea1bec33106f90f9619983e48847122c21144258916109218ec30306390c7e181831e86370c0c18d44598912116222ac48908a9114e244845288af122422b4f2986623ca21a8c32f06a13fae1998fea9f7706747dd4f5f89163d7a7b1c3071ec51e563c2858a8d531e54354421f837e0714265821ea0873cc40e284c706c9410610d809b0126015235bc6b702cd40fe0158336a07b03ac7ba83368d8b1e5436246df8f2a1b7a7a9cf53047940ee72886051ca540e629a855ea06f079415f5035809e32ba819c121029d40c60278cb0a05f162c816c3370e0e1e32815c6a50f1940a601e90230385409e0958f5aa04b00e4022836486a301142688350a047026c04b801e866f0c9419b50219b36397409c8d36a03f0fbc20183ff1ba940762f7861e87c70ccc1f1501b83160b2c80cc11702891ace37f86b2a02f17c416050158a6214bc25547938f2a1e4a809c2ab05520a8c48f501185560aa43e8500f80fe055a805d00b201e04f409f8c60a01f322409c8c74a01b131c276500b990231b409d8ce4a013376c1f88efca00f251c45682cb126d0f8e2bc83e2a00b0ccc1968418a007047c03e814ea00319b428f861c9fff122c2dc834d085139fe7388da107ea39fa1f1c0db07c51fe63eb82a50ff13ff61988507095534966ba8d250272386a7fdc977009e223a7fcc4a3002e0712161c30505853fde01c80548d9f1bc436749db93b60a9414d892893b7251c14f89da9feb034c1f24ff3802e01527f8cfe91fd93fbe00a80549fdb00e40e24feb8912122c1ef4fe9899e132c3294fe783ca0b0211ec1ad04793f9611789a09fc70ccc06983e29fc317c41614fdf8ce20c7a7eec33307c53f6e28e84aa8edf1dbc34ac74d0d291c2e26381c08da31c2c3684fd98112085a162c30505893f5e18285f10589088618482209fab0c0c0ce831a9fa712c426f4d65843a357629e853909553566088810b1a1d0c8e33e83229aab35546ae8d59070635b26aecd551aca0e046ae4fd189620cda6b2c3871aab35946b1838d1aa93f3e6c8810b195d3f3631f86350bbd3f2e32c860e9e030e241c28f009f9306ac02f81e28e0f1d3438346a58e9a1a927e3c2ab0b153dd638486a78de21a9a3abc38d071e31e2356c6690596062c08d82fd0e9e1d443ab87ab0f421d6437186ad0df63dd40a28f210476037c14b82769e6313447984fc58c8a190431f81b9052a05ec1114fc3860619f40d2831e9f8319f47dfc1a506413ef63cf87a10ef53eee1788fb98ce20c827dbc65d06253ed623f866509253ece0d083208c4b01fc03e8625007a007a7d8c5ed0cd6194a7d7c32f091a122c1a845d58b9e17543294fad80be07827d5c565080603142c68f53047d1b5e3cc86d69f5308a411988489f4f036c1f3428385fe0a0a347c68f0e053dde17d8f769f4b0cbc01f809f06a13e8e00f8f39049e0a427d0c06706f13e7e091811f06f13e763d586d09f3711fc24981431f331d447cbc7a10d593e5638587208bdb17b42f584aa9f27019c1bd4f9186060c8a7c7c5d309d93e360af80ac9f1717bc3104f898232112a7c3c52b045215327c2c52b0362085a7c1c06706f93e062f983d508a93dfe17b86229efb11fc0cc8f7709263dee37d8f798eb21d5a7bbc199062d3dd62f4811b05753dce18285f90a5e194a24ac48709293dc62ce861e9edf024c0acc1a10181055e0ab816902b13db620480c501d53dae25f803306851a3e3cd868e8bc30efc20945dd8bc218dc2ee4f698d061c027b3c603080e16323b9c7910ee53d96302858c8d0f1a1c3c5858c9ec716f408382909ec30fdc06380ea9ebf16f408384268b9b17342e886529ebb14d41104f5b8bde11527abc3311ead3d6602081c49eaf141c035837a9e9f17e41604007800e00147a74f55819e03340c24f538dae1e643c24f518612087a792c48d0a7e0eaa312c149029601f40c280cd1e49188e31186350c493c96040801f0292052c7924f4f8aca08f2389c74d0e251c2e3d587788d071a0c3854f45800e00147a24f4d8e161e643b3471f8efe1c7a36cc32d0db11b1e3cc86c69e970e1c735472f8d0e1cba7a4c4bb06811da626f86858d0a1da27a3c4df093616127a2c2b70aca08fa386c6850e191b0e3cd86c28db3104419c421b8612086a360c7990d811b2e36c87910d953d0e25e84de9e83064c23f804f09263cfe0588f3d8eaa1a7e3bf869e9e770404082801e9e73040c07f801e9e6f122404a8091003e0f5c22a84530a060dea190c30306413cd62f7812308a93cce044822b015d3cc602281c4862b0bec18a4f2f8716152a796c16b02e60552795cf2b1d760e147604f2b87120e3c75b4f29823e048c1be4f279e4e3b141c88eb69e4f0e2c1c28ebc8f7305b40ba81548f671ecc3f987b5045e1f623d9c7b30fba08ac3dc47b3845a08dc3d94f2580820612791c22d046e215a6f6c3ed07f237b2790c1990625) (ReplayFast.packedGroup 6 0x1cc7db4f8d83121a843588f8ca26701cc0c490bf21f33cf405650f1824243e207ec0fd0b56059c37082828d6b026c0db82208d5f43c405640a5879e109a051c11705fa062405281410146029c35a86a90225029635786ab0d521a2c0528112a23314fc88c51318cfa1252897c67d208d44b60c690bea25717943085129845e152a373c6e70289449e28a908aa24b11bc23d8900a2471c943aa40ef823a03bc0a851218866289a88fc1070851413632d904ca23b408c110511b86660cc42295119813e088288bc6b90e51416e82d80aea22b1e9c0a346e78d621b9a845c1170bce422c0a351138f4e183a888c1e71ea1443e17e86e30d160aec07b823b05214436342875ea16f0b6485b5057813e415a344c6890d99436618290d89fb33f6402a510b9f2e051a836c19920d9442609682c2a20f1cfc3a85105862a440e0a391018d621bea87fc08b01593ede28a8fb6a16f42f40f2832102d205b485b50fd8c82424287dc66f208d43e60f28fd6a167045c85950f78a563c04368854aa1eb047408f801ea1670b3c8594fb983423ee2879c12302a943c634f86baa1df06bc14950ed8e7e1c8a875c1211fad43a608e80ef02a5439e31b863f0c41439633785f10c41438e69b8d2f070234ca870c3851cdd437e2da8652a1bb0da486dc52d073d43662fa82c30ae715cc32950d7833a435633d8320a1a714b410a50d18c72088285cc1212171433e867838f0712399a867ce6b070a39d2866c5f905893ede044852b1f6d432e0f2909102ea3f5a864c1170596051a863c2d10cba0c5284dc189217e0b3c84d50c5811208ac05650c384760a0a860c1b70526191c11150bf88e6196c24950bd83ca18d431c82c502ea424285dc7550efa1a7c3a78f9d046a02242958f870f56074c05750b983ca42de8488641058942d608b90b38bce0af2858c65d215f0c54856c61121571e2c37a454f8106057c2a750a982be4252853cf9d0d3542962f483690895428e79c8292a14302341d0509f8bf6116284ec07b003d426e08b8473031a1d447cb8073028d426611b906ca0d714a483550978456022484ac31520e602b2128c5f5024a09441635093812642460f28f50a11f1e0c2a5508d8a2a196423d81190bca0da430887a50895422e30887a78d661e9a844c11b0895421e01c81c2a09b41342494f8d9f1a051a842c4c70385420e0918456a10314a41cf507f823211a483ec5e508951e9637887a4a0f704b42fd84568c53039c0a2454f857a077c7a845498a9e18a42a45079831a124a83bc18b20eb199c18a50738d421bea838c0931ea141be3348314a0db19a418a8f7b9ef6124a835c08b073d41a63be854ca0cf051c7cc8492a0cb17bc22b47838dfa1e0a831c1a309294186294854ca0bf124c82ecf790f01416e390869aa0b314d47a850578a7e3d4282ac52d042d39fe80f8e7ea0a702bc7d6854ca0a31794224504f8a52151a826c61120971e2c3a85037a0923cf4057432386060c8a808c6cf0d7d40267288e45072234aa7f3c19d1f213f6601a803703093cfe79f90489fa3059c3b24fb7815a152c7d6c6a30f053eae00980549f5312dc8174fa3868e10a27cdc5e50f213e2604580ae9f0b08847ae853d09d93df6015902e9ee314d410e46e98dd21d6a79bc08f1e6d1ab622f86ac9edb0c1c7d14f47895e3d1a6b2c3091ac93d9e0d68faa9e9306347cd4f33a03e4022790c4b31ecd3c061148f8493b70bec7be47f9860a40da3d8c38b1e011ebe0128fd08f5b40443fc47ab86023f623d4c3091fcd1e8680989da8f3f08d47d4479b85f63eda3ccc4f51f591e462408f888eff0c9c7a4475980563db23a6c66b1ee10c5e17d8316842b0c0410a41e38356078a0f0c1ab03c10dc619483708e8b0654799449388fe124a19ec32706790d0e1938342850b0bfc14241b5835206d20d9c1a90365085e180821685030bfc140423f835a08fa37fc2fb1e410c4e17d831286230bec188430f85f60c3a1e4c32b07910cfe193833e86830c9c1a04345864e0d121e2c32b07890f3619583cc878f0cac1e344478902111a225c48108950e7e242839e888b120422246b98dfe1ae237ec6ff0df91ba637f86e88d471bfc35141678eb2059a358c7590d611c9e3ac87268de31d643a246a18eb21a82008c6f100211bbe37886ee8d2f1bc434b46dd8de21b72344c74d0d111d2e3a6874a8e771d3439d47318e9a1cc23bec77f0ef91c963bf87248f171e843cf473f8f421cfa38ec7a10e391b963d086e48ec31eac3b0468b8f561a2a39ec7ab0e791c863d587208dc71eac37147778eee1e2a39cc7770e711c663c887188d331e4434c47378f361cda36ac79b0da91d763cc875c8d031e64340472b8f321caa319c7ad0c651d963d886328ec71ebc31947618f5218ca24ec76109391d7e3af849c8ebb1d7424e46bf8eca127235ec7630939059e35e81668d771aec0b346b98d7e059a35ac6b902cd1a2e35a816680231a2c00846898d120042340c68100210aee17e82ba857b0bf415e4449890211221cec48507390e8624283a087970cac1e54ded880237b2813c489204d405e18290169eb712247ad4fdf86063f7a191c1a506453f861828fe09feb0ccc7fa5049832e3ed27bbc6691eed3f2627a8fc89f3f0cc47cf4fa186623e827d3c5791f4d3e0e1988f82a08f067c24a4f938662)) (q (ReplayFast.packedGroup 6 0x712816c4bb09bd3d962de914e98b707ac09482be97d71ddc11f8759059e16325e0c77716752c0e1c18b0296e3062c8824b4384f62f321e5c0cb0ace0f2a3b2cb430ec90036006823e8f2f1bf43cb49fd93fa280c22f88d0963b1ddc3ba46bf847e1b7435f4b118dae1baa584c663062d2b5625285a495972b5412f8c5b05f2097412b8b0915962ecc58c8bc1176200ac204902d1ec92b2e12e825f021a2b2c58e81f71622466c5894b0984ae09741308b0917d62f4c0fb8b7523362e6256acad51606095c5e6825d17ce07dc5b88b9523370c3409981c906120c0c8cd4ad584062b5412b8ae095ab09740fc8ad502660c241818ae715ae0724105830d121d316e62d84b709662bac1018c0898b7468c25a82611612080c62d51a384c2303a8d0c01901013d961fb85631ec9467e2008336a337082c4874a918b92137a447c88f004a0084575488f955600a454844dd89761372389c56d1fb904ce099830706121c2c389468f804a0cdc34780508e27223c8cd81328d7b1c4c35e519d8d0e1c42808c4f520223f228cdd17116720d928ccc49f0a41465e17a8520a32b16948c9c4a50a41278611790950da21eaa14cc29913c1464627d8f92a31f029c028518d893e12e47c9839b0681462e1cd877ea313141c03581f2a2f3151426e510da21a137a5dcc4f30eb9223e0998b39060a18f4183864b06120c0c822917106ba06fc0e08b3f005a005425084b90bbe094c3d08b9d17722a948c48bc1111e159c8bc5189881a042c58c517987d20d0c388872f02162c6420691791781461e21e8a6a967712bc59d518586860f248c1c72f0e212d562198a7e911f2ee420f8bc0910310d421e8880910b2214219888e96a30c1c184870a967f18f4183864b06062cfa5a1c485011a059a59fc2b50b42175a59dc565117d2ce61838309038f134402281c6966f13ac2eb4b0f89f63e0a568c3e920892a660098080951f0e8c7ab48c789760cf2460c545128922fe2e184030b1518062b685a485f30c1418382b981b615e4129427f89f6148213ec7730a31083651c82a313b104ce32283050c7a0c24181813303ee080c0ff8b39166e2d445a1820d167e09ac12b8b550c3a2cec30282b71272264c11289f2841b04cc0ff8b4303ee2cdc59c8203060a0c24181830d04fa098459d82b7131624b411381d5041a217a13ecb4316720c345a886450c7a0c241818b550c3a18144d18949044e075443c820d81762a62099d183161e2ce445f8b3f118e2d0c17a825d04e208040fa82f316762d545a88b37096604cc20181378aca031414d823d0dae1e14154858a826712cc5688a8f060a0be4183830906062304099813708063f1c496891f121e252415c827d04fe083c10686011fa13f1e2b280c5053e08f436b87851f8d230618383031181231e59f8b39161e2b440b78177060e0c0c1648139061a053c460c89f053e230245fcb3923062c3c5688645060a05bc0bb83090606099413582571686053c5aa8b3b027222fc44f88c711660adc1148b3711ba07e4800918516a122fe5a18305061222fc0fc8b37056e227411288b0917f2d545a186450c7a0c245a8861d0c0a22fc11288aea30b18144705183967209bc5a1825f167609a459f8275060a18f4183864b06060c348c1918503f22cdc15b89cd0542176c4f8518596862cfc5aa86450c7a0c1c325830316a2187430289dd0542176c51e518384de2d0c12f8b3b04ea2d5432283050c7a0c0c49682b7166e07e45a8861d0c0a25228c0c4bb00620d0a8bfc63d0c96177a8bec4bb1fa545ee2b3917981960f228bbc63d0c96176a8bac5650b153fd62b68ff4a2e718f432585d6a2e30c1c1849129807206fa84ac52b22513c3617e85e70ec11fa63338195046e42522bbc3dd08550f0619987e30fd21fac3f283c106d2118478645738aee15ca308c5e70c21444600f9023222145be0398189028d436e04690daa2db18dc323855ea2d7057c2255169825a17ec22a51678cd616742ed51658cea176a8b1c08f0122007a8b0c675208d457e8398316a2bb045c8adc5e7057545661718fd6a2af196c22e8492a27b0bb419043198342024c18c913d1ea144ee23d908a863307dc18c504b834244ea309d04b0c25455615986771f21422e167908aa24f0b3c8935153887a10cc53d51519e72007c1218290a27b18e489e514b848e0b0a8a4cf3b085129d621a8a74a27f16a4142431983420c6489dc2e7063544e689c8ed10b8e3c7a89cc5c30b923b4a18cd1491ede44fc33b867b012618e411080390cfa18ec31a8637034244e489b8319055a0d7c7fc8f3107623d5c18190b703ce007c134826b228e108c20c914b08a229545008a8b12020b3c89d4a55886a10ec52a506189ae41828a7c107085545362f2904ca2933dbc89f867b012618e41108039034244e489b82e703d2079c18d82ad06be3fe4290826904d6007c1d88f572292452e08e814ea293106c8a08ef59aaa1ec477a83911e21451e06c80d5030942d649a897d216a22aa47ec46f08e2116c47e5145879e108a8a1c0f3029d4506237847108d623ba89fc1a1227b0b9c190513b94a22a1c5458a7f211a240289ccf51043618e429e8f91055a3fb289bc2eb1f7143ae32e85e508ca42ba372c12105890af615e86e50de90b9617290eaa0df066483750898bd2422289ac1890cb2) (ReplayFast.packedGroup 6 0x6a2595c48b091213541998fa703520dbe25d84bd164a17842e18ae9092e126c2c587850dae12e40858a8316560dbc1ab8b4917523fb406291b69657170c24b849b1ef92c961358ae495d312ec25e8b2515d21782592c4d5080606a2574c3e9097612f45f58a8507d62f92572c4d5035212f425d810d14d92b6e5d4835116792a16245848d169a0d4460d4a83891612345598351153529b6245848d177a0d445a049fd891612348d949bf8d821a3238ac6970e291e5620f8a6c8d4f1a9c57744db8b1646ec26d43e1832e3cfa1e1c1ab095a2ee20d4c6430c7627f454291c3150a27f40d482750786317c629860916a50f0e1e186030c0e2d521e1cc4f0c0a09bc5f041a9950a27f402e8ac10c9a190c31d817102f2157c56d83c303522bf462781ff03ee15141908be116de0b1451d8a05061a0adc3ca43c38c9a060c31d817109122a0c2a28b0703fe07dc1908f51137e28c20d4cadb091612245748545160e06a40ff81f7165e2fa45b98c3715ca06ac19483331f4e0f841e18baf181a158415b84b120212ba62438ae895b712242468adb172e2e3c1c38fa117112ba622d8a8895cb30dc2218c46950b2cac4fe8b3500ba2b3c244848d1f420e1c59249fd80ba27f41018ace93fb27f41018afc93fb09d413786430c76187c4fe83811582192424482690bb2080c5778ae9161a2b941f086070b8a2be42218a8493fb46bc1378ac10c8618ec2438649091230c45ed827504d2187c61d85d9177e181c2e28a8b08b62a1202ec05d235e2d5c4fe450d8a1a13625c9c6030b092d5e5ab83910726300a5abc06f0c7619342af8183090e05c4246835f180d27f602e8b3500de47046278b730c8618ec243817102f2122413a8c5f0c3609bc12f82c517d205545d782b70c0e27f20d4c48b091a12f425d81a896ab09bc5f44b5384de2fba0d9c4bd005e074c0d941a9984a0d445a9405d972601745e581a907122b0461d8b570b862d525abc63b0c92175a5aac3e1185a121c245848906a6305c20f8a6d08b629ca524d117073d1e5612f8269173d0dbe245848d097a12ec5a3835117e906a602e8bcb158218ec32485d714922fec60985c316ae2d1c5aa84bd0352170c1fd84af0652110c5ff83c306de15843ca4b579826170c1fd84af0652122c244848d06a22fd425d8b5508862ffc1998fa707862e9c1b78561035a1e563ae879496ab121c245848923952b7e1a8836494930e3c02e45e1891612345ab835118510dbe243848b091a0dbc528843314910f0e245848915bd01765e58ac1091612246188c5300ba12bc61983e918860f0c60185e1187e0ccc7d38bab0aca170c81745e198622f2c02e8c331582314c62185e107872b0462984af0c7619241f08c3f0bae170c5f28329090e122c244848d1896107c60f835106ae2d3c55e81a9005e074c26f87670d020f0c5aa4c4b891612242468a6d06d22922621c3e917ca000400280290042300c55e83e106ae30fc60f8563083e4612619cc31208a30ca5f2c48b091a12f425d8b4f06a2307a5e5cb930db22f2c5f28c33870a300a603c0c107792f961c48bcb98620e3c5fd4b93964a0e245954b2f891212347d04ac198962b04603838123692b065c98ac108222cba5c9cb93215529865e584870916296652c843314c12f2e243848b14ab10f452a4b9395822fac62183ed158209ac560817f0c7605c43248bcb18660a441388be5063e2e4c62bc29f054a274a5c9cb93127930ce1308ac19582301c8d88c330702312a580c56320563d82560c48d0912315c5808fa118660d7c56091cd1895315e62b8c330712312a597cb2f06be042c5604c57a35e315c1c98c4aa39f10f452451cda39a042c2218b2f07c2310a8e6c63b090e122c32484890bae461c8e5cb5514d9461e243848b091210d48c351c980763eba8e3c40b17d51a1e343870487c310341f051c589161224246837906ee006425283e6937f08b44df51c384de18828e0c489091a0dfe035850706fd42ae8228c068c1b42ac30651bf891612248dc502ba05616328dec0f302a5434e04690d297270c345c951b5a36230ca834d069092546c6244848d1f4246bc580839118ad3d0e7a18316a0d341742a64feb846e24fa7a1d0690df11a9e7f582751fd62c042588b0d07fe170c7a1902f23621a9c5744f43891612242b0856315f22b7e06983e68d4f12c4353825f15ca2b7c8da85651e86162c8ddc7770ed93fae58084b1159e00ac20083370e0a1c0c3bb86851fd62c342e18f43236a2b9459d825715bd3fae5808acf005612c420083370e061a148dd8f43236a3faa8ddc5c91fd709ac57243e1891612241f04beb8ada3faa1f0c0d307c11a9e134826b04ae2b3c5868adf005610242b280c5066e1c0438487050dae1a9c5f551b986663e9a8dbc279047946d60eb8adaa3672bcc1a88ad2a36300ac1378acea35f1224246910589f60dda7a1c4b1091612348be8af306a23d0c56950a988f601cc0c4865905a208dc85491048e0f17ec09682c4800f12dc3c2878d0dae1c1c0038336a15f19742f290aea1c7433c87151ad9a16365c1c28d949fc30b7c7f051798ce6177a442c1d922f1220644088848e6300cc0d946db8e621b6a8d5c5c3087d46a62f78450a34f13ec1bd51a58b0a145426c40c98a0e0df202cc32b0192016434051a3897600c41a0514f850e))) (q (q (ReplayFast.packedGroup 6 0x474e148828f0206070a8e8c3d1084d47362cf85daa3970d1c21151c984820b0a319c73f0c65470e12e861ca3831304276453b972e0b3c08b86e68a6f14ec29b51b784920b0a8dac3d5164946ce320864707a2166c2bd51b187aa15ea8c3c333065e108a8c2c107052a3d7c8aec3330af212aa8a7c245052145362f4811b089144f61e88422a26316043074a4986d22922855c4292156108a88fc979087a25fa88bcbab0f4f43b45db41458bca046430787a7028943e621e89a0a1e3041c14a50dd85d2435a864c193031e20fa863c66112f525a621989688e2b00c48c0871500a1431621e8974a17305a422a49e585520a6c4f250ab82020f92141c0f905053dee22b8451024e3f7237fc6691ef61bfa52bc43314ad30ce61984dc81af035c0c250a59eae3c9e7938d4f1a8a0e0c6a450998c12181476750979a0a33e41c58c76897f12fc1a25087820e0a4a79ecf3d01511cc625f87309e273c4c6b783851e0940fe0c582d10f3540be39f86f4a023046488a912aa00f1cf45d54fa586a23e9410d4ff5950e29de2198a769c2b10d449f4c939c2a336c0e68c929c2b07640e58e149fe3251414d89269fa310f44464fa79e0229927bec97b086a259a7b6c95d087225d27b0c3d3003d3d4e7808a6508722a1a79fca350872287279bc04503853cd621e88529e0310f421d8a5e9dab18e432385de98bf0d6c2144c538b5203e47e84c4b807200dc14a4c4387160e7a61fc17b018130ce3b78050985b18e432385d6985304841614c1f8126086a60dc7550efa151a60bc2190a8126fe0b48175018106ce012802f036626fc0284c138336053a603c3a51f252ffe015840917eb15947d44bef8aca031411f4beb833603025f4c0c50c852f960ba8f3696030fdc5804be18652404207ec48301f92f6e2548f6c96a716d45a94b9389662e4a442c4ad11092f6622e914c93c314ac4f04bd1832a425a5e5d1711fe12efe1ff8b54977b13045744a73887629ca54dc19715352ee6258903e976f023486e4baf85c242e25d5c11b21492ea60ca90c4974f065c84c4b9f86023c022bbc5b50aed2e5e167915c971f0b8c8784b858316431a5b9c19f21e51ebe3378494864b0c943d7479983561e6237fc6690dfd2dbe2078ff496cf122479a4b5780b613cc0f04b55896e0cda5a9c4a91e76007c1a78428969f16f488f4b4d8982130c3294b4b833a44f2141c5a905052d261708b4783ca1c1a5a0c06500c23d4259ec49322460e82595c3cf1649184e33285150c2644b2592c12308a92ba627b84aa807f00fc0c2439d81160e72572c2af03812b6e19784d10bd92b4e569838d07063b8a569ced7070e3b52539c439085e29ca29bc53709552a6e117808921f241224edc66913b52a160458529074129be0d2913094c318e4320861a91e719ac2eb48f188b6412245fc5a10bb919460c590c88c87159411e417f8ca205fc26a86428ca3015c328817f090e122c0b88179091222fc20f86d902a22304238846714d52306243848b091223c422d88f2917f19440bf91c709aa2be402e835f117d19460bf835f09aa05fc02b91c70352194445fc10b1571194632181a9208a2cbc20f835f0ca2042c55a4651890e122c244844314d611bc8c38a6f0b3a312a321c1a906be042c55e43c3883e45ea0bfc4d502fe06a21abc56d07cd05fe1ab88c114c23fdc0bf80bb238a438a0bfc8bf0786122c258802b066e1c0c342836f090e05fc26c843d086a0eec538417f91820d5c5308489091604341998fa70a8a2a140fc80390ca2060c0bf864904d6190a542c26b17a12a0e1dd8ff694db08d40574a618786037c31d864909aa1054530826b0bbd230602b833b09aa0d9245fcb3d04d604345db4357917e2d2c1ab88c1168d27f6000833691830e045a7435786be0d5c54d48bf89aa2cbc569805d169e22fc5a38b2f071e2b4a45fc35f02162a6a2f0c0c50aca3d4c59d43c395a20f0c200840318250f0e1f88ad107d22fac2008bfe86af1354195c10b0351015e26a81a900ae042c541405786b62d2401c805702fe18ec0b8864904d609841388a6d063e0a445ec8b85037e19440c1863b09aa075c186821f03f2309481c88c080af015c251848b091a13542f084af06560d441ab8b470b8617841ff83c31efa06a21e1c48b0912158c2b28a851f4e2b6a195cb49007217841958a6d09aa06a412b8adb018a15945748b3b0f0a1b5c11f88bf056e2d9a195c4d50352037c5a485e1095e18ec32482970b8a17644fe8277237e2a14195856307ee162c1e1878493fb19440c1817f0c9209740fa86438522087a1e1c5c509aa06a406f836f02e205e445f8b670c860f0c0a78203184922fe8e081f903ee305c612838b13f9190e5ec8171052e18ec18f864302f20b1480381d71709015e26a91c9169200e445f8adb237e2c945428a6d03523fb4843820904c217842e285630486091457284af07ee162c5fa8785065a1b1c00f84ab00ae079c27781e116cd2b962b184b100560fd481748bfa3922d2401c817f0c9208ec45f8291038922fe8e48b491fda2cf413585e1095e2d242b28ae50dae1e1445f4b25a3922d0256dc48b091a2b6a574c26517b12b9613c82871752031411e436f8c92135431d8b250bae2ba457284bb097a12e45308b2b167a037c085836f08322a0c1ab8b41969200e48a74b3d89aa) (ReplayFast.packedGroup 6 0x13fe27f8c068aef04042bb46bf835a1afa280c30121ed0f0628086410c720f0417a861d0a83168c82245018782409c92f926524f6191c1dd80bb0762150417a82070a02305c7ab828f0f423c9a1e0c3b9204e1f5c2d190450a3e497c932927b0c8e0f0405d826103f20a3c82087a109961eb67a98f3f1e0208cc21e87d489973934722838f1a550f0631c83b9204e1f5c2d185990a3e497c93282f500a649ec320864d1796132c9398ae90a7e3d9419887ad1ef60f0405d827502ae47f43e992ab046629da955c3b90a3e142c291927f14ed4aa62e385c91d1149c693883ff08023682953c4ff06ed48069008a64a49349246ae52a592ee407e21a89649e6710d45284df19e66407c20083ed1be1295e52b8a5ea5473a047428e3b0bc2366a950c17308a9296e233847114b54a7e034844f025d355e1fb8d56a53b26344cb82cb116d4a6e094922aa533089411989aea4530bd48005027877648a214ec29d12453dee7bd91a700323f74813529784ae0a5294ac09301812e7e0468b9ea527132c0e0529183ca48aa947c4331449295e21c8a56a51b0a7c4eb5275853e2762936d26d044a08cc4e0525b83360552929d25b1469417e332905f0a95490616589f4a46b243c86d893aa4530bd491486410c7249d430e85a30b3e47049299241208a48d42808206a4eb497c27b92652382494c3eb85a3247e49d23ebc64105ea18e430f47d38fae10f43e947d58faa250a4b4c43d12d149fe93f925ca517090480b52898866259a943c42f12c9306e3328c1b09254a163ee8944982f132c60b51c3995e393c0e98dfe98c731dc0e88c628a83190431c826123850e9e26483a70a814a0e93f9074a503170c5fa527f8f06496293ed027234d2c0625b8b00a4f706841758fde960304e458041b3841606ca93cc911127a08b44ae5229877648a26e0cdb31b820fcc6dc52298c720bd432086212452167c8e085a3208a13dc0fe9279183e48d293cc59f23821664265925315d149de0128bf4a4eb411491ac365076248d2939c4cb038533f60128fa88367074c0d94cef99de10241fa8ec899df3afc1fb8eb8990f33bc6418c8707e6323a677ccef08120fd467e4cef99ea0fdc67752719ce2100c6ca526f8ac61632936ca33045226723eec935059622aa3eac975045a24523e5c7cb0faa1fcc11487d88fab08cc11287dc8f971f543e5822d0fa149ae32086390c3a166480a51e78596479a934c94311520b2c49950698cca41a2933c59f11e5499631c86472399498e01584091f5148862bc9220a3fb06448fe51e7822e2dc279fd1e71e7d47f60c991fca4c3168c209525f8c8218e4132826b0c3d477e320864723bd49763338316a4b710d451152598cce152a82ed05d0a91495e06880f4a4ab042c6d85253865e0cb41b248cba4a60b3416888caa4a7280c1658902a4a3036c20c524f83ca4936090924b85c20b123d2c4650f49492617a81e50492405a923c5e5023211a4224524581a615ea921c71d0ea1490617a86410c72187491fc5991ab91ba689686e9216548be0938456a0cf419c16682d1119d419e48482cb140d3be623784929deb48cc43c44bfa45e08dc25f4d55832e419a3d8cd551dea1ec41c9838f1df11e9632e82cd17561e94308506780e611c4833523d886a28a2005c00b068548ee07981568c5311e43145233a4662094167885ea4731454308523782d6125291ac4c90a813aae7548eb307063aaa919c2cd05a2208a7d3c6410c723e9a918c191030e2092917c4bf04562722916c4f70a4148ae16d82c4a437486c43c52298c8218e410181ff0c39489e3c5860a9e7b3cf42495225845628f2911c347169d488606d83e4a43f08bc459521d8c82191c16d91ed848247b416144bf947608bc4d14033806612fa90dc859045a2252893c659224d486690e9219109d3f967f2921aa43b487c117822b14493f967f282372439487e4cc82371371486e90d888ca43321bc11688829fcb28cc11589c09e4748647918a390456271a791cf231fc9486690c8892a43b08bc4ce521b90a608b443952199e4621da4ddc433137547a621e91e8a42f034c20952158696011a909c2f301da053a524c4851491484616d824118b547d63338312a3e7236c4f682cf146d3fd606980f49f4f168c30f428181f20a02780cf0123ea10e49004f019f4e3c0421c91f494ef3fd421e843514e126de4db91f314ee47d28f9d1f3136f10f421a89b6a3e747d421991f2a41f0e146ec4bd98a2a2f62906c5152099482e330866314650246048804693cb12ec442420d93ca083247cc47108b623e2904c515146d481e28081f2a40b066c03f80c0987f05ac61f52038122040c0235201943a08b44d851ff9476237416789eea293461c8a451fd830e236a8f9c9bb045a289a4dbd1f3136d47ee10382c303e547e63208647095215ec1ec801ea3ef13fc1bd51f5950e28d411689c2a3e729c41168a2280c7018c0308184a3e310b451351ef84823f848f6c17305213d861998f60a3d7006407a51e7887a479a8f4c435136d479e21d8a18a3cb0bac7e051e388e23d22614c2dd049230a28f0c431127d477e2cc857a9ecb477c7b2832f1ab9477e1998d5ca3bb0acc19151db8c72191c59b51d9976e1c9c37d51d787b615ea8eac4a1094a1502319c485175617a43194b1196220b4a884c2492211)) (q (ReplayFast.packedGroup 6 0xde2286c1c50e1600f47a84343a1be0e4c6d4835d1d320e4c36c8ea31d3e12cc00792ed1d39003e20f84bb064e170c1f78563220e003c00483430e221a0c38687770ece1d7c28685849d330e4c1a98e98a20f158c25d84b3083e170c1e4872d0e561a143c291a4a1bf0e4c085835f198d41de018841f260e0f1a839d0730155051e08b82cf028d40462349010a0bb4174422823712914176119823510f1416e24590de9e970bbc86a444b846e4a0a0adc3690bd2046c5d5844b0e86056c392839e824f049c1eb84529e3f389471982b71c8502c616d8b46815702ac0ad80b09b8305cc1614b718cba04642348b7099df022c3f44a858116416c542444b8926441c2254c4f87063d2a15ec2cb20ee045c15e46c585660c720eec6c5035e0772618c67b0639303e2fa91b698130bbc9724c03834245525fbc65924712fc6156831a97ab41748244bb39f2a2eda5d1c59f0bb92dfe2d985de96c733bc6e04b2f81964b9a58fc4fb06f92bf625a84b1096e3c7a575c9810a412aae1528a389303127c27648b1894e1482447c2f3040d1cc67af8f308d9b2d3c3e987d681af0c1c07f80d70d8716cc14846c184860a3234ad0150abd05de0bb869515962e8c5758b7f11621b045b18305061207fc5ea82b7121905de34a8acb17462bac5bf88b10d822d8c0bb8c0902661914182863d061207245d981ff17aa09ac15b8c0f0c3a18144c94695916205dc5bf813300de081c34a81c904ca2eca34ac8b116c605dc6048b7f0d822d5c366869500de04cc3618aab111e00bc8c746c391622d8c0bb8c0916fe1b045ab86c90d8604cc398835b17e122c6184830523122fdc0bb8c0903ee0e2c575417795fa0b245bf816f02ee0c2418181f904062d8c3608aeb11622e8c12f8b1f029e04e4459830d04ae2eca458caeb059204cc182816f02ee0c1c18482b7130209ec5d98269163e053c09c88b095fb08045ea46c18266082c5b144dfa27a342c09e8d2c836b12f413d81d109be1d9c36086d7036a002411e4abd957a300c9908c31165e2bf48d78391189d4c8655e8c0326420e1457e5321957a300c1018383189d2af61af835d06562af2619c0a718654c7e243848d01760ef298ec41f23014c6e33d855ea613048c0cf815297870acc98449df8b2612aa3ffc3090a7a194a317c19b00fe05520b0c56d081616920aec48508fe290447287ff0902292c2be862f02c20574315931b0ba6277c2b684ab263e167c52949df890611fc2428a471ebe277c98e8bb507da2f0a98fd11305920b3c4fa81ed0e0d4c6e242847f26354c7614f894ea637294421d8a40a22b17cc97f84568c1f4454307531983420c6a98bc07316e14c562f984ab06e6115a989c12d0bf60b0a988c5b11f451e5e3cb85caa22711e48898628a5ff0cc497f530f8ad615b42b4817d084d4c361ff930088b304ac093801e86eb0f3c6149145084a18fc2dc81731e7612ac1ba8458a15b42b4189530ba2020c4a84fc12d213d4c26175831e8be717cc2fb84aaa60f460c19f530580d20df22dac4c30b6a12aa981c06701014c061fd8c00a5e3231c97891aaa5eb4bd497b52ff89f612aa02fc4850902017c27a837094d71214240848308fe29ac1a38a4aa5fb2e9412c8bb4a5f719cc96752f9802a03d28d5c48308fe46aa97bc4810906158c1e252f58e561cd2979d18325dd4bc639c8710918f121424188c6a5df120424180c7078d4bb62069044a5d7034c00f52e980620cfa973c56704794b96338831ca5c7181425985188da7023436946ff83321bfa970c51b0955032603580c8a5bf16e421452dd838a0a2c32946e7822e1b9c85952db8136071296ccf57012e0dea2bace831cea0e2c69b45718aea15c4329442b8b6a194c2ba842a812f025c7a846db898e07122b5c56b0ad2194a321c5650196190c36d83c8a5af17c416352d581da408a82ac08d20a94b4e2d785ad09554b4633b82b31fcd152e294854aa2bf06548af52cf8b62175a966c195009e08c48afd15f015d4b2e11b925ca59313a42f652c78bde17ac31f88f30b3a42ac1a685eca58b167447952c38cd6186a960c59111e54afe2d88428a57b4ae448b88410456251295dce8507f239c2266c4cd0ca54ae695c8237045a20ba95cc90f045e20d295bc67509294ad600f902300720882959c947108608dc4bd52b1832a4a0a1abc41b06ae105218ac19506291b46295854b0da2085a369c52d21b61b4c10b52afa2be02b2956c16d02ea01fc9099162a557190431a855ea537139c2f652658c6a18fc2eb525f8b3e48c617a8622a417434c86d86d38e4e1b4a847c17f15810c46333908f062147ce24f84f90baa13b2619c0310a8a12b40ec8c32a3a347443338237108a20cc9198610a3a32524884892d0cb218428dac3690a52196428a84650bca151c3c086f10e4e112c8cfc15f073d453e44c88ab045a227a8a5c2cd113944f609d813f1b2544d603591892296007a4f4c8d313d20b3c50a5109913e2524167892c920f0b3448348cb919647ca87bc6650cb628ea3ead26d0fa942867368d39070a39da011c023233d421e117913483d707ac94d5027831e48c27bdc5b523a13d9632f920a9e6f16dc8a7428385460a0a780c5fb221130a62da913c982f14b48504bbf804a2efa603c5f323692f2e2fa8c2895d317bc84147d78b7a421a3e9c4d11e6d) (ReplayFast.packedGroup 6 0x6c0ad87fb002e1f6422d8369176e445c39187210fbe1cfc3a786270f7a0b940ef920b07761f2a313c7910c4e3a721dac3b90037056c3fd83b50fda1ecc00d90fb01010ed60ad87fb09461fac3d9806f002e0ed43f987d90f6a116c54d47b3802e0ed43d9832d0662438a1dac3b502b61fec28f936e876b056c3fd801b01020bdc28f83b50fca1f0e2d18622876b0cc40ad87fb15d21fac28f82f708c2056c3fd866d002e1f6431085f10fbe0ebc88b87e282b71f0c3e483b50fda056c3de845d0fa11f2628583b50fda196c0ad87bd002e1f649b9936f0fd601bc3e487b5032e2a6c2498a6d0fe51f0e3e187f302b61ef400b87d926e61fac4588a6d8e9e1c845db83af0fc522c61da87ed08de196c249819707761ed23e4c15b00fe1ef23e1c543076a1fb40ad87bd0bfe4dcc3f5845d0f8622c482947c3802e1f6429585430f6a1ecc53643b582b61ef42ff93590fe622c428a815b0f7a4dcc3f5846506623c441b483ad0fc5056e2ff815b11620edc2ff815b11620ebc5b3415b82b61f245b387c3076a1fca5b3c7ed031a196c23d80170fb20cc419987e309261d3c3a887211f2e1e2c5db90db0fd6427c3ef8147071618423e4c13100360cb419880810f611f0e00b87d9210e0ec43da415b82b60edc3f9415b802e1f6484383b90f69005e00b8b6702b60c643de87fb1eba1fcc3e187c90fbe179c28a93531fbd1f263e1815b002e2d9c18c87fb1eba1fcc9be87e30f7a0cc4199909f211a1faa3e1c01716ce056c18c87fb0f7a024c16482cf0fbe424c0f2821b0c820b041208ff8894f1f0c25387c882b7005c18c801707721fb49be87e316ce1ef4238801721021f7c1dd87f30a5219940ad84a30fd542061e0909296cf005c03f936f002e0c648408b6721f61fb25b3d37d002e0c643f190810a3e1fcc294866516cd42067ae88b1002e414e03f936e9fbf0ee43f64f5d8776005a408c18f10212fc632f808b0a5208d426b905294db065c82f4811809e29b2394c64704391a8e0b4831e85d306741748bf0802f1a8c3948016901f0cb419980f308290bc60ce82f11fbd1ca61768fc121ba1ca200bc6a30036020400b44a7894e20623f0c32d066617f62d08412895318d419044a788be204200bd36f26fa005c28f82ef1f820ef2251c331066646a200bc8b105ce19ec29a90b7061212a400b84a709464354618816902da05c488d8f5d0bfa4b720a2c80f0fc20b3c0a247c38f8611a4239880e8f871f1422e87c2a00f07941034d63a10243b43c846a39ac61fb41db86a29fe701cc0a34d638f6a065c9be87e30d46006c1988d6301024dcc3f5845b06d2080c7f9903906c64de467b4ff388b64df43f186550c6a124c927874f200e1f7a6b1d37d0fc60cb419887b11fe61fac22d83691ac601cc3de820103f21ee482c4ff386620ccc84f9373223611443ef87bd02ea17bc82c87fb03be1ba23e8d3730fd51a8e35187d096cf4df43f1833316ce2e3c3f587df08b6056a351d37d0fc61fcc3da82351fe61a8c9bc87f30ff619641968331116214546798cfb0a960e143c086a10155184616786108e534df41de46a386620ccc35191a90fd51a8e3da93790fe608d49be87e301160da484087290d46063c057537f80e60f829bec53f065e0cc404f83aaa6f705cc0b58152a6f31ed402787d0a6ef16c48c3537582d212529b9c12322354dc619783310a4614a41d587fca6df0cb419887b08fb70cbc198808901161f6a9b6c43d08664db440485b110014db6219918710014dae2d890aa9e4b027c792536984821b0a3edc7fd1e4a1f6a9b3c4a109ca1a529b2c11d01da054a97dc4eb25f54d8e0ce82e902a54d8628a905ea6bf0b9c1568c30a6bb0aac484535b846e250a9acc679208d4d369a68974a6af0b34308535588b611c423588e8986b0e441c28c34a6a711cc0c6904ca6a319d42ef534f88de11ac4b04c17921e305c49d46c58cee0b9c362534d907e08bc48a534b89ee13e43294b3d811a14b459e5185869a16f48c25349928e24dc166897ea68f10d441d53458b3246529a1c895046228ea9a0c23310d94cfe1188a32a67b357425584fd1ea14cbe1798156886f10dc997533b855e177299cc61508354cde30b841aa66b19ac2ef533389ee13f4838533192ee10ec4ad532f887a257a8ffc43d11bd28168ff8907119a0b4450249078596241a995d11923ee4caa947d28f14654cb60b686391ea14cae7ab821c94e310e45384e9f87a6040474f5135a3120b6c89a45918b2212aa994d0c512f548662199218a5674acc9948235046621da994c893046228e2993c87b12ba08c450d5325846a08dc49e532384ca081a952c8a9087a22b24b4c96925494c8648c822f10853afe08084269d733ae41f78ebea60f376c1fd8dd6a5cf10041ff8dfca5334a644cb8229143548e691c8227044a21b291cc99704622132619c4a51865267e0fc907090ab1e7c42a8227044a21d242ac8550462267a8dbcf31234b090c7b14fd585d23f528c7c095011e0dea8aad10500d90f76197834d0202109c1ee84aaa27b01f48f5510785ce30c2006c2b7001a078a878c7d31e62415c7b18350a1bf024c1104e9f8b62109a74ec18d08be124a0dac56503693a662de90f09d2b07b42fc82c6986707a46b247318e620d421a1c34307220e4c74a475f804230ca2c2c0c920ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2b020b8d29b160e0d7402e80df082d054694d817102f210440a88acf166a311c5838c25083e04ec4604acf87262b3c1af810b15294a6e94d8c0d07262bba94dc38d071e2c1a1f2c3e50ada17ac30f528b88de276a937d2590bb50c7e6ae90f285870ab416191ed052218d418f526b8cee0c7c361526188de1bfa92cc5950955492621c843d136110de9988437247f10e44af5227845608c448a52158fa62d3a799cf3309d6473e21991ce9e67291c2758f32a4271594259860509e616343c286c70dae00328c0d18103b61eda905c7050e061ddc3428f46a39b19745e851c98a5614128cfc3931cdd4676237906ca12b196428a9094a30f16c42ed50378a2a49fa7f9c469206d29660c4847b1fe51ece23887b294ab0f3c21247a78f4e1e42021ca5514e6296201fc043007d459e27484aaa0f3199483c4f8d80e63e328b1c12d0bf60b6c8e4515f88de3ed2772cee5070e3baa175c6710b460bac30f5151813a007a89ac81d0e9944ae17a87c2a23b07b4255433380fa3cea16ec2dd066529865309166a06f0464828902f207d2986962859d0baa2ef453046bd832e40da1a0c6bd0681446e26384c5008e007a225c4650a52112a88ac6590a2a44aa888c6470c7217622e8c49502d60292282c46f26c1138e17b815689c3131c2e885cd0ad6141425544cd89c6125c27044c98992133200bc017226943de00b933c8b23005c2c850f5802e4d9a879c017223943b600b923e9867005c61950cb802e4baa4efc01713bd429e00b9114a147005c98a45f3802e17ca1bac01706e916d600b85b48d2b005c34a4459802e116284fc0172569427600b90f4a103005c9565053802e4b22814c017258d408e00b92d2a043005c96a5019802e428a80ac0172535401600b92e0a003005c9354537802e14da5dec01717793fe600b91109fbf005c8b14fdb802e45426aec0171ab93f2600b909c9f6f005c8144fb1802e40526b2c0171ac93e9600b8fda8c4b005c3124f9b802e3ec22f6c0170bd93ce600b8f3897cb005c5f24f3b802e3cea00fc017003d12ae00b84aa8b0b3d5c2c292a7012d3e2e06285650d7d3a7632c8e9c8dc30654370481787f6205a3c8c4650f213d7632e93568a9b14ac2a64f4385c6432a5b8c2d116e13cf6245930e9e2317bc30d479f8f3e4ae2126c12504993bf61579368978719dc5e146c181fe1b0277dc5ad25813b9e33490f69db70b7c9454ec9802e408a629c2ff18a53ae60cb8f3c8a0308a42804e9d845e3eda314c1870c51184e237861297c306ac5f040fd85fe03f25edc5b717b5296e23b8a5a9ceb04749094ded813a48526ead0571f491b861158316842319bc7c5411b8b5203e418084810236059c62986e104220a1218fc16b063d37060ce90f29ac7148c4014bb3854e135c401401d832a00725b3c2a525992cde1b48d6295d33e5c37a830e95a711c48364a6d831e013c08944a9857e05a425482c094930bdc80746a3830e11cc086853a858718fc31b82d70d460b0a163c0172491093612682c69163210c41d8431107d001e2b280070b15207600b859d0c7e4b24479481b8aa6156c2b548198b5e134a40bc3ff07de3bea1f5c3fb07f20fac77e480f89be4082406c18d08e201cc79e480b90aa4af2404cd331cce0e4473c4807a64e201699293411071200e3338f42900319cc81c47fda12205d43fc47fb8ce62cda3d5c52b176649623a2c745214e1eaa3f9c6410c3d1f8626a88be8fb716cc14947d98be20b8c80047c99e56352a3e3ce83189e39d23e2c63f0c3d18ce17e865f0c650cb6242832c8f832b4c7738edb07023bb23dfc2a90f7b064496546338a5218ca3ddc081040d1ede7a6902c8f6b0f0486f47658f0a49ba365c4af233a1dfa253c19b00fe4a52228c67b1fcd112e39386f106d2467c83e4333848209da198c2cf20310cbe15f82c102d218d418f432d8a5a1d920a2d2270ea1005e1968333002e0514365936c828b10e400bc32f0666005c212816b230e18dc24a9377065a205c21d87c9082605142d18818828b0ccc1968017065e10940b591870c6e12549bb881708761f24209841504c6037c2be83310c7e11440b985ff0cae203c25387c504e6061c1618144803b14a422540178fb2005c405801d22c2203c406843b100100761968333003a1b2e2098275082900763ec80170f8200741968333100203d40738ded1bae0fac6ea40178f6a1b2c3f087bd14de19d41dc83b7075a005c24a819105f605a40b6911b085e03ec3df880710061edc3fe93710fb6046452446cb8f6a1fcc3dd832d0666498436547bb94de005c21a881d0f8e0edc1dc881b21521eea3dac7b5101e1b2e21786ca8f6b45843da47d988661f6421e87e110191fce21a88168fdb3ae41ff83ed1d9108fe2b3823e8fd70b4437f47e5871642ba3f1c2a50fbf08cc4ed47d9891e1ef421c8800812b02541d547d18cba457a3dac7b50f791536333822d0a991f2e2948c1a8f934db440247bd885e10cc40247b581e6168480247b380e62a6a3c8c3691f351b2e21a8808879b16cc147423f81960adc11f86cb1f910dc6241848107990046008871b06e11cfe33b8fb28e470f0483846278cee0c72251c241051e0a3431f8dc0876b3da419b42e58c7e18d42ed415b8cd6473200dc63f0c39005e00d83b1002e1fac0ad84a30ff5005e1da87e30fda) (ReplayFast.packedGroup 6 0x3729c1c535252523ce81188f2a703408c95a8615091901a6034837880f301e400f537d8bde12329bcc0ed003d4af631f92bca41714bc298920aa42b06bc0e086438266190a74cd2151d31116684e815488a71164229537782e601b479c536988b611c4453530588de4da2703c459260927764a4829f13b9380e6b98e0324c6381a9b9c94305362492491c93d0536248a9b8c96b086625e29b7c47108d6228a9b6c96d08ce22a29b4c47b115110ae21592df09554b8608092e0a38b16e48e25297a52e0a4a2c5c58b0c9a10629b3cf3905694d8e534843d14c54d8615582a511bd38661a7801e805f00c40178e18a6af0c1c25590d10ae6474a9a5c5bd020e0a4c12b8e98a68311c44ed533d9cbe32c40e98e00a66b09741328290a663398c2f08d92a64f303c7fe5325a2da45e298fca7f14a2280488b89c2a62b34a41a18e3ea61f04340888c7ca6170aac1518830a1b343441484d599ab24362975c50909554b861e984248aef2d4c1ee85769f1f194c7c752dda3d2270a96ac9330bce25e2969d24913594b367d08508a5970ff46fb52c98ad615c420c52c78c8e18e42ed51e1898a4b7a307c305091a183c8f052c18c9605f421452bd8a1216d295cc0f1003d4ab631f92aca56b408c2eb52ad8a124342953d0230ff5476e29789df23b503060b7818101814a6e46081be849b02f405a8184825309340945287a1a2123292acc2d23e70c2410e8f51007a47ca907c03d03892cee0098b3aa41749646165207853620c28fcc29b125547ce32181c4a3af475c51b51e18bea12aa82dd05b0b7212aa8ebc4331451471e8df8a17942e10cc50c51c5869a134a8dfc439085e288a8d7c365075e0d428c0c5c52301460e088810d191935666ac810d18c145ee1de8365068e010a8a3cd4f1a920e1c6a551318be6475a6b4c3f5081235a268ccd131a420fcc68c50d99ab231aa68bd20f1bd1100e6898d1f0706345a1fec40108060ff478150d18b7616dc255508f88b2115a29ec53d0a72277c61641f183e212aa815c43d14bd408627e84aaa00312ec0bf4f558c8e18e47aa4fe98bda2da25fdc11117f53d5629c926e9de73d542e485c71de53f6631e864f0abd3ebe5b081b317c53e6e81580ea9eeb408c2ec4f7386360c740b690d09eab3ad42e18eb0836b17140da4c13937e304a76fcb690c7e4cd2623c069234d30ee19383291dbd30de0ba816d2042053a612c66d2002157a606c8bf20892fee0868c80973f49546674b89969e26da5b4c59f169b19ac30e4b3b802a427a59ac175161b05b40a94b078c7e18d42ec4af98376007a57bd1e1128d1c0e82b83bc899b2efc2e184cd0e052bce1d583bc95df170c1ff920b177d2b3e21e89c0838f0a1c0e34ac9a04645e2562c6030c12398a560c17502f6037230dc5ed0c3518ee1e0863a957b01b400f4ab990a608944394ab59e761092559d1f91ab92abe39c843e8657277c1954aa3846608a44d149138456244a550c99d141e2e7c4eb4a9d861a277254ac5f308ad04a6094801e94c3049400f4a4d8f0e133634284cc936b03fc06e49578e0e488216bc5b522910b0e12082d70585122e23c848a9183010401e8184836b12bc0da475988121d647ba8b54903705240c247ff8b3643da281c37b06f2140c22a40578432481a01fc057007d1e5602b8fd889c3015c27044c980ae13223b4c05714c11d7602b881a8d4f015c9a5469580ae1ffa06bc05701ad10ae02b842a80c7015c031457180ae15c22b5c0570ad51a3e02b91f28ca7015c5a6457380ae15ca326c057228d192602b90d88c87015c7f4462580ae18922eac0570ba918ee02b8f9a8b9b015c2e6460f80ae3dca2c5c0571ea9123602b8652830b015c0c2448b8cae44c2244c1170bce183a243c18b05964c2c80d436f844a089c437436d86da256c219895686db10e4943432ba046176a0bfc4af02fe162a14cc0291f5106a628f855e801f12bc0074183883e190a0bfc7690f0d015e02b8abc82e3107c0b8918322f505e622e88a682e3107c7b54151854e0a6202ec0f326c5015e0a8805d00ae1a545fd8af3186d01761c083870712015c5678c0c80af0d740a8805d00ae0e241c081710d4e4c7c1958aae82e305c41a9835f06562aca0b8c17102a2015c1c4864d0306122c244832b06be2a545508179211e471c0d78ab90442110c20f81fd136a082c54e417986522b041b7863b0c9212242468ac90bae12bc2e18179157246fc0d48aa3035a159459d87850eba0dac1b68a4c82f3122c24484430f2905c60a88057070e01740b8931f06562b120a8c489091a46bc0a8837680af0174243848d02f21a545fd8c37071e2bdc1de931f01422ad45c4805703fa2da202bcac103b212c40d9805702fe00c461d81a9080e1a3a0bcc32b06be2ad202ec64d0c762bbc2af8aef11821234244817906ee2be45fd835f156a080c57b810b00b92be6460848d091205e41bb8af3871e080c57b4aef91821234244817906ee0d7434a8559186d23064608381070e193431d8c0d06ba157a567c20315dd23062ac838904061a9c1af832b152905e624f84a5200a18ec0a881790d2a30dc1c08c0c8d2b0e341c38bfa82f312941ae869482e305c45838389186d05c61c9838715ed054624f8489091a47147d083792536004c8228faf02a205c41c98af3161a2be4259835d001e)) (q (ReplayFast.packedGroup 6 0xeac734c4fb11e609fa625c40107e239a22f0c2a1056a17841ad825718960ee45a789b7056a178413582690542095c62583b900a602fc73d835b169e02dc183932303ce007c32684191bfd39ee1ad8b4f054207e489489b6917722ec73d8233229d178615a826b04d217841ad8b4f07724a622f0c26504d6095c13482b504f20a847d58ff700aa4f149a5803b13024a641d693db0bc24c8a9edc9c724e207e48d38a73978229cc2e1842a86f74f6c1bd45e19eae17829edc3ad2533106c02145e18bc229ca8fcc38b1a5d46fe8fc89dc9ccb07a4732511185ea3b7a850c5b31fb5391e84f911122e12aae55590a112892aae1558aaa9bff46fc94c43f584c24eca0b8ce471bfe392c1fa81711c654f6692c92c6a7af0a9451e53d38b2a09c47fe820686ff09bc12f837f040d0db68e382a506d946fe1f491bf06da08cc538c42f14e14c8611a9320a533295c50b823306d949e694c92789c7f3a2c69d8e6f1b3e4f4c71f437f86fe46229eac0c92626462245dc8bb11b9312e625880aa7a704e43ac437fa6260dfa9e8c2e71015312e7f78fab00aa427c3238c4aa79f128427653cd845a0a6c485492192420a6c49d4c5798ae25229e5c2cd1265315e116891a9247315c49153c9926224f41668960a77724f44b082d1114544462ca911087eb39146c883f51c954aee79283bc91df23bc95d4e7183f239c29c0cfab1fde427c405533383f24ac2990c23310e54ac6738880aa5530f04916526b8faa0db421c929897ff39547318d9317fe38d2905c51d22fb19ac9c048ef87fe0fec73548c9919223bc16688d49e9b3d348be49c7938e397a79ac893159f2b3c4b448939126482a736c2b904ed393e9548e4f0b86394a71ec22f121527264e48229046a21624e3cd391b3a04e44e349c9912a089c4e449c79cda38f474487591b39224e4498229046a215a449c9c7044e224a567cacf045208d479a4acf9fa2089c567520ba64225ea8b8cd5d0441365669780271b292d4e7ff8b531f4944a6999907107821482850c2a912f53e2e35a8ff89177453c11288ba9cf7453c11488b29ce33fdc820421fa2e200e48948093043d39960dc84aa9c73434480c4e379e720a32714c4d7119d1a9e33f86a70a412a0e3e984d11ba90a861af8a83075e0a84701cf570f6117868d690a10bc24c52694c5e11a792a0e0fc82a094e739c473d83851a7910ae24d84bd1c050a861b182a10ce6482c150867306c6146c564826b25690a861dd835f06c63eac5418f7100aa0054150842b040e0eec1b18fab06be015400a842b22da0eec7d5835b22920d7c1db804304de12e6138841a885710ac1d783b70776469c2a9820118621e8425c888112d2476c45ec231044e49aa25cd1c516a64012215d0190b6e16ec802916c85430eec02a803715063dc41d7835f06c60edc1ad8fab009209ac958926f056a435c10383030cf609a412b91a70a36154c21582070a3e0eec5398881008625a4964900509722f0411392dd239e022c45e82a1101922f621e88bc978342848d68e29096200ac19b8e390e0a34a45e08d3c9c5339947338e291caa38dc738832709ea3e2a71cc3851cf64a0471c52b18776015401b8363256245b49dd52b18776146c15693c4a4df0b9c15a526b934210d44cc51db9c9234ac1c28e44a31f0904160434189ea0d0288ac16b029d40a629891da8eb300ac3ac4aa588ca4452321d053205117d69378aa4849317d412445e989f6463a158c2b124d50ca60d78642823717a408d401186520042889c18722251eae11687aa865b0c0419650618cbe41828c2c23725611d1611587448dcf46145a7468f859e1b9a27bc4f70d1d4f1e8028fb109a53e2e25782b71f154f1615a90d1056a3eac7fb9367252d4e7e8a0939f11d54d5e9ab87a0a7874e34238846f054a22ba9e0c2ab10ed4c1e7b181b922b94b2e1fc92ca802f141c703801687fb0ff498349d380fa007a150c6610cb6272a0a8c15113a60a8450e52cb87fe4b2a921c969110208c41139242a70b48e449e8839045624422b7c56f27091b0e15786c2a77f28dc23a8a18a77b266421889a0a7673ce414853b1a7664ec2921d1e913410e561ca924309252c7658e8518a7774cd410353b98552227a9dbc0130385257e4af82a912794ed65a78968a7670a941558a34a763250c1548976a75f339472e81d91dd542b696a90aca75b480c7e453ab8ae2109a9d4d39f120611d4475429d92be0a7449e53a785ea2da29d2d3a51d763b34760c3831d813d864b484372292109c1a78f60a4df04cc0e781c9153d2a960998b7903962a92709ccd91c9a072c7094b95972a0e4456b44e589ca155c28d902324dd4e9647e936ca747336472681d91d954e8633985d8a387146c5644eb19d62390c0ec8ccea2970e2c7604c939926470a884d14b22120b441658938a29722bc8a5889ea73f11dc23d8a62a73b091c15f424984920b029cdc5e7215b1974856460d8cba18343cd5327a64e46229cccf3b084d4bae7d892eaa72f23f4093914099f733ec639838318f133ee1c8838519f54e56167898aa72719347e453918b3640129c7c67324154e36237847111c142068409204a417482c2af41458cb60514249538b8ce6482c2eb855f0b5a16bc802538988de11ac50f538784762e5a82dd05b091943d633990f4a58b408c96253858ada) (ReplayFast.packedGroup 6 0x34723cac7951192287c16789ea90c3442450284d720cd20666ae85a50a3a05c23cac8c905a20b2c4fd45d78b620f0433586430919164e52d88ea86e70f8c6f8436d8a5614a445a421fa0ce237a0b8c6170c2a2d4a01dc1732229005e1b18016807309a45bc4017807202ec00b4039802e015401c887d0cee2d2c54c4039802e3fbc43e821f22fe00e43ca88bf01e900e61af80171f56020443e821f22c2015401b803900763b5440c8fcd0bba4afc7f78373040607dc1308595264a4ac47ee836d02e10dce8b0835713be164c091908306e6429c9c783bc843f3eac43e80170102087c3ca864b0c7a09b42eb421f802e3eac040835f052e015401d887d006e4afc2e0806f00920994135820303ee30b493286e52716095c9d3938117fe49c420d9161142e295c0c8925d0df61a8405580d790fe0b3443040b98b42106a059d24d04a500e600b803900aa02e40598fc910fa38fc06b821e9c7f005c01c8055043e0abc43e421f83ee087a43ec35f10f9352632392ac98bf3f54040487d802e02ec43e4b3b805640f243ec01700aa21f41818b3b18bd34ee14f89e69a5f47142f64c5f90fa005c02a8c5f1faa2a6262fc87d04ca09ac7e0801700aa00dc7d5808121ba2d2c1de863708363e8c021487d802e3eac43e8c5f040607dc9588fd90f2a020262fc87d002e015462f8b3b1a2f0c1c3d08b7898bf21f400b8055056a0c1c59dca990f2b05240a5879490fb005c02a8035007200dc43e820303ee4ac410d83b722da317c921487d9a2e005c43e87a11c8a080c7288a69871a393243ecd17002e015401c803700de0a3414986370c7e191c59d820304ba09848b692711c9e187420d887d143a26c45328a69032a3a7268bc01700aa00ec15a8b4f006e00e47d5826b252e18dc040904725312dfe6c98e551cc61d6471a453d8a7a437a538c67516fd1f2621989aa8a0f3cac3e4850707023522201c4031a2e0e2c1c88dd294af29c452b4809901234bc8cf8e6a901320241c6838f1a75202674183911a6d17862f088089c0f4b1c8e04e038ce24df26cad1d50ad5093e12782949897365401580291a152f360f28c1e97833bec6ae917c974744dc2904b8981a2494200bc35f002d2b865708391179929ce2a28ff08a0f3cac6a24459925a08b448642a18c5a42c205fc66b1ee902de15a926f1f65014e335861e802f005c02980b708b2412c150836306b60c8c7d58fef077a141c1d280be8a0f3c949e8831d063618e40b683aa88b302dc00b80530bc2202482582a106c60d6c19183bd074a3fbc7d580bf9fee427c173831d0636081c31b816909a64c9a05bc053002e0a8460482e7063605b498c831d0c720c8c13f835b15e5014e00b82a100a602dc05f845906c60ee41d88f57040e09c413785dd08363d4c79f8233086d116602987b0817f02dc029801705423eac7f78ff7101630cc764932b1c720d8c7938e470f4102de02980170bc240241b1835b101202dc1dc83b11eae081c138826f0bba1e8420d8b4f008502de1ad83631f563fdc02a8037016e1e8476a85dd10324f4a05bce39051a141c12e820680a7005c15081f908b24ccc8948363016e09fc5d182a103f21164999912907721f541008017016e09fc1d8910500a613ec703862f117611c48fe836706c64aa41ad850b017e195430b83951eb629cc73d87a094e73b3c76585c307fe26dc1e79200817f09fc88285ef09f62f0205bc0bf016e0ee41b1805306b607e45398b890bba3f3445f859f1cd12e263ea88bb08e20d6c3e48b890f412f064db92c120b52d4e183928694e739d484e8abc88b3080400b82a106c60d6c539805307720ec422c85dd0b3e09fc8714459854202fc28584cb0f422aac5a7845923fa4ec48e789690a52417c238936094e70d6c1b180171fde3fdc02a803714e6177445f8ed50fb6206495f826104ea16547ee92ff235a05c4625892294e73fdc7d5801714e613ec71c8acf8f42132a539c055006e3fdc8ed87a1051a097c08691ac938f00647ee442ba79a3fc20f9c8432152251a00bc42b04ca07cc4e380530632068419086352646005c3d849c784ca095c7d58ff726461ec41bdd32b27a907ce21582b304ca3f04134826b03e60d6c150837b00a644dc7d9827f0a4218dc31a84a5211e106c855804286f73f041ad82a11f5601547388035077a0dec58f827f0bde19c430f437b91260eac3239149159d07ce132837b0bc220240f983b1178107ce12b8fab1fee4cac991850703e64c4c064437b88560acc1358269055a099412b835b05420d8c93881f906f644dc10f827f138d0dee0fc835b05420d8c9388fab1fde3fdc02a8037138e13ec13f8b5306f5271e53989c68bc347e48708d3a885738fc13582a1085617841b18c2d27020ec470193229c7f09a4150842b0bc20abc99992a905424ccc1dc805303f2087c820826b06b60d8c40c9265083638fc13f8e698a42423c252936b24d538fe77d8fa4885717842e082a11e0209ac132826904ae2ffc2158e3f076247e44048bc19eae4c8a215c25704d2099413582af03f2087c0fc85c124e20d8c1ad89c7085639a45e04f018bc21704135826504d2095c7fb805517fe00ec8a78e3f06c630b459d8819264647e440480c91ffa3c048c451f9870647e28a7c25704d2099413585e100aa00d401d8ff71f560a841b18c2d27b6))) (q (q (ReplayFast.packedGroup 6 0x86c0bd824f1d91427e157825721321c0c74c80428e0744a4381509984d6419e134841aa0834a54381503d8e0e316c1be4adf875a2b7a01ec7d3037e4a4c01e83aa9ff33fbc1d54e69857e05cc7344fef813245423f9c6390fe53f6633787af0836104c30f8d2f02d603c42f785eb1ffe0f9a7ebc5c30b113f3e9b4936c8f8b18dc3e24ebb9d76207a7bac19124fd3dc693e91049e7b0ca47d243118a560c424f3cd45084d273e46289e7059e273a55ec06d1e750ea61de834b07520e8c55e4edda3be3572697c5ed0c3d23a66f981391ad5238e3208d2e91ab0b0415f863526e91eae45b88d511da238c3d588e8902f11dc23a88ae87d70fac40b43fb9e7a3b7443083f907f63c1a79ecf3d10c23c6c1ff8efe8b274d542c94edd87f20fec76e4ebd8c6e3af27acca1911d60b445314f17856a3d7c0214f0392f24f2c4a143e5a03a0f9240bc8171e060fb478b4f3d9dde0ffc76b4f2b8a5649fa769c4d70a913b3e77f8d6b070a3c3a760c4d71f0d3afe230847711ed0d261a483649d7b18fc323905a86930d241de40d981b24a7a75dc845059e20ca6b4c961059e24c26afc0730155355e68883851b8d13de27b85209a8b18fc323864b20b5255e4ab82b890cf219c165882a9a3317e48c747578eae33cc1c98c6e96c72d8c13b429d9a3235a46ab8d5e82a3054414e4d439c86333c0538d42992b35140ea81c9192939a662d82bf02ea446a693c6491a4d07be1db81ee96c70f8c5b14c29985239a275bd189040d385e84c8ed30c0e3b324e6c2a5053e2732709c845106a0b3441945af8b5e3b3a708cdcb021233926a7d2071069352e7318e610c0639726a2ce01039e32c2691cdf112452fc61c88cf086f701ac1bd4b25906a207c16888448faf11bc0a2457382f64dda2b5c8ad0546226a2aec5730ad609da272cd2309ca0e3c1c88ecc89cb353c1c68d4a80d33f5c383806887a30f446a2838d1d810f4675e8ecd07023b121bfc3d7164905e6239817883df07bc1bf84e523850dfe0f7837f07a21f5c28d855d0402434461887a087a315442ab84e70a3608040fc8c311ee24d5a1bfc1ef06fe324c2ad855312d210dc8e290051e7a0f44209437f8ab207ba0f5c1eb0582091c162801f02e605d402341ef83de0dfc1b291af204a1f4c7988535234a3fe20f7c3b706fe45b48bc855d03de1f5e4b487d7220e1e82547c597095507be1bf836522da45e41d7855d12d20d3421b92ab03de03cc1798b2b1eb23ec42558a8f03ee4b320f7c37f06ca45b48bc855d12d20d3c21b83e9220e4aac0f7827504de097c078922917e2007c0f5910883df0d3495583bb1eb23ec4255841b04e207bc547cf27151e081a707c8350dfe20fa129c25305723afa2aed1791926441c3d086c10c4a15726a3c07d203115769d887a10d9a15726a2cebb070e3ada031c0630101348e75e8ebb072635121bfc3b706fd244e489893e8b6b478425585b52755257e4af82a505562872614c2a52781189629a8f8a8c1f07b491541ef83de02021bfc4eb06fd155607686248a13251c115891883df019c0f7850886ff0dfc88387a10c1e15544b4460f86fe441c3d08555220e4ec42aec2a5055644822aac6cd0b7a12e629a86b51ee90dfe1bf904506fe10dc2fa804309ce0d642aa855d1e56385c707838d1c250dfe27383591a4625a461484ab0aaa351c619835d075e12e407983750c1e0dfc793460f89ce0eec61484ab260602040f78509202a4e9225cc35d075e183c7938f570972081a307d10709ce0d646918969185212ac2aa855d06ba0ebc0ff81f706ea3e84755860f257a1424214901506664422691c5f50aba15541ac835d075e139c1dd91071a46384407980f11f6e3cac7e78ff920b22a648524fcf8386490c54c90089e57351c7954e119a46441c2fa855d0aaa0d641ae83af09ce0eec96484ab1a8e3eac0f4850d20b21ad40ba8fb71eea090c4da92ad07ae16126a3cb4f13f607a42864d238aba15541ac835d075e139c70b8e0f1a4603cc1dd8383071a0e4470893031a95348e70b8e0f096a441c2fa83e907764b246a384ab07060cdc61987010d060e447088d231f57490c4604d23883a0dd47d08d229c23392470881cb19a93dd67ed80191ff13d9629a90f29eb3166c1e884189c2f337470b81cb1ca1383e7228cd10396383a07ec08901f93cae25585b50ae2108a736ce6d0831183e182860f0c7e4bac2b982c09e03232c21e821fa0ce087a097c015025d3b1e76185c31d8d27764ee82a5237d39e61c08e789df714a42824ecf8c7e16b49754ea986b22bca746d0d10525088e29f809f044539a642182a91069349e86684aa98c739a463181db039e349a460d30f1f9d1436263850c825f004c09788c09cf743441474e71a3a61c2a258c4b1096a3b426a3c025005631fa691cd231ed6351a52dcb4f14b539a66a68c6b03a6348a723cb690c7e056a5f8cea91d6a333c77992771d192abe027818f17e129d638285c3155d163e53a8a8a8b13163c24c85889c7f064492e4bff886620ea543c8c12109296e7988f59257d285e7af8f31084610942678f5893f71b340df87d30382041496f4861a212281443084d7043d27ae92e83171eca2a1a10fc21f13e20b3c51e49dfa422298415f427d8c1209f240cd345103123262cf9265274d0ff696583fc916b1454308487d827a) (ReplayFast.packedGroup 6 0x34941cd802f104e232c9cb8cb8904f44240858d9d03a7074c6b943df82520abc40587fd0a3a0c245e082f507bd1f7611b87dc8ffb14848cc919318664b6c87b463b83ca09246ae82570ff90df600c80dd07ae0df2269c5c3119d00f67988f250079093e12489df037a12aa094c08f06ba04a20dcce352662397a094c2010252023c15a88e70372148427e801715e609a42858d190406093c1d6923b101e134c31d8a81105518ee10f88270bab013c43144d3a2122a04456424f91ce148427e922d04fe142c14b83bd20ae3872094c08f056a239c0dc852109fa13e48cc922d04fe005c1348297101608747a886b520ae0a1c144817502da3edc0948a9501ba0efc100824e8923119c23d8a30849f4acc9b28703086a093c2ea93af0c7628a42348a20849f4acc21a88371fd63df20dcc269002e0ad40dc808f049e147486882f50a160a5c473820303f2095c2718edb09a612441d6880f16fe2a044138863086a013c4524491835e138c13c850b254647f453b888109ee14ac4f0927f09222642127c2b5101606e617a81f9049e415c0dc8e09077938761a983bd1c3a1ca41d544d386a6387470487f309a5387653b888109ee14ac7ba92530f6647fa094c1291d2934ce23288d883c307843cc805b1a6538263378d2e9aeb170c257902c9a5b41749a1897c91cf0d4c5a7482b9056237c482801d11cd34961a98ff9077932ce72d8e631c6a060c72b4b7f920a0db47ba88de95e741140474adb86a62bca0d5c7c50355219e43388769503397c2e18e6290c732fc2e18cba904f10d4413886f0596218a4e4c7f32459271e0f38b7e937747ac7fa93988f57168c7ec408f802e023a2e9c5991f49173e4e4891b12fa08bc42243a588260e941f344bf897e486a128cd6504a22dfa06bccff0396387a047c08f0772035a047c08f0f56173c2e98aea8b9f08044dd85c101ae3f043d585ce9377023c3d58aea912b08745bf8dd50c8e0f723d5c0d721f6035c1dc820304d6035c04791e503f208041ef82690836142c8e084ed201a08744059271075a225440787aa912b19bc3d785ef02de194a445c16f092905c60b88e7e81af080c06b45b588ce2a0227bd2dd23d226ea06bc5b50606035c27b808e8c77209411a88dc8bab08c411985d511163fcc44a45d5846208cc41445b5811e035c2da80c109ed16d604785b50ba6170406b85cf811e13dc184817710162e6454f825707fe33f42b28b768b6b035c575808e81af035c3388303011e16d430a8f8e8b6b023c06b82b30ce20bbc190816b0a3a0c0c3f985b504d2175402143dfa0a6014a06bc20301ae030404783df0b9e13a431d43df876226fc61f80c1201a13b48e093cf1ffe437c13485d507be469c4e38f7087bf41941ef45d588364cdc99c8f8e87bf0f7c2ea826b1be1175693c90e2874b485c20d40d781ae0bdc134820302ad035e047826904d6035c157900d26964a6206bc26b03f2080c04782690a3a0ad48299167034e15842e083bd2082202c6259271214e035c2ea83a515b5035e0bb8fa91731023e06b8a6f011d20de40f8837108a2104846883c811f035c173808e990f18b482f413b827604fc6e64b7f9d92086a14ec29d1b3523a69d7900b101e0764474459392fe25dc23988ac811f09ac06b82ad16fe44dc8cc831903823ecc31a86370e7e080c12b826902b230fc609827f011e3f7c917841b0b26321c7b090e3039a3b3a5bfc26b16fd322671e8926990f38747118e091aea34943ac4b7f877a0d941a380d70d8a09a494c48e391c6416a4e0c235044e27023cac7b312310e9e45680731085035e10080d6853b32240538d1a82e3321c053829c81af09ac10180d707720e9c405817103f209a412b852104fe3d3c20d8795026232cc56dc10b23591e569388b7e84b3096498943a782e20e9c61985208dcb34b472a83851cb10e9e700826b074d0fee0d19294874f05c406b81f9040609a412b83a7056a06dc4ef841b265e0fec3ca86e50772201a1d3c675055e499492a4341a34203d2163c2c71e8505c617a80d706ca147456d8341074e3afc2cf817105693afe28e866f256a0ad4868849502d64a5a1a0c3650a3a0c245e082b50dce07e41a04adb81ae147456d8bf50fe52ce621d92b295b70d943378adf16722b6c82d40d783f2035a713c2af1e6138063e983648b0f170c2c34c3ba326466497f922d0755035e10180d697eb185430b85991e7915560d781330aa9164e9aa8ebf0b25264646d87d5101d23ce45d82cb11e64a14112899091e708cc22c434195060d02381ca052212417411a92328bdb013c48a43419aca12846ea402f987600ba0d5cfa50bda15ea017ce631cbe32c47138e351c02395c72c84af005e06ac2b284bd0681035e47982010e06035c4df909904d2304c1358257057e2dfc76b927096ff1e5493c86e59896398c72f8e55250238d206bc26b21321c0c10088f304d2427c2e0926517ea04c43728fe524e2095c5bf93c91966013c06b886c996731f46598cad0eb232fa5fac25710160b0462592710f2a398c72a8bf51c693f967f28365077a0d1c90c50a798ce32cc14c8cbe8e5305d40b6814e849f1ca41274ed788721f52717d261215906ce70d8ce51dae38bc0d98eea81a308746b2821b0c8e190476480d1248942967648f5091e7147413588f3213f427c15a424f9aca)) (q (ReplayFast.packedGroup 6 0x7e480285d5043e0d347ff914507520ebc88245d58132146c80284e71f62095c134820303f200bc2ad841b06a61754868935f16a64f1c7e2824f247625a444084f71e02089c54086e5275d175615a90d521ae05b482c8969110213dc11388fb0baa1b9247dc04f197115ce115890a89bf15cc26f47a592e2251c4bf89530f4a24da372d125121211c454543d99f160f647324395832e0e52265c47112f10f661ec89b4813301b4017c4cb14fe026428e866b005e0caa04ccabd0a4213e42749193204209fc91684cb06ba023c313809922ca19d42d991f31016080c8714253a2121b9204cd17706ba13a48c9902104fe148412983bd11f605d40b6817b013a026454390cd0fb64ae47364abd805e1772265c4cb14ff146c95344cb899600be362802e899729fc26581f9208a177413b8627157a0d8c4604abd900e202c1be8df0899729fc31385dd258e13a40fc820304be025c28680d11016411447789230995025e2d991d3012e4eca53fc51b09d6278681193a08923013c24849919982327c66b823f19a9255e152928c8657408c2ef84e9065523ee1ac92ba91c723e447f48d582163392467ccd9021636ea462cd571b85230e2cb86150c2e3cf22dac4710b6901a67ab8068912b0eec954487d87762e8a394c1230c5d1b9e15790a08c1f19bc30f44fd8b7213f22fcc5f90c1d046e151811a89b712bc26d4007896e001a35fc97108be25da35ac31d265a0c6a2b9d00b03b204ec43e8d5287cb42dc44943a982e605ec55e437d81b615e4433428f92ee0a8c4924253977a3aa2061c66f203901b610180c300da09a4997406d8406094c7e1806d0f42030c0cf923b1cea07e4822932f04be0a3c33787b907ca132c35f880a851f3f0c3d087fd04fe1b9a036c20304a63f0c061819f247639d40fc904500da097c147851d1e5a4362147d19304fe219c40590e280db067c73a923b16e63f0c13b90030e52488458f806d101639fc4af91da80db15cc03690c1003d094e061825301da1ad40fc828f1d921fcc7a8428f851e1ad406181f904a6097c10182f101e64114076880b07520df4434c4a10b6e474a1d4d3cf002e147479483a8851f094c12f81f90406030c35a82f101e641140768fa5051e219e76483499aba3d42147c01710162b3c2dd828f201a0d2235ac0c31faa464c8cc8253018603cc82280ed0406097c13f86b51d9243da35ac80b00863d8c1bec7a123b50b1635a81b70c8e4062129c0c304064cba10fc6371a8905c6480846714fd030e1be8203018605c4129808f04d20ab43fe9045233248b413f91930a16349456d8353003205b40bd92e1064216fc32a8f351ec213dc10f880f0362231421e88c284a70df413f80c3063605b4916817115b607e41be820301860c6c0b491930a4213e4162831d0c6e2bac0b8886704ee005c1d48b890486094c021486786fa030c18d831d0c6e05a400b81f904062bac0b883a901e226ec021437d81860df4604482d902e4e7a25fc017097d030e06181f9040605c401781a7002e410425f46a7a01a4f3c6b240c384be07e441685211e9e2bac1018171005e142c0d380172082202c0618d171c9e38d47318e5f1c8632c43538ffb036a1e842de8ee7043d218e15289a0906f2464154890e905b07e412f90170a3a080c0b8802f0a16069c00b90411016208c727882d1c8634ac78f886700e6233a416c7a127622aac36690d1051e19940d7821e9047405c276900d09860a3c3d08e4d1c8634ac78f8caf027e22740278822905711c49bf482788e2116c47d43a987520d9210fc4f714ee278444041719f8205c410f802f04ee48b400b882704863e2c25f4827805e1ff425fc80b11810a3631b9236843f05c4575802f002e087c13c820303f2097c916827f0ae623547b18291051a18dc8788adf092a4114206816d07d23d4440580c31965087e575802f0f4207e412f87fd11aa202c72180c38922087c5028e4f046e08bc25f939501851fb62b9828c82e319bc7df81708dcf202c8ed43df8cbe151a0b8c02f0a3a19bc0b883df0f5e3e9c30f816d075a17bc1bb820303f23d444058e491a560e2472643df82e21474017866f040607e482283df23d603d47fa80cf0fda3d6c4038b1f23b50f7e2ff82770dce35143d5895709fa285c21184ab09da0f7c1a3889523a91eae366934b260e3d7a0b8c51d005e19bc3d081710f5e187c3d5816b0bde239c86c91b907c7097c20b41718a3a1e84868817104be47ac9d94171a08a257c3d081711be21b34983934a82e309dc101904507c6005c4af817118511b9e13b8b6307c6201c7218e531a5636447228c4b1602392a0e3c6e7169e071c74c437d805e47940178269011e095c82287f30ce20c840b6816b02d234bc25083030f8a380c28e84171ffe0f9c1be8ada8d7f3b747a845b588f616d227ec34d0845124677a923310d20b2c41641839d223ba477781831dc1047e2488d3311c101b608f806c87bf238c0be82f913cd04a65a08f51166a0202061c237243d00be047835d040204a48b98c2d2416466404782af0ffa148427e919304fe0f7c134850b04062b94277801704ae3d3c8228c2d06a64cbc4078417005e0eb433a8495259e05a454a83e7018620ac99e8827196a326c6568cbf19760c9c25d8565056e12bc35f482ba21220dc455889f003a2282017c353077a) (ReplayFast.packedGroup 6 0x10f441f41d38776074c41d867321ea157c297925925f5074e0e983bb0ce6157c1db883f205210b441c41d3877610741db88b083670f3c2e884950c7e42e20a1c3bb012d03661338258816f06240398142808f011c03f82f31825015e499894f122a445c4b640478762011c9918f5713be011c1d883b904ca0d4c05b88e7055a09e412b9323137e30fc8228f5700ae29844c893151a7234a468540578c7607a40f38056816f02dc15a86370c6a19c40d0831911aa095c99189bf187e0dec214845700da06e42ba4047877209940508047055a44dc06c825703ee12a41b28f31083606cc47781d283670ff49cf81b301ae230a0e9d39f0b21036613280bd008e0ee41a9825700f60c8431b9149226e0c6415683bb03ee411425481d3037225a453b83e9082e164406c8a8283a70fa494d81b90a3625a408581d283730eec4b484f7045229da023c25704ca07dc15a807b26ce0934023828b07620ee41b287d311f2154c20d8f16808f0ad413c83b906a6239c1ec829503ee011c53081b90c463c021ecc243050e4eb214ac07b03ee411460f9071036e2aca145c093017a07dc60f9071051619042bd4057a1a20a5402b83d88af715ec6ae4a839506135c3724a839d0e0e1c73b476f80a21dbc8164a81879e01b247ccd490529238e28a8e21041638c20b8c82702e1175647188f90ba9024679d834f012129fe1dd928e94c30eec4db4a478c0e2b1474549e79d061814742499193220e2c65b810b1b2d277e236810b080526466cf810b1979242663483431995240e31c86410c3923f62f8866f0c3923ee13a902322c911b667d846c8d7f1afc456457b850e06dc9c9857a88b3116449a48e9819200f246ad295137e4a6a0e9cd9d03a631f2467ceaf1d22386c77781b51dd5230e6b488a2808b011400f451b8a3632f2411cafd10463c1c2598f04904712b42578f088f573d3c3d54819903a2d32343c4b70d0d1ffe3ff8d5b1ade0e346b547ff8ffe3c141c78f188fff0e4c1c88efe8ffb22ec23887d48fdb0c0c4df8f6f25351eae12484aa8ebb3f2461f469585962392305cc0f22b217e48cc84aa8bab119c53e45bf8322063c4394047857e05d40b98f4f13be093c02345b592ea14544bc459990821454422446988d211cc4b645919cba3a147418e3b242638aa26fc4df11d115c649a890d045e20ca2aec2310bc1155e275916d0ff5154e22783788aa31244884451b993632c465f92131959035e06b81d9039a325a27ccccb071a331a25fc38d07063792236ccf319da0e2c63743d380320f4c9cc43e7876e010a1d4d389277d0d5e23783e6853b20fc236884484a70ddc1d4415788fe120c2428a468133089c4d04097840200be01780970a3a185430b81570132164481186948133025c0ab802f0a3e094c40c802f012e055c129809925ca1e8428e8bf50b3243b488c8d6525b207f4822850684a7055c04b851f005e230c2cb911922e20ef40b687ae82af025c28f802f04d64b9440582750406203c28f826b25ca055c00b81f90a3a167c5fa82611cf6405c41187a119263c7c44e4097805e09d404b409d831e02a204bc09d053a00bc8ca86c523264664810922d0132098404b87fd097d035600b88c0813b02747e0802f0b360a748cc9021245a026413082750406055c06a80170816230440587fd0ffe42940ba89b481ab3f04017859b053a466481085a115d6148413f809904c2080c7a7801706ca43c461987ed10161e846498252813b00bc14e852109f2166c8cc90210b422bac13f922d01320ef404e8203077a415c0e1859b0b42098413a87ed211e146c205801706ca0d1c1ab85bf003203547b08c631e6a433a28dc41515b62b04692409d813a0d2c61d44d186120c1c385801703dd132e32b860a853b00bc14e8099208a132a14ec02f0aa20a720dec1bd1fb50a7600b802f0b36401404c84d10a362b241db840b0db230c40fc8261040648ec2a987a118524ec473d93c3049e0a7478088d48aa7005c27e83dd262601b4467455189ce4e42268c02f0132132e00b81ef035e04cc265875d2009132e27384d106c90f9e22d8a30838f4c1426588ae813309ac017406d8b6a23f4481846511ed00be01780990a3e01b204cc0170131060e15f8c5b14c1026604c83b70132146c01781f90406071c618855104be060c124870705820afc62d903d200a18fc0b980cf2766139c7ff87a10aa60f9c4c88969009e22020c1c0990a3607e40e38551005e155c12f8c310f424ec413c87ab21b239ec0bd8041150641648428365208a10341f480f327863c040c145578aa202640e3820303f200bc2ac825f1862154c78080f3208a0d9487881ee8aa73bcc6a18eb11085154604c81c70a3600bc13b855309ce155c2a8900522ba15740be85f513ce25a22a9c1c704ee026461881f9005e154c1248247200a3ec44338fab13f647122a9c1c704ee026428d8553043e1eac15c8a1708460d4c0f74553840600bc2a9923b0085154e0e38277013230c40fc802f07ba1e84122824310ce026401781c718620f74614896909ee089c46043dd92d23c0475841c784ae026428d820303f200bc2a9821f0ae2435415a8b4f038e0f7431245718a36087c0b4816b02da3ffc7d19005226245542bb45538aa600bc02145538baa09a404c855b0aa6156459f8571082d175604c851b0406))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5612f8269002e09d40c081f7040607fc06880150036202c1d587031a5a21a40c1811119d5060e0c18ce51dda075428a8ff08307180c0888ce8802b034412f826904ea06040fb820303fe48c400b801513ba390c6578e531c4a3944719921307d203d4067939d0aa1005600b806f0682060c3d582c1002a39a458387a120760f721a0c59107d20d022c8c0170a36164456285511cc1176e00b8081260647ac3e083e92212124428d40d184d209d40c0820303fe15540798f7f208a03442ed8869124611d44f38e5c8bb727742d7ce5114d23912268cc891061114e18e86b504be18dc8e943dd9962390c72f8e6303b617144bd89471086199c5e88cef1232415c4a943ab8306026c29d4181830209a400b80f30aaa41140f7418184d207dc101827503024c0c33985af0bb5060600b827503fe09a4618825f03ee080c04093031532316c03091eb07d206040f7840d24620edc229806d0b220d7446780d781ae44220c0d059002e30c40d790f1037e42149398f63184a157c1d586550cf247f40c093b12786124c3a78f9d1e0213dc4b491cf09c641520c0c01707b9053611589bc8073222c0a681f700de00e4565827502661914182863d061209a4137861f03022de45e98bb116be2e74303820b056e264a0c0c1f702660c14183818117322ddc5ac8b7b04f60adc30389d0830307dc09983070606134413d818104162dd45b08607153913465d0919b16b906061838309131211bc4c3414d83ee2db45c6826904de2f148cd8bdc8073222c13a8039026606bc0be83070c960c0c00b835d22e60ad43d08c9300f63d8201cc88b09a209d4322863d060e0c24181880b173206040a68b8d16f6187c30389dd00710606268864f03024c0c56d488b8c7a222a268c64f0c7a1344446c1430abd1346134835d09a121a670b8eb51d5e180c75947bb893612640ed8a908f7310041fc8d9a8f53116c23289788f3307e489446d59daa45f2364c2ab052e25a421e86cd051d18be15282ab13e1188623a8bf6848b09144344571a00a4c6a18fc36920d63e54830429da6422232068c01b1016097c137826904ea037c61980d11cf6077c0f28571053a1e8496390f301da03c4310429d8ae2202c13a80d103ca07dc00d8269002e09bc18f88070c5e03b4879829d1c0e324a14ec29d08723c0a14ecccf1a8638340e5829d1c1d18be40387031fea3ad41f78eac863f15c4405827501a207940fb801b002e097c137826901e603c438190f3063e333c6a18e0d2366072c5ff883e8c43277400b90270e0632546a7882d26e63fc45d3889f0d1e24b22b8c80b04ea03440f2801b04d230cc13788fb256610ec40380f301e21c0c8798e071de5006e00b880b04de09a413a82f10fe6188400d857103f207dc88c8f57208a11b40888f26803709a413a880b04de1fcc2b891eb25f2025c00d8fdb100e1b6c76f8b388c4309d4405826f0fe615c48f580970f7515c613780f1214a07e4311453ba1fa1ea2271ceb103ae075467344b18a3e3092202c9a911910cbe75e8422841b29fc5a792bf041907ee0fd8f508473079c5ed8e64827f04fc75384e3047212c47478e41002e33340ea83bb027e3a9c0ff904b1d260c344a285150c46252211cc13f1d4e12c474781f703fe39047168e9304ee0c3406f82391c1603440e4820b121e441c5378fd5181212a42e7857111324324304853a847304fc75381f703fe3a4c2588e8f1c8209dc2aa8ff7199a075411c82090102004c62d81c3210a06fc267829102d60c6c4058c25221108e613b85551d263a3c720830d1c5a07549818e9b0f321b2436a82390a8a3a941ae8404827f04fc1018d40827f005c72084b11d1e0804749830d03f201bc66680a703aa0cbc98c89bf24b6227c09f8ea2865f20d47ea8c09065e3aea2a0c143011d138e1a18d408963005c6668269021636ba202c3831d2d0dfe2f382cf26a50bc601782f706fe309417b854126f62924271802f21ce3dfc1bf911105e213b487d8131077a07dc13090570522202c3d08e331c8a364472680c50962101459d454186fe00bc17b8c25002e43ec1bf84ed005e4444079908122f513b617b84ed012e01fc317835f137d13b62a08f7e898b45241e98e18805f00bc261c017210100be17b802e86ff0bdc3dc807f005e0dfc13a8f7e86ff3dfc2cf82f70c421ee403f807d21f626048e084ed201a130c262937b22920d8c1de88f91bda054c00f816d07563e0c2f7837f0085006e31b801a8f731ee427149df805e391a3dcc2750f7126a68298b688f730bdc7bf87b9002e2fac0174991805e1f0a310c2f70cda147c80a862092cb07a48f948f982ea047488d44bf897e375c1c38dd2849b0ee401740cd819a0932477c67b20710fae1f483ea91ab14a429589a887d73f741f548c386ee141a458caaf14191e0e81193508dc30a140d791188ce31454769463f89aa177231dc0970abd17462b280c51f3515ee32c85150a9515d629490368aa749fc37d86a10e4e310c0564469a3b21b8222fc45f0cca431a22fc9750cbe25da216c43912b90f6618183070f41078e27981e2864316848bb4295845a15343c1906e851730d45818af484cf168c78842598762025a0bcc179115225e44b283cf08d105e60bc847308be25ac1e7897282f3229445783cf02f1074e1dd825903a6210a12cc3bb076e) (ReplayFast.packedGroup 6 0x150214cc3ff05310dee9738cfc835b09a401681ad06c632320d6c02d04d209ac12b8dad04ca373c0d6835d1bb106b60c18565096e4b9c5df87050eee1634035c6071be900b6035839104d200b4035838d1a3501ae2278403005a09ac13481830706181412b806b1a2634342778d0906a60d7c7ab90451a2a31841cd835d07d200c43658d1c80d7005c227826b04d2060c1c18605096601ac6418c7d06a64114642835d07d2322c2c685c3097615141f1406b897e01ac13483931bad01ae0d6844f04d609a40c183830c0a12cc2778353208a0d741f4858d0f0e1ddc342806b1b02362419385c309761364287849c80d709ac13481830966113c1c18605208a0fa42c687850e56100c132825700d603249ea837b08820f2c26683d507ae2be47fe44cd9b32377c3af8dee897f095c1a1444f805a09ac134818304ae15942274403805a09a42858403005a09a425f83870716346a25fc26b04d2060c1c184bf0aca18141ae8353099913be5689212899b12cc6f38d971bba151425d85870b860f8a25fc02d04d2095c227c3431a19003636386d70aca0032016c26b005a09a40c1838304ae12fc82283e903ee113c2668da7070e36a2266c6050aca484c44584f11b05113e2278545099a484c1ae8daa899b0d746c4402d84d609a426681f7005a0e0c822818307fa484c6c3838d1afd1336016904504d2095c6d2838d1b5100b61f4838304d609a40c181f7005a13bc90984cd1b1113be1348257005a36ac1358269099b0d7420d402d84ae07dc1f4838304d609a40c1802d089f1b046c7402d84ae07dc1f4826b04d2060c1c186050a8a00b46bd84f325c61dd43bb8fd6805b0fa4033860509661594909858d11161e1427786830e563e0c7c984410796361422783d507ae361c00f838d005a35fc1a990a3231a36021c1c26b04d2060c259826504ae368c00b8c810706371c4348dcd099a370c19c83e91b2607642a285c3149a45d2445c4b3163a1632266cc811b2607642a284cc90d30994134835d1b86136e1c68dca870709a41328017190209ac0c182571b46159426d838306ba370a26dc8691b9a364c2a281d906a641146e283e90b8612ec26d48698706370a42ec35d1b99206e6468ccb1a0e1d64679428985124a6a3d5c59d10311e66793846d0212100a3b2c2af0fb51b2617a82068d83484c6bc43e3a37613621e1d04507c634fc36087651ace0fa46b583531ac20f0c39587850d9235c420b879917250f8e3b283e30d931b6436443e387c641123ccc5c704d235323b2d045081a1b263648d1c8e530d1424d8f208d930d7c0858c768d8315942b38d710816359a067c0cf07160e1c6b581ff019e0e1c1c18eff06be33fc77286c1021637ca360c38707063bfc1af8cff06a63c2c018904507d21b642068f1b1e2a12cc3028563083e1d94341872b067e0da41e240cf8d823bdc1c68f0e819b033c06691a08d831b046f3835f19f204441348ec28d830d7c0858cf88d730eec3cc4577894a15da32ac66f1e210496092939c8b7f064c2df41c585ee1ca20dfc1c509420d240df4619829600e440d45e99eee27aa2edc30b11e5161e257858688bb3d3c81e44458bca117422245cf8772025a2b5c12d0bf648aa10bc74f1f3a1d6c18086b9042e03dc87745518b3a4b0a0d1c1a3256d124630c8dca87bb28ec23988dc86831e8428342918e022d5213ec80b011e0c6a0c1c1830682060c6ed82031a420e3c6fb418386ba060c00b8c8e830736846fd81d9030634841018dfd095a15141a98de309ba1dac3b981f71b1a13cc28c8df70c1207fc6e84183830637ac1c48df6830737ec13e8dfd014e00840ec818304fe13ec1a98de30e2a107482281f90402025c12692c51f7217a44db89c91ea109f63af82908307005c64781431bfa368413e8d21092237ec3af8de30722060a13ecda1028637f400b8c8f0a8612446fd81d9095a07dc0ff8d8d1ba213cc1ee83531bc613743b5827d1bed12461ae83dd82860d066fe8ddb071a37da148c3531bc5060e1a98dda830305ec148920e81eb0adc65540d19a96291c4f3401b871a39e200ac18103ee080c0ff827504d2097c00a80d101ea060c434801a830703d40ff81f704d2097c00a824f0306034400b8e43195e0f742a840f583fe07dc134825f002a093c0c180d1002e09d40c082030682006c07a83dd221212441528cad19360adc4f943dd840609d491840f5849e060c13c80f5246215aa07ac01700de44f407a92f90d821b9c80683dc8ad7398c73084b31c6a15941f4858d0f0a1b5c5978e5b081a176a00dc01b1a590d060ff81f704d2097c00a824f0306034413a8181040615ac2d993b323d60d044058b410a7318e429c832a868317fc1a0456b8bfe07fc0fb826904be0054127818301a2005c0c084a90ad61c0c8848861092232ea2b5c18104d2097c00a84a903fe07dc068801704ea01bc1ee8ef3256512a680689811cf5114e9dc88ac849f3d3c12784a2830701f42aa8e3681a3114c18d849f02d6436200ac25f04d2005c13a818103ee080c0ff806f002a3f547e086c5181212a435a80d1030616442b582ab053e21744e790308ad715ac14784730b9e25ec4218a9b1231173e151930b12162a6c49345918b2224ac151897e8b230aac69d41839c86394c7288f1f0c0a280c21e8a0681a3173c43486c91125)) (q (ReplayFast.packedGroup 6 0xe6031802d8c96000431e806b0bbe00e4327816f06120c0c24a802d037218ec4db402d805a0d4c960406b805a0004822817d0c7a05bc325836106aa17d42148495064225a201cc03900022de201cc039172200b41b08111153d00e601c8b7704c200e45bb825f16260be45c5813303a212f45cc85c50ac60fdc0bf4039807209d40354039826606d45cc402d802e00b403a8ad700722c4c0008b7902122a7a03ac02d011d01ae0868b12805b000401680c100d61354327863d06120c0c101855f101500b6060806f159607dc03584d502ee02841dd81ff00fe080c00b802d00ea2aa2016c133039a0c1418383090606176c942891f0a8a00b2060c001002e04cc0d78309060607bc060880a80d704f40998305060e0c0c03580c500de07dc5658b5916ee000415b8b7904f6273448e40c580d605dc07a8b9480d703140bb8305061203ac0358eb7051501ae075806b018a05bc184813881d704f40628133060a0c24181806f03ee2b2c000813f01d6082c8cd8b9d056e24344c58231108d04fe000820300721914182863d06120c0c1dd801700fe17d4884861d0b464e9c45d927907b2039c58c413d818a04cc183830916f604f403781f715962d845d0800104162ec40e4827b121504f60628be316f605dc0b7830900d62b9c1c88be70ab209f209cc14304f903d6035809681d700045ae80eb16bd031606281ff00d603d4075820104ba2b741a18bac81eb00040bb820115c103ae099830706120c0c0e4827b123e15cc41840c5811e07fc56b408f82ee0e3c5c6406b802e0302016c13316862eb2013cb51150d00362638e708007074c4204001801a042c132808f002e0004674826b1a0e00b4006825704d23404203813d0c0e206c00181f718f204e4257835d1a09000e132808f002e33a41358d07005a00340758ca8800300b400b800d04ca095c1358269000233ac2598003208a0fa46728603004e07dc6508cb109e606b42a2806a804f31b480580270ba101ae1ae8ce68007005c132800119c20e346724001805a005c006826504d2000c2b284b30c0a01ac062800118de04e42038cf0800318142598565208a0fa480592130b1a04e42e8878518ca31d400083870d0631cc1ae83531eae31dc8c58c70818b0034001802d0aca18140358017018a04f40fb8cf1208a0fa49098ca680d700ac204806a818b000c302802d002e00343ac80c503ee328c075c2b7049903160018605096600b42b28017011e0034132825704d609a482281f707d2146c31192130b1a329c3c2878f049a1b5c3778be905aa0e1c13c830b194a0ad4062900f0aae34b2062c8af260608cc1dd89068007003401680c5002e09ac09f80f5067241140fb83e91a0632ac09e860905a61bac37686c70d4a078c00180ea86730ce409e8d02867333d425a80c508022cea09fcc7b0726340a07ac02d002e09ac07a4139804e04e42e840f583ee03d2016c017011e095c09f802d06ba0dea09fc13f001a005c12b82650216330a09fc25704d604fc04783390c0e1814750433984ae0034047801704d604fc19c8383208a0fa40168ccb1212170c0fb8589195a32743c4854509e61dcc971438382160dee27c8cc48673042c664431f846a0c7a126cb1117dd06b66728cc30c06159444541599dd63c6c3028f18827708c43ee410f93462524113887881af062c584408f805a0034132825704d609a410181f9012e0eec00b8c130d72023c1ae904506a6093480580d7117632ec65f8c9b196232b465c84af056e181c7b340d7987e0acc7dc8fb302b218dc5f2842900da06e465c40759f5e04ca035c68716a900b6085800d80d60994006802d03f2080c1598017035a09ac13480970776304c4df80c10c16225435c824d2416499422b919900da2b946e580d71b3501ae006802d035a09ac2a084fb2046411496287fb04fd00b60068017055e06b4016826b04d2099412b8df900ea043c0c18df9095e32346e78dad0b82367c0ec806b1bd20dec15b833880d737e46468d9f03b2060c25785c100d604ea1bdcdf9191a367c0ec84af0aca2f8419ccd8b03ee04ee68f8021014e04ec1a98de0827700c43b7410f897612f46f08f311aed01ae6e78dad03ee362c15b81830672117440c806b127101d61358269030600b412b8dad0aca003400b8c8d0b820dec6ec400d84d609a40c1802d04ae01d46d68565070632340d68df9001a367c1a9904503b237841f485c3200100360878269070600b403a8c8d035a37e41328dcf04ae36b413581831bb200940fb8d9f1b16076415b800d1bd211741f1400d9b16060c27a800d0e024b9c5aa410f84d609a40c1802d035a01d46fc8383191a2cc468f8d9f03b2029c02385c3108501d604b83bb011e080c35c825703f209941c189bf057e0ee41348c13077606b41358183208a01d46f98dcd1a3a36ac6c48d9d0c0e04ec3fe82b71f72234203ac35303f226fc15f83b9187e304c1dd83cb07aa01d445d8fb30c6e10a40dc407587720ec460983bb0142402c26f81170b8606e422f897712a62464087841d06ea4da48f18b3d00ea1c521eac3d509be0f8e2e1893687ab227471488cc8797364c6c78d79056e203c269438386be06b4016826b04d2060c13282570a8236b46e78df91bb2208c2b285c325ce45d47d4878500521b5c68f8f4503ee362a0d6c1ad06ba) (ReplayFast.packedGroup 6 0xac2089c1c9132e0c0c45b81131f7626ca089c1a5135a07244cb8075109a063c16a865b08de124c3a987550d521a7c488804f1e8210cc7c480af00de26ac4d281632622044c17680df00750c0e0d289ad0392265c16a847105663932169c2b3181106960e4899705aa06941698bc313650b4e1838075109a022c1db89af0cb214542a587810d42204448841c983920eb41db89a5064226ba0e4c9ad0f9201d442689ad031e0b4c16a85b1060626941d789af233a26cc335864324ce072426a8d62860719a403a832d10990b4e18189ad05a60c244d7432180ea06e4426430385a626bc19086fb1ef201d4426818f05aa025c92f830285a701d442682d3075e2694196c08b16ce2442169c30b05aa19a432e89ad13660b4c2cf87d886430b241858075109a063c16a8e3f062e3ddc4d7865d135a26cc16985f10a3e2da2182d04506c90b5616a9249076e26b216ad2d3060a26bc16a8997061301d442681b9060f0eb44d2430585aa265c4d882a712210b5653792d285a7265c4c6929d059a43ec4d9416f89aa03d203ac2c105a601d418583bb058249e40b782a5135e38fc37d8f7903220b54181d15f13650b561609249058209943e442c182de01d416082a505a90be6391801703ee0fea16ac72303f20ec47ab904503ee000479342c180ea05bc0498017240a0ee416083bb05aa23b453382a502f90b569cf816f0fc601d2160c19106160eec52f8f5904660a949cf8e5d05b60b020b7c075122205bc1dc895a82df024c00b920505aa228c0c883bb12ba199c18584711f6a1d443ad878b0dfa0c4c4af892302de258428a8aa506fe25648b1893085ab228c18593bb05960b1c49842c18cce47d437d86f51ef21e2c7da88eb14c622d44fb42bb8cb244ea03ac2c10576300c03a416f82de1c8a0c9c2db200d01d61dc91c70762099450483bb143614a450f80171432064c1d480750a0a1f2c49e81d903ae000466c42c185820c6421e82d3877226b2160c5c107723cfa15dca1d063226c215bc6630f2e035a145c117057503de07b81848513252c4ae893d19de20e2016c02d0511033601680cc84fb00b436a4279805a0cba023c02d008d04be016812e84ef00b42c54265805a175a12bc02d1b290946016905a843300b494d420b805a13220f8c02d0ed1078e016865283a700b432641cd805a17320e4c02d091906160168184814b02941e792a0807f00b40a49379029600fa0dfc02d043213820a3c473031a44b47cc81468373065411b85290116154c3de41b5a10e42a4487409583c6074c00b807f00f607dc10181ff00de000482583bb24be082c4ee81b504921c1c12788bb08f602540e6830d03723fc4471890e837307540e48c96812b0eec45d847b0e0e005c798870b2526070424f8f83012a06e4708830d037e07540eb8cfe837f243c49087a7128106e6000825f04ea2c1c16041b5802e01bc1dd800103e209d405a81b9037e4be40da824d8a7241c20dac9dd11761c2c0da847b02b24ebc5398eec8373307c0dc41f193ba0eec12680c50b421654491824f08ea07c2126c2610572105c8228d22841700042d98f390dce3bf480c93b3036e097c13081f122ca1ff20f8ce11221228140ea81cf0a2a34020f1c1d3002e01ec00081e30b664ecc12f88c083c7000482581ff0406074c0f189dd01a209d42d09045124611d43dc8e6a83c7074c10181ff0809074e03f807b040607fc000904b0f42082c0f181d303e1078e000807b20961e840e981f7000201ec82587a11e723cdc12783bb155601fc12681e2849f3574838424d917611ec0e7420b83ee07fc0008241049d07c61dd8aab00de0ee48fe93b11dce4f0c7da87550efa07c428a8e6110c215220f8d11f0c5e0aac9ae91e71479078e000807b20961e8479c8f3707762aac03f81f703fe01bc0f893b3049e191c83881e283e32aac3d082410486219c0f1c8bb039e061c28a8659211618bc22c41d3840607fc000923121ce0fd20dec4cf0379073e5518c56839b0eec0c38017192a3fc421585150cb240444a041b9877622ec4ee847b030e005c0da8c951fe2449c22c41b593ba0b3c4e69108835b14d432484e703e2349a0d4c19f200643a400f40198032271a0bfc2db0a7505f623987ea82ef0494124886682df07e492f413f8002302209ec66d035104e607d832c81eb005c07a4133840e46242f041098262020207ac1090266075c07a41338266042464c81c901e904ce08481d501e9042608480f503b6073c7024109992232ec0e880f58002324a062c00104ed01de07a8dc310ba364c07a8dc300ee373c2a28109190207640998d110ebe0312099c0771b9e12b407a8dc306a641140fb8dc51afa137427987670ed61a0c3b98dcb263a14646e486030816060a084c0f506be370a07ac07709b6373a075c3bb09521e82062c3531b8901de00b8c8100ee364c0ea80011b6101de04b8017190203146e280310406344401081f91afa016c05080510d1a1a4c34886970d061ddc34c87090ee201dc075904506ba0fa46e6931d1b92102c6e5818308f6170c7a340eb812e080c688801719020eec6e188c5071e2efc13f84910305031604b8203002e344464083bb1b260d641a98dcd1b8623140ec838f04fe17fc2488aef030503060f28250811f0b8c47e4075943e145450d406b88ce2cda031c1e50755))) (q (q (ReplayFast.packedGroup 6 0x11fc21f833f06c22c8458b835d165a172419c4361805210441318ba4867f00a419a833d84c61b645d24335a08a2c82002c4850902120c1f6833d078e0f140028334867b1214241872d0e5e1c34382833d067e125c4fe4335801212641da833e805700ac1dc8370865f10041fc8b288057120423f83a3065e23dc2428a4b00560ec41b0432f86e20ec41d18109065e00ac242847f11ca0cd41c780e716510dc604b8370866b04241978335090a11fc1a1841514810e8e084932e83670fe45e340a5836618dc052428d88460a3421243838c2e156c2904371865e00ac1c8838f18990d860398888814b18d4052432f82120cbc5908355802e0f2a197c10900520d7c1a9835d208a0fa4205832f152e2ac455b92f302c90cbe0858029164e0cbc58b81110673096c58d432f890a12040659077065b0d4c591430d86ea41120f0c6d917e50716183838282cb231c1838abe805700ac566810984ea00a205fc56701960dc2015c02b15da10040158aed02162a4c1ad8af106c62bfc019c32f177100ae1af810b152500a60159045005200cc0848acd005607141f4835315e24bc40858aff06c22a4a019c02b15a20594019802b06a607148d587370f0e170c39c876d25e202fc60e8c23172600043dd8bba806707140b292f10b8600cc05f81c5090211fc5588c1d184602ec3018387182a4c0c2c4813103c21e320b2c10900560d74596810b06be2afa084c02b06be0d740e28353208a0fa4206830c80670d4c015c1c500564c041aa802b80660fd40b28015006600ac08580bf006f2ca41c68b328067059401480bf038a120423f8aed18163004301838717f2019c0198749006d00ce0148aed038a02fc6058c01070e2fe4033860302ca120423f8033006f042423e403380522bb40b2874b0f1a00540e28683017e302c600838717f2180c0158485090211fc590803317e60e8c20d8a41147e19545224033890a120c01887288057059401480bf038a120423f802b15da302c6008aad0c0600dc1c38bf906b64c0c5f9813108fa1d2434180331fee2d1201bc3ab005707141ff802a806b00dc01a861880570fd40b2832d157600ac00a8b2880570714015835b183a0ce41b18c48865b02fc1ec838d15860f540e2802b06590f660b283f5017e0e3400a8b3287ab0d8c62a4269802a2cb20b2c16507aa09a405f83d884d300a400b8a9282cb0f8c0b28b2107ee02fc60581c51802180c25983fb0f1a1cec13443fb8b1a16242b285c725f90fde0b283aba60207120b2c3ab038a0ffc01281c5177e05943808683060e0e3460e835918910eae05f811107550f6605d83d887eb00a405f8b05071a2bea1f1c0df090a11fc1fe841b07720ec452043d995760e3456143d580522bb405d8aac8797042c556421f80ce019410f438386c62ab21bdc02500562a5a1a1c48508fe055c1e78a40806712142418032805302fc1c183cb181600a41a18c23017e07141ff832d16aa315438083630d060dea1e5c0bf038a120c1a9835d06be308c62a8ac3095e46041d5c001179d0e0e0e2848308fe0eac1a9835d06be2b4418683830b8610fc39a8683118e0e4c60e4383957e4bb41c1430d890a120c1e5871107aa0c3461043d5890611fc2e188c7087e4bd460c43cb890611fc397873925ee10fc2e18c4087570714242848307560d8c1ac8391155a2fcc018833f0e221ce49808269890611fc21f85c702162ed41348b2087570eac1c88c04875707141d5802906590eae1d4801715590ea6000811117690e0e0858b2c86f70c1c5614343817e0d641aa8343072231521aac3ff03890d0e0e2802902c90cb61ff8164861b0cfc0188abe843f2d9402f8bf882cb120c23f832c817f080c05f816509f60d4c1af809707620ee461f8157043e10a20b2c0bf04060d7c242848108fe025c1d883b9187e26fc52581571ffe2a5205fc38306f605940e28201070a0e3c1a1854117be31245e38c2f061a075c2e284fb06aa30741d183a9017e278429043a9890a11fc5288a6f14250e0e10081c502ca15045da8bd7061a0d0c60285c503ae11fc2ee897714de251a1a1c20306860e0a1bdc34304060dec1c1c485090211fc04b801707620d641dc8c3f02ae290452a8a4a86f7080c2a08ae3038a121423f8aff0b8a025c1d883b90bba29421aacf4d118d0d0e98681c482cb059404b433996aa0cbe7b488c6865b29d45aa41e18e9611f20b2c20304022b640fc8b5b0a160cb45c3805f09ea1c6c38b86cf0e1a07841dd848502ca18ac241847f07720ec452783850da22e047b5835317050cb65be83bb090a11fc27d827f10fa00bc1dc83b100d223949208a0e864309648c843098cea461a181d2271286089c4ce41c5860631740a1830318ba1214240847f03f2025c100825907722fb4525870713ea0c2427d827f10fa071434a8a0e86130c0c62e8203161630e41c48c5086070c241a983028613309c1848ac706be0c0e1818c1086130c0c242848300620cfc341876718220d7462c84bb110a2e6a183c48509064ba2181c38d18a10b561dd82a524e90b0e0678f128583190427f90828563065495741c98cf2157a0d2d279100e0824160411385aa044c36293848227044c0d28997054a24420d2c113052e302416a867702260a5c7f389b3052e0b5445b8911053e2614161898d064626b435182e70476) (ReplayFast.packedGroup 6 0x26dc27b8a771c9e14ac0b8905f263d014e04b8017040630fc28e825f21b244dc0fc82590b9e014c7d2824f1ffe078c274827c83c700bc8fe850b0f4226dc27b80cb1e5629da0d5c017070618540f14053840630fc28e825f21b226fc89b82750bd61284017825f0406147402981ab1fea3e041bb834083c7078c10583648297052c28641c5812a00520c1c24b018903b60e2814306c60d740f780ed220e0edc1d783590776060c0f381e91eae0b5c4b480cb0aba22020c1c1c5028614d41b1835d03de03b41db835920b2143410390a502ea05ec5a7827104ba09bc4da8f3700860f5c1d240ed8a6a0eec5a081f7010203b428640d386ba07ba028c0d3210500c6018835f19bd00c608580219b22085c0f68d0f002e0d7463f8353208a36f401080a71b6a0764018871500a2107c34b8db90ee2102c6ba8182842f07b46878dbb071e36ca0f6cdbb03da36cc10b81ed1b6636ec12c9191070236da10bc38d1b7d07b60f68db71b76080c1c38dbe83db0d746de835300ce36d410b8b0f06f236fc1cd835f18fe07b48d1421786a636d41ae8dbd06be31fc0188217012e36fc10f839b0efe07b634181ec843f019c10b9303024613b404b8dbf06a60d746de8dbb0a064114186840b030617742e1860314f610cc0ff93091515085e1a9835d1b7a0eec1d883b91b2246446df8545061a303453b41ed8ece27946c841e1a2ba43620e4c4eb181905663db931c82670a5c0998159037b050c99241598286074c14b8159002e07bc099916d052605cc0b582f31a8e450c8224159828604cc8b681ed03c20a5c22883bb1852074c01581bd111e019c27f93b303920bcc13093b1042e02640fe846f0b92056210bc0d103fa4f5c88f41bd83da223c09992ab03da0a5c0e981e1048a01f40de92ea83db04cc0f082f303ee1f4c0f6923b208907b600b836483c30a5c0e980ed85e606dc29a82390c4a42747a880ed161904ce14b801706ba07bc0f084eb03a60bcc0998535036e08e459a8f5082670eec1ae829709d6114404b82f303a609140998017052e07bc1dd8245075e30a40d783b713f607b41b389691e6613dc45e86d283db27ec1db84c71a924bac00685f3008609841d24133802e0a5c0f784c7077612ac04b8c2903ee07b41db89fb026622f44b441fd85560aa44a441e189d60a5c228801706ba07bc0e980f312be03b431281e1048a16f413a83ea83c303b4312825f0019074e14b8fd50f4107364ab9372838b0eec04b84eb1001070e11d828a808b442c02241b389fa17ca0c2ce6f189e399a0b3c303157220fa0b2c29b12390576237896c82af13ac0a1938e829706dc37341498cc60ac2032c5a320cd018600083af06a60d6c0f7835102920184032905913f505261dd8081075e0d4c1ad81ef06b240941a891b713a504261dd9383056a19ec31d40d39eae416204cc50904620262066c3290385032e9298433087a289a002c005042d02fe0028c528177001478640b3800a1aba051c005014501e6002910e80bf00143b14045800a1ada01fc0050d7500de0028166806b00143454033800a1d82015c00105e100a6091805c804b176458385b3016500261439214800b0014004810b021a0004553400586b60014004802904d604345dd4009800a0024012832d16410096004802b004a01f4015806500ce00a48f580370822098c1398bfd17f22d945d2823f17ad0096012803306a600a401b8bfd04c609b45d28035176900de2078ff4806b009401580cb0ace02fc39986dd047a09ec0668045168900ce012803f0055009600281e1005100260048025005600a4207856d1fc600540698ff50292052c03c8fdf020a0612012c009000a2c8c01283b9065e0ec41a18a6a804b025c01b4009800a0424591835b02120014591800906b22cb2004c109152e2c9c1f6800902222c6a004c029064a1c0439580bf04b62c5a002c02500120cec1b280250056001401980bb04d1001601580bb000a231c3418767097600cc01a8165163617247e981d7162900d61358028806700140128029080200cc135810d17910016004800507522ab2002c009004a3014463870f0e3200ac10f800517fa02ec040805f164200d4865405f80120d52012c05f004a0d8c0ae8ac302ae05940858b3282cb0054015415780561214240847f017a02d41d883b900fe01ec0e981571496007c08583cf25f22cca0aec05f00120cec0158029090a120423f809700fe01ec12c83b902ae292c1e791490b72057202fc025000a00ac6228363156e0c1c387871902ca30ac02f81fd16d50596190802a804b0d8c0048005005200940b28bfd155a103c0d94165896a0e341f4800502ca0dec19b87010d060c1c55d41658052103c61e4025801200945568165180106ce0858b2082cb002401583070e1e1c6410f800517fa142c085838716422fe427f80290ada0cec7f18b6f089a0734300827321ce4522012c025071a2aea012c4b5071a009418386830e020cdc0148023165209b408881b280130d7c01480050db241142058b2702162ada002c005005200241f483f1066a071405f833c80130014004872d0e1a07140b28b2102162ab4463836318090596004872d0e1a0d741af8164838b1cb4386800500521b6446381c51809002600284850902120c97780bf078e0f14004849b068a1c4439c80290906)) (q (ReplayFast.packedGroup 6 0xc34454881d05250c36247847126d24dbc2f7830d0aa24a92186c0970bde10cc45283cf08aa46a41d88c46860f229405288a6860725cc052896a85f34e1c06242f1a05e41fa175c3ad12990b662d985a1055e459216bc43d0039085e10b900c848b1b1498c8244857711ec81f82d122050a8e3ab82a2855b01fc00a42a398ea2fc468042a18b9200720ccc199032e21da149c5cf0aa1050e16d814285170004606427f8cbe3b02016c17300590546333815082bb16740ae411380ea044a094d071025107ae16d81ea82f305e4416427b83421fb20f6c00103d9082e17a89de835b08b418840659ade0f0c3ff403da0ae23a488c401d807a25dc537806512f6251c00e822d12324acc01e897704fe0be40f9401d851606b44218947007a25dc032827b12f625fc28a801d04150a2e032827b128e00f44bb819112f625fc28a866726920eb44a985750a961e843c09163089625c213dc03d12ee0ee401e897721f622b413d82c9128e025c16590e5126d09ee4a3803d12ee43ec032897b035a210c1d38cef04170eb44a941ad807a0ee44bb418d85424a0a032c03d076e25da01ec27b115a00f44bf8065126e06b44bd85e7059e063414341ad84f622b40328937022e00f44bf82cf0cb60eec6aa884280cb0004032803d04f606b442183bb03e60b6498c41ad923200f44bf827b115a1ecc044897b2266441c04c4065807a25fc13d848f0b2622b485b894703e60b441dd8843035a41b201ec27b091e019401e82e304160a2c149894705462d1c0f286bf13b63b6c3d042a380ca082c4bd884304f61e5445642938416210c01e806512f609ec45690b70f290a2e1f292b2841700f4032897b226e251c105822d058e2462105d137128e019413d88ad031a123c01e828b0bd21bcc7ce83c12126246414983c12126246437b86df0df60a2c89b894705f60b8c0ef9159202e3b6c08a823b12520a0407c820a8527434c1d88952851744dc14b87a123de3b6c2dd85b7223900f691f893700ca25ec1458947226e210c13d88ad0f6611c448c90790e9e302439e82ad04fa25c48448bab06ce254c01e9118851709ec456811700ca25ec18582cb0516210c2388ad30dfe08b414b87a112321c8c0f687b48517123c032845f04f635544564065891e10dc03289470cd20eec421827b115a0a2c16482e3126e0a3608b8d54851701944a386690a3e19b413d88ad031a099c2d1882712e21f6424986ad126d019628f848f1e960bbc0b58c31086e25a47ff8f7b051615c41ae80648517240c2cb8fb084fb17bc175427b84d2251c145802b12fe09ec48c827d233909ee134894703320a2c13d897b005647244bf428b84f609a413f428788de483213fc97b128e4acc1168919002e129a13dc02b12fe0eec86e8843128e09ec04c827d0266498213ec2c92692091e0318baf048e026c4e98c3684f700ac4bf90dd128e04cc94542798cb63be20d6c0a12566025c0f2905902ea0b6c94890bd035a4aaa0f9c97f115a07cc1dc827883e707cc4bd427992f625fc28a897b115a251c4bf897705a2062c5ec926106fe25c43d09163126d09ce5c282d1220218a2136c2f3247509a60008fd48287048412087f8811f173c047402f828600ba131c5150575096e1dd802e84af409c0d28d2d049e094c44f88ab046e207a129c4790d1d093e419892d046e24d20b2c9cd02ca24b2122c4d10546224a11fc4e7095508f62b183ef083e0f2211cc5350a6214cc9db91f6843f3cc47c587d2801b16cc16d921d0482128c8f69093001a3f3210bc2f51c8d03fe07f87da84270bcc062420b842600da100c5491f5a357a0fdc419237203120f6c1b70471060e0ba8ec90ade060a0f0d00d01da42120d5d2c71ea106a67c8831b0c7207ea0a7cf9f033e4c247d0814e80ab0b248de40398772078413a827103560d3c05285cf035200e41038353019201520f0c275035610840f041ab83560a3202ac00100aa1e620d5d2b714de102c5a780a5075a173c3d080010355078e823937b0c6e10a41a781a883c30a341a98414835713947d083d082e31ebc0b58fff0b4619bc2e7861a82bb19ac78841518cc6197454640cd819a03d2036c7a902ba25ca02bd34f12f211d44ad402f812e015c000802f2332005c2e78203210226fc13f8a9500da0544283811119e233dc1c28c7482a30d746064057805e2bac10085cf02a200bc33f80972332464c0fc801704b2142c1019081137e48b413f824f1a4e2a54036817100ae1e920b8cf01275d015e21e805682a30004825809681ff480c029c0ff0eb900be000851d232e014c017815106ba05c41fe8097226e005c0d288c082e305441ae851d0356174a0a8c02f02a205c428e8097070607e400b8259187e41141b281ab1f4a15b412b8569084e37520b8c51d012e0e0c0fc801704b201ec822830503563e9412b85690aee37520a8c203005e41140b880970f8a147413e802f00a644dc00b825907fa0d941a68fa5187e109c0f083db02a2230a0b8c51d04fa00bc2e78042805f014c28e8097005e44dc0fc801704b2173c0b8835d06a609f42d187c50fe6080c4cf820b03da078a105c429061a094a0f6c9b7101d078e45d88c082e3106c0d58a8e80a7147404b802f226e07e400b82590b9e142c101825f137e4b5c029835d06a61b6497682790fe63d6c83885dd23fa) (ReplayFast.packedGroup 6 0x11e421d81170bce094c1988487003a09cc0ef86ab052e3fc440590570b662544045807880bb29bc7b6404592fa0bd401d8f6d12fa025c2cf803b12ba0114184842f12cd01164be802b115600ec4ae809700ba251407380ef10820a5c157892701f2027c40580450142028c49a409f92fa025c2cf802b115600ec4ae80c312de118c14b809f0be2173c5b4409f80ba251401d895d12fa00ac45580e701de21040c78935250a2ba480d4097807607c44ae405d92fa0b4c00e8a6f21890116163880a8077025c059897d01de21040228975032e00a413c87510eb63e5c37e803b1156296449a86c5128a027c5c2896f0162202a01dd2d1128a03bc420804512ea065c059897d04f21d5434f805d1752245c17980f3017225bc09b803b06663a7c95f834f13a502e62d080f3042602c405c841706ba4cec15c405d80de09b201dc44101de21040228975032e02cc4be82790e9e1c8417980f3007604dc98892bf12a20cec02e41378b4203bc420804512ea065c059897d04f21d4c36f896703f603ec0dc835d117d02ce02289750276251433480ef108204dc16482f705c602cc455413b85de04de89a809681670a3449a4097a652011601480ef108229bc4a28045115643ec8b0904712fa2aac0a88635075a05744a8844106d211a448b924f0b0a24d416682f31dc501160778a6f128a0bec420818f07d2025c039826702e20eb44b7896712a2046407d808b0166011440580a1826203bc42082c70275025e077809712fa29bc04f896f038e066c28b80ef108201cc1f48d37101602c4077884100e625144be82d11aa219740c48935022e296424482bb0d561b8c5cb826f026e346a04fc0ef108225144be82d102620464050916f0d561b8c39e879112a2027c29f90572122077c85a41c781de29bc4a282d1108207fc0e389350162202c72e41c780e60b4432e818914b21224355857d0dc6005417c419b81de21040398a6f128a0b446b681ff1dd903be0778945033629bc4ba419b81de251417380ef128a1cfc16b40ef8772071c4ba407f833601fc07780171fbe48120e3c43d038e00720f8c43b0039071e1dc8975085a071c12d80290dfe0b243d5897d05a2130c45541c786160a5c7f885b302b625f42168017061622fc8408359115605f47f88b4f251106e614b82af0b42249c06285ab218506de1788b848143028440589450cba00a498b41b3802606dc80c41a3a58e08720ced1390bba00720a9cbfb173d01b61e18d6e80bb0da41ce40578b46183a02ac5b1239501468a093a8806b06240398262805300d4015803500aa00a402b805100ba11d4422819f076e25f495b8949003a07f407e405d80a200d4014805700aa24f441c916112be0edc4ae81b9075a252a028c02914de015a014c05114de00d4028802900d9014602e846f00aa00d40a9806d033a014433984eb20522232028c03501e6015402e846f02a601b40ce89430cba20fc9d881a3075e253c045826d05e6025c0378b350562059c95580508347301c11f85f7165625a20cec9750b6a20fc079819d003a16840d18943046e06548c2927f1e060a5c16e81cc834725d42958915034602c478141a392ea14ac48a883f0b6a03cc0ce801d0b42068c0588932834720fc4a18975046e197418a86f30dc603cc136821300de08ec3f4815f22b506762e08943046e06549d8927f0c5a0c848b48f030c1a15f420b415380ba119402a803522c200740a9815d1282029470a415da2c205744b780a51ef905768b0801d02ba20f4052934682bb05740dc82eb025703cc095415da2c22aac28a80f3012e005c8c14153a6b200d2095c2f32611017602a8035108a01748b0801d225e25240fe80fd26b225f202ec03500ba01b204ec19d02463704156815280ab00d41dc805700da015402ed371079e06cc5954055877201b402b803508de048c02e8017077625d42da8123128601540c883b1129e14a494184a70fa901560cd8054806b04ac0e3803503e205744578467013a0c0a0aec12b038e00d40f8846508f60c1c04ec1a3013900d60f8812b038e00d4457846502ba229a01ac1f1025611ec233803512e507c60958817114611ec4b040358256071c01a815d94de227c0ae81f105360b6444d41f1903e0edc45581b902810576220809d060d05061d688a0806b04ac0e38a6f025611ec4228073006a071a07ec1b9026900d64a4884508820c0c07e8141006a045c49c82db20f61c1c1d68f56828321140458135875a255204ec435003900d607d82fb031200d434d86ab0282042c04e40fd83120b248848135168e4c4c8b1891b047624ac4ee80fc82570bd4144830d05263f3c23b895b132209f40c385ef02ba1474095874d2046081400b89bf1f0207c2095c01d27620c4c12c812a82bb061c0ae801d27620ec4095831386423d6a095c94f077625d44a18667025a04ac93483130df61c9c19091a906ce3d5c8fb90db20e22452190c3cf203d0a26149846708ee099c4ac8187076e29bc0b883b912de25044b183ad107a08dc17d80fb129a01cc0458cef026a02ca133c3b90cde29bc1db85cf075a08441648267107201cc1444293861a22a414988a308c2229c190859f0b9e1952190c30d115219bc00e906314de0edc1904293861a22a4149801d076e29bc1dc8321875a22ac44f881f11420c4615481b88527)))) (q (q (q (ReplayFast.packedGroup 6 0x27b2051c05b0772482401bc3b1077200dc4bc82a500b608cc03484c323fa0384529403780b6130c1dc83bb01ca22a4168818d006e16d40514037806e130c1dc80e511520634168810105b600047214101806e06341dc80e5098622a402d92d512660af40ef9057020100de26183b901ca22a40c6903f0de61b8c37b86df0df60b4417d805b045a00041dc83bb0faa024c35884c3115201a48fe819d124a03e40d0823b02fe4b5449981170c5200dc03a85390a9d06861408b97035e2f34499419d87720eec3ea84c3115201a400b85b30366014c77e86c325aa070c499418d877201a400b83bb052e07342d9818d0faa06560d980530d863cdc12186e703ce219a0c6c3b9052e130c07288a905a201a402d91fd07762e1437c877d0b6a130c1dc818d0a921f8441640e580b6130c1dc91fd01ca0a9411983b924fe148c294852b032a0ec44d34195933e05be0008e5081cb145402d40e18a52200c055c4d50772130c016801702de0d9479883510e620abc0c28e4c80d3016c26180ab0cb20ee4034894311b628d426b83b1141e14a48da851508f628ac1ef87790ef63e743c5861113da458c0588aa080d3130c02d83b90776038411987d50986016c05583b9276222a481f86f50f160b448fe83bb0762253c2da908d08f601a45fb896d168e24ca070c0ab07724ec48fe9037077247f49d8925d0c5a148c294852b01c2270c84990711402077c15e890081c31be43be80ab07720ec4338894e81570ee48fe8979146e2a2c0e385290762294a02dc3b907762a24519865d098623fc4098815005a005c01d82a5207e1bec37986f50d621bc4371878b015649b4112825b0762293c23d879114fa02c44ff90b3090e19447ae804d83be0394070806f00b60e44991804d19a102ae1dd803b054a0ee41dd84c311fe2a2481f86fb0de202ac53e802d04b60ec4000847b207e1bec35882d1032a27fc328806f2011065616d856b1eae3aaa0bac9dd059a05920aec33b182d05461e684a8808f0004023407f80fe3a1c0ed8cbc80ff075c0ea8d04805b00b403f825b06ba0ee400b83bb02ba00040ce904b008e2aac1528195019504161dd8a7908662a22080c02913b605d44a7406980520b2416d8e2e808f3b4466e81d91ca100b603f835307620d741dc83bb005a011c0dc88e7086e007401d802902020b5c147894f124a44dc1ba85a9056a25b41b486331d8e24cc171806882030eec21e85b4808f00b41dc83bb0076011c28a809f26e1011e1a98046805b0d4c0dc802d008f4afc00b8101020a1d72016c1b911ce0d4c1ae83b9002e0eec0168f5325c2011c15a87a106ea3f7c90285d52745011e1a992e111ce01fc12d835d002e068407a8151142e09ec2068047035227ea023c017008d00b60dc88e706a60d740ca81a101ea0c644fd81c1005a4b7a0cac8e700fe096c1ae83b9002e0ad43d080f5142e27ec2538195246206120e3c233176506e60ae83b9077629dc28a819b00fe06b612d92308337454c2c7415d86ba057403fc001208a102c36c835304b60d741dc8017077601fc82585a30b42066c07a8a1714ee032c11988c083370eec01d802903e606549da9012832b3b2c72685451d990616540805082eb06442ba41718a2a06320aec0010bb905460ba8ec90431016e02d868916ad04ee1568080826f090c3614131a0d6448c8244109805e139207bc51508de2f5206bcf531e7e47f41d887b50f5a200c31880d681b3224421e889681af200c46a82b706d9030e44f8227104902e617190e4811f030c05c803b011e29bc50d40c39ea6036452f80c301ae23b405c847101ee286c83689db05a20a5c1058a6681ef035c47680d914be11c405c887b00e600ec06182b31e82196c6048a6681b300ec05c808f23ba286a06bc0b901ae286c047803a81af4b445a58a650cfa40aa05cc0b904d2286c05c80d9034a0ee406b40b98172036614b80d92096286a05cc3b90172286c6018f52817302e41dc8a56817302e41dc8a5f04ca10f453240b98772297c476817d14cd02ae0c882d1036e2dc41c580b8811f21ec11882a5011e23b405580d794be4a2c07b40ab811e23b443d804f054a08c40ca90fb14ce197418b86fb0d42035c055408f90f601cc04740f78056299a06bc87b01ae042407b8a42821308c40ca804f1f1103de1528231032a23b487d8a670cba0c5c37b86a9033e01bc027813114ba042416482cd13f240cc0908e7501be3fbc07b8a6c82630bcc5b94109832a197418b86fb0de211942f290eb071645ac3e840d780e621ea047c2a510f608c40ca810902621a7c37c8b85061e035c53382cb14ca27e42cf808e826321ec118804f0155042602782a50462297c8398f7681df01cc15d40d9854a00ea061c6c5034902e60db9247088642ba059c0890fa1028e4a181ad122902862de8428813f00bc92f40978d8a0b5a02ec10901e9006e3e3801b0309011603e86e6807700ec7b680451156017403cd1610039017601d843b12b90116022803b12ba0174168894508761b1400e405d8076017403c803b12ba039c03b8131008a03bc4a28097126a027c139811912de458c06c8ff11c85027e405925700c5025e022803b12ba251421d801d0cba04c48f592f908f2039c24386e71fe101e602280ef1082063c01d895d05920b9c17982db128a22ac49a865d01ce) (ReplayFast.packedGroup 6 0x1a60c58b71036e0b443f2402d805a00bc77883931dd5018e1d6814e805b00146a98069005a01dc031835f0216339a034c02f019e3bc2031ced900c600bc7784063871a3baa02dc0cb110213dc11588810196066c05984f680a714b43a2404d89aa0a5c2e491790039011e017820680874d84229404180e643fa01bc5e7091500b6033813a804f321c0a2400d8056237a002c001000a009c00682610b3e168c01683b9002e0d9402184371ec60d3c82180f4804f0034130800524f6167c2d1857d09860ee41dd84d5201a03ac06b400d835a00162618005001a01346018037004e011c2618005001a22bc1dc804d180647f40208027006e01a4884805a808f22bc1dc91fd077622ec8e48898801b003426a825b00a500360028063009a300c4a48027006e130c0168017001a44245698439039e25841b288bf1c4e14f2006c04d000a300c03189490082009c01b800d2682011c0e7400d852e0032029c001009a300c00280631292130c1dc91fd0082009c029910900d2246c0e7852b1006003600689dc80d307940bb4053800a018c0268c03129201040138037098600b41dc8017052a246c02989dd08721bfc219896102f217f2029c5b30366014c361876504863f240f6820680c700dc031817d052e0b4489687550efa130c1dc804d180647f401386650a2a184c143857d0c5a18fc2a34063806e44b43aa877d0e9e1cf4390804d1806009c3328005005a005c1d8893b0a521e4428a854712820dfc26a892d016205741b240418082013600282d7006d010626183b905ce47f416d82c9006e009c0028041125a01344a44041808200dc031912d0ea21e2c164847302fa0b6c1738027002e09740ff8c3f0d862fdc0b240638082130c1dc82e723fa0b6c1648037004e001402dc89d009b179c1434041800a00dc016826f04e210e420d8960804f00141dd803a800b00dc261802d0772005c1dd800504120c648fe8027008228ec46e87ef0fe20f7489687530e9e1b7c371805b009a27bc16d81e500c6307c11d8241035e0a044ec404da25a1d447cb837f0dd2051c198850b0099016e18c83bb052e0b5455585b30366014c3618efd04762e5c4f7404180b600dc02082a50dfd016e01380050632130c1dd82c9140a011e84981e504923572020c0270776130c1dc8037005a10f4219843900d2023c2d08413030a11bc53c4027808200dc1dd800506323b9c26183b923fa0ec4013805b054a011a02dd38d092641a43aa85290efa285428a8548808f009c02084c30772001418c91fd0126200c92e85230dee0774110402787620104013803709860ee402382a501561b943ef4047802e0014020825b09aa011c1d88027063200dc261938d00a202ac0ed8cb880a3145451e404780fe05ba020c017008213540eb854504b6011a020c005063208cc0138041147a00dc0288209087201d40fb800104990146016805103aa0004084405184b600b400b82a2808308cc26183b9000a0c648fe8037271a14541d88c1b0f9618b4291904d212627a2013c43d006d001601b84c3004e0014020805b00a21f7c21e806987721b92028c665077247f49c684930eaa1df4028822921f10146028843d23922682028ca3d04fe268a020c4c3006e009c002829720960a941dc91fd0556218c51e82292391001602882a500a2130c1dc8c0323fa009c01b804100d214ac03d85050a560a5c1dc91fd0cca277447089f30b66045c1d88a15271a0234002849280f701a40208051052e300c0138037098601ec4ee85b3242209049d9407b877247f48e4406980a20a5c26183b9180647f401380371166268c14f898300d200344c54069a25a1d443c58f9708e601a2020c051052e130c1dc8c0323fa009c01b83bb0452073c45d8041053e44b44c187511f2e1e2c006898b00d30b3c1bf85e7022e1a8c1988fcb0a2218a47e3405189860ee460191fd006e009c33283b100a2124c3aa877d0fbe01a411481cf012a265428a84d5209d01a601b802700a21f7c1d884c30772300c8fe806913463bec4ca4069806e009c028866509860ee460191fd09261d543be807b1f0d014626183b9180647f40138037005a0eec0208051271a16847bb84130df61be40c28f790efa01a42a6807b89aa0252034c43322be26f2020c1cf08e622ea013c0691806009c0b580bd012a0d6427492bf00822b9401683b914fe0a940844041980600dc26183b907761d9416a8433020a29fc0be88f4804f00040348c03005a005c04a8359004e03fc16a810900d20eec60182d5006e130c21c808f0b420b942198359005a005c05a807b03ee07fc13b81eb1f9228140488e0d13c606c44dc402780d202541ac8001180600dc26183b9002e0eec4fd9085004e010408a89bf00de028c152820c81470ee48fe83bb0866041453f82bb11e9025601680171c0203d2034c0370986016c1dd8aab00d202540be843d1519025621e890480d310f451c4037806e016e000904a806f0ec412d805b077200dc5078a370cb2250c03483bb01461f544ce808d012a038415789d70a2a1402070c5151ca1025603483b9039a16cc2618017012a30fc77e93351196044465840a3877201a400b80a3052e07342d9819481470ee401b8a0f146e130c46d894300b6005c05180e109aa011a070c47b0a5219642a391b50ef628ac3c580b10c22)) (q (ReplayFast.packedGroup 6 0xa0a004c005006e089c117803b00ba1c2c004405d800a00dc1158033044e08bc01d8c3100b60edc3668af702cd00de019805b00ba007403f8fc1186200da03fc1ad00b6017400e843d0301017602e81b90302017402d8005044a063202ec005045200cc02d8fc11862070c0ee4037887a0822002c03700ba001407a405d811a0004002800986c6034a002c033011a0004618805b000a03fc4fd8183020100160008037000a03d41b18037000a03d4069808c800b0174046803700b61f4c002870b210a040c9af823101424ef2002c08d005e00dc01992ab000a19ec86e90d518624c6c03f8169001214bc00981a923f5001601b804f006e08c404683af132a022c02e805b01321984017848f00662034459802b021e11bc75c806f040e3d5c04981d7000227ec0024093a12e0d7c161405d80ba0edc046405d811a00dc019805b02ce04fc86e90d51862005c2f689c5117205a400382cf131e4d7c60785f9047e0172046c037006606b47e0808d1382053a046c05b087a077201bc037122a016c16b403780663f04046403380b600dc04d80bf022e00cc0c2818905ce0bd4487814b106e03ba019c2e7013602fc019809304560bd408740bf806e0b9c179815281370b9c01b82db01bd00ce17381170bce024c0c4805b006e007432b822f00760224115843d02ce0ecc49d852d017e247c01986ab14b100ce02d801d0cae1b8c0198b970b4e08ec74c809a8127016c01b801d012610f4082409385ce02361db81ac806f0b9c0dc82f305b60bd40468037046222cc087898b2136060201bc08d05ea0b6c17981b90592016c0b2815b02ba065407f82a7207e062c37d86f51ef21bc43c580370226024c06190bf02cd030e1d980a5028e1e440b6409380b603fc0808431076e053a046c2f505b60bcc02d8225044e043c0618177017a195c2f38117011a071c2d380930862059a049c227044a06e41d9813b030e04e2046c2f3044a030c16d822702ee045c17a810f0bce016c05e865703720b240c38093036e06740b383b3014a04ec051808d0236039436682551d31067602d818d887a02f2049c6570125060e2188181876e059a019c5e706021b8c019820f2165054e44c889f045605fa0a5c949123608ac07540df925a2434115816e8137244c0c6405b82ae016c36281ac80b7000404d8ed50296016c33a8a7112ca1e0a02dc0df0b42055c36281a50872016c08689748297026c7e6412f849200ea06fc5dd0137055c362814b03d207dc0fa90230136131c0df81ed22ca3cc452d80df247637fa06fc1570136131c0a581ed1fda1b6c0f49023037e45940fc821703ea0794362820501be06740a9825f025d037e0ab86c5040a4be40a9409b829607a48b3814b03ea07e40fb81e503ce077c3628157094216547f492c7044205ec04d8c3703064ae410280df002e001c12181cb192a38320a5c14b04e209740d184e9043616b40c081aa843735741a4850d0b6606020a5c02f049e081c10d824b1aba2d040a5424b82ae093c10d84e920ae1b142528595018a0d741be824b0e62429452d86390656093210dc21b1aca05ec0c1424f84de0054023424d86e60692086d35b0209033612680cd04660432126c231046a2892124c17f046e227a097c6db025e0b948b385ad2361086628a8aa51f7a3b4a02dc21903c24cfa002c00500b5036600280d8818700140614199800a0662122c005049d090e002825682cf00140b3422d800a409a087c005021d000e0028002843b00146964015800a005210cc0050539084e00285be841b00142cc420b800a2b6a104c00526990816002870283fb001459241fb800a384a0f9c005185107ae0028c5e83c3001499041dd800a224a0e7c0051101071e002836e838b001440241c3800a3f420e0c005256506e60028854836f001491c41b3800a4c0a0d8c00523a106b6002880a8353001454c41a7800a3c8a0d0c005234102060028080833b00140d34195800a211a0c6c00510750616002882e82ff001440f417d800a20d20bcc00510c905de002885e82df0014419416d800a21420b2c00510410576002885882b70014424414f800a214a0a3c005109504ee002886a826f001443f4115800a21b2086c005110504260028874820b001441f4101800a213a07fc00510ad03ae002884481cb001442d40e1800a209206bc00510510336002886e8183001443940bd800a21da05ac005110d02ce00288788157001441e40a3800a21c204ac0050779024e2c09112812300b40ed80068033451c1c9914a800f02440038c6d07263392003c019000e338c1c38ce4800f00046678007005a00140338cb1010215142718133007500661018ce8800f001c2a18001199e001465880930f3e0064263900d06ba33847aa8095094a07a44338f510a1a05ec09b40958b82000466784ab24b215846759263053201dc0e28c6c8033024c0008019018230cc71c87a12046056c04a84c127b1025664a800121e6087411081f703be04340a98c3701e2095a049c0010636189c0b5816d201a47044c08e8d0442325412240078002333c0498ceb012a00ec64a835d201a33842e083ff02a60a7c12f80071985025600080d3199e04cc0ab802f19d200141ae8ce103c22a641c88c6c8127000413a8152812300bc674407f805e4aac066407b854a40d203ac02f22d9) (ReplayFast.packedGroup 6 0x1fd4045852902620e843e5854b06d612ec11a8b4913e2179c0a2857f0b064432006c00d00c6015c51a8077143a02f43d989a1016227c403f8057146a11ac05e807300c606647da8751022e19947a480e901c61d5434f871d08821fdc3fa80ad07c2010404280870d021c0403e85130a1e0044011839680fb3ed43a8871d20be1494008839880ef00bc8954057817a018c03e89f10172237c01a8a3d0bde01dc17a805680ef01f44f88063017a02e446f8035147a01dc164802f042101de05c88df143a01f44f88063017a00d451e808101ce0bd403b408191be287423b8a3d017a01cc8f5808105ea354205cc12b017a063c03190fb147a01f44f88a1d01722684091819f05e605549b293090aaa0b0487940b9a12a3a743bd806f0f162dcc164862080fb04b42fd80b9252201f205cc063017228f409685fb017a02c44d0852b0112421c84a88df0ef23e7410a81df249502e609685fb1eb619bc83280b91fc24564171851d0af2036c7ab861f0a6e09442d1871281af016c7c28004808b18b479740138026011444781e903ce07b471c40d5803200bc40440d380322022068c02f019b1454004400380060332067c00302a1023e001808e8077000c01d40cb80060912063c0030439030e00185b4817f000c10640b58006082a053c003034901fe001807e812b000c7734093800629da03ec003034d01ee001900c80eb000c0bc406d80062842033c0030211019600188dc80c7000c51c4061800628ca029c00313dd01260018a2c8063000c512402d800628ea00cc019005e002200cc35d0016000401683531a62142c03284ad06be319c822800f0032102c0ed85c902b234d2016c35f072632e408880011c99005674486050059003e0059045005e0d7c007840d1181003e0048015006234d469c800f06a634c2018c009072639f47408353001e39ca00ccd2b0726393200acd3d07263a12005c20303fe002c3e1800303ee07fc101801500320124002805b00a6000435386b500fe087477991390c0a1454555803080bb000c04a40538032002c00a841a80330064005859b04d607dc00a81a110ce014a00cc00b0b3609ac0fb81ff002a0064029c00501a900664338349023a2c32005c1f70406002c0248019005601f48228261000a016c135905715aa16947c985692766074c1e840198092002c0fb81ff0102014c00c8049001600148768b408033000c1308c5b00ba3f0400c405d80060812029c1b3208a07fc10187c0809b000c5554049802a005c023c0011181002e10181ff0016011c31180d100921b147e093628093011c10181ff0016188c0688137143e005c4b0800100f5011e822801524e2002e001800503ee07fc00086b5001610ec03f40438086000c02388dd0462035a023c23504660382021c003025d006607280948017000c04780050d6a0712004c017197a00040888e50800700040218003005e002403180191d99000e00184d5037a011c00181db0541000e0238043001200bc2a1800b06ba033c0368e8703aa029c001400b801200bc161800b0bc1011e021802f00120124236835d00ea00240218049005e11b41ae909705160ebc1db8353220e011c25c87a08093010c004802f00920d7c1b180751e4e024c2f081d70099011e2e481f30f424ec400e8b4f239e218c0e880530195010e1d78001076e3d5c0238061016a005c0f78239008613ac286826f04e209747b1929880870b241db807500ba04f444686730f4207cc0999335008605ec08380731ea2019a05ac017008e02d403081ef047200bc0048f5700ea402400292d920b2127c0bd9335241d02d6030804704de09c40f784eb01da27ec20d83e680c3011c137806100420d7c04cc10b000d01868838f57001200bc447826f01320d7c0f9804300e63562023cf570012011a00dc087015d002600b800102ae006c03080050a6a03b400483b7168201d405a83d32292087c7b240b58196073c118896880c30054460401ba08a02d4030802f0366006a05ac061005e04cc2d74061800a03b4030830480cf032c0e7819b239a13da031c019228e0e24762400b81da0012003c0df19b2001c1c38cd4800f034c66880bf18d60d7466d9045000e335c2058cdf0b86336430185dd018607dc27f81b300ce07fc2768063195e07ac09489cb244a0362003c0bf18d6034c66881f7193e13cc1a98cd3064e0d7466d84ad018600841df80c7083e002c66f827119b2001c304838719aa13fc0d9806709da018c55a8caf03d604a405a814d23ad002e2b184bb083e08f4396872f0e1a002c24e40c3802a030a072d0570009034e06980df805e3372069c38d19b1030e63580bf87263362050c347228901ae045806a811b02342cf87c524cd02460488eb081370784086406988ce01a2020c1890081026600081c8811b00bc4d4401380260b1203fc05b03810176017931a806f170c8da4033835e088a004c02f11dd00160008005006e089c117803b005e00248b692ab045600cc618805b003a0ebc1db893b02ce00a40cb866109261d3c3909235176e0d9c4a0805d0962052c8f680df2136420c0a9405d8012001401b8227045e00ec0178033184a016c0028037044e00741158033045e00ec618891f0b520ebc49d8029076e059c0cb866109261d3c3908bb712821d4c36f852d029602ec06f93130476))) (q (q (ReplayFast.packedGroup 6 0x4e6a015c005004a001c0758003003a0aa40c8803b24ba1bd43c5802b017e00a47ae807d02dd00ae00182a9032200ec92e86f50f1603ac0fe817f005201a45fb80ab016205ba002c025000e001401940258076004c001801d004a001c8238635075a00c4927802b06222552015c00300761efc37a878b00520c4428a8f5d125d009600380030026007401d8025062204d2012c0030026007401290a90075009601d83110281008e1208efd02e60afa009c023005e000c0c88007005200ac154807f20da0b240099109002207940184013800606440118029000e00ac154807f20da00dc01882c9003a0a6c14b802f004a004c0164025805200ec5e581210286079492787f9125604942f186350a2a03dc0a284d50afa009201bc003000e0644011802b055201fc019c02f001900ae01d80291f6a1d6c37e802f00061ef492e86ff000a07f402581fa804700bc003803b0186026c0044007827e0bd40158003004600ec046801d055200a40008007087a0414454809b0f7e01cc0a486fb02be1ac40434031805e001401f402d800607340ba919d13b9009e11882370075006e053843b00fd006600c9008801b02fc0044003800600dc0068439011d003601b800300a6011c21c8a1e8007014c001802d23ae015c01b804d032e0254006805b004e0d5c02e82790eaa1a7c00d804f08663d040578a2100621f9c037807100a2020c0448515072a26641b38040805b015c001805d006e01340cb805306ae025424987550efa1a7c3a7873d0ea61b7c006805b0006009c0278f41015e01bc041815f02c6022402283bf005a28c4024899b2446141402089d50c62032414f80330509011602a800c805b41442248447008a00b202bc037009a065c029800d00b6000c0138057005a475c2d89145009e0cec54283471429015e0cb809504f211bc3aa869f009e10cc7a08d5f1f1201bc13688d311ae16c4050404d809a014e04f800c80a3455c3a7873d0bca0e141c8844520fa1f5c02c83f3052101360598067008f01ac006403780060184006805b005e027c0668a36801b009c0018037001a011c21e80c1155e283a023c00d0006009c02380c12762013c21a80071446488c15a4047887a00360018213006e009c03f80bd009e00345178a350cca02f4478845b10561d3c85d83e10d7a237c39e89a100de020c0af808b142601041b3907d211228f45c789f0808314fc0178f25016a0d6c236403f8016034a01bc00300c610f40304003875a00e4013800300ce01340278001000d000e01c80030046009c0298041006e008c001803900a6010401385151da61e0401f813b0896028a01fc023000600e40298041004e22c401180030072014c02080270a2a3b4c3bd878b007e0c7c2f284650432132c16484350b02282c50480f303c5010651e8051145e284c32c8084807f00e40018023004e0eb40208053008e00fc51e8a2f017a02b4509403f89ae00fc28a8ed30f021bc402b804f0401015e09d87910145014e013807f018e08d426b813b236a028a020c11f00ce0194016806d0092018c03981890cae022c3c8811906d21d043a187470f261a7c38f87250d6601040548399073e45bc0ea81d90c6218142e54039801600e2023c06511c2234c04088d88073016c06a4037805a02cc5578a148007000c1d680a5007200dc0064039802e000c052803900b616c44dd8046806f00dc013403f8166015c50a40038072000c02d803f00ca008c0168067075a01b4020869d1f2e2964029907b1eae15aa01fc00300b600e41168023004e01e405988e11452013c07d8d5f0d361a7c390803f075a285201fc0b3011641ac1b3907b13e60bf408b803e80f3000c035c05b01a1000e011800d005e009c035923d0a2a002421a800280d710d40184039804e458400683ad025600de21d808f022a2abc5044027804e01e44a18037128210ec21a8098806f01e44a1806b033e00a40118949005e009c01d8515087610d449e893f075a00e449d80371e3901ae03c89430046252401d817d113e00d40da892d016225042f2806b075a24ea056c5e500d501e621e802782fa063c01d802900f2250c7da874f0e7a02dc4a4851500fe2f5401384af0afa1354056892d0bce0a1c16485050a4e149401a889f003a1f343e7910d0afe158c49e914d01e622fc4a080c524ca0abc09182b908a901e601d80b7129205f4056892d006a01e444f40b7815a24b400e817d0076008c0468943059200ac332828d113d02b600e80ad12920b7c04640ad805e01fc03b4099927e029449e4081810215ea043c10b016d02162a5808188961e0203ec2e1048d01de066803a80af01047d6906080970b8402b401b8096006a02bc1e50021001e00b80068043005c04c802080470bd4017821100ee002c36480c9208a1ec2008c00b040d00360068a3d017a018c00888df0046421c4d04023801a28f405e80630022237c01a80b113e100460068a3d00ae28d40cc80bd00c60144237915f0ea21d5438e877d212a2684008805d004601bc1cc8367024e3c941a589d2804709b4008c06300ae02f40068a3d146a06648af87550efa42544d0846f00a2199450e80111426008c1b38395169227c42f383ff0289008e51a8f25068e47c2008c06300ae02f40068a3d146a06648af87550efa42544d0874f0e4211bc02886650fee) (ReplayFast.packedGroup 4 0xc60c98030805b07b4018402b8d6a00c2014cf730061009e7648030804b06ec018402383d200c200ec1e70061004e0018043004e08cc1658074801b00e403d400781ea0016002805b00760344012400585ae008c006800511524b440028023001a22a4174800d000e00140128023115207c44ad801d051e004c01480c301e624942d480f905fe0bb401d865912664b5401584cb0afa031411d82830dbe017c2948031129e027401e402b8b5200ec32c87a30f3a1b7c05d913f0a5206bc0189119129d009600380248047001c0118025801a25e404b8004804700ec002800d004600c401a802f00ee42dc02d82d71265008e01d8515020a0dfc0b78013a16e00c2006c0051f820b9c002c00d00264584002400d801a001402d80030322001c01d802320ea1bec01280030322001402d8023007600a40b840238062001402d80030322001c01d82c922120794011802b05a2226c28a829b01f249fc92e85750c621bdc45086df0dc100ae1648005000e442401881e50046003400980030076277407e4025915e00a47c6400d800a00bc003805b001900160028025000e03ac001801d05520644015802d03fa1e6c37a878b03fa03ac01d80bf00522a940d880b1015500b60158025005e001400380eb000600741548191009602fc0fd80cb0052)) (q (ReplayFast.packedGroup 3 0x5c00986c5000e09d400280f5000a004c000832305ce00ac18d831d003200b40b58637001e3cc42148014800f005c00982e7000e00bc00880090033409401690428013411400088bf00260b9c604802900560c6c00e802302d205ac00b802d1e620024130859b0956009400f80dd02c20d92004c00100260b9c015801d063a18dc2628005117e0c8c0048015812608d40e740098002005c00982e7000a0244014802b005a302445f802f001200642c88605002a076c65f4013802600141528002802700cc00d8035005e0004019800b04ea09bc0798031000a01fc0098ef2806b0004010403380020066017800b0031) (ReplayFast.packedGroup 1 0x10006001c00682e70051000e0038001007201ec005835d005e000c12f80cf0f42402406b801b01e2009a001c005000600041528020800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28176 : (runProg 6 (evenMask 217) (s28176,get4 s28176 0) p28176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5703,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u44 Z2151 44),(R Z6555 u110 110),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3188,(R Z7309 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4890,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1362,Z5865,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6737,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R Z7561 u88 88) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),Z5188,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6092,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6879 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R Z7764 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),Z5431,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1929 38),(R Z6363 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2977,Z7073,Z2977,Z2977⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1180 u88 88),Z5738,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,Z6591,Z2230,Z2230⟩,⟨(R Z3227 u110 110),(R Z7393 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z353,(R Z5065 u84 84),Z353,Z353⟩,⟨Z1403,(R Z5976 u88 88),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6782,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7628 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),(R Z5239 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1656 u88 88),Z6131,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6900,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3680⟩,⟨⟨(R u79 Z792 79),Z5462,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2002 u40 40),Z6406,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z3007 90),(R Z7094 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4781 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1262 90),Z5819,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z6663,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7500 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z400 u88 88),Z5116,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1495,Z6020,Z1495,Z1495⟩,⟨(R u113 Z2621 113),Z6806,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z7663 u110 110),Z3498,Z3498⟩⟩,⟨⟨Z692,(R Z5263 u84 84),Z692,Z692⟩,⟨(R Z1788 u36 36),Z6248,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,Z6970,Z2855,Z2855⟩,Z3737⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5503,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2084,Z6470,Z2084,Z2084⟩,⟨Z3071,Z7117,Z3071,Z3071⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5848,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u38 Z2353 38),Z6713,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3270 63),(R Z7520 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u12 Z460 12),Z5147,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u86 Z1534 86),Z6054,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2672 u36 36),Z6829,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3578,(R Z7701 u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z734 15),(R Z5297 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1860 100),Z6306,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2912,Z7006,Z2912,Z2912⟩,Z3771⟩,⟨⟨(R Z1046 u22 22),Z5636,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2131,(R Z6520 u110 110),Z2131,Z2131⟩,⟨(R Z3123 u108 108),Z7143,(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z5725,Z1129,Z1129⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨Z3197,(R Z7328 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z308 15),Z4894,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z5870,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6744 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7565 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z579 12),Z5192,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6098,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,Z6886,Z2750,Z2750⟩,⟨Z3641,Z7768,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z760 15),Z5442,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),(R Z6372 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2988 u26 26),Z7079,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1189,Z5742,Z1189,Z1189⟩,⟨(R Z2240 u108 108),Z6600,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7401 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z5069 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u12 Z1413 12),Z5986,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2537 113),Z6791,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z7633,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),(R Z5245 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6155 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6946 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5486,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2010 104),Z6416,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3025 63),(R Z7103 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4802,Z141,Z141⟩,⟨(R u90 Z1268 90),Z5826,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,(R Z6691 u110 110),Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z7504 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5131,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1500,Z6028,Z1500,Z1500⟩,⟨(R u113 Z2632 113),Z6815,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,Z7677,Z3519,Z3519⟩⟩,⟨⟨Z702,(R Z5267 u84 84),Z702,Z702⟩,⟨(R u100 Z1797 100),Z6260,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2882 u40 40),Z6974,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3742⟩,⟨⟨Z975,Z5507,Z975,Z975⟩,⟨Z2107,Z6483,Z2107,Z2107⟩,⟨(R u44 Z3091 44),Z7122,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5852,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2358,Z6718,Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R Z7525 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z477,Z5173,Z477,Z477⟩,⟨(R u90 Z1538 90),Z6060,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u100 Z2681 100),Z6837,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3596,(R Z7719 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),(R Z5301 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),Z6320,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2940 113),Z7026,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3794⟩,⟨⟨(R u86 Z1053 86),Z5655,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2136,Z6528,Z2136,Z2136⟩,⟨(R u63 Z3140 63),Z7150,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1136,Z5729,Z1136,Z1136⟩,⟨Z2182,Z6567,Z2182,Z2182⟩,⟨Z3201,Z7335,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z331 79),Z4900,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨(R u44 Z2466 44),(R Z6765 u88 88),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3353,(R Z7584 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5215 u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1628,Z6110,Z1628,Z1628⟩,⟨Z2764,Z6890,Z2764,Z2764⟩,⟨Z3647,(R Z7813 u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5451,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1943 38),(R Z6390 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2992,(R Z7083 u88 88),Z2992,Z2992⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4771 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,Z5746,Z1199,Z1199⟩,⟨(R u44 Z2248 44),(R Z6616 u110 110),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3241 63),(R Z7484 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z379 u40 40),Z5090,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1427,Z5995,Z1427,Z1427⟩,⟨(R u49 Z2544 49),(R Z6795 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7640,Z3456,Z3456⟩⟩,⟨⟨Z671,(R Z5251 u84 84),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6162,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6950 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3704⟩,⟨⟨Z922,Z5492,Z922,Z922⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6450,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3050 127),Z7107,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3885⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4808,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1280,Z5833,Z1280,Z1280⟩,⟨(R Z2342 u110 110),(R Z6699 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3262 127),(R Z7510 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5137,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,Z6038,Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z6819,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7685,Z3536,Z3536⟩⟩,⟨⟨(R Z719 u110 110),(R Z5289 u84 84),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1817,Z6286,Z1817,Z1817⟩,⟨Z2886,(R Z6988 u110 110),Z2886,Z2886⟩,Z3759⟩,⟨⟨Z979,Z5597,Z979,Z979⟩,⟨Z2112,Z6488,Z2112,Z2112⟩,⟨Z3108,Z7127,Z3108,Z3108⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u38 Z260 38),Z4854,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5857,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u38 Z2363 38),Z6722,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3294 127),(R Z7530 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z495 90),Z5178,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1542,Z6067,Z1542,Z1542⟩,⟨(R u49 Z2706 49),(R Z6844 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7730,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z746 79),(R Z5305 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z6342,Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z7035,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3800⟩,⟨⟨Z1064,Z5661,Z1064,Z1064⟩,⟨(R u44 Z2140 44),Z6534,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4720,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,Z5734,Z1168,Z1168⟩,⟨(R Z2186 u108 108),Z6579,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3221,Z7344,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z341 79),(R Z5058 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1399,Z5966,Z1399,Z1399⟩,⟨(R u49 Z2511 49),Z6776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z7601 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z622 15),(R Z5220 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1645,Z6122,Z1645,Z1645⟩,⟨(R Z2775 u22 22),Z6895,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R Z7849 u110 110),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z768 15),Z5458,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6398 u88 88),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u90 Z2998 90),(R Z7089 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4777 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1204 u22 22),Z5750,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6627,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3250 127),(R Z7493 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z390,Z5098,Z390,Z390⟩,⟨Z1465,Z6008,Z1465,Z1465⟩,⟨Z2594,(R (R Z6802 u88 88) u110 110),Z2594,Z2594⟩,⟨Z3463,Z7646,Z3463,Z3463⟩⟩,⟨⟨Z688,(R Z5257 u84 84),Z688,Z688⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z6238 u88 88),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u127 Z2847 127),(R Z6956 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3729⟩,⟨⟨Z961,Z5496,Z961,Z961⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6458,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3061 127),Z7112,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4812,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1317 90),Z5841,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2347,Z6707,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7514 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z450 65),Z5143,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1528 86),(R Z6047 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2668 u36 36),(R Z6825 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3557,Z7694,Z3557,Z3557⟩⟩,⟨⟨(R Z723 u110 110),(R Z5293 u84 84),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6294 u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u104 Z2897 104),(R Z6997 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3763⟩,⟨⟨Z989,Z5605,Z989,Z989⟩,⟨Z2119,Z6500,Z2119,Z2119⟩,⟨Z3119,Z7135,Z3119,Z3119⟩,Z4328⟩⟩,⟨⟨⟨Z275,Z4858,Z275,Z275⟩,⟨Z1341,Z5861,Z1341,Z1341⟩,⟨Z2367,Z6729,Z2367,Z2367⟩,⟨(R u127 Z3298 127),(R Z7544 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5184,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨(R u113 Z2731 113),Z6860,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,Z7746,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),(R Z5309 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),(R Z6354 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7068 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),Z5690,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2147 44),Z6539,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3165 127),Z7170,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5704,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u44 Z2152 44),(R Z6556 u110 110),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3194,(R Z7310 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z300,Z4891,Z300,Z300⟩,⟨Z1364,Z5867,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6738,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R Z7562 u88 88) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),Z5189,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6094,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6880 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7765 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z755 79),Z5432,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1930 38),(R Z6367 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2982,Z7074,Z2982,Z2982⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,Z5739,Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z6595,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3228 u110 110),(R Z7394 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z356,(R Z5066 u84 84),Z356,Z356⟩,⟨(R u12 Z1404 12),Z5980,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 Z2532 113),Z6783,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7629 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),(R Z5240 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z6135,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,Z6920,Z2806,Z2806⟩,Z3682⟩,⟨⟨(R u79 Z793 79),Z5463,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2004 104),Z6410,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u90 Z3010 90),Z7096,(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4782 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1264 90),Z5820,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,Z6664,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z7501 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,Z5123,Z406,Z406⟩,⟨Z1496,Z6023,Z1496,Z1496⟩,⟨(R u113 Z2622 113),Z6807,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7664,Z3500,Z3500⟩⟩,⟨⟨Z693,(R Z5264 u84 84),Z693,Z693⟩,⟨(R Z1789 u36 36),Z6250,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2859,Z6971,Z2859,Z2859⟩,Z3738⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5504,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2096,Z6471,Z2096,Z2096⟩,⟨(R u44 Z3085 44),Z7118,(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4843,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),Z5849,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2355,Z6715,Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R Z7521 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z466,Z5165,Z466,Z466⟩,⟨(R u86 Z1535 86),Z6055,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2673 u36 36),Z6831,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3589,(R Z7708 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),(R Z5298 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6310,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2920 49),(R Z7012 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩,⟨⟨(R Z1048 u22 22),Z5640,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2133,Z6522,Z2133,Z2133⟩,⟨Z3124,Z7144,Z3124,Z3124⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4680,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1130,Z5726,Z1130,Z1130⟩,⟨Z2170,Z6563,Z2170,Z2170⟩,⟨Z3198,Z7331,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z309 15),Z4895,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z5871,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6745,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z7566 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5209 u84 84),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1606,Z6099,Z1606,Z1606⟩,⟨Z2753,(R Z6887 u88 88),Z2753,Z2753⟩,⟨Z3642,(R Z7791 u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),Z5443,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1934 38),(R Z6378 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2989 u26 26),Z7080,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4766,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,Z5743,Z1190,Z1190⟩,⟨Z2241,Z6607,Z2241,Z2241⟩,⟨(R u63 Z3235 63),(R (R Z7407 u88 88) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z376 u40 40),(R Z5070 u84 84),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u12 Z1414 12),Z5990,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6792,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3451,Z7635,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z659 79),(R Z5246 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6156 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6947 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5488,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6436 u110 110),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z7104,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3881⟩⟩,⟨⟨⟨Z147,Z4805,Z147,Z147⟩,⟨(R u90 Z1271 90),Z5828,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,(R Z6692 u110 110),Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z7506 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5134,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z6030,Z1503,Z1503⟩,⟨(R u113 Z2633 113),Z6816,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z7682 u110 110),Z3521,Z3521⟩⟩,⟨⟨Z708,(R Z5285 u84 84),Z708,Z708⟩,⟨(R u100 Z1798 100),Z6264,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2883 u40 40),(R Z6978 u110 110),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3747⟩,⟨⟨Z976,Z5508,Z976,Z976⟩,⟨Z2108,Z6484,Z2108,Z2108⟩,⟨Z3093,(R Z7124 u110 110),Z3093,Z3093⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4851,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5853,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u38 Z2359 38),Z6719,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),(R (R Z7527 u88 88) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z484 u26 26),Z5174,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1539 90),Z6062,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u100 Z2690 100),Z6838,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3598,(R Z7727 u110 110),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z743 79),(R Z5302 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1874 38),Z6327,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2943 113),(R Z7031 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3795⟩,⟨⟨(R u86 Z1057 86),Z5656,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2137 44),Z6530,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3151 127),Z7151,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4709,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,Z5730,Z1141,Z1141⟩,⟨(R (R Z2183 u108 108) u110 110),Z6568,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3203,(R Z7339 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z334 79),Z4901,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,Z5955,Z1392,Z1392⟩,⟨(R Z2478 u40 40),Z6767,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3355,Z7587,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z586 12),(R Z5216 u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1629,(R Z6114 u88 88),Z1629,Z1629⟩,⟨(R u38 Z2765 38),Z6891,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3649,Z7815,Z3649,Z3649⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5453,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1944 38),(R Z6392 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2994,(R Z7084 u88 88),Z2994,Z2994⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4772 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z5747,Z1200,Z1200⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6620,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3247 63),(R Z7489 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z380,Z5091,Z380,Z380⟩,⟨(R u90 Z1433 90),Z5996,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2546 49),(R Z6796 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7641,Z3458,Z3458⟩⟩,⟨⟨Z676,(R Z5254 u84 84),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6951 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩,⟨⟨Z940,Z5493,Z940,Z940⟩,⟨(R u104 Z2064 104),Z6454,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3051 127),Z7108,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3992⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4809,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1287 u81 81),Z5834,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2343 u110 110),(R Z6700 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3263 127),(R Z7511 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6040,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2645,Z6820,Z2645,Z2645⟩,⟨Z3542,Z7687,Z3542,Z3542⟩⟩,⟨⟨(R Z720 u110 110),(R Z5290 u84 84),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6288,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u104 Z2888 104),Z6989,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3760⟩,⟨⟨Z980,Z5601,Z980,Z980⟩,⟨Z2113,Z6490,Z2113,Z2113⟩,⟨Z3112,Z7129,Z3112,Z3112⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4855,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1333 90),Z5858,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2364,Z6723,Z2364,Z2364⟩,⟨(R u127 Z3295 127),(R (R Z7535 u88 88) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u90 Z504 90),Z5179,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6068,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2707 49),Z6846,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,Z7731,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z747 79),(R Z5306 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6344,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R Z7054 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩,⟨⟨(R Z1075 u81 81),Z5662,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2144,Z6535,Z2144,Z2144⟩,⟨(R u127 Z3162 127),(R Z7167 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1176 u88 88),Z5735,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6580,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R Z3224 u110 110),(R Z7349 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5060 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1400 12),Z5968,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2515 49),(R Z6779 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,Z7611,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),(R Z5221 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),Z6123,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u86 Z2783 86),(R Z6897 u110 110),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3670,(R Z7850 u110 110),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z786 79),Z5459,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z6399 u88 88),Z1977,Z1977⟩,⟨(R u90 Z3001 90),(R (R Z7091 u88 88) u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4778 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,Z5751,Z1235,Z1235⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6628,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u127 Z3251 127),(R (R Z7497 u88 88) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z392 104),Z5099,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1470,(R Z6015 u110 110),Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z6803 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z7648 u110 110),Z3464,Z3464⟩⟩,⟨⟨Z689,(R Z5260 u84 84),Z689,Z689⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨(R u127 Z2849 127),(R Z6957 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3730⟩,⟨⟨Z962,Z5497,Z962,Z962⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6459,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3062 127),(R Z7114 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1318 90),Z5843,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2350 38),Z6710,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3267 63),(R Z7516 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z452 65),Z5144,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6048 u88 88),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2669,Z6826,Z2669,Z2669⟩,⟨Z3560,Z7695,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z728 15),(R Z5294 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6295 u88 88),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u104 Z2899 104),Z6998,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3764⟩,⟨⟨Z990,Z5606,Z990,Z990⟩,⟨Z2121,Z6504,Z2121,Z2121⟩,⟨(R Z3120 u108 108),Z7136,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4344⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4886,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1343,Z5862,Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z6730,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3299 127),(R Z7545 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5185,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6087 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),Z6861,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,(R Z7755 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R Z5310 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),(R Z6358 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2961,Z7069,Z2961,Z2961⟩,Z3827⟩,⟨⟨(R u86 Z1110 86),Z5692,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2148 44),Z6540,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3166 127),Z7171,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4660,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1122 86),Z5706,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2154,Z6559,Z2154,Z2154⟩,⟨Z3195,(R Z7317 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z302 15),Z4892,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1366,Z5868,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6739,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R Z7563 u88 88) u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),Z5190,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z6881,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,Z7766,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z757 79),Z5436,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1931 38),(R Z6368 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2986,Z7076,Z2986,Z2986⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,Z5740,Z1187,Z1187⟩,⟨(R Z2237 u108 108),Z6596,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3229 u110 110),(R Z7399 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z359,(R Z5067 u84 84),Z359,Z359⟩,⟨(R u12 Z1411 12),Z5982,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u113 Z2534 113),Z6785,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z7631,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R Z5243 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2808 63),(R Z6928 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3684⟩,⟨⟨(R u79 Z794 79),Z5481,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2006 104),Z6411,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3012 u114 114),Z7097,(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4783 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1265 90),Z5822,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2316,Z6667,Z2316,Z2316⟩,⟨(R u127 Z3256 127),(R Z7502 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5125,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,Z6024,Z1497,Z1497⟩,⟨(R u113 Z2623 113),Z6808,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3510,Z7665,Z3510,Z3510⟩⟩,⟨⟨Z694,(R Z5265 u84 84),Z694,Z694⟩,⟨Z1791,Z6255,Z1791,Z1791⟩,⟨Z2872,Z6972,Z2872,Z2872⟩,Z3739⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5505,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2104,(R Z6478 u110 110),Z2104,Z2104⟩,⟨Z3086,Z7119,Z3086,Z3086⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4846,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5850,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u38 Z2356 38),Z6716,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7522 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u12 Z470 12),Z5168,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1536,Z6056,Z1536,Z1536⟩,⟨Z2678,(R Z6835 u110 110),Z2678,Z2678⟩,⟨Z3591,Z7709,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z739 15),(R Z5299 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6311,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2921 49),Z7014,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩,⟨⟨(R u86 Z1051 86),Z5650,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2134,Z6524,Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7148 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1132,Z5727,Z1132,Z1132⟩,⟨Z2171,Z6564,Z2171,Z2171⟩,⟨Z3199,Z7332,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z320 15),Z4898,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z5872,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6746,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,Z7567,Z3351,Z3351⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5210 u84 84),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1617,Z6100,Z1617,Z1617⟩,⟨Z2755,Z6888,Z2755,Z2755⟩,⟨Z3644,(R Z7804 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z762 15),Z5447,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1941 38),(R (R Z6386 u88 88) u110 110),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2990 u26 26),Z7081,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3848⟩⟩,⟨⟨⟨Z88,Z4767,Z88,Z88⟩,⟨Z1191,Z5744,Z1191,Z1191⟩,⟨(R u44 Z2243 44),Z6608,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3238 63),Z7422,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z5071 u84 84),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1421 90),Z5991,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2542 49),(R Z6793 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7637,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z660 79),(R Z5247 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6948 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5490,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6442,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3045 127),Z7105,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4806,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1273,Z5830,Z1273,Z1273⟩,⟨Z2338,(R Z6695 u110 110),Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R (R Z7508 u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z6031,Z1504,Z1504⟩,⟨(R u113 Z2634 113),Z6817,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7683 u110 110),Z3524,Z3524⟩⟩,⟨⟨Z714,(R Z5287 u84 84),Z714,Z714⟩,⟨(R u100 Z1799 100),Z6272,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2884 u40 40),Z6979,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3756⟩,⟨⟨Z977,Z5587,Z977,Z977⟩,⟨Z2109,Z6486,Z2109,Z2109⟩,⟨Z3099,Z7125,Z3099,Z3099⟩,(R Z4209 u84 84)⟩⟩,⟨⟨⟨Z244,Z4852,Z244,Z244⟩,⟨(R u90 Z1330 90),Z5855,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2360,Z6720,Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R Z7528 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u90 Z491 90),Z5175,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u86 Z1540 86),Z6063,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6840,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3603,(R Z7728 u110 110),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z744 79),(R Z5303 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1879 38),(R Z6334 u110 110),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2946 113),(R Z7032 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3797⟩,⟨⟨(R u86 Z1058 86),Z5659,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2138 44),Z6531,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3152 127),(R Z7159 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4711,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,Z5731,Z1153,Z1153⟩,⟨(R (R Z2184 u108 108) u110 110),Z6571,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3208,Z7340,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z335 79),Z4902,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,Z5956,Z1393,Z1393⟩,⟨(R (R Z2503 u108 108) u110 110),Z6768,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3357,(R Z7593 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z5218 u84 84),Z618,Z618⟩,⟨Z1630,(R Z6115 u88 88),Z1630,Z1630⟩,⟨(R u38 Z2767 38),Z6892,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3651,(R Z7837 u110 110),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z766 15),Z5456,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6394 u88 88),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u90 Z2995 90),(R Z7085 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4773 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z5748,Z1201,Z1201⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6622,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3248 127),(R Z7490 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z383 104),Z5094,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6000,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2547 49),(R Z6797 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7642,Z3460,Z3460⟩⟩,⟨⟨Z681,(R Z5255 u84 84),Z681,Z681⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R Z6953 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3725⟩,⟨⟨Z941,Z5494,Z941,Z941⟩,⟨(R u104 Z2066 104),Z6455,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3056 127),Z7109,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4008⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4810,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u90 Z1315 90),Z5839,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2344 u110 110),Z6703,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3264,(R Z7512 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z447 65),Z5141,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6042,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2647,Z6821,Z2647,Z2647⟩,⟨Z3546,Z7689,Z3546,Z3546⟩⟩,⟨⟨(R Z721 u110 110),(R Z5291 u84 84),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u100 Z1847 100),Z6290,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u104 Z2891 104),Z6993,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3761⟩,⟨⟨Z987,Z5603,Z987,Z987⟩,⟨Z2115,Z6494,Z2115,Z2115⟩,⟨Z3115,Z7131,Z3115,Z3115⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u38 Z265 38),Z4856,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5859,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u38 Z2365 38),(R Z6727 u110 110),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3296 127),(R (R Z7542 u88 88) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z5180,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6070,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2719 49),Z6847,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7744 u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z748 79),(R Z5307 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1917,Z6346,Z1917,Z1917⟩,⟨(R u113 Z2955 113),(R Z7064 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3814⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5683,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R u127 Z3163 127),(R Z7168 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1177 u88 88),Z5736,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z6587 u110 110),Z2189,Z2189⟩,⟨Z3225,(R Z7358 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z344 79),(R Z5061 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,Z5972,Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6780,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7619 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z645 79),(R Z5235 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),Z6126,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u86 Z2788 86),Z6898,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3672,(R Z7851 u110 110),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z787 79),Z5460,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1999 u40 40),Z6402,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3003,(R Z7092 u88 88),Z3003,Z3003⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4779 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1259 u26 26),Z5752,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6659 u110 110),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3252 127),(R Z7498 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 Z394 104),Z5100,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1471,(R Z6016 u110 110),Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R Z6804 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7650,Z3465,Z3465⟩⟩,⟨⟨Z690,(R Z5261 u84 84),Z690,Z690⟩,⟨(R Z1786 u36 36),Z6244,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6958 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩,⟨⟨Z963,Z5498,Z963,Z963⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6460,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3063 127),Z7115,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4836,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5844,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2351,Z6711,Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R (R Z7518 u88 88) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z455,Z5145,Z455,Z455⟩,⟨(R u90 Z1532 90),Z6050,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2670 u36 36),Z6827,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3561,Z7696,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z730 15),(R Z5295 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6298,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u104 Z2902 104),Z6999,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3765⟩,⟨⟨(R Z992 u18 18),Z5607,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z2125,(R Z6518 u110 110),Z2125,Z2125⟩,⟨(R Z3121 u108 108),Z7137,(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4360⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4887,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1344,Z5863,Z1344,Z1344⟩,⟨Z2371,(R Z6734 u88 88),Z2371,Z2371⟩,⟨(R u127 Z3300 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5186,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6088 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),Z6873,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,Z7758,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),(R Z5311 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),(R Z6359 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,Z7071,Z2965,Z2965⟩,Z3829⟩,⟨⟨(R u86 Z1112 86),Z5701,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2149 44),Z6547,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3175,Z7172,Z3175,Z3175⟩,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4664,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5707,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2155,Z6560,Z2155,Z2155⟩,⟨Z3196,(R Z7319 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z305 15),Z4893,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,Z5869,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6742,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7564 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),Z5191,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6096,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z6883,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z7767,Z3639,Z3639⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5439,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1932 38),(R Z6371 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2987 u26 26),(R Z7078 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1188,Z5741,Z1188,Z1188⟩,⟨(R Z2238 u108 108),Z6599,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7400 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z365,(R Z5068 u84 84),Z365,Z365⟩,⟨Z1412,Z5983,Z1412,Z1412⟩,⟨(R u113 Z2535 113),(R Z6789 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7632,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R Z5244 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2811 63),Z6929,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3686⟩,⟨⟨(R Z810 u76 76),Z5484,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z2009 104),Z6412,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3024 63),Z7099,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩⟩,⟨⟨⟨Z139,Z4801,Z139,Z139⟩,⟨(R u90 Z1267 90),Z5824,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2317,Z6668,Z2317,Z2317⟩,⟨(R u127 Z3257 127),(R Z7503 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5127,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,Z6027,Z1499,Z1499⟩,⟨(R u113 Z2624 113),(R Z6814 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z7666,Z3517,Z3517⟩⟩,⟨⟨Z695,(R Z5266 u84 84),Z695,Z695⟩,⟨(R u100 Z1796 100),Z6256,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2880 u40 40),Z6973,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3741⟩,⟨⟨(R Z969 u81 81),Z5506,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2105,(R Z6479 u110 110),Z2105,Z2105⟩,⟨(R u44 Z3087 44),Z7120,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1326 90),Z5851,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u38 Z2357 38),(R Z6717 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3273 63),(R Z7523 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u12 Z472 12),Z5170,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6058,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u100 Z2679 100),Z6836,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3595,Z7710,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),(R Z5300 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z7024,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩,⟨⟨(R u86 Z1052 86),Z5652,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2135,Z6526,Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z7149,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4529⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1133,Z5728,Z1133,Z1133⟩,⟨Z2172,Z6566,Z2172,Z2172⟩,⟨Z3200,Z7333,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z328 79),Z4899,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,Z5891,Z1389,Z1389⟩,⟨Z2454,Z6747,Z2454,Z2454⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z5211 u84 84),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1627,Z6106,Z1627,Z1627⟩,⟨(R u38 Z2756 38),Z6889,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3645,(R Z7812 u110 110),Z3645,Z3645⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5450,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1942 38),(R (R Z6388 u88 88) u110 110),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2991 u26 26),(R Z7082 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4769 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z5745,Z1192,Z1192⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6615 u110 110),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3239 63),(R Z7440 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z5072 u84 84),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1424 90),Z5992,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2543 49),(R Z6794 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z7639 u110 110),Z3454,Z3454⟩⟩,⟨⟨Z669,(R Z5250 u84 84),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6949 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩,⟨⟨Z917,Z5491,Z917,Z917⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6444,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3049 127),Z7106,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4807,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1277,Z5832,Z1277,Z1277⟩,⟨Z2339,(R Z6696 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z7509 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5136,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z6032,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6818,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7684 u110 110),Z3525,Z3525⟩⟩,⟨⟨Z718,(R Z5288 u84 84),Z718,Z718⟩,⟨(R u100 Z1800 100),(R Z6280 u110 110),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2885 u40 40),Z6980,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3758⟩,⟨⟨Z978,Z5596,Z978,Z978⟩,⟨Z2110,Z6487,Z2110,Z2110⟩,⟨Z3106,Z7126,Z3106,Z3106⟩,(R Z4211 u84 84)⟩⟩,⟨⟨⟨Z247,Z4853,Z247,Z247⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5856,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u38 Z2362 38),Z6721,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3293 127),(R Z7529 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z492,Z5177,Z492,Z492⟩,⟨(R u86 Z1541 86),Z6064,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2700,Z6842,Z2700,Z2700⟩,⟨Z3604,(R Z7729 u110 110),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z745 79),(R Z5304 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,(R Z6336 u110 110),Z1885,Z1885⟩,⟨(R u113 Z2947 113),Z7034,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3799⟩,⟨⟨(R u86 Z1059 86),Z5660,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2139 44),Z6532,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3153 127),Z7160,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,Z5732,Z1154,Z1154⟩,⟨(R (R Z2185 u108 108) u110 110),Z6572,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3214,Z7341,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z340 79),Z4903,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,Z5959,Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6775 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z7596,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z621 15),(R Z5219 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1631,Z6119,Z1631,Z1631⟩,⟨(R u38 Z2770 38),Z6893,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3663,(R Z7839 u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z767 15),Z5457,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6396 u88 88),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2997,(R Z7087 u88 88),Z2997,Z2997⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4776 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z5749,Z1202,Z1202⟩,⟨(R u44 Z2254 44),Z6624,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3249 127),(R Z7491 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 Z386 104),Z5095,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1452,Z6007,Z1452,Z1452⟩,⟨(R u49 Z2549 49),(R Z6798 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7644,Z3462,Z3462⟩⟩,⟨⟨Z682,(R Z5256 u84 84),Z682,Z682⟩,⟨(R Z1736 u36 36),Z6234,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z6955 u88 88) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3726⟩,⟨⟨Z960,Z5495,Z960,Z960⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6456,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3057 127),Z7110,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4024⟩⟩,⟨⟨⟨Z194,Z4811,Z194,Z194⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5840,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2345 u110 110),Z6704,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3265 63),(R Z7513 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),Z5142,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1527 90),(R Z6046 u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2665,Z6823,Z2665,Z2665⟩,⟨Z3553,(R Z7693 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R Z722 u110 110),(R Z5292 u84 84),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u100 Z1848 100),Z6292,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2896,Z6995,Z2896,Z2896⟩,Z3762⟩,⟨⟨Z988,Z5604,Z988,Z988⟩,⟨Z2116,Z6495,Z2116,Z2116⟩,⟨(R Z3118 u108 108),(R Z7133 u110 110),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4248 u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4857,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1337 90),Z5860,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2366 38),Z6728,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3297 127),(R Z7543 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨(R u86 Z1546 86),Z6072,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2727 113),(R Z6859 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,Z7745,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),(R Z5308 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),(R Z6350 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),Z7066,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5689,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2146,Z6538,Z2146,Z2146⟩,⟨(R u127 Z3164 127),(R Z7169 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4751 u84 84),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1179 u88 88),Z5737,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2191 44),(R Z6588 u110 110),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3226 u110 110),(R Z7392 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5062 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u12 Z1402 12),(R Z5974 u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u113 Z2530 113),Z6781,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7627 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z5236 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1655,Z6130,Z1655,Z1655⟩,⟨(R u86 Z2794 86),Z6899,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3675,Z7852,Z3675,Z3675⟩⟩,⟨⟨(R u79 Z788 79),Z5461,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),Z6404,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3004 90),(R Z7093 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4780 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),Z5818,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6660 u110 110),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3253 127),(R Z7499 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z397 104),Z5101,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1494,Z6019,Z1494,Z1494⟩,⟨(R u49 Z2610 49),(R Z6805 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7651,Z3467,Z3467⟩⟩,⟨⟨Z691,(R Z5262 u84 84),Z691,Z691⟩,⟨(R Z1787 u36 36),Z6246,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),Z6968,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5502,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2083,Z6464,Z2083,Z2083⟩,⟨Z3068,Z7116,Z3068,Z3068⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4838,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5847,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2352,Z6712,Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z7519 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z459,Z5146,Z459,Z459⟩,⟨(R u90 Z1533 90),Z6052,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2671 u36 36),Z6828,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3575,Z7697,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),(R Z5296 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6302,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2907 u88 88),Z7000,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3767⟩,⟨⟨Z1023,Z5628,Z1023,Z1023⟩,⟨Z2130,(R Z6519 u110 110),Z2130,Z2130⟩,⟨(R Z3122 u108 108),Z7139,(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4472⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4888,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1345,Z5864,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6736,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3316,(R Z7556 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z550 79),Z5187,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6878 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7763 u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),(R Z5312 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R Z6362 u88 88),Z1923,Z1923⟩,⟨Z2971,Z7072,Z2971,Z2971⟩,Z3830⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z5702,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u44 Z2150 44),Z6548,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3177,(R Z7308 u88 88),Z3177,Z3177⟩,Z4636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28176 ok28176)
