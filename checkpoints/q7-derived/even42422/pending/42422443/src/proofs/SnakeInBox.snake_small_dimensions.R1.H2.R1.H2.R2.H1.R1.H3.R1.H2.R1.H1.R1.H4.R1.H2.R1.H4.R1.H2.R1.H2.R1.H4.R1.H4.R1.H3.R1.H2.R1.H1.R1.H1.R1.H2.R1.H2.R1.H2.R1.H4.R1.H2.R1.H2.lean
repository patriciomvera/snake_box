import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s18412 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117658683834454) (lf 90119) (lf 90119)) (node (lf 62126769446953) (lf 909804095509356556) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 936846584397053988) (lf 121510330671253) (lf 121510330671253)) (lf 2056383)) (node (node (lf 9887580933094851559428) (lf 1134999473395925016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 67623924949035) (lf 860288695306485802) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1062957271447273520) (lf 139103322218715) (lf 139103322218715)) (lf 3440961)) (node (node (lf 12282159251) (lf 138546787516444) (lf 12282159251) (lf 12282159251)) (node (lf 5839118407) (lf 1004423676336767044) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 8707854109065387671632) (lf 16040911047) (lf 16040911047)) (lf 878297594512916496)) (node (node (lf 1368227) (lf 8265123229802647207990) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297806) (lf 9002920912068589207564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980549845) (lf 1134999476013858856))) (node (node (node (lf 1597587) (lf 79169937702928) (lf 1597587) (lf 1597587)) (node (lf 7852204083) (lf 860285395295158292) (lf 7852204083) (lf 7852204083)) (node (lf 6510272597) (lf 936856480001851428) (lf 6510272597) (lf 6510272597)) (lf 2105569)) (node (node (lf 11745222795) (lf 105560632983576) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 120959097602096) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 7453367409167124955186) (lf 1827023) (lf 1827023)) (lf 3359055)) (node (node (lf 14698111115) (lf 7600923341861002149928) (lf 14698111115) (lf 14698111115)) (node (lf 50033081294923) (lf 1004423676739420234) (lf 50033081294923) (lf 50033081294923)) (lf 16040943819) (lf 981891930814890000)) (node (node (lf 1384489) (lf 927847083871420480) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 9002776801278559600660) (lf 5436448785) (lf 5436448785)) (lf 2105529) (lf 927841589735833654))) (node (node (node (lf 1171591) (lf 7896071233846752313360) (lf 1171591) (lf 1171591)) (node (lf 1499191) (lf 1098983322371915796) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 7231952430489609371686) (lf 138003542139091) (lf 138003542139091)) (lf 3424537)) (node (node (lf 14027071633) (lf 92366493253660) (lf 14027071633) (lf 14027071633)) (node (lf 516155) (lf 1062954527366152242) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 7674728341350577111096) (lf 1925349) (lf 1925349)) (lf 3162467)) (node (node (lf 1319067) (lf 1008898683024703528) (lf 1319067) (lf 1319067)) (node (lf 44535388921869) (lf 6789068428839538032652) (lf 44535388921869) (lf 44535388921869)) (lf 16040943823) (lf 113262784528408)) (node (node (lf 15772016811) (lf 1008922871206674508) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 7453313349478921994260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 114852675792889672658288700) (lf 105564055633984))) (node (node (node (lf 11275468932) (lf 981863891120898064) (lf 11275468932) (lf 11275468932)) (node (lf 3825655849) (lf 122608834625572) (lf 3825655849) (lf 3825655849)) (node (lf 53332555816989) (lf 828760191729549360) (lf 53332555816989) (lf 53332555816989)) (lf 3211559)) (node (node (lf 1677893651) (lf 113254932774940) (lf 1677893651) (lf 1677893651)) (node (lf 565315) (lf 1004411581171810364) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8117477227315245695044) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 2214830105) (lf 927837188266770478) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 7231952416195958210572) (lf 59929625468941) (lf 59929625468941)) (lf 16846332147) (lf 5100560412)) (node (node (lf 26941189349391) (lf 981902374027870294) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852433491) (lf 8117504222524730900500) (lf 7852433491) (lf 7852433491)) (lf 9445872513900345131196) (lf 123158389325900)))) (node (node (node (node (lf 1138821) (lf 1008926176385433690) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 1004417075508805644) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 882806686598234148) (lf 990909030104334484) (lf 990909030104334484)) (lf 1958111)) (node (node (lf 9731940485) (lf 1008901980485435416) (lf 9731940485) (lf 9731940485)) (node (lf 103916399648923) (lf 1004413778987139114) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520916) (lf 1062960569982206000) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3547567)) (node (node (lf 14429905047) (lf 783718699239850024) (lf 14429905047) (lf 14429905047)) (node (lf 118211393151111) (lf 1098986074036666436) (lf 118211393151111) (lf 118211393151111)) (lf 15503777959) (lf 878304191582781456)) (node (node (lf 1368103) (lf 1008908577555447866) (lf 1368103) (lf 1368103)) (node (lf 5436465229) (lf 9003074034455920082956) (lf 5436465229) (lf 5436465229)) (lf 7986667575) (lf 878307492130979886))) (node (node (node (lf 4630618117) (lf 756683909751963664) (lf 4630618117) (lf 4630618117)) (node (lf 7852154917) (lf 1004403881905946644) (lf 7852154917) (lf 7852154917)) (node (lf 6510272537) (lf 1098987168514752548) (lf 6510272537) (lf 6510272537)) (lf 3227907)) (node (node (lf 1187857) (lf 123151745384472) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 860288695843356722) (lf 8389107771) (lf 8389107771)) (node (lf 123709890896033) (lf 9002893911361545863218) (lf 123709890896033) (lf 123709890896033)) (lf 3162451)) (node (node (lf 85837127537679366701088780) (lf 864783494948585512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 990906280049344592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15772246187) (lf 107212048302096)) (node (node (lf 31339370061861) (lf 8265105220901695832128) (lf 31339370061861) (lf 31339370061861)) (node (lf 7584096337) (lf 882786895388868628) (lf 7584096337) (lf 7584096337)) (lf 8389615675) (lf 100066497790006))) (node (node (node (lf 11208351879) (lf 963849490866470928) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 105014769303588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 846770192460939306) (lf 138003407855819) (lf 138003407855819)) (lf 3473693)) (node (node (lf 5570207763) (lf 95665028186140) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 846777891391242296) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 9002893914660080746552) (lf 1925351) (lf 1925351)) (lf 3178861)) (node (node (lf 1826977) (lf 837765193303277614) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 882782497342259212) (lf 59929625469003) (lf 59929625469003)) (lf 16040714415) (lf 117660831105048)) (node (node (lf 8633913991695749628042) (lf 1135024762163740748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 7231970434992514236436) (lf 133605361377491) (lf 133605361377491)) (lf 139105067245789) (lf 963877535526600768))) (node (node (node (lf 5033517067) (lf 116553869918232) (lf 5033517067) (lf 5033517067)) (node (lf 31339772715033) (lf 122609640030244) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 1098976173398310960) (lf 51133398229021) (lf 51133398229021)) (lf 3309867)) (node (node (lf 5704458261) (lf 123151745384476) (lf 5704458261) (lf 5704458261)) (node (lf 1614019) (lf 1004418178241675324) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8707800059272789360708) (lf 6778560549) (lf 6778560549)) (lf 3416479)) (node (node (lf 2214797329) (lf 963865985285799982) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 8117396131735627300876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880243) (lf 113260637044764)) (node (node (lf 855780147877691534) (lf 1135030259722092640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820741) (lf 9003074038853966594068) (lf 6241820741) (lf 6241820741)) (lf 1007735) (lf 963883583041880142)))) (node (node (node (node (lf 1138823) (lf 123158389456992) (lf 1138823) (lf 1138823)) (node (lf 837769598262853778) (lf 1062972117002059788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839151175) (lf 990893079265738788) (lf 5839151175) (lf 5839151175)) (lf 8658067553)) (node (node (lf 1140973575) (lf 1008906378532012056) (lf 1140973575) (lf 1140973575)) (node (lf 102816351084699) (lf 105015708942384) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 7231952437086679138354) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 1269787) (lf 7084369471799921393704) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 936857586962661446) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1925227) (lf 107212048007184)) (node (node (lf 88859811120685952419553314) (lf 927847081589702720) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6510223439) (lf 846758097832935444) (lf 6510223439) (lf 6510223439)) (lf 2023607) (lf 1008901984982138926))) (node (node (node (lf 1220741) (lf 7895990169053459496976) (lf 1220741) (lf 1220741)) (node (lf 7852236857) (lf 1004410478975811604) (lf 7852236857) (lf 7852236857)) (node (lf 696345) (lf 1099008059235991588) (lf 696345) (lf 696345)) (lf 3178765)) (node (node (lf 10035389090457605750796) (lf 1008922871206674456) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 68723839311901) (lf 882810542271004722) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005126304) (lf 9002947954557074407474) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490139)) (node (node (lf 85837127663781805736230924) (lf 92366493548584) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173398212802) (lf 1004423677276291154) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13429734148749317144652) (lf 107214061027352)) (node (node (lf 12416524455) (lf 9298167925027583557696) (lf 12416524455) (lf 12416524455)) (node (lf 123709085573265) (lf 6936777493816350752788) (lf 123709085573265) (lf 123709085573265)) (lf 16980599003) (lf 102265520750650))) (node (node (node (lf 13356032135) (lf 1134986279256686608) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 105015708942372) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 7231925411090868355114) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440927)) (node (node (lf 14161191059) (lf 1135007169977434140) (lf 14161191059) (lf 14161191059)) (node (lf 35737953509409) (lf 891817741928415288) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990891) (lf 8707800052675719594040) (lf 1990891) (lf 1990891)) (lf 3457393)) (node (node (lf 1826971) (lf 7896071250339426730030) (lf 1826971) (lf 1826971)) (node (lf 59928820162629) (lf 828739301008605196) (lf 59928820162629) (lf 59928820162629)) (lf 13577380161132323242032) (lf 13087146008)) (node (node (lf 15906349197) (lf 123152819290188) (lf 15906349197) (lf 15906349197)) (node (lf 8929206034056162730178) (lf 8117414150532183326740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 141304224653533) (lf 105564055928896))) (node (node (node (lf 13624254603) (lf 783718697226534936) (lf 13624254603) (lf 13624254603)) (node (lf 35737953443865) (lf 134153237332004) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767837) (lf 936849882931986480) (lf 53332555767837) (lf 53332555767837)) (lf 3506487)) (node (node (lf 14228299922) (lf 981901273039798300) (lf 14228299922) (lf 14228299922)) (node (lf 1613893) (lf 891820484734795844) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8707773038774536716358) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 6509830161) (lf 864791189114060854) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300559) (lf 7674728317161321299980) (lf 114912858300559) (lf 114912858300559)) (lf 9224480056519836713138) (lf 10939662364)) (node (node (lf 8781505959233624260750) (lf 105012756086796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433429) (lf 97859890708516) (lf 7852433429) (lf 7852433429)) (lf 2105595) (lf 113260637323342)))) (node (node (node (node (lf 1204363) (lf 79169937670160) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 122605478903828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 990895278289027108) (lf 999917328870719638) (lf 999917328870719638)) (lf 8657838145)) (node (node (lf 9731956875) (lf 105558217064472) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029098) (lf 111063492804656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 7674692309255023198258) (lf 778319) (lf 778319)) (lf 3375433)) (node (node (lf 6107389979) (lf 819747498674798632) (lf 6107389979) (lf 6107389979)) (node (lf 663623) (lf 1004417079669555274) (lf 663623) (lf 663623)) (lf 16040960235) (lf 954870333050617872)) (node (node (lf 127005338443943) (lf 1008911876090331200) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 1098959680723779604) (lf 53331750412305) (lf 53331750412305)) (lf 2023669) (lf 878304194132918326))) (node (node (node (lf 13221666949) (lf 819734302119346192) (lf 13221666949) (lf 13221666949)) (node (lf 4093943829) (lf 945837291984273428) (lf 4093943829) (lf 4093943829)) (node (lf 67626206978123) (lf 6789203551122010554406) (lf 67626206978123) (lf 67626206978123)) (lf 3457297)) (node (node (lf 9731956877) (lf 123152819290136) (lf 9731956877) (lf 9731956877)) (node (lf 16980123837) (lf 936853737799548978) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 7674692312553558081592) (lf 876647) (lf 876647)) (lf 3473761)) (node (node (lf 221199) (lf 7896161319033439420456) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1062972122370768988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1957999) (lf 105564055535640)) (node (node (lf 10994736874783047434250) (lf 1008919572671742028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159329751184) (lf 9002812830075578630164) (lf 123159329751184) (lf 123159329751184)) (lf 16846250203) (lf 963877535123947578))) (node (node (node (lf 9664774276) (lf 8043735258429244735504) (lf 9664774276) (lf 9664774276)) (node (lf 9076653869361651826838) (lf 107764957872164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 9002839863767970807850) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 14161240211) (lf 105558217064476) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231151800) (lf 990896933730746424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 8707746011679214305340) (lf 1990819) (lf 1990819)) (lf 3277173)) (node (node (lf 1564815) (lf 981880382318805038) (lf 1564815) (lf 1564815)) (node (lf 59928820162573) (lf 945832893065068556) (lf 59928820162573) (lf 59928820162573)) (lf 7852679251) (lf 100066497314844)) (node (node (lf 129754989936780) (lf 8265105231896812109908) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206034056095482002) (lf 7748515297854340235284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104664527037) (lf 116559171977292))) (node (node (node (lf 1155085) (lf 954855485616750616) (lf 1155085) (lf 1155085)) (node (lf 12953526441) (lf 882796792805621798) (lf 12953526441) (lf 12953526441)) (node (lf 51132995575837) (lf 891820483057057840) (lf 51132995575837) (lf 51132995575837)) (lf 3506491)) (node (node (lf 1237015) (lf 119854284357660) (lf 1237015) (lf 1237015)) (node (lf 125357547602052) (lf 936856487451033668) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958119) (lf 8707809069770579001418) (lf 1958119) (lf 1958119)) (lf 89619861569552)) (node (node (lf 15101075617) (lf 954863182198439990) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717199) (lf 7674737324360576057356) (lf 131405532717199) (lf 131405532717199)) (lf 13724936101522781798484) (lf 864783498371137576)) (node (node (lf 35737416622097) (lf 860290892316508172) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330785941) (lf 134148203610148) (lf 121510330785941) (lf 121510330785941)) (lf 2105535) (lf 1008922875703066708))))) (node (node (node (node (node (lf 155659) (lf 117660831318102) (lf 155659) (lf 155659)) (node (lf 62125695639569) (lf 909832137485139980) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206549) (lf 990889780730806308) (lf 134705007206549) (lf 134705007206549)) (lf 2023663)) (node (node (lf 9887797105876965343236) (lf 864786790262095896) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 94905178124558541550665754) (lf 882810541734133802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 1098986069003108400) (lf 139103053766869) (lf 139103053766869)) (lf 3473729)) (node (node (lf 14429642899) (lf 6715398561528040243240) (lf 14429642899) (lf 14429642899)) (node (lf 6912860231) (lf 1062957277017636932) (lf 6912860231) (lf 6912860231)) (lf 16040911015) (lf 819744752043212816)) (node (node (lf 1400995) (lf 9298167919530025418806) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125265038) (lf 8117504218126684389388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443547861) (lf 819750800632234030))) (node (node (node (lf 7158066364012550996100) (lf 6420223621556246741008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094058533) (lf 1004400583371014164) (lf 4094058533) (lf 4094058533)) (node (lf 712789) (lf 1062957271447273508) (lf 712789) (lf 712789)) (lf 2105537)) (node (node (lf 13892706443) (lf 1135012667535654936) (lf 13892706443) (lf 13892706443)) (node (lf 4362575931) (lf 122610311200816) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 7674728338052042227762) (lf 1843297) (lf 1843297)) (lf 3457359)) (node (node (lf 14698373275) (lf 7822284270745919422504) (lf 14698373275) (lf 14698373275)) (node (lf 58829979623499) (lf 1062960575552520266) (lf 58829979623499) (lf 58829979623499)) (lf 16040943787) (lf 1008895936393117712)) (node (node (lf 26940786663461) (lf 7896161332227578953792) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 801722100888240148) (lf 62128917192781) (lf 62128917192781)) (lf 140753999134904) (lf 927848737836482614))) (node (node (node (lf 1237127) (lf 8265006115321614434320) (lf 1237127) (lf 1237127)) (node (lf 31339772796967) (lf 1099000914557960212) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 7674674288259443916838) (lf 121510733439131) (lf 121510733439131)) (lf 3375389)) (node (node (lf 936836693155233932) (lf 864786790262095900) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 516151) (lf 1098983324385181746) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 7748515317645549535288) (lf 1990885) (lf 1990885)) (lf 3260771)) (node (node (lf 1319063) (lf 7084369475098456277038) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 6936642381429482881036) (lf 51132458688581) (lf 51132458688581)) (lf 16040943791) (lf 116553870237720)) (node (node (lf 12550758539) (lf 116555749425228) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 7674674278363839266836) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 114852675792889672121417788) (lf 107215269232704))) (node (node (node (lf 1138699) (lf 1008885488885170192) (lf 1138699) (lf 1138699)) (node (lf 3825655833) (lf 111063492804644) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294605) (lf 846774590507466800) (lf 51133398294605) (lf 51133398294605)) (lf 3424553)) (node (node (lf 1946329107) (lf 116553870311452) (lf 1946329107) (lf 1946329107)) (node (lf 581699) (lf 909832140706365500) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 8707773037675025088580) (lf 7315693605) (lf 7315693605)) (lf 3219847)) (node (node (lf 2214830097) (lf 7896161322331974303790) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 7305739392490930634764) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 10939367452)) (node (node (lf 25841409253391) (lf 1008923971792142422) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933397) (lf 9002947938064399990804) (lf 5704933397) (lf 5704933397)) (lf 9445872513900345000124) (lf 10939662412)))) (node (node (node (node (lf 1204357) (lf 119857707090010) (lf 1204357) (lf 1204357)) (node (lf 3691405331) (lf 990896930777956364) (lf 3691405331) (lf 3691405331)) (node (lf 1098995421161226388) (lf 891813885987192868) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1958079)) (node (node (lf 79174300680324) (lf 95665028186136) (lf 79174300680324) (lf 79174300680324)) (node (lf 138001394393267) (lf 990896932791222314) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553499295962) (lf 1062963868517138480) (lf 138553499295962) (lf 138553499295962)) (lf 3227973)) (node (node (lf 963870385950048390) (lf 7822203205952626606120) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575865442498) (lf 1098986069003329604) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1892521) (lf 864780748316999696)) (node (node (lf 30239724216359) (lf 102262098198586) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412365) (lf 81367081975828) (lf 53331750412365) (lf 53331750412365)) (lf 2023667) (lf 95668450983982))) (node (node (node (lf 4630683653) (lf 6715398548333900709904) (lf 4630683653) (lf 4630683653)) (node (lf 7852154901) (lf 1004406080929234964) (lf 7852154901) (lf 7852154901)) (node (lf 712729) (lf 1062960569982205988) (lf 712729) (lf 712729)) (lf 3285391)) (node (node (lf 26939175854093) (lf 7516815384) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570860061) (lf 828760194346844210) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 7674737345251296985138) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 9298023796645367906344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 1004423677142073424) (lf 129207314800843) (lf 129207314800843)) (lf 1941613) (lf 1135014318145765392)) (node (node (lf 10920724719606218145828) (lf 963875880890449984) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6510223377) (lf 936830091722620948) (lf 6510223377) (lf 6510223377)) (lf 8255135803) (lf 1135014320695902262))) (node (node (node (lf 13355835527) (lf 981863889644388368) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 12818186276) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 936842186350526506) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 10134659219) (lf 1135002771930857500) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 1004406083345154104) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 7674737348549831868472) (lf 1990887) (lf 1990887)) (lf 3244397)) (node (node (lf 1269911) (lf 864786791067549742) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 909804095509135372) (lf 51132458688525) (lf 51132458688525)) (lf 1076488969238724782) (lf 119859854393368)) (node (node (lf 12684976269) (lf 1008926169741606988) (lf 12684976269) (lf 12684976269)) (node (lf 120410953375891) (lf 7305757411287486660628) (lf 120410953375891) (lf 120410953375891)) (lf 139105067180253) (lf 981891934036115520))) (node (node (node (lf 9597722763) (lf 117653515763736) (lf 9597722763) (lf 9597722763)) (node (lf 4362543145) (lf 120959097602084) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 882806686598234160) (lf 68725718605853) (lf 68725718605853)) (lf 3326251)) (node (node (lf 5704491029) (lf 7516815388) (lf 5704491029) (lf 5704491029)) (node (lf 1630403) (lf 990896933999181884) (lf 1630403) (lf 1630403)) (node (lf 1941733) (lf 9002956971651933814852) (lf 1941733) (lf 1941733)) (lf 3473789)) (node (node (lf 4362346521) (lf 1008901981559586862) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 8707691942095406694412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315731) (lf 117660831105052)) (node (node (lf 1071961176664260774) (lf 107764958093380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499029) (lf 828753594659684388) (lf 7852499029) (lf 7852499029)) (lf 1007727) (lf 981897979403911246)))) (node (node (node (node (lf 1204359) (lf 79166716444688) (lf 1204359) (lf 1204359)) (node (lf 1089973376620322978) (lf 1098983321835044876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 1062950674377408548) (lf 135804116164807) (lf 135804116164807)) (lf 8658067521)) (node (node (lf 3154255887) (lf 100063074762776) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 105015977410608) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 7453313365971596410930) (lf 794719) (lf 794719)) (lf 3260743)) (node (node (lf 1946378259) (lf 819747496258879528) (lf 1946378259) (lf 1946378259)) (node (lf 8486466157489704943750) (lf 1004423676470984774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315742795) (lf 927831143100301328)) (node (node (lf 88859811084653856798556166) (lf 954868679756578880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 882786895388770324) (lf 7583965263) (lf 7583965263)) (lf 16577880279) (lf 95668451278894))) (node (node (node (lf 1613957) (lf 8264925050528321617936) (lf 1613957) (lf 1613957)) (node (lf 3825508373) (lf 1004411578487455764) (lf 3825508373) (lf 3825508373)) (node (lf 794649) (lf 828753594659766310) (lf 794649) (lf 794649)) (lf 3244301)) (node (node (lf 82209907429036952849072140) (lf 116555749425176) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 1004410480989077554) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564843680) (lf 9002956961756329164850) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3318163)) (node (node (lf 270363) (lf 1134999473396219944) (lf 270363) (lf 270363)) (node (lf 981897982089117834) (lf 1099000918718709842) (lf 981897982089117834) (lf 981897982089117834)) (lf 13429788191944845590604) (lf 100066497314840)) (node (node (lf 1384615) (lf 954876376337989708) (lf 1384615) (lf 1384615)) (node (lf 15034097870) (lf 7231925398996240449556) (lf 15034097870) (lf 15034097870)) (lf 16980598971) (lf 107214866579514))) (node (node (node (lf 11342585991) (lf 7896134284241535614992) (lf 11342585991) (lf 11342585991)) (node (lf 7010591510958326464662) (lf 122607894986788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 9002812842170206535722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490079)) (node (node (lf 12013723795) (lf 864793387331960860) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 1004411580903374904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 9002947957855609290808) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 1237135) (lf 8265006131814288850990) (lf 1237135) (lf 1237135)) (node (lf 44535388872717) (lf 882782497342357516) (lf 44535388872717) (lf 44535388872717)) (lf 111225898279995991998988336) (lf 138551552344088)) (node (node (lf 12617859212) (lf 1135030259721961548) (lf 12617859212) (lf 12617859212)) (node (lf 8043744303020015894674) (lf 8707709960891962720276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224653501) (lf 107215269527616))) (node (node (node (lf 13624270987) (lf 864783491727163416) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719529) (lf 134155384815652) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057741) (lf 990893079265738800) (lf 68725987057741) (lf 68725987057741)) (lf 3359035)) (node (node (lf 116558232961156) (lf 1008922871206674460) (lf 116558232961156) (lf 116558232961156)) (node (lf 5704884293) (lf 909834889686761540) (lf 5704884293) (lf 5704884293)) (node (lf 15906676933) (lf 8117504250012521594950) (lf 15906676933) (lf 15906676933)) (lf 3506559)) (node (node (lf 6510092321) (lf 7822284278442500816950) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967751) (lf 8117450174931155845132) (lf 131405666967751) (lf 131405666967751)) (lf 2007157) (lf 138551552344092)) (node (node (lf 35737416622121) (lf 860285394758287372) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 101158828245028) (lf 64327672045637) (lf 64327672045637)) (lf 2105591) (lf 113262784806990)))) (node (node (node (node (lf 1335435) (lf 954842291477086224) (lf 1335435) (lf 1335435)) (node (lf 4094107699) (lf 860278798225293332) (lf 4094107699) (lf 4094107699)) (node (lf 1108007568553951382) (lf 1098981670956531748) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105597)) (node (node (lf 9731956871) (lf 954868679756480536) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029082) (lf 122609103093808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 8117414167024857743410) (lf 1843423) (lf 1843423)) (lf 3457353)) (node (node (lf 12550627475) (lf 9297978760649094119464) (lf 12550627475) (lf 12550627475)) (node (lf 663621) (lf 945866978798223434) (lf 663621) (lf 663621)) (lf 16846266603) (lf 963859940119330832)) (node (node (lf 8486322024707362447522) (lf 105560633081920) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843434513) (lf 6567788569145960087572) (lf 62127843434513) (lf 62127843434513)) (lf 2023609) (lf 864791194952532022))) (node (node (node (lf 2617368583) (lf 819734304535265296) (lf 2617368583) (lf 2617368583)) (node (lf 7852236837) (lf 1004418175557320724) (lf 7852236837) (lf 7852236837)) (node (lf 51133398212635) (lf 6936777503711955402790) (lf 51133398212635) (lf 51133398212635)) (lf 3490065)) (node (node (lf 14026940559) (lf 783718697226534940) (lf 14026940559) (lf 14026940559)) (node (lf 138551351550138) (lf 1004418177570586674) (lf 138551351550138) (lf 138551351550138)) (node (lf 942183) (lf 9002857885863061717048) (lf 942183) (lf 942183)) (lf 3490145)) (node (node (lf 778267) (lf 8265096200508301541416) (lf 778267) (lf 778267)) (node (lf 44535388921925) (lf 1098999268176199772) (lf 44535388921925) (lf 44535388921925)) (lf 7584211023) (lf 107215269134360)) (node (node (lf 10994736881380117200906) (lf 113257214492748) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15034097808) (lf 6936804515414115024916) (lf 15034097808) (lf 15034097808)) (lf 16846250171) (lf 1008908582051905594))) (node (node (node (lf 92368641507460) (lf 963849492611383312) (lf 92368641507460) (lf 92368641507460)) (node (lf 9076653868811560468630) (lf 107758515421220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 7231970447087142141994) (lf 53332555817045) (lf 53332555817045)) (lf 3309861)) (node (node (lf 14161436819) (lf 1008911876090232860) (lf 14161436819) (lf 14161436819)) (node (lf 9445602264933595545760) (lf 1098983324787834936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 8707755018878469062716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309941)) (node (node (lf 1826959) (lf 1008901980485681198) (lf 1826959) (lf 1826959)) (node (lf 59929625468997) (lf 990868890009862156) (lf 59929625468997) (lf 59929625468997)) (lf 7852679219) (lf 102265520603164)) (node (node (lf 15839232140) (lf 963886876006727764) (lf 15839232140) (lf 15839232140)) (node (lf 1744981) (lf 9002893894868871446548) (lf 1744981) (lf 1744981)) (lf 139104664395965) (lf 116561319460940))) (node (node (node (lf 15944059559947) (lf 963862685005709336) (lf 15944059559947) (lf 15944059559947)) (node (lf 105565532897448) (lf 1004423674323501094) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 909834881834975280) (lf 68725718556701) (lf 68725718556701)) (lf 3350935)) (node (node (lf 3691192343) (lf 1135026961187029020) (lf 3691192343) (lf 3691192343)) (node (lf 1026937276495052932) (lf 1004417079266902084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023655) (lf 8707854105766852788298) (lf 2023655) (lf 2023655)) (lf 107212047613968)) (node (node (lf 303139) (lf 1008906378532192310) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 7674755338759085572108) (lf 131405532684431) (lf 131405532684431)) (lf 16980549875) (lf 92369916100648)) (node (node (lf 62126769446959) (lf 882810539720867852) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 828760191729549348) (lf 117112149942421) (lf 117112149942421)) (lf 2056439) (lf 116559172206676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135024766928781398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446929) (lf 909804096918732812) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 1098976173398310948) (lf 134704470204565) (lf 134704470204565)) (lf 2023647)) (node (node (lf 9887797112474035109892) (lf 954858784151683096) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94905178124558541550600218) (lf 882798991828877354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 936857579513495600) (lf 139103322218709) (lf 139103322218709)) (lf 3506497)) (node (node (lf 12282159239) (lf 6862972514117985091624) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 1062957271447494724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781959) (lf 878301992559493136)) (node (node (lf 1466531) (lf 864793388137316410) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 8707800028486463782924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135041812513980628) (lf 837765199141748782))) (node (node (node (lf 1409392645) (lf 7084306408210998558736) (lf 1409392645) (lf 1409392645)) (node (lf 7852236851) (lf 860288693830090772) (lf 7852236851) (lf 7852236851)) (node (lf 5839167513) (lf 1098986069003108388) (lf 5839167513) (lf 5839167513)) (lf 17248821441)) (node (node (lf 11745222791) (lf 116553870311448) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026781) (lf 129755190755376) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 7748515314347014651954) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490127)) (node (node (lf 981886983751221386) (lf 7896071247040891846696) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 50032947060747) (lf 1062972121162809418) (lf 50032947060747) (lf 50032947060747)) (lf 16846250187) (lf 1008913528579162128)) (node (node (lf 31338833174565) (lf 8265096213702441074752) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750395921) (lf 828743699055116308) (lf 53331750395921) (lf 53331750395921)) (lf 2056315) (lf 963877534855512118))) (node (node (node (lf 1368199) (lf 864770300809052176) (lf 1368199) (lf 1368199)) (node (lf 30239992635415) (lf 105014500835364) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 9002839861568947552294) (lf 138003542139083) (lf 138003542139083)) (lf 3391773)) (node (node (lf 1204243) (lf 95662612267036) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1099000916571226162) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 8117450199120411656248) (lf 1876163) (lf 1876163)) (lf 3309923)) (node (node (lf 1319055) (lf 7822239238048180518958) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 9002677717688710758412) (lf 59928551710789) (lf 59928551710789)) (lf 16040911055) (lf 116561319460888)) (node (node (lf 15772115115) (lf 981902372551442508) (lf 15772115115) (lf 15772115115)) (node (lf 120410953392339) (lf 8707691946493453205524) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792886373586534460) (lf 927848738507571264))) (node (node (node (lf 2885787659) (lf 105557411463192) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 122609103093796) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 882803388063301680) (lf 51133398294557) (lf 51133398294557)) (lf 3162411)) (node (node (lf 1946361877) (lf 117653516156956) (lf 1946361877) (lf 1946361877)) (node (lf 614467) (lf 1004413780195098684) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9002920942854914785348) (lf 7852564549) (lf 7852564549)) (lf 3375485)) (node (node (lf 4362346525) (lf 8265096203806836424750) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 7453313345080875483148) (lf 44535523139655) (lf 44535523139655)) (lf 16443662515) (lf 5100822556)) (node (node (lf 91277957943850287122169870) (lf 1008926170815397978) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 8117513229723985657876) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513899808129212) (lf 13087146060)))) (node (node (node (node (lf 1335429) (lf 119859854573658) (lf 1335429) (lf 1335429)) (node (lf 7717969971) (lf 1004423672578670604) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653250196) (lf 909828284765110308) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445859000902036996286)) (node (node (lf 1171471) (lf 100060658843672) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 1099000916034355242) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944788) (lf 1098992666072973360) (lf 138553297944788) (lf 138553297944788)) (lf 3293509)) (node (node (lf 3825410069) (lf 8264925063722461151272) (lf 3825410069) (lf 3825410069)) (node (lf 963883583311200390) (lf 1099000917779185732) (lf 963883583311200390) (lf 963883583311200390)) (lf 1876137) (lf 878307490117713936)) (node (node (lf 30239321546759) (lf 1135009369000869946) (lf 30239321546759) (lf 30239321546759)) (node (lf 62127843434573) (lf 801722100888141844) (lf 62127843434573) (lf 62127843434573)) (lf 2023655) (lf 963877534318641198))) (node (node (node (lf 4630814725) (lf 7084333429808762830864) (lf 4630814725) (lf 4630814725)) (node (lf 4094107685) (lf 882810540257738772) (lf 4094107685) (lf 4094107685)) (node (lf 794709) (lf 1098992666072973348) (lf 794709) (lf 794709)) (lf 3293443)) (node (node (lf 44533509398541) (lf 138546787221528) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362575901) (lf 1004403883919212594) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714698912) (lf 9002902918560800620594) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293523)) (node (node (lf 85837127663781805736280076) (lf 927833887450169384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416439435) (lf 1062972121565462608) (lf 120410416439435) (lf 120410416439435)) (lf 68727060930667) (lf 13086457880)) (node (node (lf 1333096279248805926) (lf 8265123235300205346880) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 7583965201) (lf 1098959680723877908) (lf 7583965201) (lf 7583965201)) (lf 16980599027) (lf 864793393975787578))) (node (node (node (lf 11208417415) (lf 1008885487811264528) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 105015306240036) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 6789203553321033809962) (lf 138003407855771) (lf 138003407855771)) (lf 3522845)) (node (node (lf 10403094675) (lf 100060658843676) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 882810542673657912) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 8117477220718175928376) (lf 1892547) (lf 1892547)) (lf 3309933)) (node (node (lf 1269903) (lf 7600923345159537033262) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 1062926485121433612) (lf 59928551710733) (lf 59928551710733)) (lf 62129722499121) (lf 123158389325848)) (node (node (lf 15906349227) (lf 119854284357708) (lf 15906349227) (lf 15906349227)) (node (lf 133605092909203) (lf 7453331363877431509012) (lf 133605092909203) (lf 133605092909203)) (lf 139105067180221) (lf 1008911880586788928))) (node (node (node (lf 10403029131) (lf 123151744991256) (lf 10403029131) (lf 10403029131)) (node (lf 4362543129) (lf 122610311200804) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767885) (lf 891813885987192880) (lf 53332555767885) (lf 53332555767885)) (lf 3359023)) (node (node (lf 10000416900) (lf 138546787221532) (lf 10000416900) (lf 10000416900)) (node (lf 1663171) (lf 1099000917242314812) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 8707854102468317904964) (lf 2007269) (lf 2007269)) (lf 3506557)) (node (node (lf 6509830169) (lf 9298167915131978907694) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300615) (lf 7674692288364302270476) (lf 114912858300615) (lf 114912858300615)) (lf 16846315699) (lf 123156241842204)) (node (node (lf 1071961176664260750) (lf 860268902083624972) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433477) (lf 936839987327189028) (lf 7852433477) (lf 7852433477)) (lf 974959) (lf 1008919577168183374)))) (node (node (node (node (lf 1335431) (lf 783705503086870544) (lf 1335431) (lf 1335431)) (node (lf 1089971177395601554) (lf 1099000914021089292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 118211661586583) (lf 1098979471933243428) (lf 118211661586583) (lf 118211661586583)) (lf 8657969249)) (node (node (lf 5301739535) (lf 102259682131992) (lf 5301739535) (lf 5301739535)) (node (lf 138001260044443) (lf 107764957872176) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 7674674294856513683506) (lf 778331) (lf 778331)) (lf 3293511)) (node (node (lf 3959660571) (lf 7600878305864728363048) (lf 3959660571) (lf 3959660571)) (node (lf 5436399685) (lf 1099000917913403462) (lf 5436399685) (lf 5436399685)) (lf 7315742763) (lf 927848735286345744)) (node (node (lf 88859811120682653817520134) (lf 963875879145537600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 891794094777729044) (lf 5436465169) (lf 5436465169)) (lf 16577781975) (lf 107214061568046))) (node (node (node (lf 10000375941) (lf 783705507516235792) (lf 10000375941) (lf 10000375941)) (node (lf 7852204069) (lf 909808494965243924) (lf 7852204069) (lf 7852204069)) (node (lf 1794139) (lf 846767993437683750) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 10035389090458612408334) (lf 1135023662652096536) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12953559227) (lf 1004411580500721714) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 9003001997752602951730) (lf 843877) (lf 843877)) (lf 3375457)) (node (node (lf 270351) (lf 8265069178910537269288) (lf 270351) (lf 270351)) (node (lf 1053955576127045770) (lf 1062970471157170268) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980484331) (lf 107214597963800)) (node (node (lf 1515689) (lf 963883575726948428) (lf 1515689) (lf 1515689)) (node (lf 123159329751184) (lf 7305712375291212873748) (lf 123159329751184) (lf 123159329751184)) (lf 16846315739) (lf 927843788759089210))) (node (node (node (lf 11342585989) (lf 8265069165716397735952) (lf 11342585989) (lf 11342585989)) (node (lf 9076653869361651925158) (lf 105015977410596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 7231952432688632627242) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522847)) (node (node (lf 14161207443) (lf 102259682131996) (lf 14161207443) (lf 14161207443)) (node (lf 96718788228421268288176160) (lf 909832140437930040) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925283) (lf 8117513249515194957880) (lf 1925283) (lf 1925283)) (lf 3506545)) (node (node (lf 1564823) (lf 864786793483468846) (lf 1564823) (lf 1564823)) (node (lf 59929625501773) (lf 909804095509233676) (lf 59929625501773) (lf 59929625501773)) (lf 13577380161132323012656) (lf 92369915805724)) (node (node (lf 15839232170) (lf 138546787516492) (lf 15839232170) (lf 15839232170)) (node (lf 8929188018558074372242) (lf 9002857866071852417044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224522429) (lf 1135014321366990912))) (node (node (node (lf 13624500363) (lf 92364077334552) (lf 13624500363) (lf 13624500363)) (node (lf 12953526455) (lf 860285396503117862) (lf 12953526455) (lf 12953526455)) (node (lf 53332555702301) (lf 1062950674377408560) (lf 53332555702301) (lf 53332555702301)) (lf 3440955)) (node (node (lf 116558232961156) (lf 1008923970718318620) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681115943859833552900) (lf 909834883244310596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 8117504252211544850506) (lf 16443547845) (lf 16443547845)) (lf 95668450910254)) (node (node (lf 12953329809) (lf 864791191529979958) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 8707745985290935238668) (lf 131405532717255) (lf 131405532717255)) (lf 8389566579) (lf 783718705078321192)) (node (node (lf 26941189333009) (lf 1004400582834143244) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 107756703318052) (lf 64327135043605) (lf 64327135043605)) (lf 2105583) (lf 1135020368882270286)))) (node (node (node (node (lf 1597579) (lf 79172353589264) (lf 1597579) (lf 1597579)) (node (lf 3825623077) (lf 1004393986301149204) (lf 3825623077) (lf 3825623077)) (node (lf 1108007568553853078) (lf 891820483057057828) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050849)) (node (node (lf 11745239183) (lf 963875879145439256) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150619963546) (lf 114362027737136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 9002857882564526833714) (lf 1827035) (lf 1827035)) (lf 3162443)) (node (node (lf 14698111123) (lf 837761894768394280) (lf 14698111123) (lf 14698111123)) (node (lf 180325276237892) (lf 990902981514461258) (lf 180325276237892) (lf 180325276237892)) (lf 15906726091) (lf 963877532305375248)) (node (node (lf 8486285992611741450374) (lf 1135012667535753280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223437) (lf 6936723450620822208532) (lf 6510223437) (lf 6510223437)) (lf 2105589) (lf 100066497495094))) (node (node (node (lf 2617434119) (lf 837748700628860944) (lf 2617434119) (lf 2617434119)) (node (lf 7852236821) (lf 990873288258060308) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357895706) (lf 7231925408891845099558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522833)) (node (node (lf 10805715085) (lf 864783491727163420) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 990896933328093234) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 7305793459875714990136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 188431) (lf 954855487496159272) (lf 188431) (lf 188431)) (node (lf 51132727140427) (lf 1099000919389798492) (lf 51132727140427) (lf 51132727140427)) (lf 7584210991) (lf 10939367448)) (node (node (lf 12550791339) (lf 963886874261880908) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 7231952420594004721684) (lf 1728595) (lf 1728595)) (lf 16846119099) (lf 102265521045562))) (node (node (node (lf 11275387012) (lf 9298122862643030704144) (lf 11275387012) (lf 11275387012)) (node (lf 1515577) (lf 122608700391460) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 8117414162626811232298) (lf 53332555817037) (lf 53332555817037)) (lf 3326245)) (node (node (lf 7748434236364146507923) (lf 105560632983580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231151776) (lf 1099000916973879352) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 9003002003250161090620) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 8191210140627507527822) (lf 95665028431918) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 1062926485121531916) (lf 51132458639373) (lf 51132458639373)) (lf 7718199347) (lf 105564055535644)) (node (node (lf 1433647) (lf 8265123246295321624660) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 9002902902068126203924) (lf 6241820755) (lf 6241820755)) (lf 139104127525053) (lf 117660831105100))) (node (node (node (lf 15944059559941) (lf 1008898681950502936) (lf 15944059559941) (lf 15944059559941)) (node (lf 33539064487979) (lf 1098983323579875366) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 936856480001851440) (lf 68725718491165) (lf 68725718491165)) (lf 3375425)) (node (node (lf 5838675991) (lf 123152819290140) (lf 5838675991) (lf 5838675991)) (node (lf 1026937276495052932) (lf 945863680263340100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892551) (lf 9003074068540780544074) (lf 1892551) (lf 1892551)) (lf 756694357259911184)) (node (node (lf 319523) (lf 100063074943030) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 8117477196528920117260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662549) (lf 1008898686447255592)) (node (node (lf 62125695688721) (lf 882782499154460684) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 882803388063301668) (lf 134704470319253) (lf 134704470319253)) (lf 2056431) (lf 981902379597906006))))) (node (node (node (node (node (lf 1106053) (lf 1008926174237950042) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1004413776973873164) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 846777889042399268) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023615)) (node (node (lf 9731940491) (lf 963865983540641816) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648939) (lf 891817740988891178) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135155924) (lf 936859778536783920) (lf 123160135155924) (lf 123160135155924)) (lf 3522881)) (node (node (lf 14429642887) (lf 7084333443002902364200) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 1062972120760156228) (lf 127008023109831) (lf 127008023109831)) (lf 16577781927) (lf 837759150552727568)) (node (node (lf 10773348921001831055364) (lf 9298023806540972556346) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712209) (lf 8707854071681992327180) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 864786796906020910))) (node (node (node (lf 2483134469) (lf 756683907336044560) (lf 2483134469) (lf 2483134469)) (node (lf 3422855189) (lf 828743701672427540) (lf 3422855189) (lf 3422855189)) (node (lf 794711) (lf 936857579513495588) (lf 794711) (lf 794711)) (lf 3187075)) (node (node (lf 13892968591) (lf 117653516156952) (lf 13892968591) (lf 13892968591)) (node (lf 4094124061) (lf 134153237332016) (lf 4094124061) (lf 4094124061)) (node (lf 141302345474257) (lf 8117450195821876772914) (lf 141302345474257) (lf 141302345474257)) (lf 3539279)) (node (node (lf 85835946946058649289785356) (lf 8265006128515753967656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291179273090748661770) (lf 1099000918181838922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846250155) (lf 89619862257680)) (node (node (lf 31339370061863) (lf 954868681635692608) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843418129) (lf 846758097833033748) (lf 62127843418129) (lf 62127843418129)) (lf 8389615707) (lf 1008906383028650038))) (node (node (node (lf 1630343) (lf 927820693310636048) (lf 1630343) (lf 1630343)) (node (lf 65424633258023) (lf 122606686879780) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 828755793683021866) (lf 121510733373595) (lf 121510733373595)) (lf 3440925)) (node (node (lf 3422724115) (lf 1008901980485435420) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 860290895269298232) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 8707746009480191049784) (lf 1876131) (lf 1876131)) (lf 3342691)) (node (node (lf 1564833) (lf 819750797209681966) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 828739301008506892) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 117658683621400)) (node (node (lf 15771984011) (lf 1008923970718318668) (lf 15771984011) (lf 15771984011)) (node (lf 118211795902611) (lf 9002839851673342902292) (lf 118211795902611) (lf 118211795902611)) (lf 139105067245805) (lf 954870336271843392))) (node (node (node (lf 5033271307) (lf 5100503064) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558553) (lf 115461539381284) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 936846584397054000) (lf 68725718605901) (lf 68725718605901)) (lf 3195179)) (node (node (lf 46731190542357) (lf 119852807847964) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 936853738470637628) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 8117504248913009967172) (lf 7852564517) (lf 7852564517)) (lf 3391869)) (node (node (lf 6509830173) (lf 954858786031042606) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 7674674273965792755724) (lf 61028197556295) (lf 61028197556295)) (lf 16577880275) (lf 13086851100)) (node (node (lf 131403384971431) (lf 9298167939321234718810) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 9002956945263654748180) (lf 46734814781461) (lf 46734814781461)) (lf 1056863) (lf 138551552344140)))) (node (node (node (node (lf 1597573) (lf 123156241973344) (lf 1597573) (lf 1597573)) (node (lf 133603213598867) (lf 1062954524816015372) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 936849882931986468) (lf 1761367) (lf 1761367)) (lf 8658067569)) (node (node (lf 1140973579) (lf 954863182198259736) (lf 1140973579) (lf 1140973579)) (node (lf 138001394393259) (lf 105015306240048) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553499295956) (lf 1062970465587003440) (lf 138553499295956) (lf 138553499295956)) (lf 3342661)) (node (node (lf 10330428900450345598996) (lf 783718701655769128) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035941177349128326) (lf 909835989198389318) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15436906664) (lf 89619861962768)) (node (node (lf 56628540153895) (lf 981886980865081402) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523155985) (lf 828743699055018004) (lf 44535523155985) (lf 44535523155985)) (lf 2023639) (lf 981880387217866798))) (node (node (node (lf 1155205) (lf 783705505100316688) (lf 1155205) (lf 1155205)) (node (lf 4094107669) (lf 882786897200971796) (lf 4094107669) (lf 4094107669)) (node (lf 6510256153) (lf 1098999263142838308) (lf 6510256153) (lf 6510256153)) (lf 3318163)) (node (node (lf 10035389081661512728588) (lf 963886874261880856) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8389140541) (lf 1004406082942500914) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564941984) (lf 9002920932959310135346) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473755)) (node (node (lf 85837127663780156267462668) (lf 1008898681950797864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 129206509461643) (lf 1098992671106433104) (lf 129206509461643) (lf 129206509461643)) (lf 68727060930637) (lf 95668450738200)) (node (node (lf 12416524455) (lf 1008911877164236864) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 6789203541226405904404) (lf 62128917192721) (lf 62128917192721)) (lf 16980599019) (lf 878307492936286266))) (node (node (node (lf 13355901063) (lf 79172354015248) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 122607492284452) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 6936777505910978658346) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359007)) (node (node (lf 12013707411) (lf 1008906378532012060) (lf 12013707411) (lf 12013707411)) (node (lf 35738222010417) (lf 1004410481391730744) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892515) (lf 8707773031077955321912) (lf 1892515) (lf 1892515)) (lf 3285391)) (node (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 51132727140421) (lf 6789149493632830849036) (lf 51132727140421) (lf 51132727140421)) (lf 13577380161132323242064) (lf 10939662360)) (node (node (lf 15906201741) (lf 1135026961187029068) (lf 15906201741) (lf 15906201741)) (node (lf 133605361344659) (lf 7674692292762348781588) (lf 133605361344659) (lf 133605361344659)) (lf 139105067049149) (lf 1008913531800387648))) (node (node (node (lf 11476770955) (lf 138546786828312) (lf 11476770955) (lf 11476770955)) (node (lf 3825541145) (lf 129755190755364) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 909828284765110320) (lf 68725987057749) (lf 68725987057749)) (lf 3424567)) (node (node (lf 116558232961156) (lf 963886874261880860) (lf 116558232961156) (lf 116558232961156)) (node (lf 1728707) (lf 891820491177246788) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 9003074065242245660740) (lf 1876165) (lf 1876165)) (lf 3539325)) (node (node (lf 4362346513) (lf 837769591349788726) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967755) (lf 7453367388276404027404) (lf 131405666967755) (lf 131405666967755)) (lf 16309182643) (lf 123158389325852)) (node (node (lf 1071961176664227982) (lf 105012755988492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704818709) (lf 828755793682972708) (lf 5704818709) (lf 5704818709)) (lf 115457138689183988937637950) (lf 1008919579315667022)))) (node (node (node (node (lf 1597575) (lf 864770297587499024) (lf 1597575) (lf 1597575)) (node (lf 1089973376418857106) (lf 105013292859412) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951430) (lf 936852081955274788) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8657969217)) (node (node (lf 5301985295) (lf 954865381221548056) (lf 5301985295) (lf 5301985295)) (node (lf 7010609527555859234970) (lf 107758515421232) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 8707691962986127622194) (lf 778327) (lf 778327)) (lf 3342663)) (node (node (lf 6107144219) (lf 7822239234749645635624) (lf 6107144219) (lf 6107144219)) (node (lf 581701) (lf 936859785985917002) (lf 581701) (lf 581701)) (lf 7181262891) (lf 954852740864573456)) (node (node (lf 100617059377319) (lf 981890277923455040) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 936830091722522644) (lf 62128917192783) (lf 62128917192783)) (lf 16577650871) (lf 1135002774548742190))) (node (node (node (lf 13221601413) (lf 7084369458605781860368) (lf 13221601413) (lf 13221601413)) (node (lf 7852204053) (lf 936853735786283028) (lf 7852204053) (lf 7852204053)) (node (lf 51133398278219) (lf 936839987327270950) (lf 51133398278219) (lf 51133398278219)) (lf 3408145)) (node (node (lf 10035389090458612408332) (lf 117655261069336) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16980091067) (lf 909832140035276850) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 9003074055346641010738) (lf 876645) (lf 876645)) (lf 3408225)) (node (node (lf 778273) (lf 927833889731887144) (lf 778273) (lf 778273)) (node (lf 1053962173196812426) (lf 1062970465587028060) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 138554371817700) (lf 107214866432024)) (node (node (lf 1400875) (lf 981897974504865868) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 7674647256766074994708) (lf 14027440272) (lf 14027440272)) (lf 16846315707) (lf 927848738104918074))) (node (node (node (lf 92368641507460) (lf 7896161305839299887120) (lf 92368641507460) (lf 92368641507460)) (node (lf 9076653869361651925142) (lf 122608163455012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 7305739408983605051434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178789)) (node (node (lf 12013756563) (lf 1135009369000722460) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268019740704) (lf 936853738202202168) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990851) (lf 8707854095871248138296) (lf 1990851) (lf 1990851)) (lf 3539313)) (node (node (lf 1826967) (lf 954858784151928878) (lf 1826967) (lf 1826967)) (node (lf 51132727140365) (lf 936825693676109836) (lf 51132727140365) (lf 51132727140365)) (lf 1990771) (lf 95668450738204)) (node (node (lf 15839084684) (lf 1008919573745631310) (lf 15839084684) (lf 15839084684)) (node (lf 8929206032956583854226) (lf 7453367392674450538516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104664527069) (lf 113262784528460))) (node (node (node (lf 7453250302387237781643) (lf 927833887449874456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639145) (lf 860288695038050342) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 1098979471933243440) (lf 68725987057693) (lf 68725987057693)) (lf 3473723)) (node (node (lf 14228299908) (lf 1008926169741606940) (lf 14228299908) (lf 14228299908)) (node (lf 125358554259650) (lf 1004413780731969604) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 8707800062571324244042) (lf 6912794663) (lf 6912794663)) (lf 107212047581200)) (node (node (lf 15100813457) (lf 9298023804341949300790) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 9002893890470824935436) (lf 113813078204559) (lf 113813078204559)) (lf 8389566549) (lf 837761900606865448)) (node (node (lf 62125695688745) (lf 860288693293219852) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206611) (lf 114354578391076) (lf 134705007206611) (lf 134705007206611)) (lf 2105567) (lf 963886881576763476)))) (node (node (node (node (lf 1335443) (lf 864770297587531792) (lf 1335443) (lf 1335443)) (node (lf 3825623061) (lf 105013292957716) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 909834881834975268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050817)) (node (node (lf 13892722831) (lf 1008911876090232856) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 122609640030256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 7305793456577180106802) (lf 1827031) (lf 1827031)) (lf 3293515)) (node (node (lf 12550627467) (lf 864783492532666408) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 990902975072010314) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 981874338628845584)) (node (node (lf 8486322021408760414342) (lf 8265069192104676802624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965261) (lf 9002758786880050085908) (lf 7583965261) (lf 7583965261)) (lf 2007225) (lf 107214598144054))) (node (node (node (lf 4765048839) (lf 864770298393133072) (lf 4765048839) (lf 4765048839)) (node (lf 7852040213) (lf 1004423673115541524) (lf 7852040213) (lf 7852040213)) (node (lf 121510733439179) (lf 9002812839971183280166) (lf 121510733439179) (lf 121510733439179)) (lf 3375385)) (node (node (lf 14026940557) (lf 92364077334556) (lf 14026940557) (lf 14026940557)) (node (lf 532543) (lf 1004423675128807474) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 7453367412465659838520) (lf 1892581) (lf 1892581)) (lf 3539297)) (node (node (lf 86441664369572614215221262) (lf 8265105207707556298792) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928820162635) (lf 1099008066416705644) (lf 59928820162635) (lf 59928820162635)) (lf 7449731119) (lf 13086851096)) (node (node (lf 11745452171) (lf 981901273039798348) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222141603906) (lf 7305739396888977145876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2072701) (lf 1135014320964337722))) (node (node (node (lf 11275468934) (lf 8265123208911926280208) (lf 11275468934) (lf 11275468934)) (node (lf 4362543159) (lf 108864469516324) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 9002857878166480322602) (lf 68725987057755) (lf 68725987057755)) (lf 3162407)) (node (node (lf 1220629) (lf 1135012667535654940) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119008) (lf 882810542942093372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 7674755369545411149892) (lf 7852630117) (lf 7852630117)) (lf 3449251)) (node (node (lf 1318945) (lf 1135002771931103278) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 9002812825677532119052) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 107215269134364)) (node (node (lf 26941189349415) (lf 1008922872280514644) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933445) (lf 9002920916466635718676) (lf 5704933445) (lf 5704933445)) (lf 9445872513900345131228) (lf 123156241842252))) (node (node (node (lf 42333143965709) (lf 92366493253656) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439015923739) (lf 105014769352746) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890978005) (lf 990899676335603760) (lf 123709890978005) (lf 123709890978005)) (lf 3408193)) (node (node (lf 5838921751) (lf 1135030259721961500) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 990899676537126980) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 8117513262709334491216) (lf 1892519) (lf 1892519)) (lf 783715955024183312)) (node (node (lf 352291) (lf 1135007169977614390) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 8707773006888699510796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980549861) (lf 92369916395560)) (node (node (lf 35737416572945) (lf 1004410478438940684) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206597) (lf 891810587452260388) (lf 134705007206597) (lf 134705007206597)) (lf 2056415) (lf 1008923977362178134))))))
set_option maxRecDepth 524288 in
private def p18412 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f40ca419182fa06420c9c17d03250c9e17283268d130afc68142d3857e0b4a17ac2e105e90c161718304877f0b9c1df43c385ce0f0a21ec49508790da624c83688ca31a2432846878d121a1a31ec6890c7904fe35e813e8c971af432546a58d7a1a9233dc6bd0d6118ee35e863a8cbb19ec32e40058d66001231ac6b30c691ab635986ac8d8b1b4c36846a38da61a8a34dc6d30d351b0e37486e68c5b1bc431646a18de21a82339c6f10ce51aa636786d88c671b7431946558dc21aa22f7c6f30bdd12f636184bc8ca71b1425e413f8ca604fa328c655027d193e328813e8c5b193c09f40058c5a0012314c629000919160b38493094a1adc3748645022a04ac37385a90b821ad4378867304560a0e1608282850b0b04142436b89320daa1e0c2e707812f961f78be49ae70b246bc42df82f20b7a6b7c1811add35b60c18d749a9f0bbc6b94d4b82e2352a69ec1751a9d34e61768d389a5b15bc69e4d2785da34b2689c2e11a2534460c28d109a470b046934cf785da33da17cc2e905f103de17480f683d70b340f541f1859a07c21c2c4a10709113e24e844e85fb0ba417e42f785d20bda19cc2ed06710cce176833286630bb4198437f89420dfa1bec4a106f90e0e250838284ab0b2c12a42598596096212dc2cb04b50f4617783d0853f0b2414f429985920a6214bc2c9052d067e0c0819e842306141084215830a08521ecc2ef07b10f4e17783d286230bac188441f893e107a20ec49f0839106e24f841a84a70b2c12942578596095a10cc1850431084e0c28212842f061410b41c983060722187c2eb061d0c2e175830a861b0bac186433585da0cd219bc2ed066d0f5e17783d6882f127c20b4419893e106216cc2c705b10b6e16382da895f126c2574457893a115a229c49d08a5114624e845088ab127422a44ad893612b2255c49b095512c624d84b086270bac18946df85de35b234ec49f0d3910160c28d22806f00dc202424f8302093a17dc03905f5190636f86409b0b034407a4d8383d2029404e80568cc71b7c331466f8dbe19ba189c0510a120c4a6c0c0a50142008a6bfc485095d2f661f083f107da2f621eac2ef07a935f60b282a51af70454095464d8d1219326bcc5b305312e061a2835f170133ae5ed83e319d50f562b783d49aef0bbc174840a87ab036c1ea4d7585da14a426d429b85920a6a363c51500ca12f40dc86c70cd719ec3354d7381a20f5a6b8c00f002e015a283c5071adf01140cf4d6d893a127c1e845078a0e140c3064d6b85de03441ea4d6985de0f520cdc18109fe066a14ec2c90539359e16485b3053907be16681ee9acb07ac2a1c5470a86136a0ddc17f00ca06ea16fc62505bd358e6b18d6516e60d145c34d659ac635941a18b749acb0d246b1cb7f16fa0d6c5b74d6186ae0d4c1a08ce09abf27344ea845f13a1357630785c09ab70d2c1a38cec9ab300a46abc4e105e91a36359868c9aab13ac27f85ac8703126c1d8809f0701354e36986d10aa93546312817905b9079629e82c503fa024c0f24d4f813a030a6a6c61f05b9352e2498615075e12926a4c17505b9351e2d6861b0c1912ce31284b29a8b166c2d0860c80d301a40dc4d4383ee080441644b3893605e42594d419a82139c2718cee9a83308c26f8c249a7f136c2bd85369a7b036c1ec42498586092269dc4210852229269cc071066519b6378866c9a631adc2d7c6e90c8916b62d785ad09b506760c0819c99ef01c419a4ce9858e188c13a82de970b2e146748d3119bd2e1667b8347068a2e1267bccf706be2dea69bc2c705bd34d609c80b29a67045c21e4d31869a0d145b84d2f8a7a07dc2aa4ccf8942029c6674d2d80e20cda695cd2b19d20d745c24d2b86b60d845b84d01970634041af8ce69a531a1435dc6bd0d75178615c85e09a4f16ac08c828285f300e417c4d258b02178a691c56f01b60852360c4bd0d8214ca690c27104d225c268fc0cf1a3b00d407646c98d961962360c6c90dc21b0268dc5130a61346628a85308d971b743654d178022002402c4d15803a002417c4d1389ca00ac1fa82f49a2315b42de82168d3b165c084841a8c631a7437086309a1f16642ce860c81ef00dc17c40f1828a050c0f7860304b1018607b800b01e1017e030800700bd343624d84b29a130bb4684424f89fe06c4127804d033d342e06580ec9a1314a403a8334819b136c2a585610c19032e06680cb02b9333e2a4838083db0b340f64c99830a3262355c4a107011a5635986948d231b8434e46278c4e1a4217dc2e905f5199637086648c5718ac35546e38a661a7437086c88cc31b8c33042fb89ea0bea202c2e909de0be217dc40505f507a616681e88d3f0ba417c462f8c5e1a7a666c6610dc6199a32fc6e10cbd18e635c86d30c71041e081810700450416082810100450b7616382dc9987024c0fc80b485ab0afc16a4cb980a6015401143dd87ba0fa46614c99819e159410a4c17982e33141a38ccc982f0d2c1ae8cbe830f061c667835f197d061e1a68347198d05ee0bd81868f2b32e43ca821b045a30023cacc99043a305a380c7010fa61c340fe87888e031c043ca81f90e51215642a8d07873e0ea41c989b890ab21544e883ab109d21561ce83a10712215265ccc95181e088c65c470183f608143804d05806a03d25f2c3df07d22f92681c17305a5) (ReplayFast.packedGroup 6 0x29322abca4d0aae1ab610d8a548aaf29341f48a6b0bb6088453844bd949a27bc0cd824305920b2c16682c70436088452a8a710576072c5248a4b03be16044a243c193da286c1e089ee87cf066c0be8511099212f418884f714bd0f0670182c905960b1c1088dc1042603142ab84d10aca38cc15d8a7114ce296450b85bf07ce074453783c10db615e21e0c3e70d5a1a341e08d13086a0d146938a629c6729c450b823d14a9383632f8192943727b450d84e514b1286e4f682c9059629dc53849ed9436383471a86c91436383411f89ec9c1b0b241658a2d042128de0178e0c945b002c00c808a94371b24516825d146e384c50d8a40946f08cc516ca2d0d9238cc51b89ed047e38d67098a12946f28dc16482cb017e38d411f8a7715b538d67018e1302aa17e40a38607036a106c2058d0d07de24e449d842910f128de05f831b146d38ce0cd81a303420b2c163827b152128b63648207145a08fc71146c985920b2c6e045318d9214c2718c1fd0a6138be0fe82051105286e11a823f1449066e0cd8a1a9c5b13440e44e2b80ca019c5418e1d15e5066e16582cd0366066a714c1db03a6147c0e44e278bba29f2712c4c90a6d388e16482cb161229dc5584e2180de072270fc0650105346e1a28d1a9c3b0b241668e1b8a5201d40e44e19840a07f44a54e17907e20bc0fd884e9c2b132419a4e1385920b2c53b4e118932025c09f4e0f86c602a41db42f989de0be2706c0591c1700440454e098cae196c32c86910c6a1b2c1938083073614c2703c36d1a11381602383109c070b2416580db0ade086253ec51d0a6d29162778df69437286c5224a778aca084a53ac065010906ee28a81ba9437286c53a821d045229dc2cf8a7c9c0318cc32c4df385920b1c6f980609bff177415d4dfd89fa0c426fdc5f90c0e168a50dc2c90596084c6e08565143608fc53e4df98b7e0aea6fbc0330d3d37d616582c704f537ce2c082ba9be30b2c166819a8cbb19740bd456d830606040f545698ada15a26f7c5a90b8537b65e18cd3047e303a6d5c0231b0236aa0ccc1ed03de07040cc84da9bd714f41d681fd0aa937a60a584569bcf048c2de84529bcb186c2c085a29bc718842d1409b8132026c0114de19afe0b5a6efc1150b520a0a6b3c2b71acd36d60bc8db49bbb1174190838b19e9376e1db8d0c9bb305d4699c2791bb1171669985c49bb3188c69b46ef85561bba67dc6c50c910a160b3828499c3042420f40d99ac61b64670835f19f5035606c80d502b923ee239847508ba23ea437c86f08e611dc433486f915a11d4437498f8b52169c4c74dd782d60abc3098dd584da0b4a6d6c549014e0e0a6bac1731ae90a1608a85ab08c20a146d6812c9b17058c307807f1b1534d60b1863b0c9634d26e9c6390165340630a81711a0119c607f8589027e19c41244dd1878a106a055c1150582058c32381270156193e6e8864e8c8f191c6e8c641021d37166e2811d042136ee2a48dba9b9f07a40a9825a9b8b10146e282129b9b18942574dcb81ca05840954d9d82ce0e8c6ce45ed8bda09226e4cdad0255371e15a8d509b8b15b42294dc380620162691c2091a4507660fe81d89b83033c1084dbf821210726dec2ef05da11426ddc0a703dd36e600980ec8d4f19443534db7823a05726dac625096136ce0a686aa9b6309cc69b8da78be617d46d34daf8c9a04b26d6c64b0cf11bbe08a85a90dde04b2322c4770c8936ae0df81ec9b53053422a4d55832e07ac0f486031aa9369e0cb81ef1aab054c12c469b856a1a6a071c0a71aa9022607180889acb05cc6b24129819e03ca073c0e70251369616a812d1b47192c3424d018a7602546804d8b8a5e368a34dcd8b037a0b740a081450d3535360ba8d4c8d6b06f40e9466d868e320229fc3210a7e0da22b4c5690c190796023805883b314f435a86b90cda1b140f28553036e14ac0ec4da3812614f46804da1837a36240a68d669b3f0ac430982d49b3b11dc30884a49b1706f42f885f5053a05346c4469b9b1217f414e468f8d361ae209cc08d0272362a32ec65d0d1d041608282589b370e1c25541138b7a115a044c1130255021e04480870045366622b8455078a123a6adc53b1ab5365e2db811b041e0a7a33dc53d03f619ea6c4c1bd03d919ee6c486870aa510f6297860f08fa045c2d383210b8619ec21e46ef8b86193632686ee9b2b07240eb4d93808a067269acd350259364627f819c9b1f0e1c259467b8cf61bb26c6c0e70255362e14281b703d936260b28d878c2e0b526bfc63b0d0935e604e81ec9aeb186416a4d658c320b54694cd290949356e04a83689a630d445a946d7825a34c425246878d0e1b5a6acc177095d355e0bb8d0c8dab129435d86d49aab15240f64d4389fe35ba69fc0b50c7a1552699c6c30d6d0b7e16382de9a4b0104021815c8ca700143294d03827e17ba680c0b30aa618f631e86d680af004402b46b38b4e1aca5facbf509ca2fe2675c0a103d1330e06d856f042d1bce2e084df0b851b1e0bf86c68de313c469f46e9859a3592283c1810a0d1b9e5ec8cea8dc334ac68046dd893635fa36cc34d1ab51b4e1af8d588da3080c6a146cf8302355235ec2e11aad01a628b80688d67125469940f1828e03c2194c61b1a490b5e15f82d6837305fc0dc42e585ca0ca2358c16f1985129624984a4832b)) (q (ReplayFast.packedGroup 6 0x14da75ac4f10a6d3ace305860901a639ea758c1c300ed308e08f8c229d5f05dc04f83b101853ab630b82d29abf11844cb40dd80c2037247cc8f91abd25b60fd896c9d57159410a4ea9813e0dfa1e7c3cf0ae123e623a845d11f13a9e29181c8918f231c46d4ea59ab20eca4d0c7c507121f0a46bc2a3055a0abc46b42738aca09ca4cfc18303ad23f64d0899f072e0e8c4c848c791fa07ec4634ea388fa11ac4e54ea182ca0ab47498da3024d3a7e290833480db01b4035815c9d3b035c14482108097012c187427384e6102a74dc14d053d3a460a18e90929b0e5c4a64e998086042a74bc05d005e030a6e7c183030206146e74e9589f2143a749c165055a0b4a2a5c4cb09a2152a748c15301853a3e15380aa9d1b050416e4e6588f63992745c181030a09526e4cd9f055604546e44e5f8a8a397a744c1791a6536c60cb82771c3d15be17782eb082d09ce0c282ef0ade136a078c2731b62065c0784e87805e0172742c18303022d2a1ebc41d07ae105a741c4570296107a740c5a7022e39962e0864d8c9a04aa694ce65185a2e5c1158c0087af040c1eb4bb58c3234a43444b95976a2e524edc42913b539fe065810a933f0e4c4cf42918c161824301825b0522057273ec3b11aad39ee06b815c830f061c5b58b61068a2d9270fc10904b1383670686568c73004c02c40af8c7202ba670c4f719c1380606a83d69857009c70f81339c0205ea098c0e5021d04be0978133026130a61c38d0c8c8b18443224c23823632e2026c04d033d2ffe27685a2923321fc494826712312e566148b9504562ffa5a6cc23169a0d1c6154e7982460a7a73ac051033926864d08391135d02860508e74999b0024008805c832733340c94c27862e309a73bc317181539d603781e89cd30dbc6848e689ce705d469b4e7181aa0f62737c19704b133f61b78d0899df18d450d4c1f808e299a5a5c09d03d11ae635c854f8d8a153a5a4cb4b183e0d345a44b4b86be0d145a54b8999de33f41a38b889cd3152c67583349be3011c1874d53875a354a554c33f155136ae2b68daa8333150c0cc4671892e19c2366c3c10d9934061cd8d009b170e9c6c5467b8c2e19ea322c2a90c89141e6f885069c8b13e47344dd382e2374a708c02702f50bd601482f4897b138425e453f858a384204bc0970a7d377e23c8e449b3f0aac6ef46dd82ca367a369c61d0db905fe17086d280d305fc03446898c321a22736c141029a030a735c0650a2a06e26dfc43f066d36762cb8dbe89f713e427d860c9a0b06f468245c58c2a14bc2e28d9c9cd3146427584da9ccf140418743ab9cce0eac1d4839d109d399e7338863073e2132733c3ad07422742732ce65044e08fc6584e6597c608a45db4bb5976a08a41138bdc976b2ed411f8cac9cc715a410b47498942027c0ae47478e8e1d2426d481382ca05bc0b588129aa714ec6a94e618572353272fc54109b539762fe86aa9ba707f404983af1ba6352a6e6c1791b9936de24e8db69cb7059c0964365867e0d944dd4a8d964e38ec5464e59847e08ac5274e5789ea0ffc17e4935871a24d2353c49f09421a9a72ac941072224da729ce53043a08b45574e539596088c55640f789e603da36fc3f70dbd1b1e0ef86c69ca300640764e4f80f2075a726c0cf01d92bee1d98afa9c9717742454e4987662c62244c49b093a100c24443d387f20f4a353ca470626298221dc6a706d110e621d84391a0506be01881af1c8f011402e4b318dbe0f7c5984e458936127423284711395390e2b28e41819e085a71fc0bf076938f624f84a11a250bd61a382f49c77127425080750a520ce2244c5db091138e62b282169c6b081471a4e37893e1274696465d805a197417a4e358c2e14ec0b7839b1c670b5c6a9cd530d05383e0ef819287a7127c24e83d28dbf158c36f43d381a20f4a696c2ef1a59382624e84a11b4b14741984d13808e0c32682c5bd02460a72670c03f0325285e27f8a169553019c2898e0894cf13f41874a558b62113a524c51d0669289629483369443283c7078a1b80ce0d340414a0f80ce144c5074a178496067a507c34d064d27b62cb8ce0928b130425f836d061e1b8e00883348db7019c289834d0dc60c9a366c9f3043a167c4fb46bd834605ea2aec2c9058e1572329c24313ed15e60e88b02831f00ac1e08578831b05f40c6818f0ca51ab61a28a0e8d5305946d245798d5215e4510823f15851aa62bc8229044e29022bcc579144208742cf8a248af3089c119859f155115762ed82ba8aaf088c4f944bd868a144c29943e7878203d61118ab080570f0452c84bd005629445268a55044a167c538402b8782296452684bd14a203d44f7855705920b1c1f38a17057600ac4f786db0d9a1a3435643e783a2155c16482c7006a0aec6f985bf14de13845268a670aba1804303857114e20b840aa82cb0c0e0b1c20d827b01da008400f80130af2142c28686a907ce136a07ac9ef0c020b242fc82c70d7a285c01a80d1057603d40e883fd07f2177a35ec9ef0aae1af436686db845629c2366c6cd05920b1c0e881cb14de29242708515057616fc2ed853306b629aa35ec02b05920b1c346822b14e20aec356c5db0bb229ac537835b0d79155e1ef8a6707b60b2416383e914d60aec2ed8a7107ea285c0688d04897b12f4356855705920b1c15d46ad8d5a) (ReplayFast.packedGroup 6 0x2e4c26d43098612218452d83c500c627f417b8af186320c6c57849fd8612218452d83c9078a0bbc0318b0b09260c1c6d9832b087e0bdc26d87df0ff20bcc4fe4db394b60c2443083c500c60bdc1c38ccf14b60c1c184841300c6124c18d8da90d56051404f850f152e34cc4194da98bea3a540da85a29a9f13f470243098612296a196c14b02a6397422b430990c20e1c4f083090c0617f41ba8de908350c261c389e1146a21840a986ab065a040c184830705d63b4c01180630a1e01541d54cf7829a0ddc22b49e18832105c0a986030705271624b849513c20e7c4e24b1f8b1e106c0a188c0946b163c20d4a1b8c3a286a430ca350c42212e51a8387092a355c58f8861073e212a58fc3a1075a273258dc6211aad28d6249849513c9217e04f885f0742272a1bfc37d06fe17f46d44a05889e11442fe8db28227048c08943f58e460e843ef433f867e2c121f2c34f07ca0d4c19d83f5163e281451a8d85163516e6741837c8b6b16d42dc84da9553027c1c14a5b892e124c4e3839f13c528f61d0885693cb272c1cf89e4945f180c1ba841e93fb0fac57f44dd87e228f2038c51d09b5018e2778063161501b61fc8d4e80c7131c26284c1097e13ac18d89eb160a018c1ac833f13fa2bd40388cf71a4e0c64578802f06ee011c702808b0046041c05e8db680c70c6c031831915e1018e18d8a5b00c608fc51740638636018c57e84eb160a296c023806d13fa011c2868e86862301c4011406d8ab2125424b8ed90cae19541f083be80c713ac18d8b0514b627ac26384c509ba12fc2488311008e3b6c517803101a2008c031806d13fa009c76c8aa90cb6196457a86350d9601d40418a85075a346276cc0311db2338a036c06d017a20ea76ec06f00453b6e18d823f14b501ae03580710d553b660d0805c9617291418d8b0a9d9703440114e758c3e0b6235ec4e90d79399e30a84a4976b05cc5da4e558af615fc72f4a2585961644306482583fe185c412450980ea289220ac4150e91014602885088ad715ac11f822917651426284830e9727165420e456b972608ac5fe45678ad6159c306419f89fe067a70fc16102c62062708c5610abe18326f0c2b91aa11ac62c6858b09b518f61d686170d6218f46f54db18b1e3792494c16f1251286e24284aa8c63286c3188a0e9253378405a490f840a3b32483c6231ce50c4620a804f062120a62c7841c904b14f40498be683f32094487882903f224a219cc51d06712096412820503f6208a412c90703fa20926c5c621095d36062b680231b0201140f74d53830207c216ac16f0c2e354c16a43d18ac60f4202dc05b0082011c1c149ad8a4a0cc24a6c2010a760e4c2aa48c18c42343245ec4fd0a1d22ee28d8d44819322ec46081fb1179031e06480c719491406175850091b707dc4a6487f91b626c423589ac8dab1b5443f4d3f83fa362a270c52b09c1207e0b4881e9a0f16446d84ce389c638422cbc5971c3d33462848e748873125421c443b893210ea5f3c3ad1a7d0dce1b98e66970b08040fd89088a03140426d496b970a25ac1a88359067e2dba5b3cbe716ce0d441ac8b6096cf2d9c1af8cc097cf3344663835316d52f66005801300b92ea65d483ed07de2eb24efc0bf03b506b60d686630d0125ae4b5834106a6338a4b5cb7506762dfa1c8c96b1a0e0e741c889ba93b7003400a805c93af10bc44c46e78dce2f641f783df17cd243648689de92d7341c1ce89d092cf07cc4ae439d9a0e0e741c489d689e713cc6fb4503808a140a4b0c34316f524d6234847513b924b672a892d074624d24a0c1f30402259a493c1f312c1243648688b3116f108445b490d885e276a36ac94103e608044b545538c2a1b542a9487f921a249a439c87f10e607ec43846878d0e3b3249fc425127d1ae630a86b90949361e43a891f04ce244a496c92f072e24b2641cd870d0f1a1c765493d83060752485c90b124607ec49e45038a0606725facbf509ce13a46414ba999060fc45d44d85806a0fe46c24ed789f23b56275850e935f07dc4414941935e07dc4a9490d928207ec48646a9854a1aa2769ced3073a0ea43f14ed38fbe0e7c4074951830a2542768c4e918553b3e2738c2a89c313846a049bf88c226fa354c1150d51380630586091c01251e13389469d9b185c16b4ecb8c2e154a06dc0db08153b262d481150b85193603c81d28b8719342e14ec785de003c17480211d8b03b42044d639ba2122a36cc52106de0cc236bc1710dad03666b180d90db20d841ae8ce28daf01fc23a86d69d87060c0e94195807e0652760ce1b03ad363623d8d8c908714bc6f74837908620da75fc2a70552237a759c06f03a938be10281fd074e252a40fc16b02c2207a4d5c16112d3039475c485b8a3214da421c843040a216a4a8ceb3004502be05784a490c728b468e484390c625d241dc02f00b120de41b88431075218e0fe894290b707e44a3484383f620aa2f0c5fd0bea1782420c95d03f2266a418c85b108220c2419c8431065216e42d81fd03f226aa421ce2f040a210a42dc951040a25a2419c83310c5210642081fb10b538be4d781f912d5207640e8e2f102e07ec40a484383fa254a40ec8a1103a07e44454833906607ec4214ebd81a2101a75dc00d0036022a705c0071c153a0e2fe86031d053ae61048dc8896317742584eb79cc2))) (q (q (ReplayFast.packedGroup 6 0x5640a382cd152a0e840d1803d007e2bbc60f803b06da2b3457c80c3036a02b4411403d9506066c1d081a3065900ee70e83a105960b3460f836d15f200ec01e82cf15be0204056882b04ce2052040c1d113f500f60cd82cb059a0b1c4a1882d048602b41e08ab080770e0460f8159028e00ec1b6803d036a296454a80c3159a0b3c1e2857915bd00f660f836d008e05640a38e968077307c01d88bd09d60faa01dc3f102b2307c30586ab017e27ec7158a95070e2bcc054836305fe27ac0cd82bd034206d452c8acd004e0f241688b03063a0f9434c8a830a2e01a41ba8669007600f431a862f0c5a020408b82e487e3307c54a83a107ca0fae58183c914b10f9627588bd039a06d456f82cf15990e0627e8c1f05fe0bac305815907ca1aac1c08af3070e02fc4fd8a5907d60e840c1851f0de208d458443eb859a0b1c4a5895312aa220c1a5831d02da1a3c1bb43e5833605640a382cb059a0b1c1b68e1d01860e8403c89430782090c55843c5952a0b3416383c906da38741e28af9074215344aa43c981520d8c30581590d562bcc05f89fb004e18c21e2ca9505960b341b68e1d15f20e842a6894711150e860cd81df15050bc617886e106a60d3c5c3437f84ca062c619437b8a2a14ca17ac2f514d90de6131883685eb0de4580803705e90de617a849b094238fc1bc42f585ea06841bd850f09da2cf411f8229147e2afc1bec0311c990dee17a84ff1546068c53d42f585ea291458042f5941a009c274817b0cb61a341be82f506f62c821bec3db07da2cc459e437b82fe382459c437989422cac18a8c1f16250dde1d18e6686eb0194196c32d096e12d40c9c19303710cb60bd83110cae12e433281b8862338340bd4309828634da17bc58f082d04862c1857d09b50476090811c85e700bc188406380c60f246fb413b89a21612031c063183e2bc209bcdaf0b8101c60bb84ac80c701c403185f90bea17c42488d0e80e3018c1c3813706fa0e8403885630abe04ec179832d08350bce0318495092615f44ee413b80c601c42b183a109220e1c1f5837513c101c61e48387074201c4179837d09223b4c09d42f385de0bb417585b88277397c09d89fd0b6a136c19586ab02b20fc4306407180e20e841be813700c612542488493070e20244ee880707ee278418383c91cbe136c2c7841b02a6055435585250c1901c61be8495092627941d0837d026e018c249838700e228141bf8563078a104c3fc82f306f61aaa179c0630a8213b4280407187420df409b80630922124c038814d02b20de41bb8e1106f617ec2ca8453078a1fe418489c080e30cac1d0837d00c60e1c17980710ac23b4c176806309da136a038c49100c60e841fa838705e60cac176837d026e124c038849709b613d41f282f71381125e1be81370926125a038c49100c60e841fa838705e60df409b849300e2125e1f287f887eb158c229814b029e28bc70843e5874212441e284530296053c51783e48743296c1becd9b06fa0e8423f89c487430df409b8497070e0e846ab88568743125c09b837d137a02a451e437d86fa366c09b83a1075a270c031838707e90df66cd8063070e0df41fac3f7163d0df609b8063092a12441c38d0d1aae050c0a2814710b213b4267433f8576123c6f341f1824616f414d4137826e0f6c03181f11a9e2bc209bc33f026e0df424a849310bd0df609b814518510cfe09b8145070e343409b81590922018c19f8e11013e124c1c3837b07e20df417683f5079227f2184c2ed00c60e1c18489fc87e317ec2098cf686f7027c0ac815309220e1c306837b05d60c1c031849307ea13b42da437b883e11241be433f826e054c301837b08390c2603884f505ef0bdc57f8351166d0bde1a7835516090bce2a28307070504de09b884a83e313d417b407185da13c4038413787b6018c2488493070e0c24355838305da0cac18383c905ee04dc1f584db1ada06040f882f3150a29e419f879103be2a5a1f5ce110ac612aa09bc38707060c1c355832b05da018c248849307d604dc26d83f10957157c0aa841a87d70bb42b1843f09b612ac3ef43e58b1e183219fc4ab087e2c7a184c3c900c60e1c19f85630c0615bc2a085450612136a1e4c4ed00c50cfe30189e108360dd419643098c060f6c1c3800d026e0bf476984ab1aae34342408ebb0286216c20e837512d504de24983870fbe1f8c6ab83ad0e1d018e1c38b0b00c62184184833f1a1a05141f2813707d61aac3018da8826f0f941848387067e34340a3814502862184255847f1aae04dc0318491099e0e843ed87d90791133e38c8717079304ec1f886031cbe0f2420d43f18b6a183435585930656136a1f2c309070e0cfc6868143026e307c414433f8c420c2209dc4cb099e0c1c4fe4137861218841c383090932125c6ab813710a60e844da4137861221841c384ab08fe355c24b8137147a26f209bc309070e34340a28861095611fc2408d570966018c585849707e20bdc57e8ccf0d56150429b8831026e0f9419f8af4826f04ec09b8497132a239445382b10dba368c6c643f186120e1c43084ab0902355c24b885d074227221f5cafd07b60bf401c83eb09ba10fc1f883e11471047608e802295fb0fb41f583e115fe10fc57e4db380123942184c063061237dc578430989fa0c246f849fd9cbe0df41c1832b02a6) (ReplayFast.packedGroup 6 0x27c60f45b9808e3a1a2bfc77f0eea07ec3bc457984da098c48845758a32146c30642e785ce0b7225fc4bf1c49157e1828205104d15662c88de48a2f36ec74f851683ff08040ff884e860b20fc182891e8a2f34240f54447888e098c28b4545885e278a1e3c3c7033b040c51a40a381460672299c57b0afe136a298c3af0c8914b60bb80c28a2f097c45045039b763422280c2b3130d111e449826d12e91116420884e877f060c02382eb005e3b721bcc37910390ed62c8825a865f25044a781f7134d0b8e20180608107019c041404b89a2012a15ec6d105c60af2182c20313350b9e0a281ee85c707d40f98844857b20d40ff895484a3027c04c8334849f3acc0ed41c180f6226a0cec32f0d55038e2eb8eb4813b02740f740c7874611d42a940c58c4239f2039cc69044e2eb2027c2bd1849012e0e086e880930574060805e800b29141af834d19420d646518005187a0d8465383bf009213fc5d9852b00f201cc025801100ea067428081ec80970d7c5228005187a0114025404d8a4a111419b404b86be29141df8bb3000a30f41a68ca106b2328c0398361194e012427f803b1566067402684470096013c12780c102b9013e0278bb280e706c4027cbfd04663242026c50901c60cca025c35f148a0d346508361194e0d6465183bf000a30f40248445088e0edc1b783bb09fe00ec55984a7095218340ae825103660132024cbb302a601241b8852d14ce10fc64f8ca501760ed423f841908220f8c477807f10ad0016522835f077e2ecc012835919460d84653834d194205f4027807306e214b419a8d09087e132462880c7194a012c03282e7193e00fc00286690a2d013e1af8a45009e327c01f8503018a31441a68ca106c2329c29480751b7e32941b184f718ca2ff40d18ce30cae189c2088304818b01941af8359148a328c1a68ca10a060dbc1b1804f193e00fc27b82e302fa0efc5d9802500762acc1b08ca718ca0fd40ef86690cce1a540028661060a03140638ce1081e10fc0d383d9192216842b3450386be0d645228ca3009e327c1a68ca11a123144032803f05c605f41df8bb3004a00ec5598361194e31941fa81df0cd2199c0028661018e338421f81a70db226b46a28c90809f29141af8359194600ec5598361194e0d34650836d14ce00440278333088e057425485028a5b01cc1b883328a2f0fd463243bf877e0182281c35f06b229141d98ca28a0333f40eb44df8a52075a1dfc35f06b229146518361194e0d3465083db08060fe46548ca509be15640408c9f082231941df850118790efe27b82e7069a0d7c5228ca1077e0d8c68486c718a114060188045036601721dfc34d06be291465084f7007e0c1434b86930cd618ac1fa83bf18a210d428444f5928a0db434f80070012385418744f186da0c3a26ec229047608fc5d844cf899e089c11c8c9c899f2f541118bb8811335fc04444b984ce07ec343413b898204ea25ac009005e36521fac1df1cd50fae46b8ebf11a50a26275853683b30ae416e41ab898614da09ac40d1b7e102a05bc289043102c60188eca811302c409a80b680fb0b0c07d865080f722cc311886907ea206c0b1874303b222c40bc8d8f07d6225c08a8d3310f2080c6a882df19d20a8415c825d111e22d4104860f0b52367c33a86790ce6198c32586e5095e116469a812b011237bc37985c100f601f4296823f0aea06340d542838bd20a0a1f5c1d91b8e22c20ecc86907ea206c0b183af0c2a133c1f584b91cce01e40ec88850d36225c43483f510360ebc15384cf0c2a12d2267c86905720ad445a8645112d12e61fa881b075e21a40b183eb1cce374c35b88850b5e1a6c44b8115054e396a25ac869022a354445883f510360ebc36b88a4895b0ae473a449584562fe21fac4950c4605d443483f50566352415a8ce9112e223c08a85a904120a0c33986e5114a22cc255c60f1085125e0ba8ce8892b398445a43f590d211f445243f1813a2d2c0f6815d0a8e01321f5c86908ea22921f3c7c30f82008a1f2c73f0e7a008a1e4c35706aa2dd21e2c6030a0609621d0c51d066d0dfe0f9837e87032264131897086a3142c28684da865b1b344f7431d9cfe0572178c353068e2c5a172c2e5123e252c0fb899a85cb2e144b3893085a30d4417842cf836e267a15ec56b1952089c5ed41b789aa131c29b419189a6131429b418b8306354a07ac2cb020239ec01ec59104ad00ee07a8a95007a0e8416482cd007606d40c589048077296401d83c115620874566418b807a00ec1e08ab1152a0e8416582cd0412240a01dc03d0076393a040c36d183d00f652c803d13f603d404082cd0592386c579803b1606066c67186570cbe1a446708a0f15de0d8c60f40f5952a066c0d18a5881030b341648e1b15e600ec581803d13f60d3454a819b05960b1c04081f3031625c2040c2cd0592386c579803b160600f44fd834d0a262a5404081fd14b2138c2988ce2810300f44fd82cd0592386c579803b16062964671802719de196a01ec07903960f0456f80f514b100ee52c803b05920b3401e8a830a3e072400c80f505920b2c108403d94b20a840db81d300f20f9a01dca9515be07341d08a83033607444fd8a590076009c0d18af300d2199c33286610cae05ec25a84e703222c24711859f04862b3201dce1d00f229640138e2b0336)) (q (ReplayFast.packedGroup 6 0x39c40282a109ae131426984cd0e8e04bc6bb85730ed605b4308845905da0bbc0728e810ffa044c3dc87dd022a16a43228ec906b204da073c2e905de176c1d2405d8ed611641ba805d066e039c402433789ae131426984cd05621d1c0728dd71b460cda211c2b11b96368c6eb437586ea35443ff44098226122a203c7f709ae131426984cd08621d1a1f3c42b08461d12175c2eb05da0bbc67c841119e10e9e1d387e9087a200a1d3c44d1cfa1e3438e8d3f10050e96097840a871f10ac3a6438d8a7a07ec1d1855286eb135c26284d3099a10cc3a340e780420ba400782ef0b02039a1b3c5910b450cde17682ef1afa0cdc3dc81130ff90cde0b2811702550b662d386130b810b062c8825483b313a432e41958c463522097c021001e03b2073c0ed081502ce0138374815f188c16c40978816176c204408b8bf617c42d1407d89ee065202ec62b00fa1f540ec805d003a003c045405d8e1a02bc03e87d5012e1f3c09787cb00ba1c0417682ef01662d5421b8b588167025c3e780b300ba1c045ad40b380fa1f5409787cb00ba1c043e987890e1a024c22c84850f861d7c3e383a702c6045c05986370b5e039a04bc7d30e1a01743c4809708b2374c38680af8f8601fc3af40978fa601f43ea82e905de0e3c05787cb0a56025c22d87c70b02101a04bc05d0f1214f4386870102e20ebc2a9407d8ebe1f4c03e87cf02ce1f0c23e805d0f1214f429783a30d7101f63e1805d0f120bac17682ef00fa0aac3d78113012e1f143e98d3f05821c3204bc7cb0f8611f402e878906c60c8435986af0d46268404b407d8f861f4c02e878905d60bb469f870d00fa1f14160c3b11d5101f602e87890a5e14f4307847d05da0bbc21e838d0f96044c3d784ab0a9e1baa02ec07d0582017417782ed066e044c3e5875f0faa0acc22687c50042005c00e800f0fa610f41f3433780fa0b0402e875f0faa0acc15d82c100fa01743ea82e905d61f0c0c887d30a5e336c18b8cd880bb003c0ba80171a660172160c07d1cc218ac03e81d98c3a05dc25784850f8e10c439d412f89020e3a073c0e70e7502be17482ed01b21f0a03ec0af00fa35c413c82df0ede10cc396407d815e07641d28459089a135c01082eb05de058c03e869b066e04bc10b843b06ce1e8c3cc8499012a0aa407282c1022a04ac321862d01f203f420c87a4887704943d5412f866e1a6c1d2844d0042135c1208219025e1fd43df84990add04be07d816308b210ec15980e504c6191c097807f0f6510ee0b1845912d10cde1d2844d066e02543a043378d360e9419b873506cf135c010821702490cde22683670d360cdc08a873686cf12643a043378d360b0c0b187530e6e0cdc09f86790412367a19bc4d7098a134c26682eb05de03e407f84190e8d01f600e800f011602bc0ec861f05720b740a0869b1bc20e9422c844d05d20bac17682ef077201f419b807f12d62db45bc8b7b0a56172c22b8367054e1eda1b3c16306420d9c40686b9101101f60b18021002e007400782eb05de1f943eb87e10f660f9424c80951a96045421486bf0fba01f44f6879e874b113c3928d5105421ca422687150d360ae437d87090e5604541d2860f094a1c6421d81610ded129623f8711087a1c82227c7290df6059c226871508b214ec30a8397094a1adc35d85af0c46113438a849905d60bbc34d87090dee0b0408a83a50bde161c227828d05ba1c140a18589083e1c72227c2a11b950e9617682ef0b4a16a42d5872b0e42187c15c8e8d08ad076605781d91b9a1c9437b842f1d8e1c620ecc0af003a003c04581d8871f0bb41778a54866f0e941c787ee83b335c422781d903220cda317c1451a650cde17482ed01b21f920ecc44d05da187c15c81d91aa205046de8811101a1fcc19b87e4889f0ba4176844f0c5e03643f386518572076a317c56b032115be10487730042003c3a980ed01f603941318e8f174515ae13c84ac889f16fc22682e905da1a6c0c880d90f661f5c3b3839b1d1219143f0443b81d615dc73240af8fa611343e2843b0f9e185438681710f860e6c04a875f08ea01fc057443b8f861c343e287d3003a003c17682ef0ade15ac3af808b08761f2c2d88481089d10ee386807f0a760e6c04a82eb05da0bbc1908117140210ec39d80f901fa10643e4456b8f861f143e987d50322183c29787c30e1a007400782ed05de1d7c045847d00fe1bbc5bf87af064215aa315c7cf084e11243e4456f82d21cea226c549089915ae08987ca889b0bac17680a7070911262c7856e866f0ee46ee428d84ea0b62092c2750b22095c0a18ce882132d245a64049851a0b3471e84fd183e22f42f48e051b76029c2a484c10986350c0848ccd1b122f6410b82571a8a106c09280490d56112419b4125889a04922afc55f126112d62e885cb0c1911b66b1848e851b0a3402f411f823e3ac222ec45d08ea11b4478428d8ad602fc2f484fd183e22f40408e050762130427584ed09de12d448382e513be075c06c85a30be2186c1468ccd03910a361468d99091512d645e84eb098215ac05f804706e638f44ef81d700ba333425a828f05923512313c35f068e2c8a2f4c5050b1e3812147c527051e07222dcc35d068e2c722b5c0470b7202f402e8031006622f426084eb09da12d40eb81db050e34a418d804f8ad6013a2dcc5b90186) (q (ReplayFast.packedGroup 6 0x1e9c08a820b057a0754190852b0f9a203c33d81650c2e14f40fd8063186a078c122407f8306006c18480c70f9a1db440781fb0c2e19343ef8185030603fc6b987bb0d52116423c84690ff201fc40340c78612031c09680f904fe082a07cc185030603fc6b980f8818f04b400d8181018e07840f18c3481f3091c3ad40c7841a0c240b88493061206140c0801b058a24f429580c703e605cc6ba8685027e03e41da40c780361d743e887c102ce14f40fb80c682e3006c0ee87790afe05c2096c0ff025a353415e41718eaa1dfc1c7877a825b09dc00d8183025a1f343b682a5189207ec407412d84ee0af40c18ec303aa01e40b8875d0fa21f0408a816708ea0ddc35b85af054e04b20b8c079003609f415287710ec607ec1d180bf02e109f607f801b098e060c0068c4903f61dc43f1828508ea202c62e85d70906317c3fd82fd07da316a13bc185030603fc6b9875b0f7606140c180ff1ae6091e3d68167030a060c07f8d730036075429587b10f7a11d41c6420d830a060413b82c08417006c0c281810306313c63181df187506360148a74831707dc3e840ff83060b6a053c279015d006e00d818103062d2c07f801b014e06341dc40ff80360a0407f8e8504160abc1cc872681ff0a0414b801b01fe06140c081831d0a15b40f486fd0c0617f4046814d028a054c6e7829f1a661c2c3838703041a05cc16186f904be082408a8bb50ce211c4230871b0e2e374438f40ff81fe0a0414b801b030a06040c1856d03d217d42fe814d028a0a7c0c587770ef20b7415c87550c8a1e020c5c01b050203fc0c584330e71062e0c181810c5e07a207fc2810926006c05381810306062c07f827d053215b40f486030a7202346e782470f4109f600d8281031603fc1028171830a060c633827d189503fe15780ff054a1dc207fc09502e206040c1856d03d2180c29c85fd029a054c6e787a901fe099c3a740ff8c320afc3448bb50d0a1164352836b06d20bfc18f841d08aa2004405858901fe10e20c5c01b0502062c0c28181030615b40f485fd1d361ef2157c0a70fe1062e05382050316359414c87b505d61fac23087688533081416a418b814e060c150818b0f6a3b0c0ea80790a563402140c18d0036029c3f682970efa203c29d8499030a06040c18e850ada07a4391820b0c0617f4046814d028a373c14f87a70f76091c69987cc848f0b0c0c281810306081430b816f18ce312c61b827f048b0a0412282471a050a5e00d81a10302060c0068d828417063400d80a7052e082c3914297831a006c05383af07361fb2141cc01181e087c5cb420d8e161c1c15286f884170e5c389418b830a060c14b8299029a17f40c540a7814e15240c5418d80363a142b681811b76060c0f481450bea376a00dc01b0ead049e66e8c190452326a03fc5b10651006e106812700fe006c3c2407f830a060c15b8d72803706343c382ad02ca1e4c30b82d905a61a143258d7d05061e440c68787055a05943c9861705b20b4c342864b1afa04547508079003e131c00d84d5001a1e2c03f835d06961bfc75783350d3e03b45eb4127855e06343c387970eae0ac41ba86850cfa192c33983250f1e0bac3c282bb1b3e049c06f822b04150c960c68787022e11ac211872e824f06343c382b102ca045409380791d850b660c6878704da1cba157c793064a1e5c2b9818d0f0e13640c284c70302161415783370f2218843ab83750cfa19fc33986c305b21e3c175847f0f0a12bc6cf820902860ed43c142d988d60b6219bc573066e1d5a1bac18d0f0e375c3974337831a1e1c3cb82af08ee17143c543258f261d5c1ba82b70bb21e1408a818d0f0e0c9430b872f066e01e44cf438f874611d46b243758eae06140c18d730f0a04543c98325031a1e1c30b81d300f21cbc19bc18d0f0e059407281270b5e19fc6ea4325831a1e1c0c28183054235cc15187848647060c1908ebb03a50c2613a81850302095412985f306110c860c18e6105b706dc0ea418d831a1d5a141c4750f1509261418248831b007c006872f01da06343c2818503020b6c13a82790f061dd410480e5171a2e6c0d18ba285b706140c082c10f06098c10480e5175d06363ab818d041b0394397420b830a133c60d418d830a060c15a8d73052e05040a68151053217c416d820b0f2e0c840c0814b0bf6096c3c1875705660bac3c7846b0319082e163800d1a15063637a8185003606040068bd117aa2ec45c88b9d009a395c106820b0f162f3413c8bc906460c943ba802d09d20632190c7570566061400f800d0e5e03b407284dd17210bae09182ea860b152474f42ef89fe06cc6b741998a760662176c2af11d90bae0c281830b7a0a7a15ecebb1d8507e615e81f885d3115c22885b1091d0aae5aa8c7b06be32220ffc30503fe157a0ccc6171c650646007857d0b0606620b6c59104b104de60b8b68825f2e245c08ce5069a2dda010c20317cd005e1558d7a801f112400b802105d2003c1778ec5080e005c76383e681cf027c1c2405d8c2624a200bc0e700ba005c1c740e7884e017200ec1db03ae0ad40e4401780ba18841f3848508fe064400b842b0ea21cb43a9874b0a5e0bac1908741089a39f43988d3f0ded005e0108017003a003c21583e480bb1124203805d01ce2014150812f0ffe188423f876b0fba0e9c3fe412f80ba) (ReplayFast.packedGroup 6 0x86c08c8d1d00260bfc18b8b148437040c17a848908022c3427483db0936127424585bf0bba2cfc1af817f0d161b2c25e837b1519060608182f50936127472541498292060452b4149821a167c565410d82060bd412b86df021a09740ab849f0c0a12840a4826b05c60cc4116821b09122ba412c841106262b82198c10305ea095c36f8149021a09ac1718233093e12841ba831314761044519426b894206945348411183e29820a4c10d04d609bc12e85f7093e052469b889c85c729a420886a6821b043412bc25d0bee18142d1410d8662040c17a86df04ba055c24f8605071a096412b823314d21a9c0868411036621ea12bc49f094209743028157071a096418982570aca040c17a82e30612100c1ff8a33062e28c2171c10305ea176c1718328871b0cc410d82ef06eb28741198a468663097408182f502ae18140c4825906620ca41ba85db071a08cc10e8a2309da15942c2821507fe004c51882ff062e28ca1c6c25d0c0a055c0c4825906620ca408182f506ea176c50c821f149e159410a801306120ffc52e837785fe0c5c530437586ea29cc11b8a1886eb08cc11a8a428663097430281570312096410d85f70b45086e12e810305ea32642448e53149e086c52b432986520cc4514822d14550cc6119823915950ca65298a19045e295a17fc49f09420c3215fc1c5057503b601880ec830306045768223158907b627f850e830308a411d8aae82e7127424f83331a5a0d2451d415b9576104455a4119942a08a44fa410388b2060408c810306ea17fc24f832906ed040e15081190302116430485ff02b617dc24e82ff02060dd415c8581071a177c0b9852b039a0cc40f682bf08c223ac462853b03f6320a15fc9cd11ce19ec4ac413f83f6274208cc181093604fc4cc8119093a272c22c86090bfe056c2fb84a102060dd415f85810bbe07344e881ed12b607ec6d2838f086e2a7a1c7ca9b057e126c0c0813f1332046424e89cb0bb207440e689d1164e281c1c78a890402081476742bf8936060409f8999057e26241518119093a272c22c85ff0bee128457485e5086e369457242bf8936060409f8999023212744e5815106ea23a415b8d67055a38ec574843715c9046624d81810232266409fc5f702920b7415c8374823338dc0c0849b0746262422c85ff0bee127c24e811913a604fc2f1832907a104fe24d81811c6e0e8c4c483990232274c15184a11372116430485ff02b617dc08188e90b0205942ef852b039a27440f6853b0c2e3ab44ad868303f61b142a8411985460afc24d849d139604642d584a11372127c4e38609092222a407e816b1bae1a1433e813f0a7e19cc09c895a874717fc0a8829b056e0dd21ccc18102ae126c302825d04ae0e5e12f897a871f299421b8a68871b357c46c43779a76229c21789bc86eb060424d849d06d6274c4e5846b11d10dae1aa88ed08be239a1aac46108ee273a1a4cb33047e29a2199c333148628641148a2286673964562822714e50cc61cb88eb08c22732081c181093a040c191c32308e226fa191c8e708b6238a17fc1810936127425089b71372118447041818302126c2508323067a0d0c57d82ff03020c8c24d84a107660d2c19e833285ff0bfc0c0c49d094238240c083308647126c250832315ee0d3c7244323893612841d98323163203dc1ab8a06866703dc50442ff85fe00dc1998b2506862c1a199c35b06922bda191c32306aa0d2458c4323964a0cf459642ff85fe28441a58b2485ff0d841a48a068303130424e84a11a720ccc68a8181160e0d844ff418186b60d7450841038936127408188f311d2118c47b4103893612746ef812d1381015e216843111510026004805680b30bfc08184188037006c0c2818100b20c8c0ef8beb188a08a461c436986c2320203fc26304da01fa1a8c23f175d0cde39c825f0e650c962c785a2864706140c18c4d17de08a462c4059830a005663b8bf304523182006c015001a0162190cbad174608a45c5430989da1612028ccd1199e014217fc4171b3a164c10a40f387f235aa01cc03901a20fec07942fd89fe06cc287400f801e14ca025c00f009502c600780b085e7003c1a84121801e0482175c00f05e50b6e00785b4823b003c08e42d9801e360216ac00f0d610416007810485a3003c72a42c5801e254215ec00f18450ac60078e5e855f003c72242a5801e36aa04dc00f01350a660078542810f003c0434297801e1b3a146c00f1a8d0a1600786f08503003c2d640cd801e0332083c00f020d09fe0078cb88047003c011427d801e136a124c6810cfa19bc339824884ef003c68785270241079e0f381d684e712545f84247882a299a0b8c4c302e1031e063857e848b0adc6d0420b870e0b420f1c02d0d7905be0b7882483c3188c14640b781ae02da0c5c16f121d028e2a080a282e3132c139412d88f224d207fc2a31d7d03e604f86aa80c70af407f80630c3a3b0c05f8d56818f006c0f9818a80ff08343cd40638646018c0c2818301fe35cc03f875d054e1eb203fc063030a060c07f8d7300fe0a8c3ad407f855a018e03f8063018e1d64191879b00361ea40fd838f0f39031e0318185030603fc6b980c70eb603e419187ac81f306140c180ff1ae6006c3de81fb071e1ec2063c2090415018e03f812d030a060c07f8d7300360b140c087bb0eda))))) (q (q (q (ReplayFast.packedGroup 6 0x22e443e8201113d10e64868439040205ca197c32f12150a560e482c904ae0a5424044ab87660e140f8c50903e2386a0ccc16b0331125625588dc890717f42b882b086af07ec481826710e109a643b891504ce24820e0c357092a25cc13481c086ff10b4218837e885f102c20683d909060a22132c2651b0d031e1c780c688431b540b9832f084210bc0c084c383e6221a25cc9571386264c4bc833b11490e0e158838285330a640f744b58b6638a20fac1f504062572255c0c903e62322252c0c903ee230a0d5c4d10355128e206840b08fe0f621eac3db07a90d0625188f882670d040994191871e064219dc16b06750cf61c3833c86ab11d41aa404b8982012a238c617129905c62688170834b0694238439b8736356a1c7ce8500190dae166836a867714f425c43298402236a11dc519065108e619d838f190e0d1c5ab415d847208ec5e3406f80de072c71080230237046c0ae4337866e37b2132cd2104c9089611d8225180512864e084331149113619e8cf517060d1c673433d867a113224fc1d7093a07221a9c35316ba34c45ab435386a631f41af8c8a86a70d641a98c80893b075c14381da874f34240eb429397b2074c149834881e7115c07983a6820b3a2c0824097856e330c04b445f8412045412443ff857a0aea14ec3ed001e37ea0e2c2b70391057603181c50539035e06b815c86af0d5c43c431986320ffc10e8ca3062e32aa18cc45f06360c6410e8c9e84cb2264132888c834b066c0d281a71495126e552835f13e112561388265111d12462488cc1062e332a238c47103350ee61dc88a280b3016444043f190da10ac47a429b8856271a0e2c1c507e20a6a07fc0ff0a01124e083841a88cb16e4505444d88ca35842264489884e10cc4534481818202ec0ae407381be01ca027cb95062e013a238ca91034629421d7c471091106a61d781a90901124618d8319197911966738d6116e50f561ea86e6877324ac134897686af248c1338916867b0d5c19e834f16dd02de05b83b888bb0c8c4e589c108ca23a2191c45d06451226642831718f912065fb8c37034a31c2238c31b063231e2230c0cb01aa102a22fc319063630721ffcc2718410cee1c7835306762d5219bc3ff066e08d45f144138826095a22dc4e509d21384618445586620ccc2054453813a114630185f50b4502c6058818f01a9113e27e8b92889b0cec5be44498b7a39e221ec11b02ba034c14f4423866635a2008c5cf0845001e0088006845730545fd822b171d10566098415178910ee30d831280b3099c48d4013880a0162003c007002510e64d189a5085207020c0c181085e10944d4443781aa35a2211c5d504ad106616d811d08a9105e2928256882b089c64b44078a3e09f2200c5cd0ba6095a1dcc3b902b9026e13f809b00ed0b66684896a8027004c16c43ff866e2e5a1fdccbb047e2eea1f8c20f04f90fb616a826a85cf187c17343e78c36168a1f2c17501850f8e2a582ae84e708dc60d407380e609ca109ce39042604040b643e1846608dc5fc43d384662fda1e8c11d08a505660a3815901850ef62898e308773034c0854337846608dc6164073847e01ca099c0ad004e04cc041407f80fe0cda041c02701050ed6090815a875f303c63881a3188506a60d381a917d90bd617a8214874f0b6c22a437f913e224443e837f11110e9612b85df05920aea1d1c3a3046608745db43a39786089c64a439989d629f21c7cb5318fa0d0463d405b9552016a1c6c4eb1179055e01881568263059413681308043025429d8020861f02f405c815684ef180c28280f9061d040e081827686ef040c2ba4375820612d218ec10306390dae08183f081eb040c07a43498206398a199c1030acd0cc60818e108653040c45d43138206289217fc10309f50bd6081856881ab040c06a42e382063492152c1030a0d0a360818d4484d7040c14642598206343a066c1030199032e08180ca84af040c306415d820605720d8c1030ace39c20c0c89f084222720b9c173030224ec2148938830310bc49f417390f221ec210887c82b70b542d141578206342a0a4c1030a4609da08cc8fb06d5011602281b31b21043626584c30a1d040e0ad818102920434081817314860f84522840b02ad040e08c810305ea127c250803100c239342008ab3062e344c55a415b8292046424f84a1036200c4726821b061a056a0d8c181021a12840b98411183e28ca0c0c149021a128406f8349183e2914205818108222c5411f8a60830304340a4834907c6055e24f849b13b210cc457410d8b3e04320a8c0450362285a0a4c10305ea0ef436f83d302e50436086814915ba0544565823b14a505460c0815103ae04345298119155a052456e823f1a3e28a20a8c10d02922b74529823f1452046455682871c82132c30281571b8209640678609006201140d982a51b250526086810305ea12840a483ff159e307c18b8ad28293043408c8aad029213b42b2810305ea16142ed8328829313b40868119155a15940c2810305ea17fc0ab81510c0a122464c8e430806096414e858509fe07140074119821a0464112822314e6167c52941198232089c0868a530232037c10382568233081c0868149023228a412bc59f0665046608182f5023201842008a5d06ee086e0038db88233040c17a8489040e08a40308401161a) (ReplayFast.packedGroup 6 0x85c1488b4a818f092c1ea809d065d0146004805f018202ec009804900a2188436989db199a2f646ac80c708720bbc252810d0246160c1fb85991d2a0a6417b8e99052a075a091c135018f017c004805117b2333406086d30c42004c02482cb0b223674252810d0946160c17e8e9502e90146004805f0176004c0918907018e01440b885830afa160421c82ef0b3a166474a8ccd0532057c164828902eb075c26289de82e3014409ac013009204d20afc43903920a240eb41358816101402740f5801236ec1d9405180be048c00480c101760b2c07a80510b06167417e850f1d2a0b0417f8e3905160a4a028c0090026012402f80bb0246030407a8ccd1b3a114402883b28247048c02f8497001202ec0098049199a0ecc21c82ef0b3e04d46dd83851dae0072028c0510709048e00980090092017c13d82cb1b3a167c2058123009d04de60b813709820d0c5b24123849a330c6968123090104ee1378578818710944864013999a004c04bcbd901d9004e522809702e2004a02cc21504220bd474e854b050e0daa009c0c3012e04ec02f80091752004c48381c1098d004e5d480c3012e04ec02f800904f60b1c311807b00b20ec46ac8013008a013474f828c80272ea421589bd183e004c0394059876605d40228059009a0dbc14640c381862ea402f8497012e04ec004838704ba10e42d0815f076212840228059009a0dbc1894175886627020afc335008a270c4d988a50332264a04bc15f0276017c5ec89db0012030405d80970c3615ec2eb85d90b8e05d410a84af054a0ecc6dd82d1071a12ac0e941758b8e15ec157843a82bf276c0af808b1bf610e425283390c360bfa0afc05f02be09ec27584391d6d057e02f82cb0b2213ac76b84a505fa0a34200809d096904ee09d815f02e313b474a82fd00be167c4838171008a0164026849504b105c65ec8171099a0b020afc13b17b2057c039417197b23aac132842082bf05c4267413b97b2276c27584391dae143c16a8453099610bc206844f02aa0dd425f40c383ce2fcc5d2823f18ed026622183d880b301645a9836918fd016602c835b06ba2d7202ccc8f06be2d6a028c1350816134419583d8808b0d341554009948a0114004805f1a7a014416e83e4808b017c00483e501320d2c1ce4009827601240ba805103f20974004825b1a560ee474884df03ae076c12882d9071614b40618aa9008a1b5470d83c502be14e40d482b7088e016429786b884b704ec024800904b6014219cc4eb07ce0a220fcc0090276012402881f916ce096a0fcc00902760124028827b0b42166c16583d303f23a4412d81d700ea0e2c1be425b85ca36b41d341f9801204ec02483b903fd0026028851d09d604ec06382d500920a240048e91163607e44148de5030107e6028813b0012147474884eb018e0b5412d827a801300240fc8a4884b70b2c2758ccd17b23b5c26b850f051a0ce427f825a827705d45fb813b09b213b426944d9846a3232269c8bd075d04ee0ba8bf718e209ec2c8805f1d22167c646813b047e2eaa0baca4502e90b7604c82dc82eb05d402f84d309b2012455486030bea2ffc74a44d997b203b40ba84d9075e22f427681e689b30c6c63544d789d63b5c45e8aa889a7134c1d3805089a733341ce44c398d60fbc5d243e785aa0a141f3442197e62e941138c60873b292402842dd83ae14a400e417585ba017c0ac8e6d1d2205d4522842082eb12cc0ba87490739108602f8e91199a0b74028827b16361644261813b0b3e10e409a84d31b3a36b45548ed708420d4a269c049117a13ac1a944c39a123a7c5248d7906520d4a0fcc0491b5a07e2229c5811d690b7602f82dd058e3a4473681750e9212cc1c84417856a386a1f0c54b06610f4e29084168697027c1f242dd80be2c6c1a5804905b90df602284d2869709ec2c8805f199a3a4409d8b1b0872167c0288a45026a2ea44e083a913850b761728dad0721096e688825a83db2dc41a58cde83cf0f845c58235175906be1e98baa827706bc1be825a812f04ec75a405180be2c6c522805f02b207b40288d3d02ea188c1f28907008a0b7404c859b03ae0ad475384c480a307b44b5805f1d220144024882905ca075c0ed81bd057606040ed8581012e08ec2c8855904b6079c2e781af081908ee177827b08a5079e2c8843b03ce096a04bc37d012d07b602f815909d608ec0f6805f1d22014402488291dae027436a8427086621ec261889c83db13ac0f6405180a20eba11dc90704763ada13bc26b0802018a028c05100be3a4402388bd183e09dc666843909d613b404f8ccf01f211441f284d304f5014602883ae81a3034407640db819e036a269c49f04b5133e24e8216899b127471c4321859616441bb407380e60c82260cc1716c10e7e2c7849a87130e7c1c48936894b10e4144449b894635a4373832e892b126c01d43b983f2075c1c5cdad05b107c628b81f0869b0d343368b5c869b0d141a640c9892a129410080c886531b5449688fd06520e2c493434d869a2d4a02cc0590771086671682188913241c02f443989921304287442d885a07020c0c18108710a6e244829b1151131e02f80a916a231ac01484c7062e31b2263cb5118ea307c04083630c6231ba0c0c3db030205cc1008425884a22dc45c4425884a1512262c257013a0a3a216c42d0862)) (q (ReplayFast.packedGroup 6 0x31dc1f981d8809f27dc1ae8ad880272c6c5228009036a06cc285850d009e060c009851f05aa0a146f140138c420ec40b880bb017e277c009855d1bf5004e004805500a605dc16f80511a12060c310801304fe071c0df82d5019a378a009c0cb00260354105848d0bb61144373809d00e6061c0848235025d01ce0fd807280a3060c31083b5090a0afa027c62116360ec40b880090a1a307c52280bf036a01540d080a903ae074c2ee8a7d059e096c0278051007637ec1968317150e3b4452f40518012014c0da82df163602ec1d88a4503662d2c05f81d70a561434310817103a6177442d85370a360c8402a8c1f14fa0b3c12d804f016e06ac1508459070e05dc12c80510902044415e848d03ce03d406f810b025625fc4ea88ad0676257a085c8990856265205bc38702ee052c0aa810b063a096406a84610dce12e2027c009163602fc0eb850d0c420ec40b881d30bba29f460f8a45036a013c01d8dfb065a0d1c18b8b0e809f002458d80bf03ae188428683b102e2074c2ee85370642146c42d8a7d183e29140da8259009d014623f843700a1013e05d81770012014c05f81d70c420ec40b881d30bba06ac05b82cf05be0154027412b8c26059409585c30c9217ac2a7898e823f13dc0c9404f83a6047c01180cb009d0ace1ee8cc507be3352155c2b905cd0aa627583ec854f13f427842a588aa128a14cc0471b850a56183841c81eb11fc23080f485270e4469441fb9326270c0fd89568477072c11d4199833226c20c9c1df007e064a148c43913b613ac76b84a505aa0dd2145c3cb05d10a0e22d8d4084f70d6c0ec427387460a0a07ac0f508150936126825f10fd09364c188cf08d62602081c3f9020634241264215842a0bd2132c2651c2d09be409886484d32ed44eb42659c5e1112081c1030575096e03b88288237006408d81c884a3226445581a9840a206208cc1a9023223a447f846711ed091e29a83ec847b147414e8a7c846321bc436415f82be2f220a4c4c9029107ce70581f283530d540d4404b871e012a117c183080d01be0c1806e8163007c05842138aca084a079c2db01e5026e02a809a845b091c6fe41498306052203bc14b02a601da0aec1970b2d026604c822d02ba09cc5c8415d846208bc5cc40998132057460a823d171d08b6119822d046a2f52036c3f900d906a675181a8849b102415d424b840a236211dcd97057508960da80088437086c6e1400b801618e20a8cdbb02a107b601f81ec8447048c0e9421787520d0210ac2c90421082e08e813a82a3054418241f9808e0dca0f9c00d145a0baa0f8c047107507b60ef8310827f04fc4cc41e7919a236443388eb067623120e0c829085620c20d8c81d086620ca0d4c9d308d2279a0d2cebd081906062818e1a82eb05d40c0406d866601b206ec5630aca15f406e41519a1233aa02dc32302a2016a09fc13f12b506664b689e8823f047c15d40ff858e0b241f588d701fd06561f88433084e21aa0c0c8ed055223520bac2b3054e26320b9c8d9054e26120b8cea5076d041e657834716bd01b60368441082605c203bc077020d05c61998d6a80b70c8c02d845c82a31174231847911ed049e0a8812682bf2d0c1a38bcc82a308946178223196904ee16d8456819f033c1a4413586160c3426486e2825b0e5c4cc412380ea07c2086c10d02460d741af8cd682472dac1ad8b68821b331c662836116c1040e224848a8187100c061825881eb128c2a581b08193032464a40eb99e6104467f40e98306040c06340d78a46149c12c40d382d63b32064ccd30452303a063c59d0b3209ac1988308818715842e48308818308845f8409987f6301a04bc6e104160f24676835916e5007619e844d003a07b203dc3770511016e09688f280b303ac074886680871904098402f805e267415988d8805f0ab4176401d86ba2582004c0091d0e011c02f80bf005e0074305805b03360b2c30382cd058e010c03d82e500b206941c48b1115ae24641348357060224444928243083e380c55c407b80123a1c023805f017e00bc00e860b00b60b2c1638a9d00b206945488919072609a202ccdf5003b002402f802f061e2914004805f017e2c6c02f807b021a00247438047008620a405e82e3017202fc0178e4717b2276c02c890702da1244216809709da007202cc05f00f604340048e87008e010c41480bd05c602e40178e4717b2167c04b84370dce06040ca81cb1b06016204bc40d0132102a03dc0091d0e011c02f80bf075d00761c1829901920074172813b01ca0ca45e1405980f60cba028c11d08ad007643980c3111607cc450401381a6035a004c097148a004c004805f018200741d88bd90c42014416384891aa2125c02c859f0092013a028c01d0c42017c086843900a23564063830901c6176c0ed40c7818e09ec02f801d021a2f640098de304760e7a063c05f001200745ec8051018202ec0098591059618840868d59018e378c27683090a1e172417f40c7821a01246ce859f0936031c02740c3840226ba00ec0510012017c05d8013003a048c177859d021a167c27689db1ce60a64061401d80be04d47308123199a0bbc21c80f50512007209ac12305de014402f801304f608ec061c37f065d01ee0b980c303ee01ec4b2842912c5048e028805f0026012424b8d9d0301031e0a8824d018e) (q (ReplayFast.packedGroup 6 0x1a7c00d801100123764009801f1132014e12f888c803f10cc00f8013801206cc0da85970036004c14d401f803600440048dd9002604b200dc011003e0024286850b002606d41d9805306de006c53e851d00ae0a7200dc01f003602fc0eb40538036007c05f81d700360024009801f076602fc2868dd900aa014c02d81b710b6039c0e98d4f00ee0ffc240405b80a6006c004801f002202fc286850b036a015c0e982470bb2114202bcdd9041a01fa029c01100123764165807f0026007c1d9860b01ce353c00d80bf029e002401d809b078e0a2c243805b08c9006e004801f017e143428581b50306006c01d8e1d004608bc28f81ab0c160a72011c6270d5a280a00dc183001206cc009801f07661434285805300aa06d4035801b00460b44228402383060ecc2a085f5017e216c06c83b5091d006e004805500a606cc285850d003e004c1d9806b030602fc0da802301d2353c2f4826b013e0364045848b023a3662008c01f017e0024286850b0366014c02a81b500de015c008801b00ca01ae1538cfd0045019600d8183030e08bc2c581ab0af61144135401b807627dc70e834715a9004602b801f017e002402981b5034200440cd803b13ee29445408a9103be0d1c0598ad5007e0a9c5684011803e02fc0eb80110036015c00f806f017e0024286801300aa06d442d8a7d036e039c09b8d4f00ee11b200dc01f00de002428680bf0c0617a40738a7d03ad004602b801f00de00240da850b0a1a02fc6ec80110c0616442cc85e901ce075c00d823c802301940c3810d06de0044031826a80cb09dc1b781d30bba04da02bc01f001206d4285850d017e014c0d080a900ae01941b985e900d6167403981d704ee01ea039c03b13ee29447688a8080d7007c03280810bd2353c02b806f001206cc6dd81b5017e0e1c6ec801300a601540d080a91bf6168c30d806b027e074c16782a100ee120408e848b023209a4039406b97e62d446238bf51855019602b801f001206cc0da80bf034202a4032405780de015c035860b1c3a039a035c0090342021c0da81b30a16143400f805500a602fc037805700d607641ed81830026008c158845105a2158c24782b280d7060c1b180a900762d8401380230a820dbc65f86310106331c31a82850cb601ac0bd40238306039c07480750a5235b40c0850900460b542db820f079d015e0438183003e01bc0048363036a142c28680bf00a602a41b985e90102015c01d8b61197e09ac0138631013e331a02bc0090026068402b81d8810f060c00f806f06c600240da850b0a1a02fc02980a914a22d1c6048029010e0dcc2f4808104d630343188c13013f06ac1174087801206d473b406f803e004c1d94065810e019462b831718a9019603784b709d22d846208cbd18d6019408f408798160c5c604406f98562d445b08b4f16c600b427b81ec80d7139c2748cc8803f00240da81b3003e05640358c1f0a1a142c043806f013e031c24883190aca084c157849c813f00240da801300d6021c60f805507220cdc04f81290631027e19b81290191021e00481b50366007c748816d1bb2021c00d8009036a06cc009806b183e007c04381591cda1434285809f01422d2c1f180a3048e29f40d2809a814701ac00481b50366004c60f801f010e027c2858dd90a1a02845a583e302b239b40e9824714fa026c06d810305250286117858b1bca06aa04fc3a71d2220a44b5829a810f056428585990b3a01bc090814906ee075a037ce9102da376405d401f80d6307c0048dd9036a007c10680cc803f002403c81b50366004c0378599003e063c2ce80bd017201ac60f850d1bb2142c0298055010e031c04f857b001e0abc1e980d703aa176c20c839100b638041eb80eb17c2339c5f2819501ca22ba04fc079031e002402980550b0a0f842b280a1004608ec1c88794810f002403c81b50366004c0378599003e063c2ce80bd017237642858053024216040a4837703aa0aec04385bb0879007e05e80b90012376402980551b663474030815701a2041400f85810806180406580ff07a22bac5638ae7042e0932037c06b0012004c0da8391017a02e403c83371a3e055c0158b2f04522ae2035c0090a1a376428581b300a601546dd809f014601e405e806b0b32035400c801f0162124c6a7801f013e0e0c2b0857b09a2007c142806f0476075206ac0a30012014c04380a31a3a00240c28013036a3b4c13940cd80fe1242065c0791be6063a035c009036a37ec00481b51bb2028c06580cd00aa014c05e806b00461354228808b155203e46a785e90b46186c06a822d0896349a06ac1830836052c14f82bb00c503360c2827f00d7114403540cb8012027c02980a3017a006403c80b100aa143400f80cb155206746a740cb8c060b1424140a3801206d47368e9102b2028c06584510012028c00f8aa91a9e03341e6819c819b143428580f905e635b428e81d68197007c28685990b3a032c07c833107a60bca065c01f01ba0ac2051c009036a376428681b31d2205b405d827f0146056428580cd001206d42858dd90a1a06cc748816d017609fc065800904fe37640eb824f03860aea066c3ed001e1142065c0a302b20a1429b8451048d02ee031899f036e176400dc07f003502de01d81d90055027663581d917e501ce60881d9198901466358bf318e6) (ReplayFast.packedGroup 6 0x5c00d8029174e00cc5e784eb00220a4417e83b7014e36ec01a4033802213cc0198d510755006e522801b179e019400d8bcf1b6a01c4019cbc900522e9c13281ff062a06cc5e58dbb183d006e0148ba70056354400883b703fe006c01a402b80220eea014c4f3179200a45e8835d06860d3c5a18bcd179e02fc0f940298052175c01f8225177608d45c8402989e6008c1cc815e8047004451b401981ca09b45dd401780220b1c1668019002e055440e80330381007e040881f04dd006600c8a91003e167c553401f9496007c11f8a1e803f008c00f8aa680470bec00b401f94961b2403f4019803209746fd40199496005c17d8233143d005e01480230022006400b803b0592181c16681d303b6089470d851f0b720bc4071801e8053008c01483c10aae27ba014c023002e006401d82c9059a27e41a38ae31c36074a00cc0990031008e03c808a8033005c54982c9058e000a00bc029013200a400b818f00f2004401d834703360b2c16682c7004613ac1128019106e090c0278e2715a900660c780790022008c01d834706ba181c00c82f1156e384c00fcde30775006627580191c4e2af200cc4eb0c1617e4165821500320e84713801e804700ec16482cd1d82008a014c017143e00a47098aa7047e292a014ca8f044e292a00bc02b00e627c400b8aa5005200ec1ae834715422a642ee8398805301cc00b8aa5149601b43648a8f05920b1c15d809b043a08942ec8050802f00ec0398a4b09d201b401589f1005205ec32c86cb01be0b2416682c7002e29fc70d8a991bf212f200bc4e9005205ec32d868d02fe0d7c32c86cb0c6a195c3328c2b002e0632039c07300560044364803b05960b34163883701320d7411280888133004416382cd006902260cd865313e501ce044802b00221b2401d819b05960b341638837013e02641af80a1048601cc1148a6b013629ba050c6c91582026c55e409f93e627bc1148a12813302243648099013629ac59d82291579026e16482c71bfd026601d808900da1b2401582e1033605f416482cd058e0a0c15d81d70b7e386c04c8a71149a29bc531855b0a261b6c36083630606307c52f409983b20f6c030408980da1b2401d819b0592182c1668089013200a404d8a6b03c613a432b865b0cca1a4431a809f166a0fd45458e1b163a04cc5108b28813f0b2416385d90575026e01d809900da0d7404d81d9149a167c0cd8a5104860b2c16682c7002220da04dc3e900750266196808b8056063a00bc16306be346473581bb031a0dec23d860f002e33ec6f5401382d6004a044c55d0185021e2ca829481071484734408182c2058c0b2881680fb01f430b861313a901f64cd860f133901de0ed81c503ad019e05f8a36806700cc0f2403f948a2f6c01f831b17c500fe01f8a4517b500fe0088009034206cc0da8b99175a2e7c5e381e30cae197c0058d1700ce2f7401f84f719c201f470781dd0482090c5d0800104320a1c057837880cf00245cc8bad03662e7c0f186570d2200440068a41008e07e40408c1f09fa20ec5ef8363168a019c5078347064e2fa428884eb055214da034c21d000100d670b8e19088900ae01581b51be900ae01a802b0c0e378a015c037005600ec0aa86071b0a106c18d831700d100ae03c8037078200d40158077154e01fe1148a8e80ef01dc01a86010c1617e430382c703a20e9203bc03500ee00dc03c83c1024d01de2fc80350c02178c16682c700fe01dc0cc847d118d01de01b803b00fe0d6c1a782c7059a01b403c802b0bf200d430085e3059601dc23a823111a2232c46f833b120101fe01b803b00da01e41f480b680ef11bc23981d880e7089456d406d8342002201ac2fb007600d418b831b07fa100c0a385f9095e0554303841b00d300446a783bb162100d601a80ef0022002a032c011075500b671c8098804f188c13a8366800b05ac30b81ad0025000e0b982ad05462352000c06500020c6c658400198d201bc61f8c05034601a465b80010cae078c6718ca9006e2d7a000c027195e00146028069196e138c0378c3f0346199432f865519c232b427a8e0706da32a4629802d0a2a39ac0dc8b5f0002000c69c8311086a04d425d840f078632cc21f8cb507d209ea013c02716be30140378c3f00da078c039406d804e2d7c002806f187e30140d186570cbe338465680bf03e1009e0348cb7180a01bc61f81a3004e338c32b865b0d2218d45104005980a01a465b84e300de30fc0d1806d16be0014671865b0cb218d43658077195e0ef4041407780de30fc0ef8c531c0e32b45228317195101b60378c3f03be314c0ee8c0500d232dc27180371952078c32c86cb017e072c0918caf1a360d140fe83bb1c2e072c6a84069980a01bc61f80771952078c32b865f0cca01b40d181cf18a6077c6708069195a0204657407781ee01b603f806d16be01bc083835d196a147414485dd044501b6036807700ff13cc654407780de30fc60281e30cb60c5c31a8cad010201da036c06f187e30140d18ac3015213cc65481d907d20c5c1f783df196a32b45dc8cb303f20eec253806c80ef2d7c6028caf020e020a039c037195101be0d9800880d710fc2844065948a32a202dc2050112062a02bcbc11926089c60640558952103200fc4051bce371200dc1b31b75004e100827105ad004600480550a1a)))) (q (q (ReplayFast.packedGroup 6 0x96017859f18e200bc17c802517ee08746338c990d3a353c1d7402f97ee3234013c225046a31c2012c03900220a641d740218ba2172c01784eb0bba018c2eb84510075007e027857b0355006e11a80688027004c5228bbc8027004c00d8bc48027004c5a0801f00ce2f0a009c35f0025007e18d8bbd003e00dc5a0401f80362e945e283590005006e2798bbd00362f0c00f804303f200b42b0804e803f0c5c5df401b86362ef2009c00317490016002843310cd0016474886711d6006c00f8013104223ac46c861704e205ac001816f000a008446281891b762382009c01b11b2185c43380130d061b1423880c511c1007e00888bf11d623a44108867004a007c218842b11c636c4472401f804a219c1d6801b11b205ac30b86210ec6000c12e80d31c6a24a434088e1027a024c32088c5086210ac087854911c6239406f86d30b02286c2c7814300aa007c04384ef0501009643383ad003623640b587610eca000c476802704ba034c02e805b0d0204f404780910c82043c01280e10c5218cc042402791da219c1d6801b11b218840018027118a0164466826700ba10c4215808d11c623940c8832480b3341c21588e4804f006c31e88d8803705e400d88ed0da6238c2188866803735441508e89117e183c00182b511aa373425985a908b20e1c00d8d5d0ae615dc01388e3119a11fc130820911ce348c33a86770cde1b1443380fb0bda155200dce89117e12cc1c382b511aa16a4312860f00061bb437286eb0c7619cc3628d2f0aaa231429c853b11c204e473e886700362082022c04501060d4a020c0410709015e261809c809f013c2ec805700c60aba027c1b7097e013a02bc5c70059013e15784ed04fa146c01640498c420c92021c01107760e340da85e91bc5003e2288519001e216a01ec22b007a00fc1138000807b08a41a84017802e0a9201dc017048d00ce00b84228063005c06b402f802e0bfa016c01704b1007e00b8256803705a405a4003844a0044001401984da0e02001c003095a00cc34d82df007a006445588ad112a219c29888a88033000c16f8019086623a200cc003095a00cc34d803d05be0124078801912fa25bc4bd853112fd006600184ad00661a6c01e817505be012407880fb086626240728263041202ac5558dc1144d001e41d81d28007094401980070bfa152400c8059003606f400f806d01ca00bc001883f12e2264416180fb09320254087864f0c7e044408b86a1053e265c1cd84050075000e017800300da007c00c8059054209441028ead00e600b2017c00300360adc03e806d00320164128899b12fa3a4c07d802d80861a0200dc049036600cc00d8007003215242fa86030006005c01981e9014a05141db883b1b86075c027807b0962215200dc007006605442a48003039a072c60f801900b200cc003854900160edc10880ed009e105402b805106ca213c0568b62803300cc00385f50c0601240cb8d5504aa39bc0de81011c72168a003c017009200cc00381971aaa369c0f781bd02a6094c0058348800f001c02c80030542094403682bb01ca006400d820512fa262c07d8115041202ac12485e71d25006e00b80e512e2261407d82090156289c555861b019d0066036801f00b2000c1508251109e20fc0398839107a117c7564007806606f40f581b30091000e128803300da039400c8007003600bc12280028037370c00d4019809200cc3018019032e355412a8e6f00f206f4080803100590066019854904a201b4072807102d2016400c899112e2126404a82c301f6193c08a8117130a34144cb401980b2094403680e500e200cc10282ad12fa006456480fb10c602ac35a898a80f3065c6aa81bf020901c641f8071055a2082038c251107e09b40b5884f0c2e0b4c340864100e22082039c049006603ec07e883902ba2122038c0190262034407d80fd10721a74424406d91d6092c4104059888e0e0413681a880a30eb41c98846809f0cdc53b8272809300440ff801100a20124428893304062752024c01100a200cc027869b007a080c475898b1c3e0122028c01103fe00cc256859f00a2151c76a85e080a3005c15c81e1095a0a341558297033e382c328404f904e00cc0ff89310d3621d445f891d0a6224bc16f82751b9a244c22c89aa8093012422c84771b9a2742024c8ab01ca3ae46e4804912f900f64288819104220f470f80e5007a3ae46e488390093081c092403d88b211dc6e6884c806700cc024804f109e07d4498805113aa3a244e888eb02c611dc69980a704f222ac0a182b501ca262c6e489ab040e00f44be4051809e012442781f5126215ac019404f809200cc027882f04062424028856b12bd01460278049105e080c4848033118a01444a482b5014d01462988e8912b5013e024803303fa07dc4138821009e0a8415a82b9107a214413c860f022a16a416f884d02ce191423b854d0b86039440c404f809207f40fb8827014e00ca024c0091bb200ca01dc31f022500d60728059114900ce0088034805305341b8813a8037006c5228bc8803701bc5d3801b036a0124014401b803600a618b8bca80372e745d38bbb034e2e440f186570cbe00a402484fd0a1a02bc5d3801100362f4c0ea81db049e0efc0198529179a0d1401a403380c609f40e485b7023500a65ce81dd1b76338460f8bca8037) (ReplayFast.packedGroup 4 0x6d400384eb09f2003a003c009003e00ec0da84eb0022003400385350c3a056a003c009003e00ec0da82df0366001c2758a4500220a2425f8a7d0096378c02485e9002e05141c283b7003608e40178024803720c4215881c802f378c2f480490c42362c46083b7004e0e14006800b1b86005c24680330051001e0e780111c16001a004c023006a00ac008800d148a00240d981b50a1a142c00d896b012e00740eb82d900ea06042948d6d0a1201ac6dd804d093a076c03b803902420cfa00eca4512d600440578d170a2e105c0eb401b8012142c286802b00ca06d401a8011001a291400f801b0c4602bc699803d0bba122c0a08a7d03560c9407983368037006c00481b503660074025802105110076008802b00ca06c4012401b8012007c286802b036a00d4008800d148a006c00e861b0a3a056a01ec4ad003500ee112803a806b00441d58034807710e41448ed5003e186c2c685a28073162c2b8403785b200ba009c2d903ad000601e8001046a088411b8b8c800300fc000821f007900160028061002500d6001802b0049004e01a8012800f0744003401b812e29f400e4019870200640294015802a006c0608bf8805b1884286802d02b500be02889bb072a213a013c047008100960128027035e31c2013c0270b3e3232013c02717ed)) (q (ReplayFast.packedGroup 2 0xb7c0d08d170c0613e4291849f043609540028003008a006402b400380060de45b3400580de0894301825500120b7c0038a4500220dbc002800306f2061a002c06f044a180c12a84f900120b7c0088007001a2914022801500320484002400f83ae0edc00780130005003e1db80370049001e008800d0076) (q (ReplayFast.packedGroup 1 0x3c6dd80030022017c0eb82251a2e002c006821b000a134401884cf000100160eb81db051e00b2001c0070022017c0378a45001e36ec0eb8009044a) (ReplayFast.packedGroup 0 0x23000e00240088a4500de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18412 : (runProg 6 (evenMask 217) (s18412,get4 s18412 0) p18412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18412 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4682 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,Z6069,Z1200,Z1200⟩,⟨Z2180,(R Z7220 u82 82),Z2180,Z2180⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z268 u22 22),(R Z4936 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1465,Z6302,Z1465,Z1465⟩,⟨Z2377,(R Z7529 u88 88),Z2377,Z2377⟩,Z3616⟩,⟨⟨(R u79 Z550 79),(R (R Z5191 u78 78) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1770 36),Z6556,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),Z7828,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3992⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5643,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2027,Z7015,Z2027,Z2027⟩,(R u124 Z3003 124),Z4250⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4759 u78 78) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1292 26),Z6118,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2243 44),(R Z7250 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5009 u76 76) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,(R Z6386 u88 88),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7589,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3680⟩,⟨⟨(R u79 Z659 79),Z5260,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1873,Z6616,Z1873,Z1873⟩,(R u113 Z2738 113),Z4032⟩,⟨⟨Z970,(R Z5729 u120 120),Z970,Z970⟩,⟨(R u36 Z2043 36),Z7081,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u124 (R u116 Z3115 116) 124),Z4438⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4853,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1341,Z6166,Z1341,Z1341⟩,⟨Z2327,Z7333,Z2327,Z2327⟩,Z3434⟩,⟨⟨(R u68 Z397 68),(R (R Z5070 u78 78) u120 120),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6442,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z7645,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3765⟩,⟨⟨(R u79 Z742 79),(R Z5307 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1928,Z6889,Z1928,Z1928⟩,(R u127 Z2846 127),(R Z4092 u76 76)⟩,⟨⟨(R u86 Z1053 86),(R Z5798 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2108,Z7110,Z2108,Z2108⟩,Z3200,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R Z4895 u120 120),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u26 Z1396 26),(R Z6200 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2352,(R Z7489 u88 88),Z2352,Z2352⟩,Z3500⟩,⟨⟨(R u26 Z462 26),(R (R Z5157 u78 78) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z7744,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3866⟩,⟨⟨(R u15 Z759 15),(R Z5485 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,Z6972,Z1944,Z1944⟩,(R u113 Z2943 113),(R (R Z4153 u78 78) u102 102)⟩,⟨⟨Z1132,(R Z5854 u120 120),Z1132,Z1132⟩,⟨(R u44 Z2139 44),Z7154,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3225,(R Z4608 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1236 26),Z6076,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2184 u108 108),(R Z7228 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u86 Z285 86),(R Z4962 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1479,Z6320,Z1479,Z1479⟩,⟨(R Z2397 u78 78),(R Z7544 u88 88),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),(R Z5213 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1809,Z6566,Z1809,Z1809⟩,(R u113 Z2636 113),Z4004⟩,⟨⟨Z917,(R Z5676 u102 102),Z917,Z917⟩,⟨(R u36 Z2031 36),Z7036,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u63 Z3037 63),Z4328⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4781 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1297 26),Z6124,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2249 44),(R Z7264 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3321⟩,⟨⟨Z353,(R (R Z5025 u76 76) u102 102),Z353,Z353⟩,⟨(R u26 Z1507 26),Z6402,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2495,Z7596,Z2495,Z2495⟩,Z3697⟩,⟨⟨Z693,(R Z5265 u120 120),Z693,Z693⟩,⟨Z1897,Z6638,Z1897,Z1897⟩,(R u113 Z2745 113),(R Z4040 u120 120)⟩,⟨⟨Z981,Z5739,Z981,Z981⟩,⟨(R u36 Z2047 36),(R Z7085 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3128 63),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4870 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,(R Z6174 u82 82),Z1364,Z1364⟩,⟨Z2338,(R Z7400 u88 88),Z2338,Z2338⟩,Z3455⟩,⟨⟨(R u1 Z415 1),(R (R Z5099 u78 78) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6451,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z7651,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3810⟩,⟨⟨(R u79 Z746 79),(R Z5445 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R Z6907 u82 82),Z1932,Z1932⟩,(R u127 Z2852 127),(R Z4100 u76 76)⟩,⟨⟨Z1075,(R Z5806 u102 102),Z1075,Z1075⟩,⟨Z2121,Z7118,Z2121,Z2121⟩,Z3209,Z4532⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4914 u76 76) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1402,(R Z6212 u82 82),Z1402,Z1402⟩,⟨Z2357,(R Z7500 u88 88),Z2357,Z2357⟩,Z3524⟩,⟨⟨(R u26 Z475 26),(R (R Z5161 u78 78) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6512,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z7752,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3875⟩,⟨⟨(R u15 Z763 15),(R Z5496 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,Z6978,Z2001,Z2001⟩,(R u113 Z2953 113),(R Z4158 u78 78)⟩,⟨⟨(R Z1176 u88 88),(R Z5870 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2147 44),Z7172,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3237 63),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4712 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1282 u90 90),Z6096,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2191 44),(R Z7234 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z305 15),(R Z4987 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1490,(R Z6354 u88 88),Z1490,Z1490⟩,⟨Z2401,Z7568,Z2401,Z2401⟩,Z3642⟩,⟨⟨Z618,Z5236,Z618,Z618⟩,⟨(R Z1815 u100 100),Z6574,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2700,(R Z4016 u102 102)⟩,⟨⟨Z939,(R Z5717 u102 102),Z939,Z939⟩,⟨(R u36 Z2035 36),(R Z7042 u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 (R u124 Z3051 124) 127),Z4354⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4807,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u26 Z1301 26),Z6132,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7292 u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3372⟩,⟨⟨(R Z376 u4 4),(R Z5038 u76 76),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1516,Z6410,Z1516,Z1516⟩,⟨Z2504,Z7617,Z2504,Z2504⟩,Z3739⟩,⟨⟨Z697,(R (R Z5282 u102 102) u120 120),Z697,Z697⟩,⟨(R Z1918 u102 102),Z6660,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2776 u22 22),(R Z4064 u76 76)⟩,⟨⟨(R u116 Z1005 116),Z5749,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2065,Z7096,Z2065,Z2065⟩,(R u127 Z3153 127),(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4875 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1387,(R Z6186 u82 82),Z1387,Z1387⟩,⟨Z2343,Z7413,Z2343,Z2343⟩,Z3463⟩,⟨⟨(R u65 Z441 65),(R Z5126 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1623,Z6458,Z1623,Z1623⟩,⟨(R u113 Z2534 113),Z7671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3829⟩,⟨⟨(R u79 Z750 79),Z5458,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1936,(R Z6947 u88 88),Z1936,Z1936⟩,(R Z2881 u52 52),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R u86 Z1122 86),(R (R Z5811 u102 102) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2130,Z7124,Z2130,Z2130⟩,Z3217,(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4922 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1411,(R Z6230 u82 82),Z1411,Z1411⟩,⟨Z2361,(R Z7505 u88 88),Z2361,Z2361⟩,Z3578⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5173 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1712,Z6535,Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z7774,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3881⟩,⟨⟨(R u15 Z767 15),(R Z5599 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2007,Z6994,Z2007,Z2007⟩,Z2961,(R (R Z4178 u78 78) u120 120)⟩,⟨⟨Z1181,(R Z6046 u88 88),Z1181,Z1181⟩,⟨(R u44 Z2152 44),(R (R Z7202 u82 82) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3248 127),(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4742 u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,(R Z6104 u82 82),Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R Z7244 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5003 u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1495,(R Z6370 u88 88),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7581,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3652⟩,⟨⟨(R u15 Z634 15),(R Z5244 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6604,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u113 Z2727 113),Z4024⟩,⟨⟨Z950,(R Z5721 u102 102),Z950,Z950⟩,⟨Z2039,(R Z7052 u82 82),Z2039,Z2039⟩,(R u124 (R u116 Z3099 116) 124),Z4424⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4829 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1305 26),Z6147,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2303,Z7320,Z2303,Z2303⟩,Z3395⟩,⟨⟨(R u68 Z380 68),(R (R Z5051 u76 76) u120 120),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u86 Z1541 86),Z6422,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2514 49),Z7636,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3761⟩,⟨⟨(R u15 Z732 15),Z5292,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6696,Z1923,Z1923⟩,Z2806,(R Z4078 u76 76)⟩,⟨⟨(R Z1046 u22 22),(R Z5792 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7106,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u127 Z3164 127),Z4492⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z4884,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1392,(R Z6194 u82 82),Z1392,Z1392⟩,⟨Z2348,Z7433,Z2348,Z2348⟩,Z3491⟩,⟨⟨(R u65 Z450 65),(R (R Z5139 u78 78) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1654 u88 88),Z6478,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2538 113),Z7695,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3847⟩,⟨⟨(R u79 Z754 79),(R Z5476 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1940,(R Z6953 u88 88),Z1940,Z1940⟩,(R u49 Z2920 49),(R Z4138 u78 78)⟩,⟨⟨(R (R u86 Z1126 86) u88 88),Z5839,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2135,Z7131,Z2135,Z2135⟩,Z3221,(R Z4594 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z4930 u76 76),Z247,Z247⟩,⟨(R u124 Z1438 124),Z6255,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2366,(R Z7522 u88 88),Z2366,Z2366⟩,Z3595⟩,⟨⟨Z512,(R (R Z5184 u78 78) u120 120),Z512,Z512⟩,⟨(R (R Z1761 u100 100) u102 102),Z6542,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7806,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u79 Z794 79),(R Z5618 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2019,Z7002,Z2019,Z2019⟩,(R Z2986 u60 60),Z4210⟩,⟨⟨Z1190,Z6058,Z1190,Z1190⟩,⟨Z2169,(R (R Z7214 u82 82) u88 88),Z2169,Z2169⟩,(R u127 Z3252 127),Z4658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4684 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1201,Z6070,Z1201,Z1201⟩,⟨Z2181,(R Z7223 u82 82),Z2181,Z2181⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z270 u22 22),(R Z4955 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1470,Z6310,Z1470,Z1470⟩,⟨Z2380,(R Z7530 u88 88),Z2380,Z2380⟩,Z3617⟩,⟨⟨(R u79 Z551 79),Z5209,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1771 36),Z6562,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u113 Z2633 113),Z3998⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5649,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2028,Z7018,Z2028,Z2028⟩,(R u124 Z3005 124),Z4318⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1293 26),Z6120,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7255 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u79 Z341 79),(R Z5011 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1501 26),(R Z6388 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2454,Z7590,Z2454,Z2454⟩,Z3684⟩,⟨⟨(R u79 Z660 79),Z5261,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1879,Z6622,Z1879,Z1879⟩,(R u113 Z2739 113),Z4034⟩,⟨⟨Z971,Z5732,Z971,Z971⟩,⟨Z2044,(R Z7082 u88 88),Z2044,Z2044⟩,(R u124 (R Z3120 u108 108) 124),Z4440⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4855,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1343,Z6168,Z1343,Z1343⟩,⟨Z2328,Z7336,Z2328,Z2328⟩,Z3451⟩,⟨⟨(R Z403 u88 88),(R Z5091 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6446,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z7646,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3771⟩,⟨⟨(R u79 Z743 79),Z5432,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,Z6890,Z1929,Z1929⟩,(R u127 Z2847 127),(R Z4095 u76 76)⟩,⟨⟨(R u86 Z1057 86),(R (R Z5799 u102 102) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,Z7111,Z2109,Z2109⟩,Z3201,(R Z4520 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4898 u120 120),Z194,Z194⟩,⟨(R u26 Z1397 26),(R Z6202 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2353,(R Z7490 u88 88),Z2353,Z2353⟩,Z3510⟩,⟨⟨(R u26 Z465 26),(R (R Z5158 u78 78) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6502,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z7746,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3868⟩,⟨⟨(R u15 Z760 15),Z5488,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z6973,Z1977,Z1977⟩,(R u113 Z2946 113),(R (R Z4154 u78 78) u102 102)⟩,⟨⟨Z1141,(R Z5857 u120 120),Z1141,Z1141⟩,⟨(R u44 Z2140 44),Z7157,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3226,(R (R Z4610 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4698 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1238 26),Z6086,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2186 u108 108),(R Z7229 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4963 u76 76) u120 120),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1480,Z6334,Z1480,Z1480⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z7550 u88 88),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3635⟩,⟨⟨(R Z562 u76 76),Z5215,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1812 u100 100),Z6567,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u124 (R u116 Z2682 116) 124),Z4006⟩,⟨⟨Z922,(R (R Z5677 u102 102) u120 120),Z922,Z922⟩,⟨Z2032,(R (R Z7039 u82 82) u88 88),Z2032,Z2032⟩,(R u127 (R u124 Z3045 124) 127),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1298 26),Z6128,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7270 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3324⟩,⟨⟨Z356,(R (R (R Z5026 u76 76) u102 102) u120 120),Z356,Z356⟩,⟨Z1510,Z6403,Z1510,Z1510⟩,⟨(R Z2501 u108 108),Z7598,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3703⟩,⟨⟨Z694,Z5267,Z694,Z694⟩,⟨Z1911,Z6640,Z1911,Z1911⟩,Z2753,Z4048⟩,⟨⟨(R Z992 u52 52),(R Z5740 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u36 Z2048 36),(R Z7088 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 Z3140 63),Z4468⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4871 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z6178 u82 82) u88 88),Z1369,Z1369⟩,⟨Z2339,(R Z7404 u88 88),Z2339,Z2339⟩,Z3456⟩,⟨⟨(R u65 Z434 65),(R Z5101 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6452,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z7653,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3813⟩,⟨⟨(R u79 Z747 79),(R Z5455 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R Z6909 u82 82),Z1933,Z1933⟩,(R Z2855 u120 120),(R Z4104 u76 76)⟩,⟨⟨(R u86 Z1110 86),(R Z5807 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2122,Z7119,Z2122,Z2122⟩,Z3211,Z4536⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4915 u76 76) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1405 26),(R Z6218 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2358,(R Z7502 u88 88),Z2358,Z2358⟩,Z3525⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5162 u78 78) u102 102) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7758,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3877⟩,⟨⟨(R u15 Z764 15),(R Z5503 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2002,Z6980,Z2002,Z2002⟩,(R u113 Z2955 113),(R Z4168 u78 78)⟩,⟨⟨(R Z1177 u88 88),Z5915,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2148 44),(R Z7176 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3238 63),Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u76 76) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1283 u90 90),Z6098,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,(R Z7236 u82 82),Z2229,Z2229⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z4988 u76 76) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,(R Z6358 u88 88),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7570,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3647⟩,⟨⟨(R u15 Z619 15),(R Z5238 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1817,Z6588,Z1817,Z1817⟩,(R u49 Z2706 49),Z4018⟩,⟨⟨Z940,(R Z5718 u102 102),Z940,Z940⟩,⟨(R u36 Z2036 36),(R Z7043 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3056 127),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4809,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u26 Z1302 26),Z6136,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7308 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3375⟩,⟨⟨Z377,(R (R Z5039 u76 76) u120 120),Z377,Z377⟩,⟨(R u26 Z1519 26),Z6412,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2505 u108 108),Z7622,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3756⟩,⟨⟨(R u15 Z726 15),(R Z5284 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),Z6672,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2778 u22 22),(R Z4070 u76 76)⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R Z5789 u102 102),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z7097,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R u127 Z3154 127),(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4877,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1388,(R Z6188 u82 82),Z1388,Z1388⟩,⟨Z2344,Z7422,Z2344,Z2344⟩,Z3465⟩,⟨⟨(R u65 Z446 65),(R Z5127 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,Z6460,Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z7672,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3830⟩,⟨⟨(R u79 Z751 79),Z5460,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1937,(R Z6949 u88 88),Z1937,Z1937⟩,Z2883,(R Z4120 u76 76)⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5813 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2131,Z7126,Z2131,Z2131⟩,Z3218,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4926 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1425,(R Z6232 u82 82),Z1425,Z1425⟩,⟨Z2362,(R Z7508 u88 88),Z2362,Z2362⟩,Z3589⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5174 u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u36 Z1723 36),Z6538,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2573 113),Z7778,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3885⟩,⟨⟨(R u15 Z768 15),Z5601,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2009,Z6997,Z2009,Z2009⟩,Z2965,(R Z4188 u78 78)⟩,⟨⟨Z1187,Z6050,Z1187,Z1187⟩,⟨Z2153,(R (R Z7203 u82 82) u88 88),Z2153,Z2153⟩,(R u127 Z3249 127),(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4744 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1289 26),Z6106,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2238 u108 108),(R Z7247 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z331 79),(R Z5005 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1496,(R Z6372 u88 88),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7584,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3656⟩,⟨⟨(R u79 Z656 79),Z5246,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6607,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u113 Z2731 113),Z4026⟩,⟨⟨Z965,(R (R Z5722 u102 102) u120 120),Z965,Z965⟩,⟨Z2040,Z7055,Z2040,Z2040⟩,(R u124 (R u116 Z3106 116) 124),Z4426⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4835 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1306 26),Z6148,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2304,Z7321,Z2304,Z2304⟩,Z3397⟩,⟨⟨(R u68 Z386 68),(R Z5058 u78 78),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1549 u78 78) u90 90),Z6428,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2515 49),Z7642,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3762⟩,⟨⟨(R u15 Z734 15),Z5294,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1925,Z6698,Z1925,Z1925⟩,(R u63 Z2814 63),(R Z4080 u76 76)⟩,⟨⟨(R Z1048 u22 22),(R (R Z5793 u102 102) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7107,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u127 Z3165 127),Z4498⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z4891 u120 120),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1393,(R Z6195 u82 82),Z1393,Z1393⟩,⟨Z2349,Z7434,Z2349,Z2349⟩,Z3495⟩,⟨⟨(R u65 Z452 65),(R Z5144 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1655,Z6490,Z1655,Z1655⟩,⟨(R u113 Z2540 113),Z7703,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3848⟩,⟨⟨(R u79 Z755 79),(R Z5477 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1941,(R Z6955 u88 88),Z1941,Z1941⟩,(R u49 Z2921 49),(R Z4142 u78 78)⟩,⟨⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5840 u120 120),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2136,Z7136,Z2136,Z2136⟩,Z3222,(R Z4596 u102 102)⟩⟩,⟨⟨⟨Z249,(R Z4931 u76 76),Z249,Z249⟩,⟨(R (R Z1441 u76 76) u90 90),Z6280,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,(R Z7523 u88 88),Z2367,Z2367⟩,Z3613⟩,⟨⟨(R u15 Z518 15),(R Z5186 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1762 u100 100),Z6544,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7813,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,(R Z3980 u78 78)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,Z7009,Z2022,Z2022⟩,(R u124 Z2992 124),(R Z4218 u102 102)⟩,⟨⟨Z1191,Z6062,Z1191,Z1191⟩,⟨Z2171,(R Z7215 u82 82),Z2171,Z2171⟩,(R u127 Z3253 127),(R Z4662 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,Z6071,Z1202,Z1202⟩,⟨Z2182,(R Z7226 u82 82),Z2182,Z2182⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z272 u22 22),(R Z4959 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1471,Z6311,Z1471,Z1471⟩,⟨Z2386,(R Z7532 u88 88),Z2386,Z2386⟩,Z3618⟩,⟨⟨(R u79 Z555 79),Z5210,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,Z6563,Z1791,Z1791⟩,(R u113 Z2634 113),Z4000⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5654 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,Z7020,Z2029,Z2029⟩,(R Z3016 u90 90),Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1295 26),Z6122,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2246 44),(R Z7256 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5022 u76 76) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1503,(R Z6394 u88 88),Z1503,Z1503⟩,⟨Z2478,Z7591,Z2478,Z2478⟩,Z3686⟩,⟨⟨(R Z669 u78 78),Z5262,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1880,Z6624,Z1880,Z1880⟩,(R u113 Z2743 113),Z4036⟩,⟨⟨Z972,Z5734,Z972,Z972⟩,⟨Z2045,(R Z7083 u88 88),Z2045,Z2045⟩,Z3124,Z4448⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4856 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1355,(R Z6170 u82 82),Z1355,Z1355⟩,⟨Z2329,Z7342,Z2329,Z2329⟩,Z3452⟩,⟨⟨Z406,(R (R Z5093 u78 78) u102 102),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6448,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z7648,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3773⟩,⟨⟨(R u79 Z744 79),Z5436,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,Z6900,Z1930,Z1930⟩,(R u127 Z2849 127),(R Z4096 u76 76)⟩,⟨⟨(R u86 Z1058 86),(R Z5802 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2110,Z7116,Z2110,Z2110⟩,Z3203,Z4524⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4910 u76 76) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R Z6204 u82 82),Z1399,Z1399⟩,⟨Z2355,(R Z7491 u88 88),Z2355,Z2355⟩,Z3517⟩,⟨⟨(R u26 Z471 26),(R (R Z5159 u78 78) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6504,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z7747,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3873⟩,⟨⟨(R u15 Z761 15),Z5490,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,Z6974,Z1978,Z1978⟩,(R u113 Z2947 113),(R (R Z4155 u78 78) u102 102)⟩,⟨⟨Z1153,(R Z5863 u120 120),Z1153,Z1153⟩,⟨Z2144,Z7159,Z2144,Z2144⟩,Z3227,(R (R Z4612 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4700 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1239 26),Z6088,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2188 u108 108),(R Z7230 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z300,(R (R Z4982 u76 76) u102 102),Z300,Z300⟩,⟨Z1481,Z6348,Z1481,Z1481⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z7551 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,Z3639⟩,⟨⟨(R u44 Z581 44),Z5218,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1813 u100 100),Z6568,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u124 (R u116 Z2688 116) 124),Z4008⟩,⟨⟨Z925,(R Z5679 u102 102),Z925,Z925⟩,⟨Z2033,(R Z7040 u82 82),Z2033,Z2033⟩,(R u127 (R u124 Z3049 124) 127),Z4348⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4802,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1299 26),Z6130,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7277 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3325⟩,⟨⟨Z369,(R (R Z5028 u76 76) u102 102),Z369,Z369⟩,⟨(R u26 Z1512 26),Z6404,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2502 u108 108),Z7604,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3704⟩,⟨⟨Z695,(R Z5277 u102 102),Z695,Z695⟩,⟨Z1912,Z6648,Z1912,Z1912⟩,Z2755,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R (R Z995 u4 4) u52 52),Z5743,(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R u36 Z2049 36),(R Z7094 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u127 Z3151 127),Z4470⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4872 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z6182 u82 82),Z1370,Z1370⟩,⟨Z2340,Z7411,Z2340,Z2340⟩,Z3458⟩,⟨⟨(R u65 Z437 65),(R (R Z5118 u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6454,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z7663,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3816⟩,⟨⟨(R u79 Z748 79),Z5456,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R Z6915 u82 82),Z1934,Z1934⟩,Z2875,(R Z4108 u76 76)⟩,⟨⟨(R u86 Z1111 86),(R (R Z5808 u102 102) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2125,Z7120,Z2125,Z2125⟩,Z3212,Z4538⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4917 u76 76) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1406 26),(R Z6220 u82 82),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2359,(R Z7503 u88 88),Z2359,Z2359⟩,Z3536⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5164 u78 78) u102 102),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7764,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3878⟩,⟨⟨(R u15 Z765 15),Z5505,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2004,Z6985,Z2004,Z2004⟩,(R u113 Z2956 113),(R Z4174 u78 78)⟩,⟨⟨(R Z1179 u88 88),Z6030,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2150 44),(R Z7181 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3241 63),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4736 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1285 u90 90),Z6100,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2230,(R Z7237 u82 82),Z2230,Z2230⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4993 u76 76) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1493,(R Z6362 u88 88),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7571,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3649⟩,⟨⟨(R u15 Z621 15),Z5239,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1819 36),Z6600,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u49 Z2707 49),Z4020⟩,⟨⟨Z941,(R Z5719 u102 102),Z941,Z941⟩,⟨(R u36 Z2037 36),(R Z7044 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u127 Z3061 127),(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4810 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1303 26),Z6139,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2295,(R Z7309 u88 88),Z2295,Z2295⟩,Z3378⟩,⟨⟨(R Z378 u4 4),(R Z5041 u76 76),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u86 Z1528 86),Z6416,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2509 49),Z7629,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3758⟩,⟨⟨(R u15 Z728 15),Z5288,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u102 102),Z6694,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u86 Z2788 86),(R Z4072 u76 76)⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R Z5790 u102 102),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7098,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3162 127),Z4482⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4879,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1389,(R Z6190 u82 82),Z1389,Z1389⟩,⟨Z2345,Z7424,Z2345,Z2345⟩,Z3467⟩,⟨⟨(R u65 Z447 65),(R (R Z5129 u78 78) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1630,Z6462,Z1630,Z1630⟩,⟨(R u113 Z2536 113),Z7674,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3831⟩,⟨⟨(R u79 Z752 79),(R Z5461 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1938,(R Z6951 u88 88),Z1938,Z1938⟩,(R Z2884 u52 52),(R Z4122 u78 78)⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5815 u102 102) u120 120),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2133,Z7127,Z2133,Z2133⟩,Z3219,Z4552⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4928 u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1427 124),Z6242,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2363,(R Z7510 u88 88),Z2363,Z2363⟩,Z3593⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5179 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1737,Z6539,Z1737,Z1737⟩,⟨(R u113 Z2575 113),Z7799,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3915⟩,⟨⟨(R u79 Z792 79),(R Z5605 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,Z6999,Z2015,Z2015⟩,(R u26 Z2972 26),Z4194⟩,⟨⟨Z1188,Z6052,Z1188,Z1188⟩,⟨Z2156,(R (R Z7205 u82 82) u88 88),Z2156,Z2156⟩,(R u127 Z3250 127),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4748 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1290 26),Z6108,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2240 u108 108),(R Z7248 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z334 79),(R Z5006 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1497,(R Z6374 u88 88),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7587,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R Z5249 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u36 (R Z1841 u4 4) 36) u52 52),Z6614,(R (R u36 (R Z1841 u4 4) 36) u52 52),(R (R u36 (R Z1841 u4 4) 36) u52 52)⟩,(R u113 Z2732 113),Z4028⟩,⟨⟨Z966,(R Z5724 u102 102),Z966,Z966⟩,⟨(R u36 Z2041 36),Z7057,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u124 (R u116 Z3108 116) 124),(R Z4434 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4840 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1307 26),Z6155,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2319,Z7322,Z2319,Z2319⟩,Z3399⟩,⟨⟨(R u68 Z390 68),(R Z5062 u78 78),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1553,Z6434,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z7643,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩,⟨⟨(R u15 Z735 15),(R Z5295 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1926,Z6700,Z1926,Z1926⟩,(R u63 Z2815 63),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u86 Z1051 86),(R Z5796 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,Z7108,Z2083,Z2083⟩,(R u127 Z3166 127),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4893,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1394,(R Z6196 u82 82),Z1394,Z1394⟩,⟨Z2350,Z7440,Z2350,Z2350⟩,Z3496⟩,⟨⟨Z455,(R (R Z5145 u78 78) u120 120),Z455,Z455⟩,⟨(R Z1656 u88 88),Z6492,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,Z7729,Z2541,Z2541⟩,Z3854⟩,⟨⟨(R u79 Z757 79),(R (R Z5478 u102 102) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R Z6957 u88 88),Z1942,Z1942⟩,(R u49 Z2932 49),(R Z4146 u78 78)⟩,⟨⟨Z1129,Z5843,Z1129,Z1129⟩,⟨(R u44 Z2137 44),Z7144,(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3223,(R Z4600 u102 102)⟩⟩,⟨⟨⟨Z258,(R Z4933 u76 76),Z258,Z258⟩,⟨Z1452,Z6290,Z1452,Z1452⟩,⟨Z2368,(R Z7524 u88 88),Z2368,Z2368⟩,Z3614⟩,⟨⟨(R u15 Z519 15),(R (R Z5187 u78 78) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1763 u102 102),Z6547,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7817,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3982⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5622 u102 102) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,Z7012,Z2024,Z2024⟩,(R u124 Z2994 124),Z4238⟩,⟨⟨Z1192,Z6063,Z1192,Z1192⟩,⟨Z2172,(R Z7217 u82 82),Z2172,Z2172⟩,(R u127 Z3254 127),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,Z6072,Z1235,Z1235⟩,⟨(R Z2183 u108 108),(R Z7227 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u86 Z276 86),(R Z4960 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1478,Z6314,Z1478,Z1478⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7539 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),Z5211,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,Z6564,Z1808,Z1808⟩,(R u113 Z2635 113),Z4002⟩,⟨⟨(R Z887 u22 22),Z5662,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2030,Z7032,Z2030,Z2030⟩,Z3018,Z4326⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4775 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1296 26),Z6123,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7258 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3318⟩,⟨⟨(R u79 Z346 79),(R (R Z5023 u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1506 26),(R Z6398 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2494,Z7593,Z2494,Z2494⟩,Z3688⟩,⟨⟨Z692,Z5264,Z692,Z692⟩,⟨Z1894,Z6628,Z1894,Z1894⟩,(R u113 Z2744 113),(R Z4038 u120 120)⟩,⟨⟨Z975,(R Z5735 u120 120),Z975,Z975⟩,⟨Z2046,(R Z7084 u88 88),Z2046,Z2046⟩,(R u63 Z3127 63),Z4454⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4868 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1356,(R Z6172 u82 82),Z1356,Z1356⟩,⟨Z2330,(R Z7399 u88 88),Z2330,Z2330⟩,Z3454⟩,⟨⟨(R u1 Z414 1),(R Z5098 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6450,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z7650,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3774⟩,⟨⟨(R u79 Z745 79),(R Z5440 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,(R Z6905 u82 82),Z1931,Z1931⟩,(R u127 Z2850 127),(R Z4098 u76 76)⟩,⟨⟨(R u86 Z1059 86),(R Z5803 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2113,Z7117,Z2113,Z2113⟩,Z3208,Z4528⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1400,(R Z6210 u82 82),Z1400,Z1400⟩,⟨Z2356,(R Z7494 u88 88),Z2356,Z2356⟩,Z3519⟩,⟨⟨Z472,(R (R Z5160 u78 78) u102 102),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6506,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z7750,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3874⟩,⟨⟨(R u15 Z762 15),(R Z5491 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,Z6975,Z1989,Z1989⟩,(R u113 Z2952 113),(R (R Z4156 u78 78) u102 102)⟩,⟨⟨Z1168,Z5865,Z1168,Z1168⟩,⟨Z2145,Z7162,Z2145,Z2145⟩,(R u63 Z3235 63),(R Z4620 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4710 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1280,Z6094,Z1280,Z1280⟩,⟨Z2189,(R Z7231 u82 82),Z2189,Z2189⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z302 15),(R Z4984 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1482,(R Z6350 u88 88),Z1482,Z1482⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z7562 u88 88),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3641⟩,⟨⟨(R Z586 u4 4),(R Z5219 u120 120),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1814 u100 100),Z6570,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z4014 u102 102)⟩,⟨⟨Z926,(R Z5699 u120 120),Z926,Z926⟩,⟨Z2034,(R Z7041 u82 82),Z2034,Z2034⟩,(R u127 (R u124 Z3050 124) 127),Z4350⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4804 u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u26 Z1300 26),Z6131,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2255 44),(R Z7289 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3326⟩,⟨⟨(R Z375 u4 4),(R Z5036 u76 76),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u26 Z1513 26),Z6408,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2503 u108 108),Z7611,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3738⟩,⟨⟨Z696,(R Z5281 u102 102),Z696,Z696⟩,⟨Z1913,Z6650,Z1913,Z1913⟩,Z2767,(R Z4062 u76 76)⟩,⟨⟨(R u68 Z1004 68),(R Z5747 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,Z7095,Z2050,Z2050⟩,(R u127 Z3152 127),Z4472⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4873 u102 102) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1375,(R Z6184 u82 82),Z1375,Z1375⟩,⟨Z2342,Z7412,Z2342,Z2342⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R Z5123 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1617,Z6456,Z1617,Z1617⟩,⟨(R u113 Z2533 113),Z7665,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3823⟩,⟨⟨(R u79 Z749 79),Z5457,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1935,Z6920,Z1935,Z1935⟩,(R Z2880 u52 52),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u86 Z1112 86),(R Z5810 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2128,Z7121,Z2128,Z2128⟩,Z3213,Z4540⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4920 u76 76) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1408 26),(R Z6226 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2360,(R Z7504 u88 88),Z2360,Z2360⟩,Z3575⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5172 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7768,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3879⟩,⟨⟨(R u15 Z766 15),(R Z5589 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2006,Z6993,Z2006,Z2006⟩,(R u113 Z2958 113),(R Z4176 u78 78)⟩,⟨⟨(R Z1180 u88 88),(R Z6034 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2151 44),(R Z7190 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3247 63),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4740 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1286 u90 90),(R Z6102 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2236 u108 108),(R Z7241 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z320 15),(R Z4995 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1494,(R Z6363 u88 88),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7576,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3651⟩,⟨⟨(R u15 Z622 15),Z5240,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6602,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u49 Z2719 49),Z4022⟩,⟨⟨Z948,(R Z5720 u102 102),Z948,Z948⟩,⟨Z2038,(R Z7046 u82 82),Z2038,Z2038⟩,(R u127 Z3063 127),Z4366⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1304 26),Z6142,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2300,(R Z7313 u88 88),Z2300,Z2300⟩,Z3393⟩,⟨⟨(R Z379 u4 4),(R (R Z5044 u76 76) u120 120),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u86 Z1535 86),Z6418,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2510 49),Z7632,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3759⟩,⟨⟨(R u15 Z730 15),(R Z5289 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1922 u102 102),Z6695,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2800 u102 102) u120 120),(R Z4076 u76 76)⟩,⟨⟨Z1023,(R Z5791 u102 102),Z1023,Z1023⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7100,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u127 Z3163 127),Z4484⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4883,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1390,(R Z6192 u82 82),Z1390,Z1390⟩,⟨Z2347,Z7425,Z2347,Z2347⟩,Z3488⟩,⟨⟨(R u65 Z449 65),(R Z5137 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1631,Z6466,Z1631,Z1631⟩,⟨(R u113 Z2537 113),Z7683,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3832⟩,⟨⟨(R u79 Z753 79),(R Z5474 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1939,(R Z6952 u88 88),Z1939,Z1939⟩,Z2912,(R Z4130 u78 78)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5832 u120 120),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2134,Z7129,Z2134,Z2134⟩,Z3220,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z244,(R Z4929 u76 76),Z244,Z244⟩,⟨(R u124 Z1429 124),Z6246,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2364,(R Z7511 u88 88),Z2364,Z2364⟩,Z3594⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5183 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6540,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),Z7801,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z793 79),Z5607,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z7000,Z2016,Z2016⟩,(R u26 Z2984 26),Z4206⟩,⟨⟨Z1189,Z6054,Z1189,Z1189⟩,⟨Z2168,(R (R Z7208 u82 82) u88 88),Z2168,Z2168⟩,(R u127 Z3251 127),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4757 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1291 26),(R Z6114 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,(R Z7249 u82 82),Z2241,Z2241⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z335 79),(R Z5008 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,(R Z6380 u88 88),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7588,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3668⟩,⟨⟨(R u79 Z658 79),(R Z5259 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6615,Z1871,Z1871⟩,(R u113 Z2733 113),Z4030⟩,⟨⟨Z967,Z5728,Z967,Z967⟩,⟨(R u36 Z2042 36),Z7067,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u124 (R u116 Z3112 116) 124),(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4850 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1308 26),Z6156,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2326,Z7331,Z2326,Z2326⟩,Z3432⟩,⟨⟨(R u68 Z392 68),(R (R Z5064 u78 78) u102 102),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6436,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z7644,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3764⟩,⟨⟨(R u15 Z741 15),Z5299,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1927,Z6712,Z1927,Z1927⟩,(R u63 Z2826 63),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u86 Z1052 86),(R Z5797 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2104,Z7109,Z2104,Z2104⟩,Z3177,Z4512⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4894,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u26 Z1395 26),(R Z6198 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2351,Z7443,Z2351,Z2351⟩,Z3498⟩,⟨⟨Z459,(R Z5147 u78 78),Z459,Z459⟩,⟨(R Z1657 u88 88),Z6494,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z7741,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3861⟩,⟨⟨Z758,(R Z5480 u102 102),Z758,Z758⟩,⟨Z1943,Z6970,Z1943,Z1943⟩,(R u113 Z2940 113),(R Z4148 u78 78)⟩,⟨⟨Z1130,(R Z5847 u120 120),Z1130,Z1130⟩,⟨(R u44 Z2138 44),Z7151,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3224,(R Z4606 u102 102)⟩⟩,⟨⟨⟨Z262,(R (R Z4934 u76 76) u120 120),Z262,Z262⟩,⟨Z1464,(R Z6294 u88 88),Z1464,Z1464⟩,⟨Z2375,(R Z7527 u88 88),Z2375,Z2375⟩,Z3615⟩,⟨⟨(R u15 Z531 15),(R Z5189 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z6555,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7819,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3990⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5624 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,Z7014,Z2025,Z2025⟩,(R u124 Z3002 124),(R Z4242 u120 120)⟩,⟨⟨Z1199,Z6064,Z1199,Z1199⟩,⟨Z2179,(R Z7218 u82 82),Z2179,Z2179⟩,(R u127 Z3255 127),Z4680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18412 ok18412)
