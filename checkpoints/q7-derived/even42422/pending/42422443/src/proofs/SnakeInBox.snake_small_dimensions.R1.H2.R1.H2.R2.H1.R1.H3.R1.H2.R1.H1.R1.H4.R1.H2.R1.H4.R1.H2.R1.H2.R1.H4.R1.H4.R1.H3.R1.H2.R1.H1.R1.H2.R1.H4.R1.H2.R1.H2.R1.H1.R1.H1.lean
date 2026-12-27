import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s31330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 115460666966066) (lf 57349)) (node (lf 6936696433977169445004) (lf 9298023787849274884120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940561512599404548) (lf 1004411577682149384) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740061028098481635332) (lf 3539313) (lf 1062977062656868408) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 1116985074618040360) (lf 127005875314855) (lf 127005875314855)) (node (lf 1974479) (lf 105013293023252) (lf 1974479) (lf 1974479)) (node (lf 2056435) (lf 846751500763332616) (lf 2056435) (lf 2056435))) (node (node (lf 11745222791) (lf 117658683621420) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 1135023662652096556) (lf 131403384971431) (lf 131403384971431)) (node (lf 189124053745748) (lf 990883183862710310) (lf 189124053745748) (lf 189124053745748)) (node (lf 14020088513050138345532) (lf 7453367388276404027404) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838921751) (lf 105562780467216) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 9298276011418640646208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1044940128856637490) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8117333094534983532580) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3195211) (lf 127555966140476) (lf 1204363)) (node (lf 1564833) (lf 9298122867041077215256) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 666609717040283660) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930637) (lf 1044956066809110620) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 7453376426261984362564) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 9150449844055423057960) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092925651) (lf 990896931314827284) (lf 133605092925651) (lf 133605092925651)) (node (lf 2040037) (lf 6567779557548658819084) (lf 2040037) (lf 2040037))) (node (node (lf 10805715085) (lf 102265520750650) (lf 10805715085) (lf 10805715085)) (node (lf 16308953267) (lf 117659421818926) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 909832139498405930) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 8707908114877520871436) (lf 1056891) (lf 1056891))) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221912093) (lf 119860592590926) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908965) (lf 122609640030264) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 8117369123332002562084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 129755928952906) (lf 4630814725)) (node (lf 10805813401) (lf 9297915703657241051164) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 882810539720867852) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 81372987424776) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 1155085) (lf 1155085)) (node (lf 32438747488267) (lf 11677319212) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241820741) (lf 105014366765092) (lf 6241820741) (lf 6241820741)) (node (lf 16577880247) (lf 765688906225369100) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 13825761358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 14966882372) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 127553281785876) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 783709901133545496) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 131956025983066) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1004418178241675324) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 8560280132286187012132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 8117513246216660074546) (lf 10134560903)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 1062954524816015372) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 97865662087176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771370446980) (lf 954870333855924252) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926403964941) (lf 12885426220) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151175) (lf 990882084351082532) (lf 5839151175) (lf 5839151175)) (node (lf 16980599019) (lf 127552744914956) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408787) (lf 83572547584016) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 136351925076026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 15838576735) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 7748515297854340235284) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280076) (lf 6863008534118911098904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922748) (lf 860280996443275272) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282160193960349040680) (lf 1062957277017636932) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 8707709970787567370278) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 13153894456) (lf 155655)) (node (lf 8117414155484147122316) (lf 1080947480969445400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 945860934235734024) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 990902975072010314) (lf 16846266603) (lf 16846266603))) (node (node (lf 92918464454791) (lf 3424633) (lf 8117450201319434911804) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7084369471799921393704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16107815056) (lf 882810540257738772) (lf 16107815056) (lf 16107815056)) (node (lf 16577880243) (lf 8707709954294892953608) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 131952334995500) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 16107044908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 189124053729304) (lf 12819185706) (lf 189124053729304) (lf 189124053729304)) (node (lf 16980598973) (lf 8707745985290935238668) (lf 16980598973) (lf 16980598973))) (node (node (lf 14429659287) (lf 113259361976336) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 963886874261880908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 122608163455032) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 103365099356196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3457357) (lf 115461874925636) (lf 1597587)) (node (lf 1564827) (lf 138548666662936) (lf 1564827) (lf 1564827)) (node (lf 13356277897) (lf 1004392886252634124) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630988) (lf 1062977062656868447) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885902347) (lf 10939293740) (lf 8707809066472044118084) (lf 2885902347)) (node (lf 128104447402149) (lf 1116985074618302504) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410953375891) (lf 1044916484390510612) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072789) (lf 7305649320498383061004) (lf 2072789) (lf 2072789))) (node (node (lf 5570207763) (lf 927847087293972544) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 7084387493895012302902) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 1004418177033715754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 91269397528596) (lf 1007711) (lf 1007711))) (node (node (lf 87971199107220) (lf 756688303235072024) (lf 87971199107220) (lf 87971199107220)) (node (lf 11658900734477227884572) (lf 117661971955796) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676933) (lf 127556167467064) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 945846087204667428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3293529) (lf 127558113624156) (lf 13221568645)) (node (lf 12953329817) (lf 1116978477548273692) (lf 12953329817) (lf 12953329817)) (node (lf 99740291233317385788735498) (lf 891789698409218060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 8707529810309797806088) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 107212584615960) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167055019) (lf 100060658843692) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785989) (lf 882795693293994020) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 7453250294686092181516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 138550679928886) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733455517) (lf 13557555274) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 7453286327881157722132) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 83567984345112) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 138554572243056) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 891820484734795844) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 6567806593440074252326) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 990895278289027128) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 116558702215196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551661581) (lf 738671709124853780) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 108860778528776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 5301739535) (lf 5301739535)) (node (lf 59927477723149) (lf 113254932774956) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211661586583) (lf 1062954526426628132) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 909804095509299212) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876933) (lf 85771570872336) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 12885524544) (lf 31339772715033) (lf 31339772715033)) (node (lf 827427) (lf 1004406082942500914) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 7748542319452104507412) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 100065759117336) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 860285394489851912) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 909835982755938374) (lf 16712016103) (lf 16712016103)) (node (lf 3178809) (lf 107763548586026) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 14764703800) (lf 1138821)) (node (lf 778273) (lf 113259898847256) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 990866691188293640) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1062972121162809418) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 3219847) (lf 8707755018878469062716) (lf 9731907717)) (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 63228026216531) (lf 891794096455729172) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582643) (lf 6051198665889813790732) (lf 16980582643) (lf 16980582643))) (node (node (lf 1224988445433233416) (lf 11678277678) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32439284424723) (lf 1135043453861691436) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 1004400584847409194) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050845) (lf 8560181039900245147660) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429642887) (lf 119856431841296) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 14362001484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 108864469516344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 115459727441956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 111063962566726) (lf 1409359877)) (node (lf 1826967) (lf 756690502258327580) (lf 1826967) (lf 1826967)) (node (lf 1613961) (lf 765688908842614796) (lf 1613961) (lf 1613961)) (node (lf 139104396091621) (lf 6272523563778688778248) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 89619861700624) (lf 8707773038774536716358) (lf 11476770955)) (node (lf 127554691580068) (lf 117659019165736) (lf 127554691580068) (lf 127554691580068)) (node (lf 8929206032956583854226) (lf 747687704472633380) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 8560027917512914272268) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1080969474624847936) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 864791189114060854) (lf 12013838485) (lf 12013838485)) (node (lf 51133398294605) (lf 12819251250) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105591) (lf 97866467393556) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 756688305382555672) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 136353669906516) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 129757338239032) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 8560136017098110894116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 8117414167024857743410) (lf 11074183301)) (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 945860934504169484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 738665109437841416) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017446539126980612) (lf 83567984271384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053937981793255562) (lf 1135007169977434156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112149942421) (lf 1004411579561197604) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130793) (lf 97865930522636) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182981044251920580612) (lf 16107462768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510666338460) (lf 14966997074) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067569) (lf 846758097833099284) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537319477261) (lf 1080947480969183256) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581121) (lf 1004379691844468744) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1004413780731969604) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 11140530214) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3342701) (lf 945863679390810168) (lf 1122313)) (node (lf 1026913085091496068) (lf 136349911810076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 1004396185324437524) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 127552476479496) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723143) (lf 11275624488) (lf 5301723143) (lf 5301723143)) (node (lf 11068532865973856010252) (lf 622636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 999917328870719638) (lf 14966636582) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 1062926485121597452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670533) (lf 7822176171160722800656) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023593) (lf 116561118134336) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 891817741525762098) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 8707854076080038838292) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 7896044216647034552344) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 122604673761288) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 1004418178912763974) (lf 16712016101) (lf 16712016101)) (node (lf 3473723) (lf 801734195918815274) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 108864268189756) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 9298113859841822457880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 1062954524547579912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 1044950569250971730) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001391241) (lf 3441021) (lf 8117513251714218213436) (lf 92919001391241)) (node (lf 31338833174537) (lf 864783492532666408) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 1004413777510744084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990869) (lf 8117234002149041668108) (lf 1990869) (lf 1990869))) (node (node (lf 9731956877) (lf 878307492667850806) (lf 9731956877) (lf 9731956877)) (node (lf 11289920813158002606098) (lf 954858784151928878) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 882798991828877354) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484285) (lf 8707773006888699510796) (lf 16980484285) (lf 16980484285))) (node (node (lf 31337759285257) (lf 6715317487938654404632) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 16912449612) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 111057050353720) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 801730897383931940) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 129755660517446) (lf 2483134469)) (node (lf 4362346525) (lf 756690504405811228) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1004400582834143244) (lf 1663051) (lf 1663051)) (node (lf 138554573168874) (lf 8707493781512778776584) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 8707908148962381332554) (lf 11476885643)) (node (lf 127554691563656) (lf 138549740404776) (lf 127554691563656) (lf 127554691563656)) (node (lf 5704933445) (lf 12819136548) (lf 5704933445) (lf 5704933445)) (node (lf 16712130791) (lf 747674507715854348) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 116561319460940) (lf 14161207443) (lf 14161207443)) (node (lf 1548453) (lf 9298023804341949300790) (lf 1548453) (lf 1548453)) (node (lf 51133398229021) (lf 12819333180) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 108861583835156) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 92369177608216) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 9150566962934502342742) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 891817742196850748) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 8560172045895129923620) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8117459203021131530290) (lf 2617319431)) (node (lf 1351843) (lf 102265050841116) (lf 1351843) (lf 1351843)) (node (lf 51132458688581) (lf 990868890211549196) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 8707610875103090622472) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 819744752848519196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 24741897609229) (lf 1080966172666970156) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 945860936114782244) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 108861046964236) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 113262180548666) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778331) (lf 15570821224) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1062930883168108564) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 7084333434206809341976) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 860277697908342792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 990899676537126980) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162419) (lf 127554489745446) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 990902974870536248) (lf 22541666230281)) (node (lf 100617059377319) (lf 864783491727196200) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714443) (lf 801722101760671764) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 7453286321284087955464) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 102265520603180) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852390) (lf 13825065004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120885333) (lf 909818390569893926) (lf 8120885333) (lf 8120885333)) (node (lf 14020102025499227553884) (lf 7748479264659274694668) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 864770297587662864) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 945860937054306354) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 93469494558756) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 7896071238244798824472) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 882780300131205128) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 1044943978019749958) (lf 16175145129) (lf 16175145129)) (node (lf 3375425) (lf 8707709972986590625834) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 127555295051826) (lf 90117)) (node (lf 8117288054694580748428) (lf 954846689524023320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565910645915652) (lf 909832137216704520) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 945866985240674378) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740061028098951421958) (lf 3252619) (lf 7305793462074738245692) (lf 9740061028098951421958)) (node (lf 100617059360903) (lf 1134999473395957800) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 81370236256276) (lf 1695889) (lf 1695889)) (node (lf 1990867) (lf 1044909887320424456) (lf 1990867) (lf 1990867))) (node (node (lf 13892706439) (lf 119857706909740) (lf 13892706439) (lf 13892706439)) (node (lf 131403384938639) (lf 14362001452) (lf 131403384938639) (lf 131403384938639)) (node (lf 189121772027928) (lf 1004423674323501094) (lf 189121772027928) (lf 189121772027928)) (node (lf 14020102025498287898684) (lf 7748515293456293724172) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10268893331) (lf 954842291477512208) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 954876376337989708) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 1062954527366152242) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3244363) (lf 129754989428796) (lf 1335435)) (node (lf 1826977) (lf 119856968712216) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1004384090159480844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 1062970465587028060) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3383707) (lf 8707755023276515573828) (lf 1138699)) (node (lf 57727112224777) (lf 9298023796645367906344) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211795902611) (lf 990873288258060308) (lf 118211795902611) (lf 118211795902611)) (node (lf 2040021) (lf 738667308461096972) (lf 2040021) (lf 2040021))) (node (node (lf 720655664502898824) (lf 12483584058) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824083) (lf 131953073193006) (lf 12550824083) (lf 12550824083)) (node (lf 138003407790235) (lf 909820589593149482) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 90169885884436) (lf 1056879) (lf 1056879))) (node (node (lf 88520954912905) (lf 8855139800492854706200) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311917) (lf 136353267253326) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 120959097602104) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 8560090981101837107236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 120960372670546) (lf 9463472261)) (node (lf 10805813393) (lf 85767007600668) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918146) (lf 882782499154460684) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 6567707497755597504520) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 1134996725959720976) (lf 15944059559947) (lf 15944059559947)) (node (lf 90068884478223274941366282) (lf 1116988373152940076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241820693) (lf 90166329278500) (lf 6241820693) (lf 6241820693)) (node (lf 16577781975) (lf 6936741460621285212172) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 119858981978166) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 13289119814) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 129752305074196) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 819738698689380376) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 136354072559706) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 1004423675799896124) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 8707854084876131860516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8560235103986494619698) (lf 11208302727)) (node (lf 10773096719422698307588) (lf 9150449837458353291292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928551710733) (lf 1062926485121916940) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 9127264264) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85771571798148) (lf 10469269532) (lf 85771571798148) (lf 85771571798148)) (node (lf 33538124849165) (lf 1080969471201902636) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839151127) (lf 1004423674189283364) (lf 5839151127) (lf 5839151127)) (node (lf 16980599003) (lf 129751768203276) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321931657349) (lf 8855121781696298680336) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 138550948364346) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 15839518828) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 8117450179329202356244) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663780156267462668) (lf 7084369463003828371480) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 12818907144) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 1062957271447494724) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 97867943788586) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 13288128568) (lf 155659)) (node (lf 8117414157133615890572) (lf 1116976278525280280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 945830694914506760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 1004423676739420234) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325703) (lf 3449251) (lf 8707746011679214305340) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 819747496258879528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 8560280116893024223240) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 136350381572140) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 16643981356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 11409285162) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 7453376395475658784780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159251) (lf 7896161305839299887120) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 981901273039798348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 107764957872184) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 107763145932836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 120959433146436) (lf 7158066364012550996100)) (node (lf 1826971) (lf 9150666008041444212760) (lf 1826971) (lf 1826971)) (node (lf 1908935) (lf 747674510333100044) (lf 1908935) (lf 1908935)) (node (lf 110016382146554406048989228) (lf 5460866824533992112136) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033517067) (lf 734170311808974864) (lf 8560280149878373056580) (lf 5033517067)) (node (lf 128104447402121) (lf 113260972589096) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 1062954525352886292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1876181) (lf 7453223273088327909388) (lf 1876181) (lf 1876181))) (node (node (lf 5570453523) (lf 981890282822516800) (lf 5570453523) (lf 5570453523)) (node (lf 12685041829) (lf 837769591349788726) (lf 12685041829) (lf 12685041829)) (node (lf 9224371956933029609626) (lf 1004423674591936554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 93468420816916) (lf 909407) (lf 909407))) (node (node (lf 84122707067016) (lf 6715371531134182948888) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559227) (lf 9298122900026426048596) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 127550328922168) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 990882084149461028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 129757136912476) (lf 10000375941)) (node (lf 12953329809) (lf 95667980976156) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 1004411577950584844) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 6272631650169745866760) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217707533) (lf 878301993096364056) (lf 42334217707533) (lf 42334217707533)) (node (lf 129204361715851) (lf 954863182198259756) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832804051) (lf 1004410480049553444) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 7748398199865981878284) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 14362894422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 864793388137316410) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 14966931530) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 7748434233061047418900) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 927825091356885016) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 138555109113976) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1004411581708681284) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 765703199876530214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 1044938474622779448) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 117658213859356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59929625468941) (lf 1004392886789505044) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194349) (lf 111059801817096) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154239499) (lf 92369915838504) (lf 3154239499) (lf 3154239499)) (node (lf 11068532865973856059428) (lf 116553870311468) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 135804116164759) (lf 1062972118612672548) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250203) (lf 945832893065134092) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108257235077) (lf 9150287701274697891856) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136297) (lf 1116998268757835840) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 882810542271004722) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8117513229723985657876) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 9150404799263056248856) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 801715506838388744) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 1004413780866187334) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211577) (lf 120957688315946) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 15570108472) (lf 1204357)) (node (lf 221199) (lf 7896161310237346398232) (lf 221199) (lf 221199)) (node (lf 12027664488512300269574) (lf 1004423672310235144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 990907373118521426) (lf 16846250187) (lf 16846250187))) (node (node (lf 92919001325701) (lf 3375485) (lf 7748542341442337062972) (lf 92919001325701)) (node (lf 31338833174565) (lf 7084387486198430908456) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618214931) (lf 1004411578487455764) (lf 50033618214931) (lf 50033618214931)) (node (lf 2040051) (lf 81373255860236) (lf 2040051) (lf 2040051))) (node (node (lf 1224996691971784716) (lf 13087653934) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 63225610002451) (lf 7822239238048180518958) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357895706) (lf 105014769418282) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050813) (lf 8707754992490189996044) (lf 17249050813) (lf 17249050813))) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 14630469708) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 108858027065400) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 120957285662756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 115462009143366) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 6715371533333206204444) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637979273) (lf 12818939916) (lf 15637979273) (lf 15637979273)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 819744752043212816) (lf 8117513257211776352326) (lf 13624254603)) (node (lf 1044928033423917192) (lf 119858042454056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 1004393987374891044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 8707601870102859120652) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1116999922857476160) (lf 12013707411) (lf 12013707411)) (node (lf 1466533) (lf 7822284278442500816950) (lf 1466533) (lf 1466533)) (node (lf 68725718605909) (lf 1564728) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 9932570644) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 7600815246673852039192) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 138552693194836) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 882810542942093372) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8707709969688055742500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7748515314347014651954) (lf 13221666949)) (node (lf 319523) (lf 9150404801462079504412) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 945832893937762316) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 6936714436824497684488) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136196747268) (lf 13087473688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1053944578863022218) (lf 102259682132012) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916693) (lf 909832139095752740) (lf 14295916693) (lf 14295916693)) (node (lf 17249018089) (lf 9395699724) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981046450943836164) (lf 16107724912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 954865381221695546) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 14765514844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067521) (lf 882786895388934164) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 1116976278525018136) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010401) (lf 860268901815189512) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266164902) (lf 945863686705791044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 103365233573926) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 990899676335603768) (lf 13745036271623)) (node (lf 1368103) (lf 138548935098396) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 12819005460) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 129751499767816) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 13087604776) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 136347495530540) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 122606687027238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 14295474325) (lf 92368640737296) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023577) (lf 9150539929242110165056) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 909832140035276850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 6272640672762163413028) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 102264782405656) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 860290892048072712) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 990900782491205702) (lf 15638241449) (lf 15638241449)) (node (lf 3506491) (lf 846770192461004842) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 111063291478076) (lf 1204359)) (node (lf 1319067) (lf 8043744270026546003992) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 1062924286098661384) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 1062964973599031378) (lf 1941613) (lf 1941613))) (node (node (lf 10268844169) (lf 3473789) (lf 8707809062073997606972) (lf 10268844169)) (node (lf 57728185999399) (lf 7822284270745919422504) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 945860935041040404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582629) (lf 8559955859918876213260) (lf 16980582629) (lf 16980582629))) (node (node (lf 9731956873) (lf 13087719478) (lf 9731956873) (lf 9731956873)) (node (lf 11289920815357025861650) (lf 11677564974) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 1004410480452206634) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980353213) (lf 8707809035685718540300) (lf 16980353213) (lf 16980353213))) (node (node (lf 1677893641) (lf 7084252369413516525592) (lf 1677893641) (lf 1677893641)) (node (lf 33539064438813) (lf 1135043453861691468) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693605) (lf 122609103093816) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 115462277578826) (lf 4630618117)) (node (lf 2214797329) (lf 7822176177757792567324) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 105012756152332) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 6051198663690790535176) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 8560280157574954451026) (lf 13624369291)) (node (lf 1400875) (lf 9150666016837537234984) (lf 1400875) (lf 1400875)) (node (lf 5704933397) (lf 14966620196) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 8560036924712169029644) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1335372) (lf 12013756563) (lf 12013756563)) (node (lf 1548437) (lf 12214435894) (lf 1548437) (lf 1548437)) (node (lf 68725718605853) (lf 12617244732) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 111060607123476) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 8855193843688383250456) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 131955757547606) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 891816086688284732) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8707745998485074772004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 8560181060790966075442) (lf 4764803079)) (node (lf 1368227) (lf 9150422815860589019164) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1004423672578670604) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 93467615510536) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 837759151358033948) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403964965) (lf 1116994970222805036) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295802005) (lf 945846088077295652) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 111060070252556) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108257235091) (lf 5756068777307456864272) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 8043735281518988918842) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778327) (lf 15570108511) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 7748479269057321205780) (lf 17249050873) (lf 17249050873))) (node (node (lf 85835946946058649289785356) (lf 783709903146827800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 738665112055087112) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 1004423676336767044) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195187) (lf 129753513033766) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 1062960569982206008) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 92364077367336) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893197967) (lf 860285395295158292) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 7748434226463977652232) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 105564055535660) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 1117005965339246636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839167513) (lf 1004413778718703654) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227553852) (lf 8117414146134136815628) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3691192343) (lf 954842291477250064) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 136352327729216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1004418177570586674) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 765702100364902436) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 105563317338136) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1004410478170505224) (lf 1613893) (lf 1613893)) (node (lf 16712016041) (lf 1044943972181205062) (lf 16712016041) (lf 16712016041)) (node (lf 3408193) (lf 11945836594) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 129754318340146) (lf 155653)) (node (lf 8117414157133615939732) (lf 963853888912982040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115943859833552900) (lf 909801897895477256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061028098951421956) (lf 3375481) (lf 7453367414664683094076) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 95668786282536) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932113) (lf 122605479067668) (lf 16174932113) (lf 16174932113)) (node (lf 1990835) (lf 1062924286098341896) (lf 1990835) (lf 1990835))) (node (node (lf 13892968591) (lf 1335340) (lf 13892968591) (lf 13892968591)) (node (lf 855780147877691534) (lf 1117010363385823276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248285167640) (lf 1044926379995160614) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599021) (lf 8117450174931155845132) (lf 16980599021) (lf 16980599021))) (node (node (lf 10268893319) (lf 9664299024) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 13825065036) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 1062947375842844722) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 97867541135396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260747) (lf 108864805060676) (lf 1597579)) (node (lf 1269911) (lf 131951596797976) (lf 1269911) (lf 1269911)) (node (lf 1630405) (lf 860277698176778252) (lf 1630405) (lf 1630405)) (node (lf 62129722466349) (lf 1062972122370768988) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885787659) (lf 3408255) (lf 7748542345840383574084) (lf 2885787659)) (node (lf 57728185999369) (lf 11274911784) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 1004423673115541524) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980418773) (lf 6936714439023520940044) (lf 16980418773) (lf 16980418773))) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 136351119769646) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 1004413778987139114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 6567779561946705330196) (lf 1056863) (lf 1056863))) (node (node (lf 720660063086346376) (lf 9150287705672744402968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311901) (lf 138552290541646) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 120952655151160) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 846766893926121508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 127557442535506) (lf 10000343173)) (node (lf 12953329821) (lf 954848888547016732) (lf 12953329821) (lf 12953329821)) (node (lf 99739700883462732043010058) (lf 1004410478438940684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 6936642379230459625480) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626571) (lf 878294296514854936) (lf 42332338626571) (lf 42332338626571)) (node (lf 90068884532266470469812234) (lf 837769590141796396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5704818709) (lf 122606552809508) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 7231889365801174908940) (lf 16577781943) (lf 16577781943))) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772796951) (lf 131953610063926) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839352759550854397980) (lf 13288333382) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2023615) (lf 7231925398996240449556) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 837753097467297816) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 138553095848026) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 1044940129527726140) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8560280139982768406578) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 10469605404) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59929625468997) (lf 1062972117002059788) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 103363220307976) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 1116998268757737516) (lf 59927477723173) (lf 59927477723173)) (node (lf 7986667591) (lf 1044940127917113380) (lf 7986667591) (lf 7986667591)) (node (lf 16980598971) (lf 846753699786588172) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537345173) (lf 9297843639466133225488) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 9298276008120105762874) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 105015306289202) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 8560172037099036901396) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 819738700165857304) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 9127583752) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803303) (lf 1062972120760156228) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 11408965674) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 13556596792) (lf 77978150488493595035746308)) (node (lf 270363) (lf 1134990677303197720) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062960575552520266) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778631) (lf 3473785) (lf 7453376421863937851452) (lf 10268778631)) (node (lf 8486322021408760414342) (lf 7822239234749645635624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618231379) (lf 1004410478975811604) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 8707854069482969071624) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 136352529055788) (lf 18143082815497) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 16912449580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 14966669354) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 7748524300655548481548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642899) (lf 116557896908816) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 14227767372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 107758515421240) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 108862657576996) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3359055) (lf 127556503011396) (lf 1089541)) (node (lf 1237135) (lf 9298239960631389061144) (lf 1237135) (lf 1237135)) (node (lf 1630345) (lf 1004393985764278284) (lf 1630345) (lf 1630345)) (node (lf 110016824868412175078228012) (lf 6051162634893771505672) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 8707854102468317904964) (lf 9597722763)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 1062930883168428052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461781422292) (lf 7748371178268217606156) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685041813) (lf 7822257256844736544822) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 1044940128319766570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 6567806583544469602324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971199107208) (lf 6862945483724127797272) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115557187741) (lf 119860995244116) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876165) (lf 129755190755384) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 1062939679261130788) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 129757942218856) (lf 11074117765)) (node (lf 864779649611399312) (lf 6863008536317934354460) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 120410416439435) (lf 909832137485139980) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 90169080578056) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957888517) (lf 837759151089598488) (lf 24740957888517) (lf 24740957888517)) (node (lf 837765199679471754) (lf 12214255660) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510330785941) (lf 891817740586237988) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121032761) (lf 8117333081340843999244) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980732527781374738436) (lf 14631067738) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 7822284280641524072506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053717661) (lf 14094426194) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 8117369114535909539860) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 954846689523761176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 860264503768612872) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 909834889686761540) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 8707628905994274553894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 1062952873400696888) (lf 13356032135)) (node (lf 11342749829) (lf 119857237147676) (lf 11342749829) (lf 11342749829)) (node (lf 12249124504285601153092) (lf 1004393986301149204) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194345) (lf 115457848393736) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723147) (lf 878301994170105896) (lf 5301723147) (lf 5301723147)) (node (lf 11068532857727317475340) (lf 117653516156972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804116066455) (lf 765703202493775910) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 990868890009927692) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295441557) (lf 756683905188560912) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136281) (lf 1135012667535753280) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 882803389875388466) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 8707809040083765051412) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 7084387477402337886232) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 1004400582565707784) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 945864786217418822) (lf 15638257833) (lf 15638257833)) (node (lf 3359035) (lf 127554758180906) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 15838576696) (lf 1335429)) (node (lf 778267) (lf 116558433779736) (lf 778267) (lf 778267)) (node (lf 12027736546106338197510) (lf 1044940126038065160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 1004423677276291154) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778629) (lf 3391869) (lf 8117477222917199183932) (lf 10268778629)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 909832138022010900) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980533461) (lf 666609714423037964) (lf 16980533461) (lf 16980533461))) (node (node (lf 1224996691971784712) (lf 837769597188259894) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 63225878437907) (lf 105564793733166) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439179) (lf 93464864161834) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 7748542315054057996300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7896026202252887867526) (lf 138548129792016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026797) (lf 16107044940) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 122608834625592) (lf 7047258181) (lf 7047258181)) (node (lf 3391763) (lf 127554355527716) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 120959567364166) (lf 4630585349)) (node (lf 2214830105) (lf 6862945485923151052828) (lf 2214830105) (lf 2214830105)) (node (lf 1908873) (lf 14966423564) (lf 1908873) (lf 1908873)) (node (lf 1135039063399416036) (lf 630578718380752904) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 8560280150977884684358) (lf 11476787339)) (node (lf 1044928033423917192) (lf 131952670539816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 860280998322323492) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 1466517) (lf 105565330604086) (lf 1466517) (lf 1466517)) (node (lf 51133398294557) (lf 778296) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 103364025614356) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 7822176175558769311768) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 9298239993616737894484) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 882808887433527356) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 7453367401470543560740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 7453376416366379712562) (lf 13221798021)) (node (lf 352291) (lf 837755297698627612) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 1004418175020449804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 8707601867903835865096) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 1116999920173121560) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 954865381221548076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804037) (lf 909817291058266148) (lf 14832804037) (lf 14832804037)) (node (lf 140754200477928) (lf 103363488743436) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981046451145187332) (lf 16644595832) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135801968418967) (lf 12482871354) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944732) (lf 14764728412) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 945837291111645204) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 1134990677302935576) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 666607518017028104) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 107763280150566) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 1044942872669356088) (lf 22541129293831)) (node (lf 30239724216359) (lf 9150666010240467468316) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 9932890132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 6936777487219280986120) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 1116999921246863400) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 138546787221548) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553853078) (lf 882796792805621798) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732019261) (lf 7305757406889440149516) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14295408773) (lf 9150341744470226436112) (lf 14295408773) (lf 14295408773)) (node (lf 66524279021593) (lf 117660629778496) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 909824987639660594) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 91270471270436) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 9297996766251510611992) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 846751503112175624) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 990900776048754758) (lf 16712081641) (lf 16712081641)) (node (lf 3277117) (lf 1062942977796014122) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 115461338054716) (lf 1335431)) (node (lf 1319063) (lf 117657945423896) (lf 1319063) (lf 1319063)) (node (lf 15503909063) (lf 1062972116733624328) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712141) (lf 1062964968028889170) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11342585993) (lf 3506557) (lf 8707854098070271393852) (lf 11342585993)) (node (lf 57727112241161) (lf 105564391079976) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 945837291984273428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582613) (lf 6272631652368769122316) (lf 16980582613) (lf 16980582613))) (node (node (lf 88520417976457) (lf 1116999922186387510) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550856883) (lf 1116988373153185838) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 891817740988891178) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 8560280119092047478796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410069) (lf 7822122132363240767512) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 116562057658446) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 115461539381304) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 7453286336677250744356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 120959835799626) (lf 2483200005)) (node (lf 4362346521) (lf 92369446043676) (lf 4362346521) (lf 4362346521)) (node (lf 43435877294091) (lf 76972189745164) (lf 43435877294091) (lf 43435877294091)) (node (lf 138554573168868) (lf 6124985639985762959368) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624500363) (lf 10939924496) (lf 8707908158857985982556) (lf 13624500363)) (node (lf 32438747504683) (lf 9298275998224501112872) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 860285396368900132) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 93467883945996) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1597516) (lf 14161240211) (lf 14161240211)) (node (lf 1351829) (lf 1116992771199696950) (lf 1351829) (lf 1351829)) (node (lf 68725718556749) (lf 13154902084) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 115458653700116) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 9150341748868272947224) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 136353804124246) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 909830485197799484) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 8117477209723059650596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 7748542335944778924082) (lf 4765048839)) (node (lf 1400995) (lf 864776895462899740) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1044940126306500620) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 765686707202113544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 864780749122306076) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538124898317) (lf 105558217064492) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 1004418176631062564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 115458116829196) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 684626311150501904) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 116560715481146) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778319) (lf 15571083368) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 8707709960891962720276) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 7895990173451506008088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 1004392885984198664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 1044942878508122180) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 1062940778772758566) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 1062964968028782648) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 954855485616783400) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 801722103908155412) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 8117369107938839773192) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 10939367468) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 14227767340) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885273) (lf 945847187588923430) (lf 8120885273) (lf 8120885273)) (node (lf 14020102025499227422780) (lf 8707709956493916209164) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838675991) (lf 9664036880) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232307) (lf 138551351017536) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 990896933328093234) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 6936741473815424745508) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730837) (lf 8855301930079440338968) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565911115702338) (lf 891817738707189768) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 9150666052579048063144) (lf 1062958376529264710) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440961) (lf 103366038880306) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 12616958008) (lf 90119)) (node (lf 8117414157133615939724) (lf 10201169944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369674949) (lf 1004413776705437704) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 1004418179181199434) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122371432583) (lf 3408249) (lf 7748515319844572790844) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 6863008542915004121128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1974417) (lf 1004406080929234964) (lf 1974417) (lf 1974417)) (node (lf 16577880275) (lf 8560136001704948105224) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 1597484) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 14630469676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 189124053745688) (lf 1062972118746890278) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980599005) (lf 8560172032700990390284) (lf 16980599005) (lf 16980599005))) (node (node (lf 12282175639) (lf 1116971880478769168) (lf 12282175639) (lf 12282175639)) (node (lf 138001260044443) (lf 1117005965339246668) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 1062972119552196658) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 11006312484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3342667) (lf 111063828348996) (lf 1335443)) (node (lf 1269903) (lf 136349643374616) (lf 1269903) (lf 1269903)) (node (lf 15637995717) (lf 738667311078342668) (lf 15637995717) (lf 15637995717)) (node (lf 68726792233005) (lf 1062977068226936936) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033271307) (lf 89619861889040) (lf 8117513256112264724548) (lf 5033271307)) (node (lf 92919941079177) (lf 1080956277062467624) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410819158163) (lf 1044940126843371540) (lf 120410819158163) (lf 120410819158163)) (node (lf 2072805) (lf 7231862344203410636812) (lf 2072805) (lf 2072805))) (node (node (lf 3422724115) (lf 1080966176089964602) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 138550143057966) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 945860936517435434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 738671706507608084) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 9297861658262689251352) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570745373) (lf 8043744303011894837332) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941733) (lf 122610311200824) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 882795691481956388) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 129756465823826) (lf 11074084997)) (node (lf 10805780625) (lf 10469343260) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233316286277107722) (lf 891817738975625228) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 89620398571544) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082649227) (lf 864791188308672556) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 882810541331480612) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 7305676342096147333132) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 1117009268907638868) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 136351656640566) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766869) (lf 14966898758) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 7305712375291212873748) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 864774695634173976) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 136355548954736) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 891820491177246788) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 93469628776486) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 8707854092572713254962) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 113260167282716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458639373) (lf 860277698713649172) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 107761266884616) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 13087506460) (lf 3154255887) (lf 3154255887)) (node (lf 59926403915789) (lf 1135012667535654956) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 1044925280483532836) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 882782497342423052) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525703317) (lf 6198808649475800924176) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524816023607) (lf 954868679756578880) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 122607492333618) (lf 942181) (lf 942181)) (node (lf 1157563659344281792) (lf 8707745989688981749780) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 86322065875085) (lf 7822239225953552613400) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922720) (lf 14966390792) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145191) (lf 909835989198389318) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 103365502009386) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 14093533240) (lf 1106053)) (node (lf 270351) (lf 7896134288639582126104) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 990896930509520904) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1062960569982378058) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 3187075) (lf 8117459208518689669180) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757764691) (lf 891817739512496148) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 138549404860460) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1466419) (lf 1117024657037197356) (lf 1466419) (lf 1466419)) (node (lf 104575551798932480008470554) (lf 801734198536060970) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050861) (lf 8117459182130410602508) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282159239) (lf 117657408552976) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 1080980466318344268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 122608700391480) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 111061680865316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3408207) (lf 129755526299716) (lf 872488965)) (node (lf 1564823) (lf 9298275989428408090648) (lf 1564823) (lf 1564823)) (node (lf 1908933) (lf 860280996711710732) (lf 1908933) (lf 1908933)) (node (lf 139104396091627) (lf 6124949611188743929864) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 756694357259911184) (lf 8707908145663846449220) (lf 10403029131)) (node (lf 92919873962120) (lf 9150539916047970631720) (lf 92919873962120) (lf 92919873962120)) (node (lf 8929188018558074372242) (lf 1062972117538930708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 8117306059743079727116) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 9297996782744185028662) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1062972119015325738) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 765693304271880212) (lf 2105595) (lf 2105595))) (node (node (lf 87971199090824) (lf 7084306412609045069848) (lf 87971199090824) (lf 87971199090824)) (node (lf 139101174472891) (lf 131955623329876) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876133) (lf 129749620613176) (lf 1876133) (lf 1876133)) (node (lf 3490079) (lf 8117414159328276348964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 7748479285549995622450) (lf 13221601413)) (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 909804096918732812) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 6567779555349635563528) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 878307490654584856) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064422562) (lf 1116992771199516716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14295916741) (lf 891802892548751396) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 8707628891700623392780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046451145187346) (lf 14631329882) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407757334) (lf 105565599039546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944788) (lf 14093639762) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067577) (lf 8560090972305744085012) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 10200907800) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 630578720997998600) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 97867675353126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 909834881834975288) (lf 7305658333200028598407)) (node (lf 15369314469) (lf 131951865233436) (lf 15369314469) (lf 15369314469)) (node (lf 12249124504285601103884) (lf 860280997248581652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 141303419347177) (lf 120955406614536) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3154239495) (lf 878307491728326696) (lf 3154239495) (lf 3154239495)) (node (lf 11068532865973856059404) (lf 119852807847980) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108007568553951430) (lf 12819152934) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 1044912086343680012) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 756683907336044560) (lf 10537312389) (lf 10537312389)) (node (lf 35737953443865) (lf 113262583201856) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 8560280123490093989908) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 837753098675372056) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 105012487716872) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 945864779774967878) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 129753781469226) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 107764756545596) (lf 1597573)) (node (lf 778255) (lf 9150539907251877609496) (lf 778255) (lf 778255)) (node (lf 12027736550504384708614) (lf 1044909887320743944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1044950575089516626) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342520453) (lf 3416479) (lf 8707773033276978577468) (lf 11342520453)) (node (lf 57727112241189) (lf 9297996775047603634216) (lf 57727112241189) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 909808494965243924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072819) (lf 7231790286609372577804) (lf 2072819) (lf 2072819))) (node (node (lf 1224996691971768328) (lf 864791194952532022) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11289668611578869858322) (lf 927837185985052718) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139091) (lf 882810541734133802) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484317) (lf 8117477196528920117260) (lf 16980484317) (lf 16980484317))) (node (node (lf 1253401) (lf 702645107706527768) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 16643981388) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 111063492804664) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 129753378816036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 127556637229126) (lf 1409392645)) (node (lf 2214830097) (lf 7084306414808068325404) (lf 2214830097) (lf 2214830097)) (node (lf 127556637982856) (lf 860285394758287372) (lf 127556637982856) (lf 127556637982856)) (node (lf 131957302051044) (lf 8559919828922833928200) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 8707809069770579001418) (lf 13624270987)) (node (lf 127554691580040) (lf 136350717116456) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241820755) (lf 1004396186398179364) (lf 6241820755) (lf 6241820755)) (node (lf 16712130803) (lf 91268860657676) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 116553870311459) (lf 12013723795) (lf 12013723795)) (node (lf 12684927125) (lf 9150449851752004452406) (lf 12684927125) (lf 12684927125)) (node (lf 68725718605901) (lf 1826872) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 107762072190996) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 8043537104443686584344) (lf 3959644179) (lf 3959644179)) (node (lf 12953559197) (lf 119861129461846) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1004410481660166204) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 8117450188125295378468) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3178845) (lf 7748524321546269409330) (lf 1105927)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 990896930777956364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 91268592222216) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 89620667007004) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124898341) (lf 12482723884) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330671253) (lf 1004413778584485924) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 107761535320076) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 1135009369000869946) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297895580) (lf 14967079004) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034753) (lf 990873288056438804) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 6862972505321892069400) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 1004384089891045384) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642343) (lf 1004418178778546244) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 108862791794726) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293829) (lf 3408241) (lf 1062957271447273528) (lf 22541129293829)) (node (lf 88859811120682653817520134) (lf 819747494782402600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 14966489108) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011731837160) (lf 7305712368694143107080) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 100066497314860) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810471) (lf 954876376337989676) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 1004410480183771174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 7453331359479384997900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822122132367603810436) (lf 9297915697060171284496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511308765289750265880) (lf 119859653066816) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925349) (lf 1004413779524010034) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 8707610890496253411364) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 864774696439644184) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 882810539452432392) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 1004423676470984774) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 8117414162626811232298) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 120958896275516) (lf 1597575)) (node (lf 1319055) (lf 9150548914451132366872) (lf 1319055) (lf 1319055)) (node (lf 14430036103) (lf 860268902083624972) (lf 14430036103) (lf 14430036103)) (node (lf 62129722662957) (lf 1062972121699680338) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11342651529) (lf 3539325) (lf 8707908141265799938108) (lf 11342651529)) (node (lf 31338833158153) (lf 8855301938875533361192) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953392339) (lf 1004418175557320724) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072825) (lf 90169349013516) (lf 2072825) (lf 2072825))) (node (node (lf 9731940489) (lf 864793393975787578) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 113261375242286) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 891806191083634730) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 8707854071681992327180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825410057) (lf 7895909108658213191704) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 115455096930360) (lf 15906709733) (lf 15906709733)) (node (lf 3326229) (lf 7748434241857140441124) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 127556905664586) (lf 4630683653)) (node (lf 4362346513) (lf 9150341751067296202780) (lf 4362346513) (lf 4362346513)) (node (lf 50032947060747) (lf 860290892316508172) (lf 50032947060747) (lf 50032947060747)) (node (lf 1957999) (lf 6272559592575707807752) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438613270539) (lf 864786790262095916) (lf 32438613270539) (lf 32438613270539)) (node (lf 46734814781461) (lf 1004400584444756004) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 6567806579146423091212) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 131952334995532) (lf 14161436819) (lf 14161436819)) (node (lf 103366039732372) (lf 113261912113206) (lf 103366039732372) (lf 103366039732372)) (node (lf 51132995575837) (lf 13154115652) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 120956211920916) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 9297915701458217795608) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 138552827412566) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 1004413780195098684) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8707773020082839044132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 8560199075189475590194) (lf 9597689991)) (node (lf 1466531) (lf 7822284264148849655836) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 1044912086343999500) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 8707628889501600137224) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798154) (lf 89620667269148) (lf 85771571798154) (lf 85771571798154)) (node (lf 59927477723179) (lf 954868679756480556) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 990896932388569124) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 120955675049996) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 7822104113566684741648) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 119859250413626) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827035) (lf 15839256684) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 7305793440084505690132) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280084) (lf 95667712540696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115624304800) (lf 1004393985495842824) (lf 106115624304800) (lf 106115624304800)) (node (lf 108807751488355205487820840) (lf 1044942872669577284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 8117414160427787976742) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061023700435124228) (lf 3506545) (lf 1062970465587003448) (lf 9740061023700435124228)) (node (lf 100616656707719) (lf 11274649640) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023667) (lf 8560090965708674318344) (lf 2023667) (lf 2023667))) (node (node (lf 13892706443) (lf 113260637044780) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 1117009263874179116) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120868889) (lf 1004418176765280294) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672121417788) (lf 7305793435686459179020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838659603) (lf 1116971880478507024) (lf 5838659603) (lf 5838659603)) (node (lf 32439015923739) (lf 9150666030031676768320) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 1004423675128807474) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 7231889378995314442276) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730829) (lf 9150449835259330035736) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953868503918561476612) (lf 891787499385962504) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 107764085456946) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p31330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c29550d587ee43528f2c3f523c947e62d59164a36b0fe48da51a184ba46821ddc2450775446e2b0911aa2430f3489050f180a643c28fbc2bd1ef10c26143828d0b960c228fad0e7051a171c21b47ab8f5608628f9c03f080547c60a9888ba2fe100a3f3c88b0fcd47be3268676a3db049c52d51eb8b52102a8f4c62f0c621642887c1c9221d479e031806d086d0c0e3a583030465479603685d10845478e08080fd0055100e1f58402a3c30f3435e818706b9477e79f901f03a63b7a257c3f9095d47761e780f9222147260c491c8a3b7096402391b70aea038a8ecc2590b8e45b4007828c8f4f20143d351d78136091c0d251d58dca0e2a8e9c4f91561474627f84f91439473e32486470b2147361e6818706b122264458888a397472c8e689af06ce26aa8e6c37306da2a228e5c37506d60dc44f148c5a39623141b988eea3970dd41b888cea2fb171c2fe4b5180c601140504a918b6245f252dc3eb007e05448bf8402895f1a3c25749ff952227fa524cb5114c6296c1ca8a48a3931584361841d09e9471e2b090e7236e1b0c27a44af827e12ba8e2c75d227e46cc2c851c391ea24cc1b788d4a3830fdc30b859096a32d44572839715b50e361e5838c966f011c03180a095232cdc1b7836515212cde5508369166d46fe02a840a93ff27ac4de836313fd46f68d88241044a08128ddc135096146e68d991b780c60a328dac55f0ac212aa8d9c5cf0b961d2a18cc257063146c612081a496a30e6c1d08b50a35f0ba474f51ad87f204d425751ab8dca0e3289fc75d227d46a61fc84aea34f16ac07151a58b72016c2f1808121f721ac3c0c8590f011f4612d85c705110f8e1e4824907720f8a3bcd0fb0fa119ee07382fc8b7b16f433d834b0ae609dc3bc8864871f0f2c1c751a387961b941c751a18c2e02f4169430b879e0c2a8cfc3c9048a0f7a8cecebd1daa0b7c771519b8b2a178a8ccc307232f1954328859087ff0fac1ff4f1f886e11f421147c785c21f1a78cc993018e29c278bc19f03363a52784cf171e123c1422d8f1e9e133c5c78c84591e1146562ca8402a32709641ae828e9e33117c78bcf191e2e119478051919e66066c7314e5d9cba066c797518f8e721cbc36a518d831213ca8c5c03b2309462610d8225034d461e12a80ab058946162cc84048f8f11a42cc860307d60954052803b058a1f1c202480f90b2203a8c1c21b044a06b28c0d11502a11e7642c879ca2ff20443cfc7f70f3d45f602a80e2a1cf1744873517b912a225c43b43bb877645e63af83e4a2ef190c3118662a2eb1d4c1ec42c38b36180c12a80a522460b0c87a87b2a2e70fd42b1856108451f6644787d8835f06bc3118625173106be5788621161906ae0d5821d035d45c609f84b2869b0f141a6516f8efa20228b6c5a501c545ae01a8400a2d30fd403381050845459e2d29165809a038a8b1c0b308a145860e081bd08a1457e2b0863d005606ec119515d8ff2456e45187d08f43225c3d051598492455e0c481aca2ab1b8436f859084e3183c32c40e384b209c206fc0df0022038a145c25b0515454e0598452a1cf096c87343e787921d8c1f3515187920f9a8a7c6e30a961c7a8a6c1b50a25452e3218664a293190c13a82fca28f02cc22a44a58dce129429451458b3e182c31b5143809644140155141830e09240d6513f8c8e1d2a105c0f90496048a104c2090436082a89ec36f06d22cc2134c59704d144ee2df805d082d44e612381aca26f0a54133913580fe44ce3da877d91221df2898c25104d144be43787b6a25b0a8c133512b8ed6201a891c2510072448a894c2410351449e06c81e703e208ca892c4010c5a447e405886f910621ba08ec1f5023a03623e3d11f0f8d448e173826aa2431b1c0c9835c903f207c88fc88f100d44760d181a10465446e363819309e5446608a8895112e1e3288bc153222b1ee43cdc8730f351e1640f888f0f09444e36886d30e954446326830aa21f1b8c294510d81620362884c3f72211442e300845f0c59442630b80bd08a5441e376838aa20b04c40978232a20713b436450f78e3218e23dfd0f70f7d44061e78308a1ff158c32b847e8f8b061c0d247798ef21f1240dc859103543f63968665114243ee45188749027223c40f476b8ed6204a87cc81321ef223c433482990fa20a2878c3f321e143d644787c6a1e7117c815483d831208ca3b9c773107921a62dc84148edf1dbc43447df8ee61f7a40ac76f102920ee411888310751f0644887c0a1e316b426d840a860b0f3c18250ef8f9e21f43d147e9911e1efa3eec7bf111e1fa23e4c7dd11061f223c7c87d0f1d18f60c68191005518e631e85770c7143b60c7818b005543ae0c2818300550f961e483e4a1d3039c08a50e780da0a32872c7ed1146224a1edc3c107b5438e063810ea1c33af41738feea1bf3a7c7cb82e11ef1437612d82ff0599436e10e8225040d436686c907308ba41e286cc46108ce41ba86bc241030e06b286ac1bd03821152869d0d320f611a483750d388c6117483b50d1843e089c103426784a2099a867c6cd033e282a866c7370e5e06fc1c650cb8e6e1cd4864c06500d208ca863c04f08153dae25c84c11ed543161f584c507fd3a4686190c5005e00cc74850c5a18638ec01c8e2aa18700c401b803d1c59430617482df1d7942fe16f82e51ef1) (ReplayFast.packedGroup 6 0x4a9e116835ea54b127c88d51cb820a472a951c78910214a8639386fea53f178c94ec76f10114a6e39f871ea533013c8f55261808a017c01547f7a4c211ca0eec14903b9144e3fb8512a52f0f6c0f087a510014a569238402a4cf1884933515f81ae457a949c1bb037a00aa948c18909e94a3e1259178a51b213441751a3837e468a945c7310e721c7a944c62d10e31e2443852878ea60e8c92952859dbe3b5c22c8eda905b20b42395283857a3f9a940c45d205d49fe35f874aa4fb10ec93dc64508e51a26344874aa4f3091493bc76507c949d632282faa4e7178c938c76f0f6949be399830aa4db00ec069526ba4d6119c2309026a4d740ac22e903ca4d309040d6526781ce190c3c9526583660e5c0f05263874a1d4c1ed5261a3fa044a92fc0e7022549760d986db0701496e30682ce907b158441e52598ea6495e1ed86ff24ab21843fd5253847e032c91a525182c6055c015524f857a0e02333c0e50426199a926c1670355492e182830b0ca20b4a924c2132469491e3de8810a48b456c3c552438dba10ec2895241a1da0d7a91fc6ef0a5948f61238122a477061c1ae523981ce48d291bc04b01b548d61ed921502250c9e37481c3064e0e42919c6432432480c33152238c421d442a181b50db210ec37f92230a25227e37f87a78f4e227a918c1b90dba0e02087c295021d48be10f822d034d48b60c3835ea457018c14552298b8e0a2a913d21507b548960e0852aa4471fdc44e522185ce448c897862ca3ff09040b38202912f1b6c44b8643057a21d48ad87ed23fe0bea90fc1cb0dde14aa90ec14903bd486e3a084f48ccf0e0415d91008cc3199c3918660a43308e490bc75907b548563c88800a42703e488052118c7e11fa907c187035148364318664a417010c904c0b301c1481e371852aa40b1c841ed520390062202900c36f07a947fe10983808a2306d436c848d0a2147f6416878aa3eb193488051cb8cae44028e3c64505f947163b9880ca387218439651b9845a06b28d7c29d1f2946660ad81a8a32b09148a8405f80be0184119518b8eea1eb28c2c59f0bf945de12491508f27044c3318793110145d600c80a0a2d7106c27a514d9dc241341708feca27f193418351379ce61664733512790c21c0a892c25b23890c0e1e78302a1c7012c89350c587d64492184c25b061127fe12d91f48b7b094c2de48c5879e4662452c25b2371228e01991369143096c8e348978ea245da44ac23721c52246234918a911f00d48ca46e18dc244fa441c8c5238521f617291ae8cf70f1c33d487ba39627fa439c3c122e921a61f5918485870b9c161486587d645aa42dc559229921661f6886884d30944134411d8086047218bc257062d098e128826287bb0f041ee42fb878e0bea162c255058911261f7844890a708fc874441187da104220bc3ed082d0d3e1e2834e84ef094c13b42fd878e0bf217cc3c705f10996128826484d70944135431b84ae0c6a1ecc3c107b10f5e1e083d687ab0f041ea440187d61002402c03f21890ff61f583fc880b0fac202449987e21262209c3ed082510561f6841488330fb420c449587e2125224ec3f10939125e1f884968a1f156428745138ab2144a239c55d08e51ea640287a8900720144014793900a1e4a10cc85b04311e9642d87a49057216c415483390b620ca3fbc85b10a51e4642d8790801b1fdc00647bd8fee1ef23c4c7f70f111e0e3fb87828fc71fdc3f1477590b21dd2424c85910911e1e42c8786907f216441f486390fa21ea418c87d10611f5643e87d48f9f21f43e7412d912e04b2430c8971129213644b884c8fdf225c3f747cd912e1f3242fc8a310bd1dde4518776905b228c41647ed91461fb23f2c8a30fc9211e43988468feb21cc3fa48239106208a422c89110891fae44887ea8f63223c3d84769911e1da241bc88f106d1cb6452872c90bf2284396457390c215ca42ec85f0ae51ec642e85728f5f21942b947ad90c615ca10cc7af04311ea63d882188f2b1eb410c47778f520862096c795025900363bb800c8eeb1dd400647718ee200323b6c76d00191da63b4800ca3f7014c26b840a87030f0c1c045118ab2144223ac55d08e911161f78444888f0fbc223444387de110a24dc3f109353dae2628f6aa3d70fcc8f5510f8abe443a8edc2a723b5476615491d8a3ab0f2c8ea4b37854e2cda8dbc25b236d431e1f990c6a37f0fcc8df518d8ac246328e0c25d238146ae1e591aaa3770fe48dd51878c0a461a8b0c3f722c1458e1fb9162a2e31a3c8b8514787ee451a891c59b2245454e1fb9152a2770fb489d44a58abe1292888c3cf2221441e1e59106860f0f3c183430d879e0c3223fc56308fd0b3612e82cc85a3097416842cf84ba0b3a292c55f0a49102e1f9840a88af0fdc22b445187ee1142227c3f7089d0d6e1e6835a86bf0f341af4361879a0d82255c3f909550e461e5839087170f2c1c5438987960e22146c25b05190a2612d8288851f096c14742d384ba0b4a86ec0b521b912ce1fc84b2895b0fe4256428784b60a1a27bc56109ed13d62b084f489e715842794359879a0d621aec3cd06b90ca612f832885ab097416a442387ea108a229c3f708a511561fb845489630fe425844ef8ac213ba278c56109e10f861e483e087bf0f241ef452d8abe14b2294c55f0a51149e2af85268a57)) (q (ReplayFast.packedGroup 6 0x4d3e0cf8080a69b4a54135534b8b7210429a4c515228d4d1e0558605088d4d1605380d2a6871eec3ce9341833a054299fc1ff07960f2438d83bea67716b499d533d8d061ab299dc4d5218d4ce61e583cd027e1a3c19453378c1618ca4ecc3cb079e0f244f689d9057a271a99ac3cb079e4cb2999cae506ca2b3a998c3cb079e496a997c0a501a54cb605882cca657054488a8268a65316e4993c05b082d4c9604f81aca64700f40a89321a22a44c298fc7370e8a1b5298ec5b923354c6e33e93198256126298bc68323754c560b681a8a61f0f341e792eb80c60a1a1e1c3c30db6217a972c759246b08fc91a52cd80820ff4959d24704cd1a3612e825b060d1a263468688a56300f4131527b8baa4acc21b525d8c1a18ca911c0f324f515ce3b98572a42b06240d351c38e621d0433b519984920f7a528c081226644c244fc1cb0dde14a23e5c0f501ee00aa105d21507b906c612580f925d606c424392ef16bd06c612583e7090e03e410580b114a206c412e87cb22a20f7c3988ab512a60eac169857f0aee18348e1916522fa4c1a3e5c24b07ce121c07c820b0162294418081b10576097497787cb22a20f7c398873507260edc1d592e505a615fc2bb85890c1a470c8b2917d23324ac49669307152a488c55c47cb8f964c3c3a8889ea4471b6c1e18751147a2a3c555925d0d66488a44fc24b07ce121c07c820b016229440d8825d018245441ef8731076e0eac97282d30afe15dc2c491c322ca45f498a8a3d152a08d444f854315494c561ba8fc2a61f1f2c0d8820b0162092c1f392ef07be2f2c55c83ab06ea0b4c30690148f974bbc51482bb0416030412583df139e0e4c1db83ab05de26844f9930f0f95488e3f7855d24454c4614f8f94a60f450c7e152f38b3a100a958c3c911261f1414652238c821cb28e1c04300c62cfc8db5199875646841db824b01f2082c0588a51060206c423f80e121ce012c3e2489f873e227a8a1cf97054241327e1ce6320260a8c7c34b3fa1da00ac18f835c94a30c2c39983e50756492a44cc63d09e9224e058825d2285222605880e08363082c058824b22a21d8c3b283df076e03e4399830b07560b4c2bb809d090618342c4858704f646841c987350e5e1cc43a683c92562097406092ef25ca224c59f80130096013402783290572175421586ad23322d7c7e1852d0a4a13bc0d8852f111228a451289f313d22874508870307861b6c359855b0c82470a444d0ad0e06226444e88890f4a419c528823503c1419e359836d0d9d3f0e25a849f09963f0c8338a29215b13f45df5067a0ce42b41b690e59d0a066c7ac50ad94a2150c59d50679342150c5034fc39f8642b47b88e8d20fe419c2ce819923d92d7e98881af16112cfe169858904ba00ac09c93069127092c8a8876307be082c9728765076e0eac24183930e9a4ac415d92ef25e602c4169860d0b12161c2bb82bb04ba155498886ad23322cfc5288a6f14da29641e286b30372224a59fcb5f21ca2d145a48b3f24462cea872c3c50d664c545e48a250a760db483f4b5f978a2d7c36d90e4a62b06d44498b6316b2488c5aa48938ab21b741c087ed0fde224c39686fb0c822e92989c04d05714bce56b8b0d1612291c58386dd24ba14ec3f68893035e1bfa105c20b013a4bca987c7ed24b94c361b6817b0d660d3a979c24b01f2082c97592ef25ea1cc439787330ec61d9418583df076e0eac97952ff9dc20b9c7ca52fb9da60b9c7c352f388624684031825d25f60b4c2bf8589051a4bcc112835d063e4bfa97dc0b925e74c3421a809b25e64c3c97d9311835e2f243138b94a5f718e497d8f090aaa132c29652fb972a4bec552530f8c72273c5848a7f06ea06bc2ed9080a61b18e45e38a7116162e5c0d7930b819e3b8a979c63925e54c2627e84ff175143960d9838121ca1bea983d1a104ba14b405c81c505a616240155305832613da981c1bb040104e609e813904652c463128621162127464ea862113a14be697c862514594c0624f84eea5ff024401552fd82e6080297dc5db20994be6313862314114bde91d8187065a06a297ac24b22a14bce2ab8f0925e34bc45cb4f09a4d63c22978ca0709fe2e32972d2e525de2f2c1d58b610db60edc53881b316160e4c15d8381090e1fb45e388930c461d4496086fea5df0ee494752e5a5ca264c976c24b01f24bae880873322a14ba6007801901c14b9697292e7876e467a972c10901bd4b8e0df83b10401495e3a986d90a6e495a970c3cb037e08ca96fc1bf071d4b7616c8cb8a56b3e2476a82d91fcd06060c092b4a5b70e54918c2bd24614b66058860d05a14b5e3218395057a0bbc3e587cf22b61ffc17d820f242d468e1da91a2a5ab0af41ca82ef0f961f3c8ad87ff05f61c8c1ed52d3837e46aa968c0c71d3d4b3e11b87510192499a966c10105060c2a965c15b02d600aa964c04301b14b1e24f84f2a58b016413b52b98cae4ae2961c6d90dfd4b065388543172d4afe0c984f4a57b478c18552bb87f20fdc29346678c7e199a95cc10506154ade0df8204a56b1ad41a65199a33206b40d5816b21d54666045809321d6466401548358f5220d2959c071022947f68fe8114a5634544957c7310e664aa244fc1b30db6227c0f0510d80964432956c7a70df94aae0c4916aa54f09e418383050e824a9a954c2790616) (ReplayFast.packedGroup 6 0x34223d7c81b1a921ebc33c867d00820f341e7885d05220a1c144930f10b200642bf8c090ed61154403851508021194607485d97a601041e683cf10ba2f8460482db04ce1eec40784010806119423484b5181e2fa45e6485d80820f341e78063051e15fc18a82670f76203c6a6840108ca11a46a9934918651ebe40d804107d621ac12b885d0f5e20543de8859052209a242cd35b079a0f3c1438289261e015c00c857f17fa300c229847110b1206e21c881b0fed21ae9ad83cd079e16cc2dc828f00c62ff240dc73f07961d241e683cf062a15fc30c828f00320b323fbc45b008209ac3d6c7bb101e100218ac3cb079e0b6c1678d088627095c9ad83cb079a0f3c3d6829105460a1c1448cc7199a33a402b80190afe16042d983eb006a0b5465a86030626334c229847110b21dac40a880710ba219433e8bf319b10c4e30183eb04ae0f2c1e6845b0156100440387b10ed20c541898b2a8f5b349c3fb8cc719d2206c3d68cd2903700d42dc805b08b61004403881110121dac3c1898a8f5b00d42dc805b07da095c5e98cb50c06206c43587ad0bc619e433e8cd917e6100440388110ed61e0c20b84fd01012fce1e683cf08ca11a466f8c2509962fa628a80b30962115400d89dd8afe0a3a40dc0350b72016c40d8781101e105c04084fb0805197601a87bb101e2194234845b0cb91fde2dc805b00662774134465d8b72016c3d987bb0f6a1dac3c0876f10b2020403f85e1047603a432e87f697a70f2c1e78a038c2e02f416a49dd8f661eec3da876b0f02262e3b78417010213f42f142c18b5a0b042188be28edb2fa45c842c1858233bc3b6898a93b7282c468cbd316791db68788071085e27743b691bf099e4d6c39b874526c6234436a90cf1bf123462708e170d46433a3b6c42f26b6276c3b6933911a2066c5f984e11406385c1518cd897e74ce46fc8ccd1bda12ec3428c6e94074ce402d84e10102385c6908cd891a3326c2708c8e8edb276c468876c93b700cc0188c6691a301c421789dd26b60f341e783c90522379c143819b001e27dc4f2840b06c6133c9b1476da6b610bc03889dd17e6138426f876d194e319c2dc859711a213f493948d19a86469427c8a028edb016c1f683cb079e066c4f789db11a202043be87b5182a33946c0812704c61db415e80a3059a34b260ac26919b21a0c26791a90026102a5f9c7370e8a37e46478ccd1ae200c40cd82a3188e13e436a8a0a97d32e5c27e8a0697a70d941b68b6a93bb08bc11081a700a64da4205498b85821d14677935b045e13d45c842c199de4d6c11783cb0e6e0f343a283cf0792262c218842f09ea4da45e982870512015c00c801b0afe16042d986d505aa0ca443d8d131aca36445f784cf1b3a4d8c33e83ed096a105c40e88190ee60b0464084d126323672160c25507960f3c0188127033600344f882c113b92f4e677898b086210bc9b4874526b608bc27a84b521e24db47018c15099e13549ae8c090d462f4c09484e1181e16e45f98be90cfa126441c8815082211c49ab8c0326ef14345db4bf3981e2f4c1108229065e2fbc5f982050d9a06740eb89a49c07262c21890f11c054dce09381509c0710bc351829126d212d4267935d26e600c402d819b01021dec3b588371c06385c270812926eb105c2b684989c0716e442c841708e213849ab8e030876288a9b9c74526b608bc27a8ca7193613845de86cd19014dc63b98818a6df165c939d27304d14db6677935b0e6e1d146fc8bfd191e1b549ad819b144e1b346c8536b806609a29b4c22f044205b40d35367803203729b2d13301014d8e6c884e11b394d8627e898ea65744cc1334de7994e0a946404d4380b616e4040877b0ed6105c27084cf1935349e9ad8d429a431df43da8268997b066c0404c6f85460f2c1e6819b188e35c419481252655311e093932a983f066c0a8498ba6b608bc1e58221079a1d141e791bf0816003c0088013005a014c024804f050e0a3c148857f0b0216cc2f682d51a42114c22a84710906142c27a81a72352262c60f8c51188e2f340cd84e10976284a4c5c745045e13d48d483cb079a0ca46f383ed1316329c5e98c6718de31ec64d859700b6094416c80a502564d7c133498b87da46a44c580a5197a4d845ec498b87da46a45f08d27197a138425d80c513154d861f682d9014a098c65e87b318121dac27084109bcf37e468e8c8f199a35c46f6859705b2049c33e84bb04ce126c41f87ba9a430f2c1e68329045e1d149b08d2107de029c6f39363197a37e468e8ccd1ae2165c12a860505b2099c27a87b323521ec433e8deca6c70fbc1e583cd065208bc3a28bd917c230545f482510c0a0b642cb84f504ce46a43d98d791811379e1f783cb079a0ca41178745194e319c6378c7b0b2e094430282d909ea099c8d487b3193635e633e87b0997b016c1e583cd065235e465a8cbd04aa049c3b4819b0ef602026bcc05b07960f3419482511bce1dac3b484170252049c26f91a91af1379e3bd87b300fe032c9584d21992a379c6908c0319a635cc1f6825505b2029402d812726be4ac29b0cc5d183e311c61b8c4d179a309461783ed04ae049c02d80ab04d24d7e3ba87baa6bb1cfc11484cf09aa14a29adc3cd079e4d662e8806d051d4d5e1e683cf26ab113c22893538afe006414751478c16451a9a8c01901b5))) (q (q (ReplayFast.packedGroup 6 0x35c61d991aa9ad71d8436a4d6587fa34b694e85e09a3b1654689c6cd0536178a4c9d3611325303e0538461181d337e16c8e5e98c30b8c6304cd98706468241fc83f0fc1334e9b8849499431b8c2924c958a1a2e2a640c60d0c7531be306863698c3074c88b826a98bb182c2294c578afe0a2a628c61708a931362a781c10aad30fe2a78557187707042964c3785464daa20ac5b900b61052617c5b90bc52ff68c0912297a711a42004b138d8e4c1239fc02101c1002e61b800b067630fa005cd130082167413587b321ea1f643dd880f162631bc6268c2f17a609745fe88130fd204cc39f873704521d1461d83430526002c18c856f0ada19e433e827718a2001c1fc91bb0a1614ac223845b18c2169c306871710ba164431985e50da9002e12e813300160024095827718a215ac2d985bb07f21a0c8dd8c5d0a161684223859108b618346304c4d86f6461c62684c10972315c628868318f714548dd4c6f80821674689934c965b01049794b13896a134c26c840518a2315c33e812b08b20c6c1bd8bfc959734f45658cb9162616746374b138b3a010425a9294959734f468e8cb905aa30cc56584c11596131499f8ca09597337c64a8b1318f604cc565834319012c4e2ce804102660f2c1e48cd919a6049c56583431b5a1c641df81cf03fe054c6d1879b08b220342024acb87960f341e78b2d16260af45654cd38b3a010409983cb0792360c38c83bf03fe35946be829308b2334c8984cd98b3a010416d8cd899df101440887bd04d53256677859d008235cc64a81271a5a383416d934c9a5b1674020813307960f2438c83bf039e35ac6cb4cef9a5a33bc6af4d6b82a60a4c9904cef8e3233ba690c12b1a4135362ce8d43808209aa696c2db1a4f1674020934c9a4319f424d4d1d85aa0cfa68bc45b0c0218b2689c2d705ca30bc9988c6099df169c674c60b0c75337e99a8d0899b309ac22d8cd38f76203c2024ccd8ace100a647c5770b0e1ab2644c56d06310b5616a833319710c56338863885ab4ce40998c8f0b3a166c6208dd31bc20cbc19a82d51b1636cc6448d17052600f418a82d725621eec3ce8cc789764d0265ac6030c5531be0208c6f226132ae010801301b9329e009802101b531be63781329937100c8e28498991f0cd46398d331a7a131418a813300820a4c9a19130862b049418a407b80b2066403d4c6f852634ca633d29504d13066262840285ab0f2c1e7860d05a930561738266981f14342234c09a25e18aa601c0d30a76442a5fecc2f17a631325f9c5b90bc12f6634191a88f5b04a40a842c18f5a44c2099ccef079a0f3c16081330fa20aa41558d331a7a2fcc020803517b12fce1e683cf0fa20aa45f98cb897ef19c48a24bf38b3a0f341e785c7051e015c3e88291055644c43dd8781269e2f8a5f7c19f0fed0c561e583cd06292f868b784029317010494a8266891f00d4201916f00fd0c4e020831282670b046778133091e4d6c21b486b86da0dcc56348598afe18ea40dc3cb079a0f3c3cac2cf26a60b322efc7810fed123e153930e82670b04099848f0b2e1654663448f9bba16746724133826635621d4c7e70f2904ce67782c1197204cc1d486cb0b4e1a7c40d885910360f341e780412262123c3da876f0bbe01c44c585b305720a222efd35b079a0f3c4358bfd0bbe018c32d828f13bb15fc319498b808244c43da876f23350ea667782c1197204cc1e683cf075212d44c58041080620443de913105220a242ba857f0d5218ea4c5c2c119de169c354885905220a8c9878bf690b333bc9ad82c11b8e16e442c87b50ede178432d863890b30f341e7913100662fdc31d806313b90ea667782c1197204cc40d83a910da1ef48988265008200f464493310676345c16b8db290370a4415082a3261e2fba1d4ccef05824d6c1d48dc70b72178467782c1197204cc2d3865b0fea1a5c38b87191b6618dc9ad8dc707da094439f83cb04520f341e7857f0c1618341478dcd0a56345c02b801b00c602ac16b84b106522fdc1328dd31ad600cc3d9812b0ed11fd62d386ad0b0e18ca1d4ccef058232e4099935b008244c43dd87b9101e1fd4201840110b24cc468e881b191e0cd419d898b1ae236e46f9837b05ae14fc29e83a89037169c25f84c71bda37cc341881a90b316e42f08cef058204cc65c85b9008244c43dd880f0802100c3c087b30ed62f8432d83cd079e2164031828f17d315d42bf863690b3262c6078459057221625f0c05b0fee13ec20b4bcd8c16454a4c5c5a7079a0f3c38b86ad0b020a241478063057121762d3881b8e2e1ab2247c041091e44c23fbc05b01011976341813509a646a2247c7b50ede4c72189d295226104ce1e583cd0626206c698813300360c563428328826734c469e83cb079a0f3c1478581065204cc143829126724d6c32e8315199a37b42478c8e8cbb33a470d8cab091f010413484bf25290c561e583cd079e0a3c2c08329004216cc2bf8287052232e41f58251008209a43d987bb0f6a19743b5880f0ede0c543fb8403080217846a4861d08a621743d88471091e104240dcddd19ca389c6c0804126720cd470b832f194e371425f82e526990c4e1898d5885ab02c416a47af88e21052189c313197234f49ad80410f5e30646fe930f052236b413487b50ede1b3498e47af903635245e987af0c06) (ReplayFast.packedGroup 6 0x103a249c4bd08b23252207c789081e124c63b8d5d21e2165c37b8b8b1bae33dc6c783351ade19f4095834306321f6c3ef87c10f7209dc00091308f6f0164528440f98ee1bdc3c4840f21e2375a207c5630ac247943c48c7700ae103c8788d8f21e2372c2af91471ba235749248ddb0a1a15842af86cd09c22ee23c4c4931aba165c63b86f700ae157c0208c352262451c3dd880f0802100c92484b91c2a116470346f789a636e2249cd5d054234da22bc33d18ed103e8788c4481a714345ad405780ae365c02b845701a631c46ae84930b26103c26b8c9f0dee386c646803b0972228c20146f788ae31c430182e1014a164c26a8ae91919135e2658db2881f103c0698c6b0926015c22b8c7107ee15842af86f7193e45c46d98c7f096a133c64687c706f6135a37bc49301a63294235848b0dee13742b08425192613845c846f7892611ac20780d318d6015c22b8c710c060b846ae85931c36323401d90c50dee135e19c8c8681a7124c207805708ae357419e8cb709ae338c06987b71995034e01d846b0c060b8405285930abe13048628401100e204441b8789066a034c65f853b1a422eb42698cdc89af115c65b860305c202942c984d719962ba601d8469218a1bcc6bb48a38c060b840528469007634aa412d29d08011ede26d8e1a892732bc6b4840f80ae35743db840f195e209424991171c3d20962b085630b7616e468d4493904a165c128855f0ac6124c2ff844e904b115c69787b31049124e1f887b10cfa361a207c40f18ed124602c88a2881f343430180a500ae115c3db8d2f007235742cb82510abe158c88b8451089e354400c857f0aee45cc6a385b9081e11ac2348d5723f63502207c3f10ac2157c2b18aef15d22bb4249840f0922462a26bc4d71c35343602b84571a1934be17382d91a5d1ede6cb805780ae31dc6a19249007235742cb8d4b1ac60b9c89184630c02029c26c87b69b5b16c48df4d7fa53a100a6bbc55f0a9e155425a81cf080a4a8c0694d69867a33aa6a1cc77067a32ea695c55f1022202c3c48d2a8f6f157c3dd87b70f0e34ae43780d30c5a073c37985529a53165c8964d258b2e099a68dce0123ca341a681c1fd0abe13647134cfb8c1a0b4a659c4cd1b7132662dd85b9181f32cc8f28cd098074a8c20048358abe135493a8dac88e720d42394b8b8ac2158c2dd85b9170733dc8f28dca926f479421b45b38cb61222220c4311825014e02991ea84ab15842b185bb0b72340c8f28df680af095460190f1181e32646ed845d007635742ca8db31c2a029c1f785610abe158c67d8b8917162e0c49b84050922124c22088070ed21ec402b840f0b6533ee6d984b91c2932666078c99098233ea688c55f0a6a2e4a67dc461171932662308db30abe375c2868b92981f36cc7038e0b1ba2119c25e8b8c980732646528db3193e1434230855f172520962cb826b807209aa12ac25518ed15be2868d2084ab357425a84db09a6300c68880a504aa15bc70a8e0b1bb60fc43028595007611742028807102220dc19a8d7f025619f424c800d0f62138402b85b38b6645cc6fb456f9aba12d426d84d3180634440528255104a381c6e885950076119c2028807102220dc607856f19f60cd46bb4cfb89a6381c1f884b50ac2158c0958499001a13846f591e519f601642168c06981f20dc1f880a504aa0cd46bb812b0cfa126400687b109c2015c2d991731bd520963028c0f1bae14344124c0f8c0a11842ca803b080a201c4098c0f1aa1344668d8d251a5234ac2ca803b0a1a483440388371a420cd46884c0389a6136c25a8d691b7e300c6eb8dd11bb614343008825981e20943b98d21066a35ba601cd5d1806350c19e8ce29a870fac44882e71a85300e1f58891101621bc4088789100e204c234803b1aba164c6a580a70c02303c2238c0305ce0cf466e4c03814e300a6dfcd5d1c22389470f8de508ba14342ca803b080a201c41b8d211b0f0cd46c34d6989a6136c25a8d5d1ad20cf46658ce319ba335c2ca803b1c2e36de2868807106e348419a8cbe9ad3169c6ae9319096a136c2698d690182088c11582071b7e375c6e88ddb1b6e14340ec912e9b7f00e42cb934c9a87165c6a14d698072165c17193211b6e370c6e08dbf0a1a385c40388371a420cd46b453218b4e4c6638c8c80a60b4cbc9518868a52f157c2b19162a52b1dac41b8499092e15b421d8410a50b2ec42b093089b5b4cec111822b0abe43c46d652758e36153a3b8c7730ee149ce2678db290b315d442c4dc58abe3712935c1510f3620341ff52498e2e157c26c854ea41b1174202512f8abe29b26a1d2471a85445e2b0855f0ac6114422780210b0e12ca867c7350e861b5222bc55f0ac602f430b84569c4f1c6c2a94e1b8abe158c228844f002215dc20546fba4aa1bea6cec5610abe367270bc467080938360b982049c070d741af83211bfb0a042c84df99342288c29d8a289be703cc93a4deda2fe05326f3c503108b21144044de183f6037a6eed20d0ffd374e92a86fc9b9b4cac0424dc7896a12e46dc8c549b8b1c5c2a74db98ac2157c6d14db38d0646d26d6c2010aa1368e09a84ac9b3b0fe48b84c2d989647946164d978abe158c6c8c60b089d362e2a180c9046e1d441d29249252d360e37781cb071d360693592849afb3a4c79d845d1e6d35ce12d82590561)) (q (ReplayFast.packedGroup 6 0x449c9c0538384e60ac29c0c3a306e621ca9bfc7c105a202d4091537d874a291a9bdc14903c54de62a5922487070e0c16753778c4e150c0f187a70e054db618e9120a6d7064c1b05369876e49e29b1cb0b06da2b329b0c23b12e54d7602d932926b71e2403f4c71848631c29abc18d09614d4e13c82b0a6a308941b0434d82f60d32961c52b0a4a07148d4488790c2221a92ac87324aa4b0a9a6c5b926dd495e2bb857524ad4d0e02084049b9b00cc6e65127a24e1fea869d0d31de23b9c22d8ee8957f2afc1b989c08b7f16fc20c5341806634a402d9134a67f064c1af52b3808244c20f2c04103c948ce12080dea17348cc585420da1723c8422e90ae83cb4acc68d41e383c608340f25339819229ea992d1e522d20c12990c001080127f61ba89fca63301a41465201815e480298bc0b301b93efe7dd8eb308ba3efa988d27d178d4afe0e58390a54701b41455285a2de021293eca2509fe2eba93ac7330e821b52932c4cb09dd498e21684f4a4af120c32c5243801e4d4291cd1e7051948ce27e8b02a41b07e406f520183da03628f9c0af03da0382582ccf316092bfe57f837315bd46fe1b389c2a31713f4403876b082d45c68a8824501bd45261168122a25f07fc06f512da2de2192867c1bf0719431607c83049c4f389c7da84631d4d389e234845b1d55389605880dc9c2f2bd4569839915b9385610d82270245382e08f8df7808603726f5c2430401376e23c91529b8f34b42004db98aee15d46dc4dc395460e9c51b4dbf8486048a6dcc301051600641684db786020b3a289c7530a252ff601c8bfc80170b540054b5b8b2a2d6a03dc29900f536ce01d8bd298c300e46304c47807a311a6d4d2ff2099369e3ac9232912f0e7444b4d9d847e48e2452d30f114930e68e88c38974f16745d34c15807230526c3c03d226135ee2ca91f29a3b16ec68e4d178b32345a6bcc0f324f914d60dc92428a2314d42884d77847648026b4c3c72291346e2ce8d1a9acf1d948a84cbf831e32fa6a1c3a124311bde25a86f69a5300cc6944d118a7e344269bc23924c522461f58890911f0fac4474c9b808e326a697c14308ad34ae269931687c71d7c1f14d1b80821002686c59510c933fe28a845499ef492c1664a518b2a01045284cf38d8e4afa678c5c10b861d2a1a6c6b3069933be05880ad220133ae0108013024207dc06d4ce3838214a266bc225043a080a663c067046532fe13f835e996f0a949884c9b855a45b2620c133052e0a4c6d4400b80163102643c133052a2f8a638c56301f608ca633c6cb0ed9316e62d846508b6425262dd08908be421261cca2709f62ef2616c617017a152c22a4c298c9e164223ac0e90c8211d2609c6850d59147605d851d08a92e9e0208cee940b02c4169499f8ec645da289c5370db24b0c92b889d041a144a37bc4bb18cd15ce11c9264897b0d9c1b28a26888312f493986f7088220d470a44418dee2ee42b984bd04aa13841188561044608ac41a90f118ee080c50284410862069c609819b133d281663b82310ac2088c21881a71826066c502444198b600dc064844100b6066c20b878900f91bde5dc8573097a1584111822b0abe14bc37b84e121e2080c50d8b910a722eda50dc56114d51bde2978573097a49cc111822b0baa315402b81430406050c0ea8231044610c40d38c71181915ce25e8bb924e63544939933b21e215cc63b929709c210c487882310ac2088c0d386f7180e283e0cd8a1c8def15842af93768ae731dc94b82310ac2088c2af85631c2a382c2708431034e304c0cd8a05143610ec507456f89c212dc5d344bd990e17546168c770dee115c02b8d410b2a2ee425e8c3918aa30a46e3867d025613840208c9a897b321c2ea8c2d18ee1bdc5dc840f08ae35042ca83ed04aa4a5c2b98251008212f44038811101220dc3de876f196e15bc1508da11b36359c6d886011af115be37b82550ac2466c8e98aad0d9a13646d08d9b1ace15bc6d34cb7852244c22b9c3ed197e33746758cd704ae138433e812b097218042b94ca5906e126264cc4e1263512f62af8403096a12f425c84c11c29321e616833518ed30b66a08595185a00fc20188110f7a321c64c8d9d066632940948cdd04d20a846d04ca5985a165452d4c99990e3504616859514b6049464c8129024e35ea64cc5610abe325634184b2990f067469b4c7f8002100a2b9c573093131c60cd89a0985b12ec61684b518cf36cc2628dd6985b20d425a8db3098612ec70a4c0f8ac2158c6074bb98ac2158c6a391e519e12e0e2b0856317052e2e25a8aef8b5a431a576c2a7008e038a574c129198d2abe3be87988fb7202c4378628897b07ec2a842558b7216ec2ea8aed00ae1f6c5778ae9097a12dc25c825526762e2a25ec5bb0b721f7c2ea8aed08ae12f41508c770d9a1d0c39a86d50aca2d6c5c582310446136c9428a17264a2aba5adc04118cd2bbe57686f718ed2bb61188223028606a42dc85bb0fbe06743a185d50e6a1b543668a2695d315842b18cff23ca37c2528c2a12261228e2b08563180247945ef47df8ac2158c6ca91e519e51f6e2b0856318591f1e2c385790c7512f62b085631931103e63b845700ae35742af86f7081e3374614914721e2492466b8ccb19c6165422c84bd1b6e0ff23e0c0b105a11ee61518be68f131e0c40e440fa19e) (ReplayFast.packedGroup 6 0x1ccc92b873b03ba0ef438f852f229e1aa412192f50c7e4b4c24194150faa50da175d0bf1fde0b5c7cb41dd8e664bd492b82910b820ecc354871b05d629d40ee8a610a7e2dc22e0c48327ee4ef4396873324ae1cec38f86a90aa219649ec85c104e224749c98a49a33a29247f382e12045292616e90c11fdd24762a8873325ea1cec31f812126764e4c4d2826d01c200849f880af0a5a46a427484370baa49f45248a71178e408c6ee891ca4fb294c93e93d50eae50d433249a594a64e4c9f38a49217e49f49ea87571349294e52993f8a7cf3f9c81182db1f114eee1b98a06a7131cec39993e6a43321ac4e341dd872607728dfc483277937763ac8ddd243143be1b390d28cb30ecc32c4e8d84b209b40154b5d8e761ccc1d98d830e3e2c3e354855094eb4f545b542eb8e761ccc38f839305d52696a1a866285d70cec175499990d646fc4e948d587660e3a2b9c99913490bae9ec863f0e8223543ff886305d615cc5788a470a7e2bf22b9c57327122e5c5328b55140e2e3458d8373029229d22b9cb0f14dd0bae9c9874111aa1ffc43187fb0f9a1fe48ad88010f4a18fc978857305d62f1a2b9d27d16ba18942b98e8d20fe067c4d041dda7f22d3c5308b69162a2b844fd8b7916e206cc0678625057a077487782eea7131894a144b5d96ba13fc4f947d58faa4e245e347d58faa49f29c4cbc317462c2c5b08b9708760e5431290968fab4eeca1493890c4a2e4c5aa8b8516364b6c15e87f10faa37ca9c4d38915814eee43a88810fda200ca10823d06e650ba969d3bb066a4b4aa1bcb7b27ab4f544fd54359102200c90b8d43072a29627fccefd1ff20b647d953e9872e0e8456942eb8c4a0baa32cc6970e921cec3a387330e82360c9f081cb1ae209749f68611066630a400c865927d233c415a543387362d2a248c59b092126661b989989e5f005401180e094eb0af4797491d96d62dfc3128ae491ab294c53a875707b512f625e891d06e627a2465c8cb11a950c62cf86368a6b246c4a188e7127a24944a786b30a7214d2a17c75907b950b65ba84fd13f54c269848a1483cb16740f2542b8c0e50aa467c36706e62792465c8cb06e6233a247ce6320123e1c805859d00b630e42475257a4ae181c326942b8d4e18daa14c7590cc5509e8048b5b1f0d495e335860724ae18da9b7c3b3064a4f0a96bc7590cbd0be60cd8f5085d72c945858bc714e22d843ac865f057a4b5c17c82eb019a16ec9b754258eb2197ca11d203242d474698491d1142950864ef89cf14464b6c4f94e03a76a380a6fed3b503264cfc9ce8dfca78747549e191aa94eb294c53a891d27c2292490b8bc694eb0f541ee875914e92c3e5d7853f172929d653a83a1161d507e1fa83f3086d294e11e823913411e9e3d38399074a29623d3cb63072e29ca37fc6db03661e9c37f49a594a60d944d2541d8d2e465a48ec4bd168d129e0e284a691ab247446a541b9b5a10daa0cc09f056d505e112822d017e43aaa0ac60f08f2113aa09c1430355504604f82aea43b150490e540f8f3e21b2499c7571265503607480e7163d502e87581aca813106c679413f827e12c29fec18727f94f7e18e93df071916fe02e85bea6574cac04053878e761d049c3499993360d9c4cc48cb919e0d9c46549338e9e2df248ec93306ca2472a03c5a70c6541d68408eef08d241d2a02c5850b1619621ecc75707b1500e5308b4f073e2df2a00c13502ed4ffe5e38a2509fa2eea253c52d0a56129c2ab53fd80d24fa265fccbf167d452610e9148a7ef15d49fb53fb803a0064007827f21da01ba44cd33311314fe64fd823514c13c7e78f85c9086d4fde2bb8658a7eb150c29d8b92a77b160c9de53e98e921cec3a3873327d14fce3078452a7e31d243a393ef815e02b411953ed8c220b429f5c0b904654fa68d9828ea79743ac9e5802aa7cf0ce438f45c18b82172c15b53e5848205948de82050126022c0dd81bd0056096412f833ea7c7079c07053e1863a35c49efc22506b94f7602580e127b700840bb436182f20d82590c4fd16414f6630882cea7af19349d753d589fe2dc248cc3b1064a433a467c8cf06da24629e9c27920cd4f4604f93a4a79f05a407053cd8e2e18ea9e5c15903494f2612d8259055d1cb62c085870cb114d62ae85350dba1cb29e3c21d09e54eee0df93baa78b0d741ad818f05154f0e0e382d0a783086c1f253818a824e029c9cb0b27262bf29dfc16503554ef62c48658a7771cec1d892df2766080223ec47d09e94ee63038634a76f06fc1d8831d07194ed612d825f06b54ece30887c08a23156c28886d90e5b213439653b18b8217f29d7c6070c6d30a63298c28a75b0c941c64f6d9eda12e47b353a1802e00940704ad186ca2b42833d3a106b5221e4439066a75706fc6b853a384f24e8a9d4c32b06b54e9e0258176a74b05b40d553a386420d6a999c3f907ea13ba435c86b26654e86190831d232e0094925539f87720f82464c8c711921642486c90b121a1642483c905120e16429cec32106b94e6e0c39138a7330c8491d5397884610da9cac25d04b643129c9c4ff139d4e4625084ee8ae7033c2b9538f813e0ae29c6c10704654d5e27a935709dd4e2e05a82d0a7132be45788ad7160e4a3629a928d1af14e1e296822509ed4e1636c81b527031bf43d3c7a703bd449e3a783a3047a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cec3978676a76337cc911935f90661f5a0aac4411ab9053e0aa8005029d098e9af8262946b0e6451a53a3989a37ac2ab539f83aa076479a51bf87ea46fa9cec36f06c627a2549ca3715460e7c54947a78f4e500a9ccd02d1dc2117481f4c198062306203dc03100f536ce2cc8db2a72319ac9e2537f8b3a4ef293ec1fb24f9235637288d4a6f31d7c9cf533f8d824e72969c6c127450d361b6834ca5471afc9c84c158b36305292bc6c1273124663748918a1731b8c9bc50678d8e4cfa6edc5d125452dae3078dda88e715742394303860642e48338b6aa1730d8c1b88b3ca0cf0dac5984db79fb20a4c7ca42978e320cfa048c2971fa100a685c89ce803f007c2188028803f00a4048801f1b6e1a9c0714db78052047c08d869f003e495c04d92ef0d4e1d04969887b276a4f8496b8ea50c2236dc83393d8a5af1aa49c952d3a33a488680a900908d23b4a8dfc5c90b21467680a90091da63e1c2cc919d248e448a870d3b3237e43845b551bf86e20dd44fb519d8802346c01d8ea2a1c30dbc50550df808e469a7fcce4b1ff13a9686f8f7d21c20b647714e4b9d4a392a761c60f089d290e56e93e914853a9617482df05ca3a72725ce4b1d4a0b6c7614e4b85ce392a7eecab7156213f44dc4a71873629c27bbc29716b53b1629c8bac8583167402082c095ab2b5416b82e31d8938be77082971d6d09c613893fc8053121c0144db986e2289a65bd3d506c60dc45a34bb181f2048a56fd2d7285d2aa6a168b7a950f13246d64a33950e0e5c5194a8b95be50ba477c31d23a9220e27d8ab08e5b398c809829d1fa109c67bd82e11d45077671b829b1c5d00a61388333067a007c54881dd25de23bc37981090e82452434f91d706ba36e443d8f3320263b4c73193f9201200dc2c9829d08d23f445d880288b9729e4540836714ed0c0e5548a9906ce2a2a138c69f25de50ac477801f02121d048a482710c222ec41af872d10f6091c09180f926fd09c647791490d3e120c977942b003e04243a08271218a0d7c39691bf280a21ec12391d702b205a43e5812284e323bca1581dd0d3e3df424192ef003e1bcc2e5827106064fdc96985fd01ee048c12388ed0fab32dc8ce430384b623bc34f91491c2a4bbc00f873b0e8e1ccc3a08303048e220c3ea48ed94f226a41b98a8084e33f947c38ed30c06166c161922105e6118c138900c83bb50ac0ee833d066623b26dcc5a5276123b697788ef003e1d048a4869f23ae0d7443d901483bb4bbca1588ef003e1d040ee825d0c222ec472c914906be1a7c80a887b11da091c3ea937e9763097400f85cb1b720c048df8bb083bb50ac47781dc9cb339647d68f771ca939667ee8f77052639627eece85052a3f727bbc29f05323dda9fecfad1de20b647fa41dd82123fbc7718e731f2e405414f82d9033e07729fcca7f154a189455a4f7da1be0b6c8704e4b85c20ba47be4e2d9c5a0b841738e4aa7e3452489c53e7848e45240d352d7a4064b5a90bcadf242d4f565bd836b16693dfe54e8a8f06ce2ada53acc3914e92b7e901942895ab3dfc16e8ea6948b2b7c522839715a9443e8878c5c996f32dc7e153d3877245e29e2c5a9275d077601981dd2266098a9d9c9b115520dcc54c530986e20dac563524b853e395a78fc2db1fc523be24388ee934b04a425f8a5a91eb35349238d1a91df1cec399942b11de492c99d871e91df1ccca1586a7003e45943a4873b0e8e23d4925871f0d521a7c9d8941f0906046409092ef134a035c06a81ef11de08cc9d9940521d62d7632c9392934b507c34f86a90d2e18fc9748f2f1e3e465c9d98b5d22ae2692925c6a7285623d400f916502121d041dc869f065e0cec1ad81ab10f61cb247ac01f22ca1cec39988f526121c7a47ac01f0d2e1a7c19793b1283e1d0412d85cb232e4f1414448efa5de1a7c00f81090e764e5492587d5276e1cb447691af1cae0a4c72648ed91ea23b41b388eea77b16642ca8fc4a713165c2cd859d215d4c2600f87490e8e172c984824303f607bc08c823326324dbe1a8833ea613096c9d092e90faa4b4e2e5828aa5130b6c79552858012296a93ec04b099a50028d7d27d235e3dd293ec2a3052a3f628cece71054239328a7c19b1e7d44d679d8f3f1e6e124c79e473f80261cfa860ce731c9a0b6c72d472da02a3f447318f87052a1cb285fce571c9a0a4c7314e39815e0382718c6a70d2e473a716ce3105b638b266fce3919be39525d8c611059e4dbc2c8472d80b21cb253ad3091761247618093ec8e5b166c019913522611a3e4328035250900a67f280291da504fe347813e891f166c89841dd80660212068c71b067d00a630182e1014a4a24068401f890e495c00f82470132120c0d6914922ae06b40d5816902ca460c9d28f2f01c202cc01481830e761cb49fe91a9055e14b42a89388805305949d087d4803f027434f81dd01f24e5492b87490e761d1c3998741091e090c1de81230e3e1a9c3ea81ef003e00a4999823327a60652247c6a9123a17cc0ee93950cae495c39d848f27120aa42a890c522121a5c8cb83f927423854296448f923a17cc0ee93950e664bd492b829102121cec3a08697232e0fe41fb83f507e64e849998e15229214b42a8871f065e123c1ae88ca923b07749ca941f0fab1a9ca0e465985d64f9a2e0cfe905b63e2a0eec09d0d3e) (ReplayFast.packedGroup 6 0x32403e4471909211c42ee8dad08c646a4a7284df0f61212623885dd08d6393c83091a909be2122727c84909c2109482c467988e217746d6803708c611ac0cd84bb0cf246a426f884929ca1ec67ce859b085e109482f87b120a921266d68fa10b3610bc212906520b21ec6151944f265119e66d68f9f05ce10bc212906320ae34a415185df8bbe1eea238c5dd1b5a118c23585870af2102c0088679097610943d8842f08aa11c4832851520c51ec6341905c88e3161c22984710d06164c7cf90570546513c20a46798af2102c00885870cf21774231846b0f6210bc212906520be416c67f845308aa016c83184710a1604a4270947909351ec62ee819b0af2102c00885870cf236b4231846b0f3a3e847ce8455084a142c7cd87b119fe3e7a3d8c12909364dc4a51479d8b2600dc1738d2905461eec6e6879d0f0203240408009029917766d6846308d653a42188e4f1cfa39e421784251cfe39dc2dc85ad29a6004400994e71cf604a427085dd0cf2161c24c8453107211c440a84108bbb11ac73e859b08c639e4a738e7b0252318473a871b0d5a1b2c89187b50ede1eec42487b30b720fb42cd825108c639e42358e7d0bba18743d8867929ca39ec2708500a9d310c473e8e7929a6004c25d8e7b29cf1a0ca72c5150961538e13c830aa45b495c8f0833f0b5e1ab2913c6bd24590ea611f83a1018e489a0bdc17b07520d320f0c1b3073e0782a42c76329094d061519340a9c3081499d8200a9bf145469554dd8b0e12c293fc56124fd536e2fc91eea9b31a2419454d78af218caa6ac5a70c6d534e26a94d18b5a102aa67c45d07fd516e7f28ffb06f6401a107c2430409045e022945a822304441078116a99b088411781a6a3fb08941c6447581d247f423a50f388b643caa65c76507c14eb637493ac85e3033c31382f0a993018c18454c787560f7a9f5c2cd016a4faaa62c27501ce190c33d92450229530e14982951cc5492e9258fd0a8ab1af436a4c2582565152132c59704c9002e0058c249d67162c2be863a96af3acc16b8ece95eb0ba47514ad396ae2bd41cc8ad296af0e8c1ca8b56a433266490c54c184ba3a9447e54bf8b3e52f431949fd86e227f25bfca2b06de2dfa289c43b0a252ed63128627176952f62bf85770bf952ee2c1857b0bf952e62c2857d0bf952de56e8af306e627229fbc25d27ed52d66798ddb20cd52ce2fb8d6aa9630c7c1ac54af813e06aa60ad1cf0ced30262cd8c09182926661e889989edb3db426284bb215152b611e823f12c152ae1b182751fa118b6301862ca73f4e7c74981d71da952a6438932ea94f01448b64aaf955e0202a52c42f1ab9528e2709328a94302c4705549f808200fc79252718b2e0a8c6949271185d52763b28676a9371aec2775499867606a2a4bc32f2241525634184cf0d594876341918c839315745ce8a670e52085410887250392487434f8ba4a43b48741d38af883931574a4a41c583920712a36c04328d952565d184ff173946c60c491b0a9270ccc1c654918dce207c295548f8ed61042a46c7610eba1ab209fd121027e446aa45c24b07bd522610f8d66a3034ac401e81272301521e0e586ef0719521612483e4a907387425f8de2a55b15f42c786aca43b1504956921ca9031684356481f87ee169c40f547fa86a1a0c33f822f09e507160e2802a89ef08b427b547d844e14b2a3dc6e30a5948fe0e5923e8dcf1b9c3758590a8f34dc42094027802a009c0bb53db80224f6aa3bc6211bc51afe2e186bf0b21000e2ae8559000551d63de884a903f182c2c846058076517c40f8400889315742ac80ab0c0a1122a39c55d0ab2156c5db841b174111163de8c368007205c3b58823100e11140018400a8bf15742ac945ea8e307ec91b546f899a46ea63dc4cd18f551b6059802aa8d71dac20954698546513aa33c55b033612ec281945d106e210aa32d37128b9110e2ae85590c02110a9a5c55d0ab64d2aa31c8470a0551861508d86a8bf029c222454583aa1512a2ec5590ab604a424b4857888a204c42b545b826a00aaa2cc76b2651515e35d918c836f016c20940a9a1ea02a416281b70ed1515633e8318a8a71d7c1f044ad8a3212c425694518d7e4a42043c0872271111e300844697e71ecc5f9544f903a1dac3de8bf390ce34a43128bf2a22b03cc88a544d879a1af43a5434f8d5e1d041a782730615314605e8c50a897005401180dca193432414754498d8613d2a1ed43d060d511e00c80fd051a4442a22d109287e114aa21d04b207a118c76f468b8d161a1c3a554418d7e1d2c34584f6a87f03f4880543d81fa0b4a686c4671a1950ee03294398b8e0a32a1ac6810cfe1d2aa16c237074e031c0f0542b847e50a61d183daa84305740b791e2a38f03cc8e3541d8d721adc2c854158ec64652105c23f04154bd62fa8d6aa29708fc03c820b841604526b4c76325e91136226847e8ef3176c3aa80e722961de46b44085899e102a041c6bb09e900060428001010550161d892dea60b11a49824091812236de6db82a105363dd2a01c5cd0e954fe60b18157079e478c11981bd24a14fde12d830ca7d308fc90b4c95992a13729afc23f07b54456322922326be0bf20a5c03d226244540a553d58d0612aa913d227022d27762ba89dc8123404c0488f86a78b40ac82184bf1e7d4ef6309844ea767)) (q (ReplayFast.packedGroup 6 0x22fc3bb846308b63c0a3bbc23f07ee42e44a7843b12864e2448980e70c861d642c6857b0b12160c3c980cb120d151e1f983f707f2417485284c5066a3da20e8c3f707f212044a1843b207505f61fa83f707f242dc27090b081e705f441784fd09f23a84297894511a6151c49e84e30eee06d40e880c9117e091c241809b1762250c079891289c7138c426845d090920be0bd894a82fb05ec75083f902fa252c6bc84e3109a121422e8939105e12e482783351eb535e64a281cf07ee0fe427d895511a652144978397124a48fc2a8482f87e60fe425d84c5210d05f60bd894b02fa3a842a34777804a16241f983f90eee13847568f031a4e0e8416b81e105a23b2a3bbc0250b120fcc1fa8eff1d52349c16b83a129de3b1a322d0a509c24282242c3f307ea0fe4242454787e60fd41fb83f9129e48fc2a38925127a25641cf84e3109a1174242d08709c2420a0bec17b1d4215640da882f12aa252c4a1817d290a24bc322884d090a1ddc4a94485890a22fc064893c8eef213427193891226369c231893c82fb4e2448983c711a605f411a8483117e039c3bb893d0f160324089484d87ea0fe477a84e11df120be0da817b1d4214bc4aa894b127a20bc0f0892f12265214469823501e520be21d84e30c8b16342bd85890b064002271c3f507ee0fe484684e1212503ce21d83c71af21914079882f08e62134271850e82f74dac0bd895487b34dac4aa417b9d420fd41fc934f09e2087411288d309fe251497e817a869b0fd41fc8b13123505ee7ce83f507f213c411683f726661d0423f82250e7214b4589858d0af616242c188e71236253c4a18235036a0f141a6836d0ab205ec3f280f30ff2244c0f083d920030e844834f9da69e234a7ccd36b09fe25527a5c6d90ea61bf27a2c29f06253a867a2833b065e0fcc7ff8f4b293e3cc41fb812920023e647508f9d15d245fca6750018b3a296c0ce8ffa9e970fe48004f4587f23d1425c84c506760cbc7a54f4587e60fe419d832f1e8a12ec82952b384561d2a8c3c59d25651f2635e835a863704ac1bd831b0f92461aa79c1bf071112762ad85590939232e1f288caa59b167496654f187f20fcc0b684dca9df078416854ed803e484aa75c76307c118ae300845b0c5547f618e835b06b21ce48fe54b38d7a52caa74c59d04cd51ee8958402a23f1664170862b223e2192896d12d010151e619c833d04113df630d8f7ca78f0fdc1fc947aa77b4ef44ac41e183c206c449741e183c2239c973892e83c324bc9e3947903c1539e2fd941e83c351540e78025002e036445f82370a5e4e24063895912860e9c0748ed502260eac3c689250f420782a3cd379125d51562c185890af6163448353c7925e51549e3546992aa1d544a95455a8aa518e1f983f902e61372a2ac24507760f9c2c6857b0d594f1e4978025002e036c9e3544f8f2204529e3d3c70af616249fc86370ebe513c1d794caa89f00942c482d323ea087c8a853f98af6162431d53c787e60fdc784893ca70b253c492839f27094ef6473853b129d4e36473854112894e2632b83f507ee041423f537f844a0874102536b8d764cca9a7c3f507f24d060c484f0a5ef070495d50ff820a43fa8ccc24102ca08128bdc5750b02179460a5177837605741024fbf848a0edc1024e279c4e3efa38ac54114c91c2e38a870b0e95448e2d3905ea0cb1d948bb4f019e023aac01d8fb49e0300e40208f00a0c7181c304874aa0c34fbc9c6498b8b3a262a727ce4f04921cc48a8505fa32e16443069100a0b71d6c36a50598c0e1834909505793722adc27f8aaca0ab4ae49f99109060d3eee26283129f731a0c258469ba7124dfc7dd85931f711a46348869b0b213e8e0ac81a89f431d8ca2a4f9f84824fe40d44f9b843e06a27a7d2b9221134b61fe85bb1a593d3628a8554894f129c2aa4e7b8c1a39ea7a4c31f22413d1e0b291289e5b304c19f4f2581f603d42294e7f99de038273ec731278d39ee67d82cf016a0c2a189c59d062539e66ed90e7239644848f24e77a2fe053a73ac717280d393e12492f72331390e35d86d49a2703e41854cd38c1a281263cc75d23dd315e37c917b0cbd2ff60c393189117222c0a7487d90fa3e5c1718ee297e71b1c9b54849866644823d8c5bb1a251e7602c879c8f57334c994414d89760532054c46901523ffa3cec299269d19e626594e68bc743ec2f145718b5e038a28dc455082e315a238c6130a36115220bcc51239611420bfd463103104b605b847b08a1043628d93bc82170a343e88065220102a620b8463015243c47a440a9886210bc238841708d643c47a78f4d1c86164c0548f4b2946534c02a94691e4902a6238805b005e164c20b846b1e9a31f463c83ed0916132428a8dad18a23c94796825105ce0a8c052860326822fcca278769021a042c054932902fe04b43d54471882e10948788f46882f11c426a847108d6133c33c841720c105360cd812907e200dc0a64417833604a41f884b5006e10943d8814d80b613843ce85710ada105c40e879f0f0600340a680c300f91ec626a90588f3b066c094803700b6138424c87b1108119e62188e7c8bbb016c2709479092d11c6238801329a111c633c84710bba36b421784250f3a418c7d1819b02522ff23cec03703361e747cd8f9f00b613849948129103a1ec63cf8783029a) (ReplayFast.packedGroup 6 0x249a426c36f22952116082865727ed20c62c5857d0c6e096412e944b1d491fc612c825d25691f3e29d8f4a8b073acc75241cb8396160a390c25f04ba0ecc8ea46518ca20c32381c703097212ec7a947039eaa131483847018eae082a36ec7030e421c021c0c7390e620eac9e0838c837306e436e838105de1f3c3f847fd8b8e0aac8db47c1871a0e2430a87c08fb707ec05992368ad715ac3ed47eb89aa47aa3f3c66b0ce650d23f2d1d315591ea62ce85951f291ad601f86b48e9f00fc09486b59bda100a322c7531ba60f5a2c6d39f23bd162611c82371301160e12f825d0dde0e422a3c239046e22da29acedb204e11a482045118d3e153a287c7ff07a913962fd82b689c7031c246c2bd1d791216a61924a87ff38b466f43f98fd61ed21fbc03522590fd686c8eec87e7412c879903c87d3467ca4580da87b33bcc22c8ef6869f316c84b908b08b242721a6c23d285d078687c8c2e83a3007c6894181845a11fa0bec3ad29e505ee7f28f8705b64052076cfe51f0e0b64769402587624ada00bc017269e4dac469895509fe25140bd80ed07f20fcc00b934f07ea13c499988d326d6255427f894509ba0cd40a183f70e72149411286f30e9e518c9de88e7067608d41c69384802f074435180ed030225141ff8959271a005c4a9817d07b21d4410d81e12576253a00bc01703020d3c0e8894507fe25649c6834d11ce0fa44a58025090e0cec49e80db09c50ffe34f81d087b303b41a781d102fa25140c088e712960fe49c683e90ea207844a792bb044a526424284b92131078607681e10302239c4a583f507f2123428884e5216507461a781d101da53c21a6c0ed07e60fe49e24181869e252c0b280ed25ee0fcc1fc81811ed6253c2468f610986429a0c0c181128907464a588e11289060607683f307f2059c26e4111896e3d82076c34d129603b408883d912a606044aa84f9128a074408f941f27a252ea0e8c0ed02220f641a6894b12a6060449e895509f22514a34817d0a5e009400b80db0a9a15249e88959129e23cc31086d90bb6315a0c0c025002e0744479850f117e036c0be81e10ab60fdc1fc81ff03de0ffca42891b125e1ad43ac823f06c60f743fe87f90fce217c0c086d7061e30ec1c6894f0dba2492287c1d111e605f40f0855b0136507c9cd85d51236267c35a892f0eb20d8c33290fd10f2220436b87e710060604a1783d7061e0df411c8393124a239c0f7838c87b30d341a7c94b0a8e234c27e8bb082230d344a58111069e234c27e8954869f0d344a5850f022324f401280ed002e121c06d834f0a9a07fc0fb9277125e0f640fd81ab013e01c435180ed018222fc11f81110f1e1ffc1ee88f306e225521a7c94501da009400b80db03fe07dc93b892f03de07ec1a6894b07e60fd427c88bf12aa17d40e883ff086e23cc48d807109020d8c4a1834f01d2253c10593c707b31d4c4ac434f87ee0fe4246843b07b213147b4434d87ea0fe4278821d269e2c4c999873126d603b429a81ff119608b40bc86af069a009400b80dd1c16121ca0f94690baa160c1a787e5110a1b3c4aa4583a66603b429a81ff07ea0fe427887390e8208b41fb82250a5a24f4012847f0a5e162416892df124a244c4a7928d128515ee7c381e5201114d69d080ec87ff07ec0fb920e83a3027ca7340f381f611fa076c0ed127903c642283fe81db03c40768535129503c607680f3129503b607680f102f71aa44ac40f18de603b41fa933307ee0fe42788739044a14b49a788d326d62554297893d02f61552076c94501da03c44a540ed928a03b46bc84f912aa03cc4ac8339067a0ccc9169485295e246c49788f306c6401c1d281d081e71c5c079893c81db03b449e80f30e2e14d69fc80f28a1f1a8c6bc43e987260e94a42892e83c30f041e381e112250f163ac866482fb190432189432712244a079c3f307ea0fe40be80f307b2118c1f48f0282fb0fd41fc83c502fa117478d84e11e2511ce93d866487d3138477f43d987e60fd41fb83f90c8903ce234845b01e50f161f983f507f242a427090a281e70fd41fb83f91e16138478a40ed927a0fd44a593330e820fdc1fc84f1045a11fc11287390a5a0d341e2936b162603cc076946901e20f640e7855512aa073c1fb83f90a5a0c3c4a189530c8235c429a40f1a69e15ea076c0f31296160c0e783f526661d041fb83f909e208b423f82250e7214b41a6934f26d614bc2a884b511a625540bc83f307ee253c4a1843b1e0206d42ac8235078a0fa4076884f10a221543f388310f524c3491180e904e6244c8ee88be81db06d412b885b0a1e1c9c095931b08e6210407680f10019160e9a783d90af73e6446943d9a69e234c1fa83f909e214bc1ec88e7128a15344ac817b843a08942c6857b0b12160c97e83b7120e24bc313912681e705ec4a580f3127907460e8884d11c313e44aa484d9af20744470884d128d35e64a2854789f6234a0e8d485125e0e8ca2a40f39d420fdc1fc84e303a203cc25a84fb09f2153c4aa895911a648fca428547124903ce75080f311ce21345d8c9550d46251249cc0792989213627e88d3128a059c417c24104021dde11281a88a8f0e6449741d181e6239c2a681d109f225120e8c3f71d4203cc47390b90a9a0fcc1fc894509f625544a788d3091a521449781d112a6151c21d89430906))) (q (q (ReplayFast.packedGroup 6 0xedc4a888bd02fa211415a885312ae25041da8923120a0af49d88df308721f4c85c87ef25b62532429c17d072621144948935076a247c47d82bd276237cc21c87d321721fbc918892a906719c475242b582fa0e4c422825904b624b44a087531b3a4d7c06088010ff21e44419915b10a6488c8e38439056a46bc14a842f0ce2389c49d42b584b601c412c88f10bf20ad2780cf0911fd3bfe44b89229df3249c0d34ef795fa273c27d8b02998f01ac6634ef58be217a42c84ef3818e48d2416cd3b04051e2e05e861705a11c8e074823f0196494c21d81130e4620b43c54ecb8c82189490b4ec7820600aa762c0d501ae249a470c54903822382761c7530c4e0e8c92a4ebd80820a7c9b29186893704a424d4ead8e6a1ccc13981330466432c0c3892719de0a3a754c0af27c53a8626691ac84c709441314e8d8d06133c8d44e318b8e096c2d086d3222650d430a8590997b00c465e45c98b92500a00bc0171f3d38b600b905e9c07005c8914691802e1a426fec01722f537b600b92bc822f005c08b4dd3802e52426bcc01728d91b9e00b86e68d7f005c35f4c15802e30520e2c017038935ce00b915e9a77005c9494d35802e5072689c0172841342e00b924099cb005ca054cdf802e38c2660c017282d32fe00b8e02990f005c6fe4c5b802e3a32614c01727f52ec600b8cbe967f005c9e54adf802e4f924acc01718511f2e00b87ca92ab005c59f4953802e49424a7c0172595224e00b88929297005c8cb4947802e49824a2c01723d1250e00b91ce927b005c89248c5802e2312498c01722a924be00b90ec924f005c875463d802e18f2015c0170055164600b8590882f442420b8ec3287d23de1dc890e9193163c2be858b0b0a23dc46588c884e3096412e8270924b21ec076492180763aba48dc13319ca0a6c66049138bea244635d8d6a921b08a4959461d874e1872480c75124cd1f3e1d287ce878b190c1e248ff84b25302302c45d0c0923f62b0947e91df0104a7448c7990e32e2454c64d29c521562cb9460810f0614043484f847e50ba3f8c18b29611bfe1d988ee8deb005c179884523c51abe1cf86fe8c3b033c9bb457387a215ca2dec53f1d8912468e59324878712147ba8f87053239321bec3b711f50d862cc862885671314445417d908a0974159817d250624120bec25f04ba05f48ea89228567213c454825f04ba05f48ea88f9108a1fc4321865b0d5e0f0c1e382590afa162c12d863711fa12441be837b0dea047c1dd88fb0eb20d8472d8f791a163fbc02c82950b36187447585bd0566175487e46f584be09740be91d5109e23e447e858b0afa1fc432d863707861abc12186f51089124642788fd0b1615f43f8865b0c6e097c12e817d23aa23e41e186af0486211424886f58dea14bc2a58903251a120c47f44918b1615f43f8865b0c6e097c12e817d23aa213c47c86af0212096408f90051f0a0d842488e60909f1fc432d82590afa162c12e884e90a3096412e8f78909f18dc32c47f18d5e0f0c12f825d02fa47541dd8487109d1bd6104820721aa43c478446af8dea1abc49647c9847e1e2c3c7915b0ffe19ec39183dc8deb1bd41ca89048deb097c12e817d23aa22d412c88f91242512c06586b19d7a0b5c74f46af82fa0eec1e143d7923e06cc46e43c3920a0f0c12f825d02fa475442282bd11b60964011801507ae0e8416b82dd123e4bbc06c8e9e87af3cbc3f843c382fa008c00a83d707864a3c45880d911ae097475e8645819223f21e1c3d704be09740be91d5078623ea1ebc25f04ba05f48ea86450d5e0f5c48f46af84be09740be91d50046005435780d9117e3af2322c25d0c8a0e6c7f346afa51e05f2322c64502fa1abc1ca92ef11b91abe12e8fe68c8b008c00a80d911ca0e6c3f843d784be09740be91d5078721447f3417d82fa096412e8eb30cb10d2e472853b12990bde3a9935f1a6e22b20bec17d121e1d4c17b8845078e097c12d8d730baa0f0c463823d07ae1f242fb88f712120d94321942f200e2b7c7e88d351ff61fe437a834b10bd0f5e1e188c7121e05f412f825912160dcc803833f074a4ab40b988d687870bdc12d8259282105f60be88fa85ef05f417b88fa86c3097c12d825d1f8e0dec7e742f7908a23ac322817d0b1e097c12c857d0b16096c2c2825d121e23e435787531fa634ec7c48fe704ea0bdc14988f707ae2fcc40087f912020d841e1823d0d622324913890c8d5f215447d437f838215248ff4361908a0f1c12f825b04ba3f4c7f38ffd04ea0bdc17a837f11ee0f0c10c86af06c123861208167040919164ab825f04ba0e240df864511ad1b5e01d932e8c8b05f432283a511f5191632288e111ed191612f825d071206fc1c586d7039605f432248f384724962322c8fb11d6240c46b83630a761912473c25f04b61f22470c25f04b609741c583890e724d420bed48b02f9234e10e83e49197097c12d91cc917f236c06388b487ff512c75983fe82fb255c45f890504be09741d3839d124605f447248bf920a255c45f89510046005493c80d90fe122fe2be858b0cb6188c31a9022908b244412d825d218a2112442c1890105211648888450912096c12e913e90f30ef48cc485b8ea650aa105c0e9041521561cc88f890a3214446b839711f121461ca83a111b50ffe12c825d07fd213e4848931072a) (ReplayFast.packedGroup 6 0x10bc33b427588b21184138865b0a5e19c417d8d5d186a09d418887b919750c466ae825517ce32ec2cb85e1088a21b217dc4311a8109d6111822b1a5e16ac31d80df077a0812138c2710c1609d46a542f7801e4d9a075c05b01d50ad624380de84eb118461a85870ac2157c13a8487195610942598d471aa214342708bb684eb11646a042718e6a093c13882751c2211646f2427588ca117c6e842718aee162c2c3842f1829093e2bf855f0ac6445c8b18451049e006470d9173049e14bc111822b09b6080c1388caf1c3e319470084e103aa286a138c223046215842358c4b1846315421884e1034e283c5e8424f849e37942358c44849f11942338c648433157c10c8a6914ca14c453642198abe34442de8b8c8397194c32780ee836b310448d41b3a6a609e4969826d04de1fc44a58dec82f30e049ef835d0e5e234a08ac339292503be35086930b2103ae270819b0252140c421876b106e4dd206cc129097e1262066c329065e360a00ec115019a03bc0be82590046096c12e801502f200741d583b711b6036445f81b525a100760bc80ef01d6007406080cb075d007600e8179022a03340be82590046096c12e801503660ec406c8e9f036b3adc14980ec8367211412d891f119a232ca558914803b05e406680ef01d60a4400e8015032e01e405083fe82f30454075817d0726243c47c87d307620eac46b88fb05ee1fec43087ce822b033442280ef04b2008c12d825d002a04540e780d909c606cc0388079119209d40bc41b384ba211406680ef022a008c00a81cf01b2138c0be80eb06f20efc148801d04b606cc13a8e570142267c7e8836b121506ce12e8845019a03bc08a8023002a073c06c84e30522007412c825b1192065c05090be822b0334422825904b6097408a81b3057a3f1c7bc82931fc906ce15a88d6822b03340778115108a096412e807100f206cc13a829523ee23220d9c25904b605e69258f74822b03344228291003a096c12e8015022a3f1c72b82bd0142065ca5588c8822b03344228291003a096412e801504ea04547bc8e4d057a02840cb88c8822b0334077823f02fa0e4c14983d5022a2002087c643284903be07780eb118605f41c9884504b2008c12e801511620af445a81cb07620eac45d88ad01b222dc36c853b1efa23ca077c0cd0522007412c825b04ba00540bc40eb81d60334148817d108a007412c825b04ba005439083bd11ae236c15e8fc71ef209d414a810f11b103ae066817d07260964011825b002a073c1dc872101b2151c07581b307ae22d447c88bf01de4b4475b878f0526143a075c0cd0522211400e825904b6097400a872101d622c445a82bd02f33f1c7bc8723052a043e46580a11cb503ae379817d07721c8407587910046073c00a80d9019a211412c825b04ba039c07784e30c8a043a08ac84501ce1e4414a8114821f3a7c0878eb681df21140738023039e005406c80cd04b2096c47c88bf25a2225414a8eb681d7008c0e7801501b203340be8393108a096412d880101d6039c07792d1018e0bec75b891f05260f52077c17d07260df46bb83d506c62322075c8010fe605f41c98845116222dc07588b4819b05f41c98845036a0d2c46183b90e420ef445b88b5115a22c411c81b3019a1fcc40080eba40a493a066c34b036a230c39088b504be096c3d280eb019a0c444598bf31196239c45c88ab09fa2302075c34b036a230c45888450e4222d415e825f04ba3f8a066c24f069606d4461817d11620ef4456825d04b2097c1c988a70046005406c83b9116e08e44228721116a0af40d9817901de03ac10c80cd0eea1f843e187690f66096c13883452262159c18c834727fa0d0c7e64347869605f40da871911850d161a581b5118622c44228721116a0af4428427184b2096c12e861b05ce3dcc1388343191209da10cce9d1d7e076c0a1803d024e0a5c3b48ecf0f66123a0bcc34b02fa06d446183bd115a1c8445a81b3077222c417d8845057a22dc11c83c704be096c12e817911660d147e48d0f1fe20d1c10c4345908a0f1c12d825d076a08641a483451f950ed612d825d19da0d0c68a4179869605f40da88c3077a22b439088b503660ee445882fb116e08e442283c704be096c5f98359117205e42ad8218869706d442280e702fa0e4c0118015076a0ee439083bd01b2160c24688d7069605f41de87570d3e23a2246c48d0b1e15f42c58585120d12361da87211246031c0be83b5077a008c00a80d9108a097424645838b06211407383c704be096c12e837d07ae237448f80c7057a0bec6188ebf1d6a08641a4817906b2245a2c1c23f046e23721dac1b512ad0bee42282bd02fa0e4c3eb87f305f61c9c927437d82fa23dc47d42b586fa05f20dac1b50902160c37982b50769160e379825904ba22c4a2585828e4721144578275116516ce235902e856b0ad449d43b59062242215ac8450c8605f41c989570c424b3c9f482b512590ebe75988fe836b16cc0da43ad893e13c215ac17d108a255c47283ad1dfe24120dac8bd076a06d415a434ba4a6237a15ac17d072625044828923125a072c4a68723127506d645e83b5056a05f442289051246239406381cb075e08dc92f894d12ae1e340da834b0f4250b23e9c8f90396240a1dac8bd056a21144a0890511ca0af411b80c71be6491492f42b582fa)) (q (ReplayFast.packedGroup 6 0x2ab202bc0d9086a015c12a853b0456088c27083fb01b208646ab811f01be07ec63b86f702a9015e115822309c2095402b81559aba08646ab84d702aa0bec66e42559aba08ac11184e10a760fec10c8d5708ae1bdc6bd88090ede135c0aa8d1d1b4108ae29d82551aba16545dc834704560bec6688457007e09c21a3c42d01b10bee7bb853a84e3100c404876f1a3a3652115c53b0432355c25c83f0844703641158223086a1584138929700ae2ea46ae853b0432355c0aa84d9227631dc3b588071af509c66ae853b0432355c2b084d702aa381c89d876b100e12e46bd8ba909b231da118c063055648a2115c5610ac62e7a111c56104e208ac3b6853b01b208646ab82310ac2088c2af8bbd013e2ac40d48cb302da05945d4855309720f8c6d0837116e9015e29d83fb0432355c25c86f709ae015a115c27105f615843518b890a760fec10c8d570e6a1d0c25c86f709ae327c6818dc10daa08ac6d042fb8432355c11882230abe0bea138c43b04e10bee98a851084e315842af8bb684ab10d406c422b8e6a088c10c8d571a060f9439e8561045609544fc83350d3e0e34510839913e109562b08b7506de17ec55840d984aa0ffc06c804104aa09c417d8293114608646ab84d7181a12e49798807102220dc3cf8c9915d22fb419a8bd685f7095406c82191aae0d1c5e883b517f63eec28782fb17ad0ed610c88351aad0d1e12a82191aae4a5c603834726762fea1a3c25501b208646ab8fbb05822f5c22d82fba492307212ac2191aae135c13880d9053e00cc12a82fb096a13541898dd7068e151c64642558462088c0d682191aae15842af8254868f1e745f78b8281b3036410c8d5704621584111855f035a0d1c635825589b209521a3c2191aae135c06c8bdd04e2067c20783d51aba1bdc6658031028633741da8129134a0d1c3cb856707de3292207c0d917ba00c4138819f0462088c0d682191aae15842078cdd09762ba43cc877d0f3a0fbc26a8a1287e3135c6f843d58432355c6658595134a135c66e434b8af217f2138c34b17e20364662827100660f546c783f10efe1e6c2078da1025212ec0a8440f8432135c6ab43f1806610f43ef87f7054652921eac2191aae16744d284d71b410d2e1a58c84852b00cc14a87b6878f138c61b434b8432355c6598da101b2331411887350ac2088c3a181ad069629d436a8d031b1210bc6c784b90432355c69382e51b8a36c21a5c21909b2355a06cc0d905f708646ab82310ac2088c2af81ad04ab144453a40d984aa357410c8d5709ae136426a83c701b22fc45eb8bfb181a0674574840f0f2e09cc3b5834b0856300206cc2191aae135426c83c7096a135c2af856305f636846c78c8507e209c4094815114b61e5c3cd85690ace166441b880d01b2126c6d8880509c236443ef8d9b00b210fc3b442fb8432355c26b8d5104aa357410c8d5709aa13641e382fb068f1e743bd877f0ed61e6c1a38ae90856324a17dc2191aae136426a83c704aa0bec25a85610ac6067c1ea840f0ef61e0c636876b102247942018c930aca138499343d5844608c410c8d5709b206a417d85610ac6067c2078c6d23ca324c5f784e107aa1a8c50f43d58e6a1584111837107aa27e2207c4b51aba04a452d8599044608c410c8d5709b206a439a87430d461aa419c833307ca0d7443d82a90bf218e468342fb8432355c26a84d9096a323457487970f3220dc3be879d170632641998d6e84ab08646ab84d70882115c6978255081e13546c783c717f6375c0ce8ae905360bec557440f88ae34bc12a82191aae103c41a8d8e881f34bc22b8255081e08646ab84d70ade36b46eb456f88820a7422b819905f600c404085478efe1e6c574440f88ae34bc12a83ff8432103c6ab4255888208646ab84d707fe151c2ca85d5053a09521ffc4410432355c26b84b50a8e0bec447829d07fd151e01f8bf1181a3474a078ae88a7708646ab88351a8114ce9d685908a6300cc979916f0879143e173846903c9138e899843c8637169c18d4499a53e100a12acd5d05f609541188561044631dc0d38cbd23a2178a246c4b9131510f60198059052a0202207c83517f50ffe8b78cbc87df33742708c0e87af0b8498243d586720f921e3c3c7007e00d45eb43c7991a00c45fd43b599ba1eb463543af807e49aa1c0c19d14b50df6270834726e24c6a1bcc03f11150d2e5ef8c0d068f138489d431b8c1a1c6431a4311a30e1674923934284e3066c0ce8bf080af015c62a424f8cfa0b5c18d4219849e09c410c82310ac2088c3518b972932319a138c2190a5e088c11586a91c1a09c210cc52f045608641a3887906210d260b98fbe868f093c2af8b93173214cc5c64311849e158434f876c84e3093c2af8b99172614ec53242538b0e15e431b424f84a6093c6a5425388b20c44129842b1b96117c6f2859f04e215842af86370b0e0d1c8da8dd70a1a15ba1a3c45f08b20c446f28271068b1aa431c4311885e094e1278d4b08b2350412984251a8d094e129843117cd094e188824f1a9635741388155081e49cc018829d04a6016c1f785630912042403f877b0ed6105421e876902523542188c24f1a96117c6b142758f0232f2127c55f0ac6365c127844e84e309d42b1855f04e2113c6a542fb80b2016c5dc427585f6121c13a42fb88b2117c3a387351bca) (q (ReplayFast.packedGroup 6 0x340e7178e9e99bb3b5c7c582d91fd10cb60fc832c929b337472f42db9fe63e9416d906c87230efc18e8390865b0cb44a64b579ff22d5c16e82e31f0533c676082df1dc933b62ba85810d592e065c08ce499bb0b5c7444cd18c7a24bc5b64ccb953a0e8451e4cc79fea0b5c8364cc5924e00ac11581a8997718541114cb39b7227ea657c2e31de1329617282e71dc9327e8038f8705ca405264cc7611bfa19dc32380ee992730cc6af82e7197132367f08e89053a427a642cc8505d20b747fa4c85a0da0b847f946ef86561bba63bc2cf059a15dc00880e298db49a40704c6b9fca405416f900698cf0cac1ae4c659da6405417490068b8317048174b6d8b861b225a5d447059d2b4e5698b4b073a2db262ac2811259312e68482df1abd311677082dd1fd9310677082e9209930d62fc82b89847342416b8cb8983b3e1c16b8fe48d634ad435882e305ba3de25fdd33117f5303e8038ed305c63e1a496c62f0c6224c44964c0d90fa3e2476a82e720451c3638686090c75301e8e18d6a980351241474bfb9a124b746194bf38b2a164c81745138c4e144a5f8cfe5202a0b847694bed807e3c8a4edcee308b63b5a468d14f1cdd02a676880a92009233e4ed873d119e27da39ec73d11a12f9e0ce819f1c8124161168f9a91ef241447b4bdf885633ca5eec76522e12f5e273822297a318642c8444188820aba5decfdd20ae2ee625184f0964b1bb43748ef49643277c5908b248db72a5436d8ab8971306ac5c1c16d0fc92e0602581aa92170e44374890a96e302cc23f44418b8e110259fc169167d2cf62a986369673012c7544b35920e4392598c1f927b90c0618082ae95d31714a244aaf8c321afa510c6e90721283e39c8a0e943f0ac403182b11ad61d143f84a1b8aa618d2509c0d51ae5283e30c88f28ddf1bbc95f49f98446154c37849f18eba19da070c4d701c1264e35180d891b3006446c496180ae108a4abd1e7051d254624d91a8929b0e441df47e58fca2ada0e6c93d09ae07324a3c243040525061388440926b206c10f8934927b048408c821889574b0c2554935a71615fc220492d91e6088a495c3cf060e4404032891e9253019414642b3807e0aca491c4870c71247e138828c923749fc3618590922b24545b848b991722e0248bc41d0ba524564fd84fb16e9233659a88cd16f5243e21b848123c9242e376859092130f3c2b19168920f067c0ce8e48920b3c5c0ce8e2a92073bc4774845f1dd923fe165859091f7013471248f9827246a247bcf171c691cf639e836d166123ce36286c10b2123a64c9896091cb1b9c295c1c50a55237e309822291bb39ec18348db8c1a164246cc021032902e605c8cfa91af126c2c848d399f60ecc31c48cd86da27ea465c3a7140122be0cf88ae820f02d408348c98482080236fc63b0dbe1642042c08520d9230e1ef83e1043e49ba460c5530a8e18ea45fce151bd522f6215806e91774754883873491732ce41b68a00916f05f4113821f1a26080245ac5ab24b922ce19e94ae91631a8c6d648af833a391217cc2f91d010fc6139813307e20d4c2a98590810b021484f486d8b5621b2444c04d111114ce0be826f0a6522b6113821f040922ae0fb81ef0431160e09085828eff1dfc3cd814e914b02c44529236914f370c1d083a31481160e02585831d52194a452c0b1076a07c403483e49147169c9e648958b4e1f9c31d4893848220f23f3c6310eba158438287e6911716e441a488388fe1222436d0590c6d215602780dc90a7013c7124851851e11040df92e8906b16546e34831801e38923f9c0431c491fc62fb8761231e52cc138828e8fdf135c06e47e784e216423f0cd6b0b4e34d23efcd3b04311f4e3208ddc8f9f249c894438587960ecc1c2876707fd1f0e05d82188f73071429447b782522ba42708ca50f2d1eb697d90148f4318f4278478f8d7e13ba3c6c0bb016e103a3bac6e70a551d2e0e38747838600aa37bc04b0342068c26b86f701b6079c02f47438b3e4cda39ec36506e62cf239ac26f0c751c8e1e6818704311c860ac81690de91c2e12380f904311bae22586eb28fa11fa0bcc31d075605e237bc01d09ae012c4a980da8dc31304281468b8dea0c32344c47723c9194e0348065043119161518312810b3d7474490910c8a1dec3c1877d0ed620443da88551f66021484e86532116528c543909a8ca73a242ca8c18810b3a2432287831022194c77e80852116131c6bd40858c8a1df43da88551f6601343bd876b0b62528c042909a8ca714bc74486450f0620443bd876b0332050c06081d51a1a082484581ab0986528c4ce84cf2135191602d82a5033200c404045e38b3a47b22e4c0470ae116f689093588b1f02e410c458382420f922b7c56f033e066c793456f9ca2067471d405780ae331a2b4c0571c61158e02b85c88ac3015c3f3455f80ae41822a9c05720c5151e02b870a802f015c00b453b80ae4faa288c05729b1138e02b944089af015c9f7449b80ae1a2a22bc0572869110602b90c8887f015ca26440f80ae44721ffc05719e10fc602b868887df015c97043e580ae224a09cc05702710f5602b894680bf015c02f43b580ae438a1a3c0570dc10bee02b893c84e3015c8d9425580ae2292119c057222508ae02b91048447015c3a5421980ae08ca0aac24119ae06a206cc9b91106) (ReplayFast.packedGroup 6 0x25d47528c0d0f16470419d90551c920a144da497591a633cc77b430993fa01844dd8535244225d4184848322123a944764975981a23b2184c9fd00c248844518309137614d421a88ed1d4a36a4718862523421b348a183b3157a28fc4ba8d8b154126ee4dd92811dc526ee22d89ba932714d44c989bb205d27f603088a30c72270c38b8d809387182ca6a49bb88c63b5a4d4d1cb234243fa469c9c313510d8e362922a86130c244dd8abb153d0c264fe8b7e80c310c421a8363061201843b18fa1231e0f8436a82550d460ce435d8db7233901861b188d300c2028619c948a80c3234c02383631146028403084890eda45ac398833907c1234e1b193790612228c8ce88d30d9a2bcc5ca8aa51736188c8a143638612228c21a842d1ca21a8c729836319e6036448a836f140d0d8e1b18d109ca717248ce4e51a1c22a948098b950bb62e5a724cd63098a34826dbcdb701b138ee48a939d01b1270e4e18ac706d2271a718cea5181a0ec48d04e2f944a13ec5dd418d89ea13bc0c686789c5b00a45dc939293cf1e2c75248d39b52234a1a5c581069526fe1cc8a94935b26b41cc89be936b26d44f38b3306d22852715c09101b136763ad8d9c92271a7c31c430986121a7c489430991460c24713d3790c71387e4a5830a9c373e24160901695770dcc55d4e118bb6404a59ec5a70e1e2cf2489c8a30c71234e81688f51f290c2621a90df11a6228c489830901222a92184d30f00c64bac8db80f90aea31bc18448d38862375c45190e12012437c7c388f5181e234c0764e078b0e535a248c5d10921244e3b6842d19e5228e4518913086a381c2408913221210c421a88a3180e38445bd90d293b7032c4ed85349c23228c48984350b92381c87087ad15e1381e3b283e1293a47bc1d593d89a174a543cb49939a4e264c7c748a39226437c2409109086210d4998860d090e007444a88a301222fc66c08aa49327349c22e8e9e922f245c4c98fb708c23a9a4c9c45908ba3aba48bceab1f6a119c7de49138b92245c21a87610daa1af48c782550122244c4c94b038d463bda48bcb03090e10d42168dd7003a245c02390df2386226401488e91fba1db48a68bf101960a6c75b4d03949200a248bcd0b1606121c2408431086a10b46eb8d0301222a9453f89251d4a1d948a8905718ba19ac10e82452546360448b83ad1bca1552685cb03090e10d42168dd719e6340c02390df2386342a681c487005223a47ee876d0196340a6b3d00d1da611748044b03890e2cdc0318481085a375c6b3845318ba15fc7528b030519359e2438b3700c64c3c70391b70612173c10f822d24c6359c49280289c0f121c2168cf3166e10c421a802901da23a47ee876d2732032c1508e9e9c07087410048a590362292436c48710d938061d08ef29bfb14dc761474f897e1d3a6f6cdf31c59371e6f98e02981311a46044db18b9a440a643c7311b6124d617f8934819b1a14066468d8d1a37b2178c3a705e10f5e01d83d693cb1b1c64348c59be62312439c9e51a651ba637488728dd7371c699464f8c9e1baa6f9d395003937c628a84c90aee11540108579096137ae04b808f013a00740154de58c6218bc243801d0b2109c613982709b8b1d4462b4c098c06447a256c2e7181104f609e84ac92ab4ed44aa42d99e463cac16c8e9294d337145344d979b2e3e1a6ebc01122e937460b684f891ff255492b88fe9ac73e2c81782e71dad34867918f4305ce3a4a612c04326ce0282476cd6311d92f46243801d17a11c86390890486c744f41b1483f9a4220fc6124b7b96f63742659c01905152dee659836f06ea2dea6e8ca9d156e0dcc4dc4dcb8a5a3a843ba4d0ba76a342a466c52d09921dd225ec4bd11992a366e28a730a7a29a24fbc45b20f104ee09d821893cb04cc14c8be2936b2a344da45e58bca03ba1b1c9f706c627926e3c133052632e254bcd5f08d230ca4f3c36f06c6279a549c17d0f9528de2319078946b28d454983a5072e2a5a51aca41146a28da6e2c53f0a862eca439c32507151bee3a986fb10e52db62c3861516da088a6e1c63d09e536866d0918c97a3250c5e846918eba37f433b86470d21370635d905a928b18c43ae8945126249fa6dcc9cf16160dcc5704c558eba09cc099825b18a9246e48d82229b1f363c4e3470b97fa091c329870b051512162428f869b1336245704db184b61ce447982549b431ce448d4d9d9a6a1c141114451817611426cdc0d501ae00aa4cbc997138d365e47a900893870dbc1b189c29b2b1cec38f4d8f93aa0e644e24d89a6fa2c326c1c15d02de00aa4cbc9d5074a265a6bbcd771b063ec414f8e869b070a841528e529aef41ac7d282a31d012abe39c8aae960733cc01444f995fa2c2c27c8b029ae705a40ac802a959f4c245728363159d35be47985d29ac7358c572836f13a5358e1b88375138d26a653c89a906ca29da5a6c6470c9203ba138c13304e1297e5a6839b14bd35760be82070412011469d4d579d5e0b747c04d5185c60b5c7664d4b844a02fc4974a55872a0e8452a4d47863a0e226a0c373074626fa697c5a70d5934567fb8efb05b23eba005c00b159534464dc8a9d06ca2a3a546ca9b06ca2a32687c31d24751f563ea8fc29a1b115c3564d078a8628f2271c4e3289216425dcc18d1771245e3618916838f02fc69d81c7077d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac2367c5af22c91ace16f82e51ef518762ca859921010ebe9108f331ff6049c1d745e38da21b4c34f8a1a8ba32834504456f8b4217f2213c623145d0ee6308861504650e162f1832f1ff50dbe351929886d333cc724434d9dde38d414e8eb8869732146788ef0861b331c7d641cb869a1d1c6578fac82f3089c186411b826e0ca2072c0e50236072c1c2834b16f617442138369144a289c2ed836b13d205e44f9937906de28a41ce8339213d0da61ba819f033a0da459a8bc7168e188c0bc8bcb16c20ee41dd8a711c89109e2138a25144e176c1b589e902f227cc2b7836f1d1e0a7c7e2456f877215ba2e8cb7b067a1b3c213c375033e0da45e38b4702f22d8430e8bcb0c463a3c1508e5486970e140e5811b01ca0d2c5128a270bb61b74840434ba3220cf41a543858396046c072838516f6109c2e88a2706d627a4424834514e917468d380510022003c8fc8a9106ea067c0ce836911ee391c5a3829b02f238f467d84371c7e174416e8e5f1c8a0edc78c44278d66109c513836b13d205e44f986390e3215be1dd8d7707362682213c19f033a109c2b746b38d661b3e513836b13d205e44f9833b066a35dc890839b14ea05cc4d046b386ea0da45a3817916c218e430ec3b9077629c46bb4385839603941c28a25023638445134385869638c48d3434b83961f5407241cb82360394a5e81cb069645b48b385a5002201442fe917d0b860ccc1ad83850c3a289c1b589e8870b17541c28a25144e27a43aa86b30d9e223443186610dbb1894503461d91ee2cd41ba819f033a0da41748b47275239121c2c8f7166a0ba417082f91cba0b4c1d583848697072c08d80e50b4245f472c834b06de18741ba865f978e188c5e5461d81ca046c2d08e8086df28943118a288697046c2d085fd0b8a170c0e5834b01ca21cc3548a7526ae1b8c1ff875f0e262dec64f434d8e8e329457a422ba15a2f2a0f1c22b274d072e4fe811b82361a7c0e58a29144a188c3518a150d26039448981e3152215c419e83330672003c0098f6d17b212c4890948713fe27cc1ce8c8c83c7039408d87d48397046c34f86a301ca078c1a681cb0c461aec36a876316f20dbc3ea833d2321168e19e87d4884f0a84723434d8236039448987d5067a2cd20f1c11b0d3e1a8c0728b5f176613ec5df8e430ec62df41b7863921023a1487282a3067a3eb208dc913069a1a8c50a84270d3e28a4512862301ca078c217811a83c72894311814303c605bc8b685a283c717544d081e3140d168e739829f1f2d078e1d387510c46033c2a181e30f461e94431889d2542197a213c69f069a28a4512862310050d36351869f01ca21cc2f4834d033e06741b48639084e390419e8335224239245a48e511689109e0cf836f03962454483941527b60cf419d8e551cb2253448e8568869b4644489833d0676327a0e5cabb0c462ecc27d8bbe82eb1dfc00040e581ca415c7ee8ab7137205d41a686cd06da067c0ce81cb1c8d0d3607290570d522ad40728ab70eaa26e482b8ab90c462a9431c8e85033618747ac8173147905d64dc80e520ae3f7435494bd156a23c455b94bf1572188c0ba836d120e072e7258a8e82eb12d4742819b1eb205d48b68fad062641dc2d1842709a21e3a072c0e51372067c34f8ab5154a189431c8e7281cb0394351869f01b21aec36a8763156a26e45568ab9153a188c11e942f07461fec43086dd0a7a2a92072c5d508560d34084801d0912072c07248038c724052072c1090baa26e455a8aa526c2032c312866110fe22043c888030226213c0728a9d08fe1d8c8ca914501be3bc21a6c9b9156a25cc55286250cc22204401834d1ad22a72744c9cf00f225f2743d4b50fa13a068be84849cbf06c424194b50845394e342894a9ca3188c72c4a0d8c462832725c4d3223539268739319010538c602891909c5f446c87384ef09e2173c98c4e2ba96a0a1c6ed8289032251223a3cee51f4a0b9c836438b87160e34163874682233dac9e284c30221380e2348e9888a307142284b579c962d5a6ebc57f236e19426dbcb8d172213ec50342ef819e0bba6c5c2251c05309661290089a2307142964cff82fa07e40134b3d83ea07b410c4a0f8e82283a4c5c98b1f0d0186030811f1679321e01f91f0827719640144137826e04ea612c09116ff0c4c7c345d38c92174a59ecc2500c1228e37283fe87eb43641fa88a308b23ba255ec5a70aa61c1431a4abb9c5e2eba227c60f089d2a863108bb2953f33fc2c394e48b672a7c76b85b320552a7e54f846508ce3b8a54fd04b08d23b7a1ebc3d71fc926ee8848535937614d2412c595263a00ec4124a3fa012237e2628f328c1f183c46f40498092534a21fc43f123d27f6a5e9430936b0f3435e855292eb2cf431c406188620182271d21b09c5228e86c8ee686131b340ce89bc823740bc2628f4280c327f418483c900c226ec9108435085a14d451f88a30362046c3c585c91369228e4518435147e10b4244847b12e928fe3b18fa1231e1a8c72182550b9238aa4bacdd70b920f2403088a312ea1aac4da878b18a2185c8d090550756321c6069301005126d6752802919e629fca64809092eb4e4c98890570c4a450a184c5c9061227f403089bb244210b429a86a3136a120c8848ea512e926d618489fd00c21a8c35089bb0a6a10b49108dd70d26) (ReplayFast.packedGroup 6 0x171c5fe825b0bde01dc3268943267e0a2203bc67100de01e42e38bfd035a09048c188730e160734921806d035601dc67980f11ba101de0e6848100de01e42e38bfd035a09048c188730e16490c0d594a700ee042c0508acf085e44248698af0839b01bc03c85c717fa06b410f825b035650e491481cd23c217c472986bd0b8e096c880828582d223fa0e6c0790b8e15bc03c9229287201bc2e38bfd035a087c2f78285085e0732142c64d0b8e096c3378ded07e21b0491d41cd80de460c43980790b8e1c2c5fe81ad043e06ac914864d220222940e68481221214d457841cd80de460c43980790b8e1c2c5fe81ad043e06ac914864d22022294078d4a701430cec606407980de06aca5383c280ef01bc0d585a300de09240d68185228206aca539439078501be03b806f014201e43518ef714fe1f545488849086e234c873872c80f30284142807700de00a49c98a7f11da21cc03c8af10faa1cb412c8a911c5638bc8f389ff086e03e443684a3093e13a4a049121063a105c86981211426073203cc8ed161229fc4be8e63202601e42ed89d2814301dc03780a10ec61a8c07886d481430a1403b806f14fe1f545488437014200a420d840d161225f415f83091d123a0a15fc40d08360afc1ba89ce8613176c15fc9d315f601e411d8474850b01dc037828500524e4c53f87d515e22a4421b848103ba23b43968ddb1c5e1b3c250849f057e105c86942859ad61a8c078c6bb1ded01de03b80f1122627f403b40f18ce201da072d1e51212194203bc06f00ee2c0c03b85e901ca10ac1b440e589be03948b6802d294e459c54880770d9601bc833842b010608741f388d3244240248c88a3f01e1039603b806f160601dc2f4806f08560da41e18a7e80ef01bc014939300ee52f4a5c80e51522459c8b685a5002217f435f85c526022bc422a853481cb01dc0378a7f078603662d0917c80ef10bc0379393096a29fc014842b19e64a8c3368af100ee459c0ee88ed244101de2f785e7090e0f0c4ff810b001e4704712899280eb033c065896680df01bc548807501ca10dc03b890f1092439a03bc0e500ea01bc54880d9090e196c142830910f643848338fdd11d2032c03b916505ee15d42f243099fa2398c3969013201216ec82b8595006a178425a8d7e850b039403781dd8672532a03bc34d03ba0a9414c8eba80df01d406c80e50faa3f7482b8aa500de38bc24f84a100ee0a1426782be85f72f9c8c842bf84e604cc7178487003a10dc339866b083a439c2738553044625149b686f0850b36a43d68ea50612314469084d10a6901de71784a1093e09cc09987d5090e037c973817300ee451c15f94b526da1b1c142864d1bca19cc4fc42bf90f646448068481136e10ec4d94077890e037c0b992e71c5e128424f827302661f548e184810d564ecc8b182fb00ee52d46798193050a10945e882ff167a327c5f384cb137a26bc6a0834e80ef439c43d843710a605ea037c0750faa036407290571fba121c00e906700ee037c15f834b080e1024354863b0c1a182c492876522a2086c10e821f084a02fc0378bbd00550d2e072848701b201d43ea90571fba419c03b80df057e12d4612866b10f6532c1d589b91cf6067c66e83178626393215fcda90f5a095e3668ab680ef4b9c0b9887b1fa2398c7c39191078e404a03ac0e500ea459c03b83390ce2292203bc07522da003c8b385a501b2039412b807724520bfc2f38a750d32371c8e087a280ef039406c807504ae30e48b68011294e459c5488339066601dc8fe8359045a33da12bc25717be476212bd4a722ce2a448338257147e01de338807684af419c3c7887b18ee0eaca65407786720ccca65874710f646441d7407581b20394243801d0b4212142e3807500ee29d434c88331006164203bc273026616842e38e2f1d0e1a0c1a587ad181a3a9419d91c117ce10bc29a8a0680eb12142d080d901ca121c00e83851fba29d44748c390d32250c33a810b068219c40bd865921820cec197819f053e01dc03a8e791e463e147bc8f8d04ae049c1f681510f2e1f643b482bf062d042e2e3810a8ceb121c00e85c70b22250c13981330c2a1b4433a822301be0d4c1ab8173276e0cfc86e8b3c8da309cc099867516d90e1613981330b8e16847178e870c9a0d2c1c286592202525ca1d43858b42121c00e85c71c5e1a0c2c8827302663a1c1a5861505fe22941c2933d05f61b1c4189438870b12d436884cf070a2f7c43d43859f0e327c8c88f33070a4022242c5a101b20394243801d0786415c2f386990b221214419860d0f5a303419d8be71371121606c83c31fba419c07290570da2121443d80b10ce205ea242d067090e12d4368885510f612145bf900886971934243801d0cde0d2c46b48038c1a185c3d1c48711d210bc4ed876c8f1f419c888948910f51b462438bdc8697193433786090c1a154c363892a81b303941a586a301b20ce43688d6b0d761af4a658e3a81b31a8c07280d90da317d4072434b81ca34cc3c78a91067215c4367800f069635ac35c86bb0bcb10dc240842286971d84243801d0da217942a983b906951e3e07286a30f1e03666b586bb0faa03623c7c0e5090e007469987610da217942a983b902f51d7e1d1839513e91416479835a81e303c42824747a05e405c1748ed68dbb00d403e46d38c1a)) (q (ReplayFast.packedGroup 6 0xaa4a6cf5120d207547724913a99a244a49cc6c9044e30a2336c66d148514e629c8a4692570b8c56a82d708b23b2206cc16f02ba12243e880d8924f18349e1925a924b13b410c491d9956037c8d1832885db0c4c1764913a31210dc90a896092133d3c3c548ff9aa2345237ac6f511ef252c88048f1812a235e046802a8d2b1cc434a43c38faa45f41e148cb883e1e82266c8f3197d121624283588937133424d48c58e164402440d3f5110106f60de80be8eff066c3bf48b9884a33ca453d0191fa640741be8ffc860b23141828227144122960e28674913b4f6ca008dc2813b0274436c09b00c10c9e462832710d92236265933c91071e7c0a74881973214e45e2487d9e9e280a3bfc77f010121b637a83048dd3422422e90948937126c37448619daa405c22e901a90a7472c62890fe8eeb46b46d185810ee9213e0f290249067089c10f8200896f12dc81448318c822c5a401c6f522011f4e0cd89a48fa303fc76347a3826e14423c7d10f1b211da611d89388e8f1a5427941f3834e07ae0f981eb04311ba6a37851717ae1ba238ac0bf0c791c2e34b894a8de30ffc8c246e9893646b2368c46108ce421234ec69d285d1a9639886a48d7f446c53a46b7957226fc54e43898382149a0bcc17d0dd20e244a581788d6729a45c646a58e721d0448d469da406198234ac7390e821d1448d45638ac616422afc273026607dc0f786530abd1a4e06f816f03e21fba2afc1f703de157a33ac6e70a5919be19e81aa89a3405426890088cdb2954a198a5c8ca319446c4466992fa03245234657930a031c53246518ca22df41d38a608ca30e8c1d08a728bfb1c545cc45f1a02a40247c3850f1da517be07392868aa3112c2a845e7855e01ba2c7c0b50b1d179626b92368ae717942b9899a8bcb0e8446545e3a0123b4c23390108b970adc037436596820d945b9436d86da0dcc59945c593aa2b4457345a395ba0d9456445698ad2273a2b9c3a3134d15aea43854e8ad32b841b28acc82171ae4085407580ea28e4063896e8a6302b45b844eb85823a7a271ced31fca0b7480344d19cc63b4c6048fe4895b4cd465d8a04894715cc527899b06da298a250c35b06b223cc116860b1a9512161168d4a88eb0e9c1d088b8887725e44bf837312b90d9e1b384098812119c234907e88133bc42328eec880f2da49dd8b96878f2bfc4e643b595a6385a1b4c3b506d211944fb43b5a0ee41fc22c907a875f10042b58834861b41cc1608faa85b70c3435982da873b01bc1c2c5f9056d0dd63af8a01073a27b21b5c6950d4a16421b4d07308be41ba1b3d07720e611ac773434f931640221a6c59923d90d2e38b8638861343c417d42bf959e172a14acaf314f60dac564428986723192141c3391d49059e22c9040817b13ac47c4077983a401a037c07714fe0c2434f828900de06ac19d806f035605940b380bd0612169c03781ab067a49d40e68283003a0afc6ce42838696059c05e83090b4e01bc0d5833d0d960a0c03c8077032e229c8108e651f1200cc2cb91a520320d344ee8e071bda376c14a8fd2869b00743f0860b01be014c2ab8bf0869701bc0d580bd06120cf4141816700ee065c25a84d30d3a136ca2b88a71cca3e2480b85311fa6243c31c4309861201dc53f430980ee0c24037834b227206243f2434b82ce0d2c38c806f0356059400e834b0612059c03781cd00ee06ac19e870f0e0a169c15f87e50312246c2718741243a46fa1a5c30902ce01bc03b85a7267a1ab433f918d0fc90c269d2806e857f183406f86b08513121c144428380de09249e98283051318e40b34283a0ca01ba0b3c06f03560cec03b806f0356059c53f833d0cb1059e037817d00ee06ac0b38a7f067a30320b3c07903560a0c0588247170103c6215847e817b02f42cf82bf01e201bc0e685e2817b01bc0d594a700ee02f41448167090601bc0d5828582ca037a0b3c06f017a06aca538077051201bc078899f057e06ac2ea8077050a44e40b38308850b01bc05e81ab294e01dc06f81f90cb229fa0b3c1f902fa3b1205ec0f100de06ac03c807704ba0a14141834b0482059c0b18ce5017a17c4205853515490d2e037828501e20afc0e6848906961e2c95c86570ad10d2e03781ab00ee03c415f828500f20a0c244899f294e10bc2ea853514f628e45538a9910fa37742159210861329fc55a8a3d153a332c3e98aaa857f17d407841cd844208bc0d6410b8e721adc5e840f181e227f433880f1839a042c03781ab294e01dc07882899d4a29fa078c06f01e2435c15a40f1890e03c4085806f0cb606aca5380771706455c14482411d4a28c45408a7914ee25b41b390151f0e3b4c7f280c90c0612b2144c06f090e48cc8ab428584ba01e40d5923d2272012c05889268217042c0e6c06f039a47242b7410b82160732141c25d009602c499a89270769073603b8b8900dd042e2f785e7090e0974078806f0356529c03b915704420904886810b039a419ca5a86c705060a120e6c42f090244240e68a8114f229dc8778a7a839b1eb429a8302821717bc2f3825d0c1a19bc334859109363682078c06f035601dc8ac8b8281b310ac4414079843e46e203bc07700de168c0d5407780de01dc03c80a1a3c20cd40d5407980f201dc2f8825b0fa20284349894a814321cc2b4810a80ef01e406c806f00f2) (ReplayFast.packedGroup 6 0x2ba4a408d2b24fa26845384acf852212d426d8d3d062632e2566d3830265279e7c98edf05ce412a0a9c1d7098e00fc0a9917f0809057645f8e15229205724d4c1ab0fe620ba492c4c509823cfa46bc241010e0074464930311e24622346c241010e00741028209231202bc0dd804311ad06160d5842d010e52bc120920f107e061497589a90911061649294af13fe06ac2168087003a09040d4809503060614116927501221a34566847f138635e44f38a7e959b021c2444925886a4efa41fc83f02ca0904043801d03564b8c0218e25164a501241fc24102ca463ca0281ab25c61fce04387f28a6f2ae429b8aa48f87021c00e83d519c91d1e49282228a1b143441f438f8e8e08bc48d430b84320e3c1858222826f096c09b83510f8600aa564d18f24ea10fa36fc22d0d261fbc021922e8d4b1a94277414b8c121b7a039c00900e6052a55ed3d11b5929a62608a689577165c151805b0a752abe897871d12452a9e28a8c508567066c1594a99810e244a229c489068e114a438c0a71a2e21c4936413f827e29d2549c477086d2a3e6f5806095032d4c1ca8b668daf21c436b43d7a02a3b4c1eb900894f30ac4030412f825e24f2539c29100c21f5246ec76523dd22d6358858d148d16ae02281a886ab02f410c432795c22da40678a6086170d543d143058a862c320e1c2b900dd069e38b8a0c82f316ac0bc93d711b905e62d581a7008e05e419583b3073a22d41824179834e011c2d58df3073a0ccc0bc925d0d2e252c18541a78b560c9c30681a70c9a18da0d3c5ab064e18348d3868d0386069c6b8873483a316ac6f991f9009a29e45398cd30c1a02c437283b3064a074406e432584f609f4192859094f301342d58a7919de18e424380dc94f319349dc4a73809a16aca768cab27ae200a4ffc5c900dd039e073944e928b10d40d544cd8c5e18c4266491380c201ba43dc08701120182301c3c9079a21ea162c6030589243601d8c0324d90f16a1183c491472da411e8a068eeb4d8c4e74615a0124b347c345d186e62b9a2c2c7331b2915f688d84f313fe4d622b5c2a9055a0e7229dc033265513d62c888a31409124633589448843108427a43639d3e38cc1518ee08247452409180f90a7501fe03f90fb185d081e16882cd0c2a433a0aec243040e05740b7836288ab0b04817406b80d60652123c4c90815069e010832319f5055e043848725f2021c24385d081ef0c4c79140f589064e5a04dc5bb04ed026627385cd0d0e1b22043c08702ca026411791d681330264043809b01ea05f40fc81aa81eb026c043809901ae091c7628c6c8133026404d806e813302640d38087090e36fc8a480f501ee1154217816302ae0d8c4a9858b28623c94780445581324f9a0d3c09b034d111e9d5856a86c707f454981ea834f021c0b28483010e29cc12381a727ce035c76285850afa102c489432d83063e8a0d6c35906c648ea043c09b010e08bc89c408781364fc403793c90356091c0438a7300f22cfc05981ad00960f94223842f030e455c8c185f30bda19bc22092ed1cfe1cec00f8557065a23943ba8493071e1e9a223c06f048e06b40c39157035601e40438a7327e20f9415b844709224d62223c06f28360ae205ccc0d01721ac205dc4790176115448643f9814e111a134c3f904d1110622082b88927407480f90170926406a53bc25b00da00aa50fc0bb08a5148e57e8a1f15e11156291845492170cbc4854a7381364e92538c737253529a623292cc869f05ec1a746dd8dba00d45f04a63a286405252eca5d1e0e3c842328f1c94bb2974857846721792976235846921551cbe39c872f1579296621782b88a732c1c29c8af085df189c1774a4ba95a292c11d898094af40bc1898f9694ab2ad455286211571293e737904b20563b7c6048fea949752b44fd49bb93763a92521c7a91f16165c81644af9f2a0c4c816418b895e46a40c5835c9473037c0fb87ee8fcf18c43178d6f0fcd28c66118d38944f09e495c4a21883613c2275c4eb1dad286e50d902a862f0c5c7334a1f8a7a2c3250dc3131f25158e2a98562925347d44948306941b169c6864a09a24229d24f2c9e514e928062ad855d173d27fe3a091008d5f150c35749fd811a3be24fcc2b90562023c4fbc271051d27b62178431057127a61588435055d014e6d68053067d27761508f8893b7341c55c49d5911a05024cec111133926fe676933d0ce922064408a6514e614dc536428184e604cc339866b0502144244dd2c1179520a6414889a933b414484c908f06fa3f7a140c28104bd0bfe17d858d1339041e17f8106937b1c5427841bd906606f2131c0c500e6098a3f3c3cd0fcd1ede31787b681d712ec07549b79be6387a0d9cdf3036526ce3a99428934b2fec6494935844e24d246dc25d11b524fe00e8487127d071e00c81c6912b096c75646e78dce372a2fbc5f7143d206e12d88948b07206c2c1485187962142496c741155d233637388cc8fcf1d7449647b784b61f9a1f8c4bb0f6d097e12f83f0870313141c049a18b4e374a1c5ccb71efd0c96192838a926f24dc15b499b8bda16424c9d263057210ac27a447588ea128a4c5c641163d25be5378a4b112e296247fc8ff1aae345238ac225045a1c524b3c39514ad25864a681d903ae3a52185c30b11ba089c8d5495d8b1a128a0b8c17102be))) (q (q (ReplayFast.packedGroup 6 0x4cc1e583cd0792069410086eb036a10cc5f181cd033e26ac4d7869f068626b4698832f1a7106d610080a51ab2002c0998273036908060528d59034a002c0998273079a10cc199887317c60734698819f068613944d541a5814a3564005813307960f341e481a508660ccc5f181cd1a62067c1a189e313c20ce44cc83951a7106d621982ae834b002c099827308660abc0e68602814b002c0998273045e0f2c11082290792175414d80a51a620cd4199832f056234e4a708a350d3e06a430140a58baa4c7c0528133061e0a6c2ea8273067a0ac447e8602814b04cc1a18c730baa08bc39b8221079a1d1436a81a90d9a06744f5400b82660f2c1108229079a0f2469980a505aa30cc0058d31036a4cd41a18d09067234e41bd8b29158a312c1d083a3149a2cbc38b8204814b069419e8d33034a0ccc69880a51a7a165463981e5824e0e020d2cd3d0076030405281331a660a6c65c89a51a4a1ed43b78d1c814b079469c80a5026609cc1e58749040239ec6ac82cd05aa04cc11783cb04420f346848c331a6206d41bd8acb18e6326c69981a517c60d0c0cc89e0859b34f422e8bf71a9108061e583cf0402030499682d5189604cc1e583cd1a121c746984201814a2a5c69e40a5814a079469e813307960f341e78d391a12280c6a4925b266a0b3c1668d5f1866161c01083291a6208041a18d3284030ba41e583cd07922b145638397073221c2052c1e50dd202941008d591a7231cc699822f0442326c5f181a5033227641e98331139204cc17a8d3907960b7496a89ee86630f2c1e789c1072a275a100c0a5057607941108229159628c410040a58576079469e83c9036a0cc43758a31197230cc47780a50f761e1c93681cf0cd90cc60f28331036a04cc1e583cd1a7230cc69882dd0e3b0dec699834315891ba6374833d0dd206d43758d3d162e32e2374c61b0576079411082290dd22b2c32c8201818208045238ae918e51ba60f28d330dd20ccc69846e99a7204cc1e583cd06f60d0c59541e583ca356437487431a7a030454b86710e391ba60f28743018231cc69e8339197226943748ba68e870ce456546d78b320b8436b8cb483cb35640da8c331632357c33881e50e3b34f4233845d1aa6352438e874283cb06d469e833719721bac4d281e4963334f419b8cb90dd606d458bc50f1865002e00581b515951dfe018877e96070ffc36a42c5898a321a055c2df06f602ac1624aff848a0802575c1ef0d1906ee0dd852129ba4352374c4c51a7919b61e5866d1a711b4636886e895d3074c69c4a9f8b2a34b203fc05b00fd2a06026920894273cd416f8f2a85fb190c17e49d1885a01ba4b6c58124ae0a324b0c425206d13266f884c9081600440098a9e82a3186c0a8826112c236a481f845b08c6258478381510b3625b48788e9a92db098421884251c6e3c440cd805b06c614ea4b0d03f08b640b499d903f08be41220a8c961207e117c22d90ab1f82109485a84311d1636b44b68f6f02a2133c85d41519b5a12d40a8496d88be116c87890aa92c340fc22d902d207e118c99d896092834a8c277911b0f4213c45dc87310e7202bc058821d0dea25020a8c1290062066c2708d0b02a1258675884d51b59220e38885568263066c4b6412f826204bc653484b9106212a0abc157010e121c4e847e18ce21f82473c8e712c118ae2cc862a925700d43ce4693836a1a4a177c3a705dd02f610e80bc87cb06d41f244218d861082226c0ff0899041e032810691ef121c5744287851a160412d857511ee0a1a0e3c011038d2316130892a913b37cc46243af8b260eba1e1c2910785009e013889c9337090c50945838232160a37acdf30de917960da85e4817b08b405e49978ae6265a4c1c48715d2441c8ea863492db13142cc92850db9258635e8bb080eb01d4523933912d925362f9899a821f25844a68eed03a63d5a029c71900a50366215848900f211fa029caff15ea17ec33894310b16167c9d78c6f228a0a442ea861b28a62a04883805301b20aa40bc8983021d0366a29833f1c3603643364a8195ea19c457f870f0e2e514c2cf93af18de2fa412985d50c360ccc19a88b501be24748d192a704be043c57a85fb0ce2167c637943113060ccc4f449838e2e0a448838053130619b456f92f09307386c80b901f067a131c79a410f96ce2e3c5758b1913062a0411f810e95ff2bd404385fb25e12bd621a806e93bb401c4ee9020905b090441644b18b5233a2096d3490a2a161c09684b119d604e2574c5a718dd15ae15286cd033e4692071c04d0b4a15ac0714ae78546016c019853b04ce49c43d984fd28b12b76021931695ab11dc5e644f7a70e30ec23f873909ed01a613981332486019403488aa916b082445a4ad38412291a568c04b01b92b3e8f2835a959b0f7c73e83e095134d64600418f831e0d62538c9df145227cc44b89ce82cf11940b34a33a022403422c900893430dd46c744b7898212da463cfd31cca01647329023202e1bde2cc83f689e706d437b4285810e037a0dac33d1a66231c2798285066a06d447ec33b02ca04cc1e583cd079234c469c834314662a22463cd33050a13cc98f860289e70a141e68335026610d446381cd1a6634c45f18343033e26aa142cacd0bf60cec5678acd09e6021c14244f382fa08bc3a4873704521d1453a88fd09e6) (ReplayFast.packedGroup 6 0x19f4095849c8f131e244558c42918b165420147898f1212d42678c5302525174420879f08622f3c0188c1e918310b45e747899156310c218842f1b5a10945e790c318be309c62482a32696066c3c487f6915713144558c4311822f3c2168c49086a317c3c6c78d1af523064558c430ab605fc624819b0a06211c406888f117b10ac62f48ab886210945e78c4902ff156c0cd817f036d1ee605980b10f71224e21a8bf890e71564583854b161921c65ea8cad192e06dc22d800290d300d401f8bd48f6f15742ad85031086211c3b5880d0f6d215e279927c907b10d462f481b8fde2e323f8c55d1402127c5ce47ef8ab2156c5c8849f17251fb62ad8b908b7f15742ad85be8a8b118c2348dce814f029c2ae855908c2215c2a247df884a34fa3edccd519c2132466d47d385ce34a23e1d34b036e386421a8c0a8ecf1574243876709022e1406589888f7334642248dce8f6f31fc20947a98cd64eba2a2c55908c215123d1c559160d1e4e34a93008f1b44ac9a547878e56156410882170e4a42e45e0879313211dc6a2e81290ee11d9e2ae848115f11d6e2cc8bd2836f15742ad81b68887116c221474f812a02344a987ce8be310bc2f847499f4e11a47d64747801e00644fe4745a95e27fa045c087003a024c04583648b57062412083650b56455a318c6310c5e151a3a1d0c7086d1cde0b294ae8e5f1b7c08b472d805612a43dc471f810e121c98893930c4a4bc21e8c3d1148a0e844b3471d84461b8c2274415882a016c9ad437d9ff6403c805837d1fa108e613889f70b22252c30c423184fa08c211bca47047208dc4bc45df986e00cc2ef412d8b6630b429a400b801604b2389c00b16051c260058940825f002c097411b8016046a185c00b06151bc60058c708dd7002c3a346e980161f0a09bc00b026d0576005815c8dbf002c3c6435580160d522c7c00b0b1d1b4600586de834f002c0d346a580161a92336c00b1591114e00584528923002c24844f5801613d2091c00b024507ce00581f28883002c22045638016158a333c00b1471194e0058a0c8c5b002c378449b8016126a0f5c00b03d5184600587a28c1f002c45540bd801602f2301c00b12a117fe005872e8bd7002c47c45db80162cf22c2c00b0c1d113e005844e887f002c21f4561801625d22a9c00b1235151e0058d9c8a67002c686451b80163312070c00b01c11446005893c89af002c48f44ad80161eda22cc00b1125115e005881a881f002c3f843ff8016194a1ecc00b1181015e005805687ab002c2b043d38016154a1e7c00b0a210ee600584d68757002c22b4387801620f21b5c00b081d0d1e00583fe8273002c09c432580160f5202fc00b00bd0c0600591928467002c11942238016088a10cc00b04310b4604e8b5084d3002c243801d068e0daa103c43100dd069600581e71b0607c402b40f5834a03d415c41e3837e045207ac1a5066602c402681e311ce0cf419c82b7126a09a42bf8889040e09ec47d800b04ba0694121899b045e03d2134c25d05a209f407741e3834a02c412e8ced191e281416882b904de09b419c8533070e0c9415b41a5801601bc12e81a5077217ac07741a5a90219fc34085a11826323c03782690602002c12e8a05275a24649ef821b044e078c79691d904da0692180c00b00de17e4a40867f0d02323c0588339140a0b4418083ab0ece088a134c0b1010e037c120825d01ba010c5c04231a87a26da050c99f24ae478418f9227014209a42e382310016021c00e86a101de02541dc86f484d30f3c35e8d0f030e47841a081970d96416c199833522521e9c80390211e6a27747c48377007a09a21e7c32f23c105e61538178879b408c76a8469202d0f2e4a59212879329cc47887d487331fb433343978d2e1a9c2c8438d8bf6390a1b6c5a70c750d9600582410fbd0d866b981aa8663061c00b430f8b9e1b5216ecc0d0b1a2b4a16ac00b07fe09c415b41d783ae14bc16a8e650c360ce486083b301620ce401f84c708ca21a4405886f10221ef42cc86f305a617fc2bb83610cb60b7472683c31b0d0b7600586110e1208cc0e142d58c360e4c16f82e90b0a1c7c9458e5b1c661b9425641d78de61c3c38887131ce639bc73282d51c820b74733913708ca075c1728e4d0666054c0938e6083af39bc72084c708ca00fc202880b10de20443de8e6503ae291c6a6910b0c5a39347358e5b066643348d042dd8e2239bc3898e6505aa39040eb870f1ce61aa416e8a4705ca36b472642dd8b5a431c10442d58e2639943888e6f0e1e39cc3ad875d067a1a9c72683c305ca43c45348e6680d30b5481f82dd205a4e6422c800b20920244034829101be07dc0f787d514e6528436f8723050d0bd600585a9272223042a386730c710b5616a902d05bb10c43ea42d581220b54826800b0c16206c4e142d58f520244148846908ca3b84824806901661f6c28d8f410a2a411416a87d31ce10b5605980612592065c0e7874e8453176c284409184520242166c127190d08a614885c904510a6600587ee845f34eca70422984521cb415282991fb108a672b8e7105361cb20d2c38d0e96089411381a4844319c41a54205a6b2446c8f2420192160efa0e6c2a922f906d648b88ff118a1b441ec41a5886a22f2099c2a922cd0296052836d142902961b28a16801734cc0528d590016)) (q (ReplayFast.packedGroup 6 0x5f42a98943275d030e05380c30902270a0d3c5a70e1e19cc31940c38c16169c3c7863a814f06eca6f84d9001a02d42ac855b01862e445db8ba908d2112c2408e75014d030e0dd847708f2537c26c8335001a02d40c6949b26821cc439c833b034e05f4061846925e1030e23c800d0ab2387406185a109720e3c2258bac83770cd426c94df03762804884855d031a526c9a0867f10ba0cec19e8b5715ee2bec27f89ca8377003405a855d170a10ac23480c30e2e06063058767280d05161cf9380818702d4006803b1c3a3614714849d0972471446240a789723872039c55d170900de00680b508d2119c7114007800e51aa00ac0c91321003600681810902029c1a58de3016a00341688c8b018605140c08481014e00dc20d85590a8a063435d80150a9215345e286211781005605a800d05a2322c06181450302120405380370a8a156400a8bad175e152c5504015816a00341688c8b018605140c084830902029c01b801d0836156400a84bb0a9e2f0c6ea871b09fe06ec4648a22806f073c01b855917262e542a58549173218e45c68de30976188c6ea80730a2a373a053c00d0186060420d8483003a02d416881451916376466b916b084213c4261867f014e373c40f8de308d6206a0c0c0b50302074e3b3848883030b44006855d1916021c04e8a1103362fe20a2cc8b0aba15640a28ba114ce07540e98dd91b6a1c6c5c285570192127c4c48dd5013a519c5fc41458e52084410b87250906106c6e48145130a29940ea81d31bb236d438d8557173212d437e817f22310516241814512d2051e0658a46828b120c0678668818702d42ad80c314d628042418b910192263a061c00d018615642ad8bb71402152c2408b91177e18e4a3b8bba8187003416880c31bb1005625d8dd50d0614542a28de30b4e21744ac818101050036168800d002a10942978cd7041216b406184f10106133c1de933c818714bc1048393016a1cac2ac855b176e2e4450081c108d6120424182031776263c12293e916e90056168800d0b5a156c6aa84d5085e36b4a698431084a3a440088013002a030c0a381d90872094425882f5172228045df81450902098c656414585a21ca4392855b028a2efc1c986fd10520a7217ac6a52936323a14ec55b17222804236848104c718845dd4145989a02d410b87250ab6362c46b93a315fe13c450e898f16ea2ea45c88a0112922efc0a280cb109a12041318bbb0c42306a128c6f30e2e1c6c6168b5710e507662ac855b03b21c6c85c8d8b09e22eda0ecc1d90d5a1a0461f41d98a9e463c61d4147a9a60054009842509aa10c42d6842f016a15747dc8e8d099214642a591b1137e1aec041822d24ea11fc57c82f514220b9c4838dae818713542d6855b18d2333c5ed819b036e03ac40c8cdb108e3ee426485190a0e152c36589be80e7517c3c29344801b02d42188425085e003425a84cf00e62f545ff8c0b28ca04f2039c07302fe01f6a338dee80e700bc2ac855b192232a464e87ab0ace15ac641400d801a10bc21284311b5a3a440398bd5192232a463481b7088a2072039c42f084a02d403e80c3028e07646fd8dbb03360a8c2cb82e30a7601cc6e641d9836e20743c1805b197a0a8c6ad4147a9a2004c0078dad085e10946738ccf02fe03ac0db805b0336130c66d881d19c23ee474687831106145c45c808105220a7426b8cb0818736b421285ad0ab6030c667817f01d606dc0cd84c319b6206467088470e36141c365933c81871094061881d036e3512061d4d10026003c21784250f0611146fd817f01d6016c0cd84c31c3232f421e8e211f723a3428b82911a0a220c45c84d680fb10c45f2400d816a10bc212843103b213546d68e91082a074c006807d17e900360e984d50a5e00346dd807d8e36155a006c19b28ce0fb40bf81b700b6051c40e88170f06208c03e80c90186517c00682510fb507662178425086202d40ec8dad1d2210540ea8ce1182237d471082a30336177a20ac55d17aa32446548c690b2e0a8c20a80c715cd076625a84cf0dd22f546518c9d03b23cd42ee832f18f917762ae8559025617743c4c42519211ba60ea8c1128ce384a2dfd4750a0d158e8788dc8889306dc44942d1a1e234fa09ed34b036e305a05ac789184202d48788c42816b1e24610833d184e30f409e80b518923d14460413d8982316425c8c53016a31243c48c21067605f42b188270f7a0cf461e8c2714a222f205ac789184202d440b8823027a12d426084b918b2314c19d868302fa31ec62784430892318c61885a70e2e217430687e124b904f605a876b100e04f205ac0b50f1230842df81b7269630ac5e78c5f05560b42370c565291e210a05ac0b518b213040cb855b0dc2211c406813d965a309c3c4833d184102d605a8c49010e00742ac855b027a317c2ca86e91086211c4098837101a158c62984b90806001424b45638f12308432e86831a56139c63d8517189e110c2248c631862169c38b85630ce64972374c13d18be065c2ad85070d9a30f209ec0b50856312205ac19711562f3c05a88430ed64d2c41e40b58f1230840cb88ab179e30f40d18045081a1364043801d0ab6140c28384b90d961b346298c5f0cba1a0c09a813d0b424a441c38c7b10ba1ba405a892c91571e246108035036e20743c187f7067a309c14f8c3c893b) (q (ReplayFast.packedGroup 6 0x1fbc3e14093896a001404988690806201c3b581b71816132c608409389b2134c7094003800600da039d27d010e51c201bc0151a7d000e002800300e600dc2608465171901ce00185990c3600142068007006a06dc3b5880710ca100c232807304b6024c7028e13183202cc5b58471193a51c4119804b010e1e8461c409380e6171c12d81b70ed6201c02d85a1000e1a0c2c88c190126002c438927d067a36640cb8ebd19a9024e341825b000e382465180b30c26012c8d68d2b15a21cb4290812107fd01ce01a81b70ed6201c201881d0f06001c04980a7001601ca053c1b7103a1e0c67c892b1b31024e0db881d0f06001467e892b1b3d01ce680892b034d00de0038c0b1822002c60240038aba156c2cc845b0886000c4098413100e4c8200ac4310b5a001400390f1218e12d42678c9d02fe302a002c00500e612d425d80150126127401b4073800a01cc41c88150126029c645817f17f24d2c21a8dde814f01cc41c8815085e10c409e40939072205400290f1269611246ef4073800a15742ac855b28ba127424b8495001215b420c8819108e156c28080730126322c2178ca90d9a320a049c4db066a35b2039c015006f0cd48788d6c802b001c5778c8a800b15742ac855b097200dc24b8495000a005201bc55d0ab620e43b98815101a1044209856518fd0056004856728f6104a006c4c50982328a003c559000e0034536855d174202d424180151725003601b800700e600341fd855d0ab6029c5c88b85090612044c28b950186132c28a8b8d0952155c2ad8b910aba2e1420d90ff163624eca048b3b018a281c94888850e822e5c23f87790fa248bc0498aa4818b15745c2855b1722502459d84ff0ed22e5c55285fb1b81030e2ad8b910aba2e1420d9341140e526c2778b970e8213fc2268b8d0ab62e442ae8b850836193c49d934117721e4c2d08a8f086d029e00380b5020602d406280c9001a11a401b800700e60fec2ad8145003a030c4c7834b0836029c6568dff0a2a112ca41878d131a38a42d08792828b02d406280cf0aba120c57c40c5800e157453380c5090625a2062c0b5001a001c53284690aba299c471855b14d600dc039803b07f60fac0628145014e0d2c20d8515195a38746ff94830ee21e3402d8e29086a306a0a2c0070aba12045334037800e02d401b8103890e1204061c55d14ce2e140648988806f157401b8b85020600dc05a80070906195a01bc0c3138600da081c145010e120c0038073001a02d42ae8a67170a284408184670292328a0a2c00701e602d2081c073001a0fec2ae87f109ba2e72079c66915e1001e0798073001a0fec39585590422085c392855b000e082466b8393020600dc5c98b9103821bc41018985048a2da41ed88010ffe1e444318481083611cc5ca410380e6001c10485590b4e1c6431d870d0c1648940ec400781e6040c039800d016a15640038b9328e611a46568dff028a15342628bac828b51cc2ac855b176e14bc39487250a9e2f1425a84cb2236526c9a086f90f1a2d0c5e188871445001e07984810a5e073c00680b50e561ca42ad854b028a029c5c88b951732106c0038e0f1b8a16543024007816a003401d855d0ab616643ad86230c0a201c48680071bd105162a5854901e6120429784770a2a2d7c039800d07f61cac3948725195a37fca41878d175e315c5d940f380e600341fd80b50aba15645d080f3170a11a40a285150a92152c5ce8163290632b20b1c181016905162ae85591742070403980b5128e074a079c5590aba2e84039800d016a2e1422e80c3192e15242628b9c80e7003405a855d00e60944079845d08d2030c70783350b4e1c5c6ba855703fa111c6de814516b232041bd8d22828b01cc07980c3016a003422e84691c1e040e38b80ff890218e2079c2630d0609448d681d500e615745c280f301fe481c11281030d0646b43a0847c8207089c2ae8b85083611fa07fc1d500e603cc90f8b5504a22e340a18729042a08443928b99028a03cc49d855d170a075403992250e76040c07f847e8207098c3418251235a157420d8b8481e724ec2ae8b8504a203cc2ab80ff04c61a0c12891ad026a15745c2893b03aa1464079855702c601cc0f584e908fe256435092f081ff040c07f8d8282c711640b187d081e7098c0ea893b0aba2e143418073016a1c4485c829d093603cc32b8af0853b1a9c4ac426384a2075403981430fda2e34131829d0e0e14b4112855d14422e1214ec14300e607541288b8d04c615745c287ed0aae106c27b4263a47e2d54394821504221c946508389173205160a28a6484a30754039855b09b2134c06185250a4e1ce411292c7172107660618b9283ab15642ae8ba100e612040538b92837720ec24e40c3801a02d422e84671c11029e00680b508ba11a42338e0f06963822039c0a7018600dc2ae80731709069e2608da480e711dc23d8479014e030c01b87ed00e600341fd81a71a56147c290844d089624ec0dd92f10d7608cc44c8045152506ee49d87ed25220dac34a85a11525069e23b80a7018600dc3f680730ab213bca4d84f126821ce41128529175a2f0c27f8a2280e7029c06180370ab2134c3f6807308ee13bc2788739044a14a45c94073814e030c01b8072818702d406187670c161aa4a0340c38c16069c2d380c30d0646b4695833b0a3e) (ReplayFast.packedGroup 6 0x1a9c86340ff80d60ef494586a70d3e01f41dd94790412436c606833502de0d7490c840b06ce2bc2035c07d0a9a1c6c035869f01fe30349c940ff80fa153438d806b0d3e36b49c992f1025a2922035c0370e361c1c0fb81ef00fa03142a58711195603fc03581030d4e1a7c17b82230a9a00745ae804d18b60a6498b853109da283c46c41059bd610b429841039c4a23ec021810280d707bc0fb810510a6289c30786eb00d5040e99693b7088103fe01b80c501fe27c424440ff8bf21222062c037003a337c062848881b732ac7dc40c58d2e0a72061c70307ad00f601e8bed1f1500f6020803d1e6d01f61de807d15bd02e619c8ade816b5344088407d82ca02d438d82411b1620cc03e40b5806e378405a80b9193606aa05cc0371bc2090403387110e0e02d41a385a103de32ac00e80d10d0a247419485911c4a0b240218440816b02d40219312816b00dc6f0824100ce0bdc3838711003a389406e80b3271e16bc34b8239283102be79b8f3b08b63d0a044c2410406335c113808b231101f604581f280e7079c0df80b880cf1f140c380430ccd015e0c38364806f015c1de8067041e070401b817d048645dc6cd80d501ae1a7c3548fb902fa021c4658a7480cf00dc1de817d03ce090c02b91771b360ffc08f806f067a0aba02bc03701aa035c0ff817d0232183c2a6801f125e047c388870707561a7c353822319a236c43a1403780ae00dc0fe809d02b900de03380371b7d019e121808700c202241de8d5c80af02741de88be806f0ef4868401582f2437a006c5b91fad002e0e08348800f0704912852d0a922f62002c007040e001c00580610009002e243800b09e600161ce84ad000e47e4338866b0b4e121c17b863b0c120012005c00d000e19c43358761090e002c0d5842d110a0054048922701be32ac120883f0da218448fc86a3067e180c5568aaf0221005600386710ec20c3c915400da942183422b839c80171d84880913f020219b2003c36f090e037ca0a8cab05ee19c43358761000e01340e88339066623ec45d93170d3e1a8c6b5918f081e1aec15b8603187622cc2168c3f067a0444249913506fa3bdc48a819d0ebd001e2438cab0cd6001c02194a1100617da003c671057100163b082b9087e0e72001c0050856000a002cd5b006e0014003819b17c9001e0028007098a00fc2ad8de71189000e0018d44800f001400180070fbe3724027843129a22ffc267807c800b000c002800b0f12322a005c005000e002c0f8800d050a01ca006c00703e200348788066801b001c0f893ce8017001400680070016021c00e8015015e079c02b8952815f00140058087000e48dc00ac007015a02cc0578387066a197400a933b0f7237540dd8d6c802b15642ad8527176d002e0038015016602bc058807303f207ec0058527067a43c46648d191b6a0b5c3d14073800e02c4059804b27b601cc26d8335067a0cec6ea8dcf1a3235b4664824f1b6900560068015084a019e003804b00e6375419a8d6d00ce3632039c4d32801019e0068007009604ac33e849d10821f8c18c8343025e29dc67a4015801a001c0fc817d03490036001856280171a0c26991ad0006001c1dc84e90ac50016002800b000e134c34191ad001a019c00a821d0d25019e00384d30d0646b4006801d026a34ac0258003015a1f4401587f100ce13040398df4802b001c2698683235a00340258015015e079c06d4015800e134c34191ad067a012c001821906aa0e1c0c884e9004e49f41f28ccf1bea07e468f84c11b760b5c57e400d826a012c043940119fe079c0f88d9b0f96064410c400b800a000c0038c910016048408c8139002a12d40068bd91f7214642748510802b120c3f89472801702d45ea80031922001c2ae9473001632b456a81ab1906037c0cf90b901fe2842005c003192251cc002855d002a28043f8849f0982002c22d8b84802b000c648855b08ee106c64b845b172100160018005192210b400a40b5800610b46484015800a2f544348c9d0186067c6414005800a02d400a819f000610ac6c94005816a00540cf80051b5500560028003002a03142168dfa818b10d400a40b5816a010400380c3018a12d42608e1303f60a149ee40c58ab6379c59640c38ab612e40618502816b001419e80b519cd030e2ac855b1086211c41b880d199a125205ac003067a10ac6674005806e0012053c08709e500de001842d1a8900160028015981612e419e8bdb165a201c41b849d066a2faa002c5950ab600d40028403101a211c281819f0c8a0cf46614005800e156c25a84b90982384c0fd93dd067a065c66d8d9f186e1b342df40038006005420684370006356c01b934b0ed6219c2dc80a7000a02d464e833d19b6030c6cf40b5800e047c01b934b1032211c05380b518ea001c2ad833d09e6330c93e86cd19c2130428040b5800e047c01b934b0ed6219c40385b9165a02d4061c6cd0542466a05ac0a7006e001c0d388571905029e01b80030aba156c262878d1b56067428186e10f6d000e0018d61014e000c00380c10ce2270c1a585ff062a02d43c380de816b15742ac8087090628045d08a11093e48940e440a7800a353a049c09d15b9000e21a80028017001c64b800b1945000e00a8005000612d40498dd517f2134c0bf8c8a812712d40028599012611941fe88070ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x22c421b410f821e29920bcc23f0476271a052d121084617345674007800e05e49b484bc800f001c0b9833502f2448432e86be800f244c0fe8179000e0294a4b832f037a07d48e1835d19ae0ae4024876d005212044dd41f5837a0294a4b83b1122607f400382b9036605e401b81cf24b61f1c69784b5086200a466e82d9148606741bc41bd83fa244c00382b9090e010c06e81fd000e244c05281f503fe525c1588179006e008405983b906ae06f49d989ed244a32549ea86be837b169c31d867307a5029648981fd000e0ac40d98179067e0d4c18f831d06a2029499681bd0b4e0a020dec2b90cb2498c01440a5800e0cfc18f81fd12260ae40d98179041202943c586790d6210b45898028814b07f4489800705620cfc1a8831d06a606cc0bc80a524b630340c7c99300510296003833f063e07f448982b9037a37aa003c179122607f4243801d006e0ccc19c85af04da063c69d820f23861b14360881f11b6001ca3c8d8b037a275462d4007814a00dc0bc85af041e1cc429984b503fa470c36286c1090e007440f8739276e244c136833910920ccc1a093691956001c25982110cce0d641538215203e406c80e850d1ff9085617d89a0842321240fe820f23861b1436084871956007440f8739000e12cc2d793b7014a00dc0bc87310a66244c199833926d20d5c15b842d005212d445389a115520e8c1ca837316c9083e243801d12260ccc0c7826d067221240fe835d06b6087411782a7121d0296052818b890e007434c86ab1285029610886470c9a244c0bc873b0e661d040fe8487003a085405293b7041e085c1678943244a338c2d78b6b0316525c45a40a58422193448981790e761ccc9b481fd006e27e405285af04da4cf405a421782f204fa10ac33d04290846326891302f21cec39981fd04220cf426c8215866a28244fc42118c92191c326891302f21cec399936903fa121c00e80370422164444686991232083c167921913f20ce431d873b14922dac61f4211890e191c325864d122605e439d873303fa169c2d786ab056227e49db82cf04223a949c942118abe44bc9b7420f8af21a644f24179890e007410781790b0e1f820bcc20f090e00740bc857f0fc105e60fe820f090e00746b586bd0d761ce410887611226073c40f86a302f227e46e380fd024b0ae42188487003a1f84306800505721d846f5807d024a0b6466e8a43058905e61078487003a1f843069405042200149b48037067236b46db8d7d02f22182108c1fd1226083c3b08487003a0cf415882110c9a09f41d58d131b8d08462fb82b8841f07f460342038b8e167c12f41fd8bf2244a0f9c7070e22088a0c7c27f031d07ae5798b1d1736471c8ae885a83cf220442c88e483b340bc879902683af086c3bb41d5993601ba0e9c8f724250746124920e83930a1c04841bf95c20f1456041bba9361a0c9ab41b7886e16b43a141a78bea32620d2c5f5032b00146034191890e04f20c0c92509863cda0bfc481085610b41ce91e502fe02b405891f526b2448419981c282ff10b4215848701ba4c4c0374179833a26820b7cb4b05a5058e35487c682a751e419c895c8293066c29d41458336460209ec03701bd04e673b8890825f0d9c096c7ad0c2904ae8089009202a3fec8078f33200e11942cc812b02a5047e0e582db01624b2208dcf631ece11ac74b40eb9cc6403c79980eb2015044621781c2820b09c4145401b86a6173c146801b079d036e243801d128502e6a68801317b101ae1798845129500de03580371225019e7918f4305ca3cd201bc0db0d2e0ef405c80370482059419f81050222019c4d4891c8223059412083bd25164dfc4568025237a0ee408d804312aa018c1af4105877a059412080db006e1c5c9bf91bd00860a6206dc3bd01b6040e0b2882e81b701ac48940b993fe01ae01b83bb00d61c5c382871902060cf4104804d03a202e434f86a903c60ccc98b90b9027e1c5c38c929925b2036c069c111014a4044a2d900d01a6403a081c11f02061a7c96b410380d61c6438b810304121ac419a806b0b4e1c64382870f006e00749d58927020a1c2c11141058c1a169c3a0867f0462236a081c06b0b4e00dc00e811f0206012c98b810505ee32ac349822d032a04b427687410d2a11fc3178488820b040c035803700964c5c2d3801d0d260414096c7050e1e158466f8222820b08b400e874111e618bc082410380d6169c38c8717006e22b408193af138604166558489020a03c40e14103820601ac382870f006e19c417b812d13ee0ac2096c06b0e2e1c649bf8037003a1332081c10300d61c6438b812d115a47d4097412d820604b4035412f8b4e22b49d79100825b169c01b801d1a26227208fc06b0e321c5c56f408ba37a4dfc456808a820701ac2d3870f006e007496c8cd30c1a4eac34288db09ea09f4158406b8d5201aa001c00310bd01f61c68ef680d701f434f806b272503fe7a184c7209503161ff82ae80d7040c07f806b077a4a2c353869f0d2e01f401b83bb018a1b949d591a327c20c8c0f18335193e02940888fb92172470456e85ed0571031607f806b077a4a2c062811f25524cb432c833d06664dfc1ae411f820603fc34f83bd00d600dc1dd807d003a073c9458a75097a31ac64f9009202a4044058833d009a166431e8f3324c60acc0eb410381fe) (ReplayFast.packedGroup 6 0x2414043801d0b560cb490781cf17b2323c676816f015e04943388ea5057e030a05ad20f0ffa0a342ba85cf1ad60b4203bc241065a483c4d4833f019a153a002c68d067201dc34681ab010e007407e824101c620b469d8fbf241e52640c187f31af2001404f838b086a404a002c18525ea1a84002810a80ef03f4120868d2932060c0c48077096a2f6405a40778d1a0cbc2ea81ab013e069403b8253062a298c12b901480ef021c00e824101c606ac07e882d0d1a52640c18d790fe6175404f8d3b1f7e483c0ca8481071610c480a8a3300ed0696043801d01fa0904346949901c606ac41681831af21fcc116809f1a7621e4907861b0baa0a1c0e38aad14aa1aac34c91c327662f4421685d281fb02540d540e3810e00743a340dd932226544c483a30a2502be04887e481571934345408b824e0d0c07e4057890e037c07181a527664da40268487262e0ad4712940500ae001c18c4057890e013406e80ad003a0bdc69d808b01c6069433b824100ae16042bc88952832459202bc6cf04de121c65580e3034a4ecc0268e25280a007417b80dd015a015c1948197011619dc9b48037039e4c5c15a833d291a0ce425a80ab015e0ed479a40ab829e1e5c87a831d1fd2409c7ff9017015640ba18ec14f0f36203401f831d118a413218ec59906f10c6601b9009201a405422d83b5059b0ce480341a5806e06940268487003a19cc8fc88590f8e1cd417b80dd07a634ec05682cd04820e1c02b86c8859b00dc3e381a5056a038c19e800720263ccc18c90090b2a073c19982cd1ff50c6625a8d2e856b2a441488487067a0ad2045c487067a022c5488291056b10942188abd01be36b400381cf096a062e799900b1cc604ae02d877e81170ad401b83390c8e1cec0268487067a16bc367833301b6062c3418319262e30fc045800702550c6601b863a802f005c61a401b8e62006a18ac16503090b8e23486d684d70b8c135430f8d721c4a16bc08705ad02e626780b8838f175404840bd8d0e02f2011c023038d0b6e2ca8d6485b315f42784017802e17da16bc21f0da102ee2c280ba835b061c0d642d3988a4082168c96d0d590b3e1d5881e850b051c4bf80cf12d50396116821f01ca24120dbc1b705090b26217804e850b049402741b78bf2013e218804f036e015487894d306720a620dbd0f10591013e2128431036e43c4027842508620b2419c828507c2532ca4583e90e660aae2988488850b06ac15582fb14160b2419c827513921aa414242ab886210bc87881ab11620aaa164c1ab05570ae43ea82aa858b17f4359428b886201bc0de82190cb624fc212842f086216a461a85cb1b5a01540b186a9041e4f4414582c505921c243b642c9937a1db2162c431043230d42678dac837b10942178431037a01ba155c2fb13610a7601b87190b1a299214cc58d0412299214bc86d01bd0a2e42c88da850b28a41d189fa849f16541274217896e410c25c902a82d7121c10b40d3890e034a08ec6df1ae500e608e8f0500723eda08ec0411241017e32686490c9632cc9f9400f8032003c08e887b2402017a03bc431201210d421684892026402c32d85950b7201dc41088130ede201c2f08d1b052217247c34077886a404c216900b0b7219ac33985a7201a3f9421893470a1605ac03b81910e2e00dc0768539202101de80490130b2a196c00e88590296194c25a8d65052202442e480612472018c1458d9700ee05b483281d706620e420b5c1a501da2bc20adc4311cc503b6271833901d900562fc801481cb37cc0b5894f02b60392140c7570eaa2b8a13fc7510c421aba13ec4651ce509d680386cd2041098e2a3863481331d0404c847e84bf0674991425b882e4d52070c0e11489094e14b863884a3027459b424f8f624a7446241478192051a122c087097908ee2c48a6082ff05fc21b423985560182035c06b220108ce1c98e0c84630d9c8b18368845f2afc561420381aa24bc2ed41d38a6e2aca0e6caa5036b2ae429e8aac824318dc244860b21fd03861e88a5e81a7169c3d481d3043218e406980e10b4e18dc305834b1b0206d2070c42b013a01bc2418121006e172c0e1893726b201340c980e0836b120c31c92ef006e021c578861b14ca228c5ca8b690742369c418921681a718e438c80d2827f12f41fa40d3813a01bc10c84370bf6169c31b860b0c12162c31c92ef04a62fa447b80870696158401b81b5039a0cf413686a90666014c4c1820302424ba4070852b017a04fc06942038942054c1fa410f87ea043a0dac70f006e027421b809d00de17ec2d387a911ee021c3548053036a4f7497483cb055e0a5c101828e836b06d49c942198432080431c42198862044210bc0370c710816076861484031aa46d641f5a3ca139c1024125886601ba080ca0f06b503f63f487d919124b12072c58f1005005e2fa80158ec247bc351821707a6182430686bb0902039400b8dad002a10da00bc0170ec247bc32686a3042e15fc30685770b0e37b410f83e7090e00740fa8227000a080439083d30d761ac477b40178d461d848f7864d042e15fc2bb85871bda03f4080822d0c1a26d449481cf000a121c00e80171b0622dc19c8124842f121c00e87e0842b52a465a4211a6461eec0048274827b04f431c420f8d5212c20f0c1e1294507f6996812283eb18c434841bd8572)) (q (ReplayFast.packedGroup 6 0x1fc069807b085617cc2f685fb00160274043817d1262035c37f8cf301b21cfc974813b242617cc06982a918b602cc08086190642253206cc07b0856035c679807f01a617ec0438d0281af009403f80d300f610ac04e808701ae452452486a90105035e03d85ed0be600940be8931003e01fc90980d300161cfc974828f03b6316c0598619072d01fe2419109057601ec21585fb01a60354043848700fe09142038cf300524ffc2ea8291010a021c312866110ee1f3429a902f018230e4176407f80fe03569bc802480ff01ec2fd85d50016021c2438a5300fe1c7ca1b869d262101fe354802480f7027415b80d504da002c04380250906034c148801f010a0274354869f06720ccc19e8937224201eca768e7f221214d4978407b804a4bbc069809d010e121c084824526b201ec79991d528b6402c8098e6318d6271456c8adb0bb200c403f40d5813a0ae203dc79523564f0c10d8e150afe2142012ca990016009412581b1298e035404e81fd090e034c5af8fef202a01ec59382bd16c501ee005848712de02747398fef010e01ec0cf89f280f7021c24382bd1646277c58d823500f5035604e8087090e2c245238ad7139e2c3411a80d316be2bc4739901500f7066413f40258016021c5298291090e08cc328807b16122f245378a2516f226cc40087fb0f4a20ac3e68b95019e150c012407b8906002c3288233010e294c148807b0eb2040c1ed92170ff618fc32087cd2426299c5c28ba515f20aec177407b8ca229845708b7d16de0c9c4fd8b690ea219042a1866310fe21dc3d2882b0f9a009623782f126f60c4a005c087006e248c00589cf02d64b9c04380371246002c03d80d701aa03e404e822b004a090c07d88d32432036459c8d8307fe139207dc0d501ae00dc491809d125e144459c890681f3121c5848087006e08ac0ab8a5501f2239c5788b110c42174207cc5c50c42168a06cc09d120d01ee04e8087006e248c005848716124b9c6df815d01f203ec1c983b1035e0882012d3c911d5002e121809d001605741d881230505002e01b848716be002c973816b013a39cc0cf8085205e0274739802504ba035406b8119010e00dc1158243039e281c1ba891907de18f403d8f4303f6160c484818480f701ec25a84bf0bd6411a03dc10902e90096042809d010e08f481183b103f207fc8d08907030a281a005c0d702324b9c0b5822b0486073c042809d010e0424012823d1ce640bc81181f923e607fc7a1890701fe412c50380f101b2059c00588110f322dac9e4888f0efa484c101904d00f611041548fda847b00dc119c48716bd009601b848716be0bac043803704860274119833d004a241c1ba423387260bac0fd890706ea0ccca79416b82d6121c01b8b5f202908ae04e829100dd08861108103047a29c2081c1031316485a110cae116fa2c5444b8b4e843f08ac51442119f1e0a8c735408381064e4a042d0f10b5a1094069842f013a021c24382c90386172c12c8dad0402015419c86a3099e522c042821100524ffc554862507460bec80a904d0d9a28ba108c4f10e124522042c085024a055a0ddc6bb037508363ac828115c901fe9ae84fd00fd08260a8820c83db4ffc55483c51641076e04e82ae8107020c77b41d9878617c20bfc5f902fd055e0438157140d073678482988113059404441c98d5232020e3c1ff03f60cfa080c359043a45240fe80b3020107063a48ea2825704ac79941b983363cca0dad317030906b69448f228227292c4748b21155250343e4811283534b3c5c64181830a454c2d9414f8dde0efa05ac763016904fe4928181205503c63cf84c5029d0366263814e80a717e4069813d0bf243dc2fc85ed044210bc2fd8345085610d4069801d0fea0e5c305860701b2034c00e87f5072e182c3038053091203c453a821f19e645e409f41a5868609dc3ee8376832b166c0cd8211091d06161f9816703b105be3ac823f018e350c1d083a91c02200403882130f4a504c0ed40ef84ca35349588f6481430284037808d01de49d41838721050d03be2f4806f014200743908dd701dd05560d692ea824b22bc17c410f9a8e1e9a085c209021d040e321921681c72a3416240c39456109c4e940b59a6a1b52005c0c3006e06d406180b50a5e002c0e940b5818614bc0718ab903a602d454e897309022aac074928714fd02d655a8a5512e6042c05a8102821705cc54e8973156a29543a9823f04820dfc470802501820e4c36d8a9512024b949af9217150a0e643fc40b58d962a7411f89b916f62a2c39380b5113e1adc37d41038d462ada071c1d3039a030c29781c10692121c55a80871372070454e80e3047a120c5558ecb14fd038e12182328187276c51e853f0d522ab205ac49f09fa2ac2035c06b0e6e2a72035c06b02ca02d40f68aea816b01ac0b2824101c60a4416b872300de0a443f98435039101ae035816500ee06aa035c103010e26040b280b50a9a15245be8b7716d224141c983b10d321aac5708b4f0196189c0dc82bb057a01ac58a40b582ca0552057cc3500dd01de3a28037000a01dc1db8037120a09040718087003a16ac0d4809f016a0c546768bfd0ade02ba05ac9050482038c043801d0b560cb401b8005016a1d842fa8c99231e0c3c5a68603059e30fa05ac24101c61d1404f8037000a01dc1d880b503fe) (ReplayFast.packedGroup 6 0x7408b4131803a3052097c01d113104b6005912e82470074192411980160932089c00b12bd042e0058962805700740154109801625ea081c00b12f1040600e859081ff002c4b240fb801625c207cc00b130903b6005898681bf002c4bb40dd8016256a06dc00b12d103660058488803b002c00e401f8b32007a06bc62517190356481846b146d033621a804e818340247c385e3040a04b4966831b181d02fe19c8a48817b3ccc8049015069a3fea05dc4311e6a3f4c8109007202e131401f824e8167165c150825e81370d0c02e809a815b1d74240871c8157061c0029268814f1d842fc86d50bf2027600b91c2810f002c06f4083867a070a03ac017043101ae2ce82b280c7005c005813c800b02249b4800500c609040b28b0b15c21d5c243897d00e2120404f920f15f20e2c105406396162b843ab848700e236e42408074800b0014243801d00d6029c243801d000a01ac0318a79000e0ce4041406b82ca02340434005813a027c1208165032e02249b481cf090e01c403b8005241e12d42a68549090201ac1c58f331096142449980ab01ba082c11f8ba51bfa2e82055c98504162e12053c5f900c102760318089013a4da455480a7090e23a43b680cb000e3b4a053c48711d2010c3b68e25195602ac3548b210bde087a04ec08914e901de0b2807680c7121c00e8017006e018c1288239000e470c64c8431085a120404e80a7225e1eb401492652725029e2408061012e29cc243801d002e326405384b5025e38941a740a7a5e2323c0c0409d800e005c041802927262bc42779301099608c2031c24102ca02740319369090e007400b809f012a20b40448077120a483c1bf91db050e534c628853515e20c0c3d6409d84820594031809f0fe6241490782868113121c00e8017034d021619d8d208107005c64f805718c901fe1c987a7132e4f7c23a886a80eb2b844be820b15f1014627f8b2c808f005c31c403b8e960452011ced3201200ec03f40178902005c0ee8022807336045c640238046033400b90df054e169c21886730cd619c41ea9419090e007402b90df054e011c1998083067a0ce41488671007201443f0815300e9014602b9479067a0144304860b0c1a0f4c883810b0f4e054c35d86a30956038c4ce40838942183428240758cb6178c0424039854e19c40288487003a18bc2a387e7053a054c2f140238e2e033400b80570046077421890df0b4e121c02382a719020db430580390cd619cc1ec805700a20074199848501061a8c25e40398522015c338865b067a359c04240178b4e19cc33580cd090e00e41ec8739002e528406f8df703ee44bc0f780ad0616071a00bc039019a01d448980890b4e244c3388a79002e1c5c640866b0ce60f6439c827100c60144243801d012e020c04e80070aaa132c452409d81da38b4014880319e61c5454440838e72155c61f8007017a03b4041407580721c5c011c487003a033483280230cd6169c33983d90e720db43e388591902182c0288487003a02540468cc10aae129c2aa83ad005607143738905017d008e2d3803702ca20bc1b68c81120a182c011874e8073033401c8061090e025404680750c16442456e8c5d0dbe0db438c88b480eb018483285a7086219ac3388487003a02743178547032236042568191006e19ac0288487003a02443f3807506063b4a04ec0610b4e10c4335867100a2121c00e865b10b2239404e809103a640ac8248f931f7601040598f3f014e360204ec8591902018404e922a807300e4044c671056219cc335860b288a36441b686e318aa27e201cc0cd002e19c415880bb012e018c14885a708620144243801d0cb636040448039095a079a044c089006e2bc464080ec8177025c04f8273086219cc3358671090e03040c894a101be32ac1b6885910064da400383d312ae1b1c0894039807202ea066c06f019a0a2c2fc85a90572015c6d680550d52083c31d867307a60354769900d08c21fac80840d5890e00742d485f9057236b435488590296320410793d102c622c402a80570516014400380d501ae091c2aa89bd119a24e468840d781ae1b3419c82d281af226c1428ede81ab291c18287eb1dbe4124366828481a70bec4e940cd8ce2014421b40bb81664122044c089000d02ce81a888b20550276390910080a31204028867123ca10b42e54051890e007420e84910ce224443e380511a5d021e48285aa80a3021c20d816d0f8e19c433985a706da10b448985cb07a6320415c81f500a2058437a4087810e10b40d54087885a1f1c20d841d090e00742d381c90296036c04e842500de021c1ce817f0ce620cc11191f503e90276043806f083602746c886711222121c06f8555084a0ae4a65810b1092054a04ec41f083a021c243801d254a127c04e85a7039218ec3058675044a089c16c839c813b1f1c00e842909ba169c40f85491902052c25388a5019a011c19f408793a219c421683390571021651f8fd120262a7c804407fa016404c445900880f702ec50f40259cde09f4733401f9b66219471a400b95320094069807f00f610ac2fd85d50016021c06a8a53003e021404e84870212484c059839301ae33cc12280d9037e2c2206cc17b202a398c804833702623cca06bc0b3004a0e4c00f807f242601ec2fd85d50016021c06a8a53090e07b2059c025003e))) (q (q (ReplayFast.packedGroup 6 0x14d45b483c101da1d3402b82910cb6398c80490151da640341ee802f003e20d41d787f9100e16dc2da881300061b640f5406d8bf2008c15b4055986a008e00c8011002a17e4105842d013e041425e80228033004408280150bf205dc1058017036e120421889ed070a077400c806d097a0152036cdad0182096a00cc9ed1b5a12d421884250522073c00c8173031500362dd800c80ab405476984632019006692680068023029c61a85f9003210dc6d681b700aa0044070801721e2133ca6981ab05f6510c29286a91bf2001c06740198902029c1c28c3526b201b419980a48023029c61a83850bf20274070848101b601ec01b875d034e09c40088019016e27dc0558119026e0294134941a8157029c1c2807b0eba17e4070809d0902069c00c89f7186a083c9e8941a80f7029c61a80ab01aa4f4407180ab00f61d842408439014e30d41c28057002e03742d88425036e22e407d90151da611ac80891fb1e9a03aa07dc27316421b3488a8ba281bb17e407180a701ba0e12071c0a7186a02ac06a807b0ec2036c24083850bf24d6412d93d1086e030626a90f102fe227c0a987a7059902ae24080a7186a0e148b080ab26b2096c0608007067204ea060c017202a3b4c01181b71b5a11ac2a490108157073c2409109014e30d402b80170cb602ac00390151da63f94731859305c600bc80480c10b6210942359011150e47ec075407b814e17e41c28c3501c2120407d93f3003227dc03d80dd841a10da03dc4810bf203ec9f98011013a01ec22785b11b5a04c4a6984a481b712040538c35070a17e404e80e10eca454409083e1043a4fcc00c8c6713ed03562409109014e005c32d8dad0aae038c52740cf8a5e0354481846120f5029e218809f00ae0a4400b865b014e120421680cf000a008c06e85b901b6041c29a89bb0f1602fa06dc0db1dad041e16d84b525e1037676c80db8d9a014a067c42d014e027c2fc809d002e2bc429a85b3031a00a2011c5f90522005c32d92210045015e06d85f9002e015c770812b028e07bc083819321023a3c0cf80f3019e03720c9c0db0bf2015c770812b0902054488481c901e504ae0c985f903de041c14881cf12c208246d68007096a05cc0958e828413041c61a41ef8326077687894ae8327077402b87370325077624080db0bf2005c04382092212072407980870429064e24080db002e17e4104910914ba41d40838192839317e400b914c83270e742fc8017086e479c0ee81ef26b2082c8a69218820f005c2fc80db000a10c40834175802e041e826902d02a211a49058ee081b717e406d800515e2021c0ba8ee081b7079c240839d036e17e414880170cb6404c770902d209a39c4017859908023024408880b1fda1e0c4379109020e40fc31580db002a082c13d88a9119e1cf43fb868f206e031c8f281c914c9036e2fc81e7186a005c7388ee1005e41340db902d0b321004405886f0cb612046048fed221240fc3158c412042180431486f310221e0c809809d073a09cc14881930ec21d945b4832b01b60dcc50387f724764d6481b4193890217e404e80e1073a06dc16a80fb0c8e4fb41c18019060227dc0c9893681b7036c5c3405780ae021c0028c34842b17e4770418180ce067464f40bb81764efc0c0420f885a10946ed820d88ee10ac8f380a506660ae20f7c68922363d2433c41ed800a021a0adc15b201107ae23183f883d3073c486411b823613047018f7083cf015c61a41dd802a103a04dc29b013501ee2c2807a82d3196c10640fd82d203f2039c1e900e5055e0b281568263005c098417f8b5a525200dc741003505de00b8c78827705944644135802e31ba090c0172939041695780ec81f7005c33b40ed802e536a070c0172765036e0f580ec81830b8410a40bb8276036c0f3405383de299457980c701d900e601c86a9008d00ee74f8f951f1620947c64039802e0d2c10c821b0072085c09f81351a5617fc19e803b008a05dc04681dd02fd00ee0378053038500e62d380170bfe00e43fa870f00760a44489806f0c5a023421680910242041201dc01700721fd43878719041e17fc5d7821b0432018c1a580fb00a6020c0f68097011e00ec4f480c104e20f1c36981f68077094419e803b01c202ea0f6c1c3067a0bfa041d4af013e020a07dc91301f62a6c53e816f147500e600b82190b4e018c1a581ed00de10d401c41ed802e08642d3806300a600e693a81ed0c1600e210fd01f0672286a10dc037008d083e00b8e268417005c46e4205862a059400281aa825f1aec09742038d021bb408041ffa0ca01820fec249013e455a06dc23f01b506d601b8086803b0074478400b801606d201dc01d007507ee00e8360816b007405a41f980160aaa0fbc01d072d028600580a083eb002c906411d803a04720f7c00b050907b600e826283cf002c11d41dd803a1cba090c00b0241047e005811e83b7002c11b41d3803a0bd20e4c01d0b5503ce00580f280d3002c03441c5803a0f220dfc01d1b0506c600e894c835f00746b941a78016114a0c8c00b1bc106060058a4a82e300740b8417f803a14aa083c00b020d05f600e869482f7002c2f241758016195a0b6c00b087505ae005910c82cf00742284163803a146a0b0c00b10a9057600588fa82af00743e7414b8016389209ec01d1df104ee0058588822f) (ReplayFast.packedGroup 6 0xc22001ca190c46000a034c069000a0b22034c6a900d200e400081b500ea30344f38d6300d6131c0424075867a00e403481b5017e01d48d08339039901d601c937900d200dc1d986e525161a7c2c68c6527be128a036cf1f1f0901a6354806880d7035c0014069807200dc04393790d3e005c38d8c0d1b5a319429a840680cb00140c2405f8c4a006a02dc0050b65015e34f805b15460814520805701be05bc541405b954a015c01c86210001000e0018bae80af000c55a4055800607e2024c003018501060018b08806b000c32f403180060762017c00314a900b60018bb48047000c085401f8006268a00dc0031459005e00b803700361c6c38b8087003e303404882b114fd007e21a85e6802f000c06c80371502006c00b81f3003e15fc2e186c30a3a00b438d87171492008a016c01b0e0e045443e402381221a7c53f86a9283229d200fc5af006e1c4400b83ab0202112c587401b8e221c1c13886a903ee00dc001855101b1005e001847901b1004e4278f8c800b001403a8000800b005c26a8dad009243c499d801f000a3c8c7498e4108c61f4c79d87b3084a13243b58f3929463cf2002c01709aa534c01680131b5a0124217933b003e164c017801b0046118c0188035000a1324736805b03360a8c29d400588c60014735805b029100d67c886791f1d00c630d82e71d4a3e445538f8e8047164c71980230ad64bea00dc0172676006c00b94d30026118c21290330cf240c2017c0030b5a005c26a8dad00924cec00f85930c3604a425d8baf0c421894212802f1f1a3b647348c61054640640a2832f015100be25d812909161384011814d1c9a3184732871b03a62eaa011ce33005e3a7a00fc42f002e258477081510992411487880491e8205347384017885e005c011843121e20ce40ae81ab05f608044588087066653cc8cf801f134209d2011c4310385005e30d801700463a7c7708edf08be3b6c2128ed921e23a4c16e84311c660d8c261819b1576311c7528cd91da1008e00b861b08d63e4c4f39049084a40d487884311cde234455d40178046109476c8ee10b2610c47198dad002e133c15286cd03c23b72011c43108d639bc2178425209240d42c98023202100be0cd8aba803f01d40008431067a007c0d580d2804700bc2b5401f800606d432f401b884a3b6200bced308d64042008c00301b100060008011205d000600b8f97000239cc0209015086a413453186cd269a10b481c40018002005e19e801680030004008d0f1002d000600080111f2e01c498384548003005c8788000802300442178000802310bc21590390022405400b829f067a3e5a00bc01703563d0c73990150332007c00d84252071006e00b81ab1e8639cc80a81990036007e0008a068037006c217904c80373d0c00b8e73202a0664018856b054a1fdc5f9877b0ed64ca4a5184df0172411a00bc4311e86006c81784c5002d006e7a18431205e131400f801b14ad007e21a8a630037006c218902e80373d0c1999005024e065c26283fb14b62fcc21a904c802f3d0c01f8061052240547dd8f97054e0ab47ed824f2099000681780011f2e167400b8f43183220443de801f00d6006c985401f9f2e167401a8267053e405200dc06b039e021a00bc015205e00047cb859d1dc614d42d98017165a20443de833b04d6408a000c33d0001005e25c94df208d000603880170356000200bcf43033640bc2628035003e100c00b881120721e0c215904d003602041529014803740bc262819b00121ad40e780c9010e3b8a000c0031e86066c81784c5006a044c085801b0806005c408880d20721e0c423842b000208a4826401b9e86066c817803517e64134215903900b6006c77185b3029a132c823401fa05e3d0c262819b17e641344a28035085640e402d801b1dc616cc0a680cb208e132c4e6401b80062fcc826842b2072405481789450aca159c7a184c5009a0fc4823801b039e03c406c881d0f5d006e90481850996285200bc40d00e210dc001805b033640bc01a84c5080620443c1808105221b7480a879d1fb6036400b815d239648a407881cf25d1005e8178ee301920aca00ac04b0322002a008d02f00b600d480a819f17de0fdc3c1859d10223e5c402833d1e85001e6d194512375001603484630421000e00380050022005c2188535000610d404e92f5003612040388b69170a03e45cb8aa501d20dc400a401b800607fa002c4810006081c0038011002e01942d98003003e015c011805500ca0014038808d023a01b4884808900f6024402f809502ce043403f82a1003602943b281d104a9029615f8391021e3e2200dc00301a2235400d80ac80ff0154032800502e901ee0018a7e80db004400b815b038200646934065803e2bc202bc00300c2001a02ac023086a02ba011c00300de000c2e4401f803e004400b8ea5003e0ce400880171491007e24091088033237c0ad4015972e1c0407c401183da001e0378003800e00140f38002800f021c001c0230032005c32d84810006442426880110902000c884913f04f201548fa8065045a105c0118019002a17e40bb864d041602740708017003e015c934800680af16cc2ab80e500fe053c1e6401f80f2233a001c0550046006400880150bf2082c00b853500da09e4001866f119d000e2fc80110416008c05d80170032)) (q (ReplayFast.packedGroup 6 0xc218800f00e200e400c82a1000210d4816803711e9003e007829100c2023421a82a105263f64021801725d60a3432a8cef02ae0a5a00bc29100c2061c14880611e8e0a5a006c05b002e0012003c00314fe015c34f809f00ae000c9e884f9295e01e400891c92812106c00d92ab000e026400681f680af00d439b8003161a012402b80030012291c02c8103259e2da202cc0570006291c0248009006a4f4402c854103b6027c69b83a510021fe43d2915b0072000431094af0286077c10982fd04e60adc2f3842f066e231a02cc10903522c0201ac039006900b6102802c80af013c029c00314fd013e011804d933e07f400193d109f1012e0cd80188093000c5604047886a17ec037403f833e06e201bd02d08d23b82016c913005a003c9df402d800623b401b8077005900de001817316f6090490782be806b00bc000402d8006435c15f402182da4864020816903660084117402ba5ce021a011c003139d008632187d710fe19ec33282730baa007e158800b056d006e20d93408033003c7314005800a14d2007c07102b6003c00c80031a4d00660058f86801f01c40ad84b90982006425a83fb001600e419d800f00c20a44047801b1f5a41fc83e82c124fa537c869401b80c20a4419d807102b60fec00d801f061a0b0493e8fa8803f01c40ad845b0322024c83c401b80e2056c2cc806105220fec0e5801b11ea143c869840929be3baa00dc04500e2056c1fd8fa903823a8c08b9401014607a2007c07102b60fec0058039011a059408e81a1034606bc08f83b921a6365a006c44b0021002e00589ff052216bc576833d193600e4038800d02b618748098fd11e6600642dd803f093100362d780390002002c4ff809f05222bb4199833d193610c4216800f205a3ffc7ea90251e6e003402e819d0349003e0018599001e3ca479c8f311e821ec43df809a801f067426289d30d462732005c5af15da0ccc64d8431007201c4216800300820cf4000800b0d9a40b47a090030b320792005c15b20263f4479980192016175c6bd805d231602f2004c0410007002c03480470046007c00186590162382c001801f004619640a5804b00ce002c00080090c4e281c092819b05ca3932004c003003e008c32c80b11c16008c00f80030cb202c4000800b00d2244c14880f5096a003c033818102c2006c312861f004239347c58a5b00121bda010c00300020b947dd9016801f008c00f80030cb202c4005803700e6057c0f881711226048c0624003801e008c5c58002801f002c0118003096a2cc4096813e8007002c0078061052210d4218833b003e0cbc257800300420674a1340219e462d6c79b40038002002c0348003017a1a8c3668048801f008c096800b06760e4c0008069003e003c01e832f1226070c17d829100061a640d8821f062e008430b806500563e2c0ca8f36805700b407b40218002007c02985c108ca00b2007c01f0221002e027800b000a0332005c035004600e4000804f008601340078021005602c4029801f032e00f400585c1098a166420288110f3e4dcc197806c804300840ab873e80a7007c0d6404f806a06aa026c01f007230340438035003e00e460686590162013412080fd0279013600f80390cb252846064035803e059401a8037009a018c358404d82ca05ac0114037803e30340b58658806b07d4011401f867a007c19c803918ca0574635401f8072007a005c12d0015007e19c801e805b166452d8009024e0fdc730401f803e0004011804d066615c40418069005a3cd413a90211ffa06740248593024e1a8c1c08003202e130c99d901e805b007c011804d0ae2000404182df006a467c0168889006d00d6011804d0ae2000400f8083006a057401bc19d142500d60348333134215cc0ae94f2805b01a4a75919f009222243668fec803f0004011804d03aa04cc2d28c9b052252bc2f682fb00d20ccc0168035233e230c71c801f0f820e6c1d389f4806b26842b9820303c500b679a8fd31cca3ff402c808b0ef632f2011c023005a303435885a7026900b619d8023005a06ac01c803707c610d4011802d133e00043d692ff0d9a00d201bc023005a00e400081ab0f5a013c01b843525fe1b341028034809f008c01681ab086a008c02b8e9f00721eb400092ff009e1b3434f805280af008c01680391a420004197806b024e06ac3d6843525fe013c05980d10986279a027c023005a06ac04f8023005a00e43d6800125fe1b3419781ab00ae062489088a10122013a02bc023005a00e43d6800125fe1b341df8ea5065e075c0d5804f01220554163800125fe164c1978d210f5a00b41508f85024e07141c08183028202e46b1404f80ae2ada011c04f0cde008a027c023013e27fa011c02d004601a419e8e93008e000417483391e6900b6034802c804701a4011802d808e00b2011c023033a00e41444023809e01a401c80010046032c503401f934e188c00f404f809e3b4c0ce8005140d013e02780011dae00b4769859906660794768402d805a3032027c069008d00b6027800100d2358c3d6802d1d3e017c19d8d21033a04e4063802381fe188c011405f809e017c6b1402d809e358c016805f898a0212016c00112260a443d68d6300d2017c6908311005a136402d405f86220674313805e80d73e141738ed0809f0014503804f086a) (q (ReplayFast.packedGroup 5 0xc003833b0052525c01187750019001e00280030ec6244c351807c800b001c0028af4800f001403780030016009400986cd1616001403086a30d3e00b400580030a46155c00b4005800a001c005866e800f000c00a8005032e0a4400893a500f20abc02384f90be6001c0c48021132607ec3a0817d0056003a00ac005002219bc0e14011813e00160088005086a008c0cf8015067a2f9a002c0050023004c011833d0019001600f827300060104002816902da486401786430cf61f5c8ad879110ea004436686648023000c4e9816d02f2067c8744005800600140178568800b06f401c80010006010493a869f0d461b2c00f829123ce3bdc58686bb0c42006c15c8011012e0cd40138031037e0154002401b80160ccc0188436802329cc34d80250036007401e80530572131446288090ede30bc2168010800f0bcc0034005800a00ea018c2f30b7900be0d9804880570b2c0244025800a3e52010c27b009100760028f8a803700147914017800a3e4a00ac0051c99004e0028f86802300147c6400fa2020122006c04b1e6500160068039002600140088e63001e098400182b9085e011c04392e70e6e071c01294b6802700e400b8005085e0a4400880011cce143c71940118072000400d80110026005413080050572000c00980330522123c3dd878100360074234845b08ca3b4c215848d17de3c3478594df1e1d00761308005057200440198291091e1eec3c080470be600c45f7842b2049004e0198291091e1eec3c0801104c20014009842b0571004e130800300660a442bd8bef0025006e00281ab007e008a00bc261000a0ae2008c261000a2962007c335000a06ac17d8022801b01bc002c431001a00440d18159034205940cb800f04c205ec04680070072007408e82f30002163c00284eb05820b0c7f440118862000c007801125ce00ac00b801b096a4e4a00dc003062603cc76b4011800610d4007805300e2098400c8011243205b49a981790092039c0104011801a10d402286a324ea10b40018010802f014c3518016801b10c400640178ec6010a006c03900e2006421a800f002e025404f808d0036000c016803514f6021c006401b832e001c48281d7007209241f18387065a058c0178057156e006c18984b517b23db200dc6cd215d005e01c8071003210d400780530046025c001803701de1eec3da880f0ede10b400b8313096a3eec02884fb00364b9c9bc80870aae046a00dc01b160a486200dd2750023004400d8ef6802f098434d80170d9a06746178f5e80af028435082cb0169010e001807c806f281c160819d1e6d006e0dd844d025d005e0ce8f64801f) (ReplayFast.packedGroup 2 0x3000a001c1f18b0d00120014001800b000e00e4000899f0c4201bc7278071052a0062005c007009a0012003c91300060014007800d07c21cc41ef821d000e002c0149393009e2b349638d2b05f5003e0028003001a244c1f0873107be0874a75818e801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31330 : (runProg 6 (evenMask 217) (s31330,get4 s31330 0) p31330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z7495 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z718,Z5011,Z718,Z718⟩,⟨(R Z1735 u36 36),Z5996,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3832,(R Z7685 u92 92),(R Z165 u36 36)⟩,⟨Z952,(R Z5206 u86 86),Z952,Z952⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6122 u92 92),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6818 u92 92),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4290 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1168,(R Z5402 u86 86),Z1168,Z1168⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6279,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R Z3202 u58 58),Z6993,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4855 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5752,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6438,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7198,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z7519 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z5046,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6031,Z1808,Z1808⟩,⟨Z2767,Z6691,Z2767,Z2767⟩⟩,⟨⟨Z188,Z3880,Z7733,Z188⟩,⟨Z985,Z5266,Z985,Z985⟩,⟨Z2112,Z6154,Z2112,Z2112⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6904,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4478 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1265 90),(R (R Z5495 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z7034,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z593,(R (R Z4917 u48 48) u112 112),Z593,Z593⟩,⟨Z1514,(R (R Z5828 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6472 u92 92),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3452,Z7223,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R (R Z7544 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),Z5072,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z6062,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R (R Z6734 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨Z1037,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1037,Z1037⟩,⟨(R u44 Z2147 44),(R Z6186 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3057 127),(R Z6934 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R (R Z4634 u48 48) u112 112),Z455,Z455⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨Z2367,(R (R Z6364 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4937 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5863 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6512,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7287,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7619,(R u65 Z116 65)⟩,⟨Z864,(R (R Z5144 u48 48) u112 112),Z864,Z864⟩,⟨Z1933,Z6094,Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6793 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4164,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1086,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1086,Z1086⟩,⟨(R u44 Z2191 44),Z6219,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3152 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4747 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1393,(R (R Z5703 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6395 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z7131,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z695,Z4979,Z695,Z695⟩,⟨(R (R Z1654 u88 88) u92 92),Z5970,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2670 u36 36),Z6562,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,Z7351,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u1 Z9 1)⟩,⟨Z722,(R Z5026 u102 102),Z722,Z722⟩,⟨(R u100 Z1753 100),Z6006,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),Z6615,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z173,Z3860,Z7693,Z173⟩,⟨Z965,Z5236,Z965,Z965⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6130,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2953 113),Z6837,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R Z4302 u86 86),Z353,Z353⟩,⟨(R Z1179 u88 88),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R Z6294 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u122 Z3210 122),Z6999,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4879 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,(R Z5796 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R Z6452 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R (R Z7204 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R (R Z7525 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),(R (R Z5053 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1848 100),Z6036,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2774,Z6703,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z211 1),(R Z3911 u86 86),Z7757,(R u1 Z211 1)⟩,⟨Z1000,(R Z5283 u102 102),Z1000,Z1000⟩,⟨Z2122,Z6159,Z2122,Z2122⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6908,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4522,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z5587,Z1287,Z1287⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4921 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1525 u26 26),(R (R Z5839 u48 48) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2573 113),(R Z6482 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,(R Z7232 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3730,(R (R Z7561 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z790 79),(R Z5086 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1897,Z6067,Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6746,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z262,(R Z4060 u86 86),Z262,Z262⟩,⟨Z1064,(R (R Z5343 u86 86) u102 102),Z1064,Z1064⟩,⟨Z2167,Z6195,Z2167,Z2167⟩,⟨Z3068,Z6938,Z3068,Z3068⟩⟩,⟨⟨Z472,(R (R Z4679 u48 48) u112 112),Z472,Z472⟩,⟨Z1355,(R (R Z5649 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2381,(R (R Z6370 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u127 Z3261 127),Z7099,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4943 u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5870 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6535,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7294,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7639 u92 92),(R u65 Z128 65)⟩,⟨(R Z888 u26 26),(R (R Z5174 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1943,Z6103,Z1943,Z1943⟩,⟨Z2886,(R (R Z6797 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z4182,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1096,(R (R Z5382 u86 86) u102 102),Z1096,Z1096⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z6974 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4764 u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1402,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2513 49),Z6408,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨Z703,(R (R Z4987 u48 48) u112 112),Z703,Z703⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R u100 Z2681 100),Z6571,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3581,(R (R Z7401 u24 24) u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z730 15),(R (R Z5032 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),Z6015,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6624,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3868,Z7703,(R u100 Z180 100)⟩,⟨Z970,Z5245,Z970,Z970⟩,⟨Z2095,Z6135,Z2095,Z2095⟩,⟨(R u122 Z2992 122),Z6884,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4354 u48 48) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1247,(R Z5417 u86 86),Z1247,Z1247⟩,⟨Z2318,Z6300,Z2318,Z2318⟩,⟨(R u122 Z3215 122),Z7006,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4894 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6458 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z7209 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7531 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R Z5057 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6043,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2790,Z6716,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),(R Z3986 u86 86),Z7774,(R u65 Z226 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5299 u48 48) u112 112),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2134,Z6171,Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z6914,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4542,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),(R Z5599 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2353,(R (R Z6350 u24 24) u88 88),Z2353,Z2353⟩,⟨(R u127 Z3249 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4928 u102 102),Z618,Z618⟩,⟨(R u90 Z1532 90),(R (R Z5848 u48 48) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2577 113),(R Z6488 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,Z7245,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7584,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5123 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z6078,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6752 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z270,(R Z4085 u102 102),Z270,Z270⟩,⟨(R Z1072 u86 86),(R Z5351 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨(R u122 Z3099 122),(R (R Z6946 u24 24) u88 88),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4710 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1381,Z5661,Z1381,Z1381⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6380 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7107 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z685,(R Z4949 u86 86),Z685,Z685⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6540,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R Z7646 u92 92),Z141⟩,⟨(R Z913 u86 86),(R (R Z5188 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,Z6112,Z1977,Z1977⟩,⟨(R u104 Z2897 104),(R (R Z6803 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4238 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1102 u24 24),(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z6240 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z6980 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z503,Z4777,Z503,Z503⟩,⟨Z1412,(R (R Z5734 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2522 49),Z6414,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,Z7168,Z3323,Z3323⟩⟩,⟨⟨Z708,Z4996,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5984 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),Z6580,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3594,(R Z7411 u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R (R Z7513 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z5041,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z6022,Z1791,Z1791⟩,⟨Z2750,Z6663,Z2750,Z2750⟩⟩,⟨⟨Z184,Z3876,Z7719,Z184⟩,⟨Z978,(R Z5259 u102 102),Z978,Z978⟩,⟨Z2107,Z6140,Z2107,Z2107⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6897,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u104 Z383 104),Z4428,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1259 u26 26),(R Z5474 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,Z6311,Z2328,Z2328⟩,⟨(R u122 Z3221 122),Z7014,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨Z1504,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R Z6463 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R Z7215 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R (R Z7537 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z5064 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R (R Z2803 u86 86) u102 102),Z6729,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4026,Z7815,(R u65 Z237 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5309 u48 48) u112 112),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u44 Z2138 44),(R (R Z6178 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3049 127),(R Z6920 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4596 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5607,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2357,(R (R Z6358 u24 24) u88 88),Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4933 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1539 90),Z5855,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2597 49),Z6498,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,Z7254,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7601,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5134 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1929,Z6087,Z1929,Z1929⟩,⟨Z2855,Z6777,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z4138,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1082,(R Z5360 u86 86),Z1082,Z1082⟩,⟨(R u122 Z2181 122),Z6210,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3127 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4720 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1388 u92 92),(R (R Z5683 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7116 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,Z4955,Z691,Z691⟩,⟨Z1629,Z5962,Z1629,Z1629⟩,⟨Z2658,Z6555,Z2658,Z2658⟩,⟨Z3553,(R (R Z7317 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3828,(R Z7663 u92 92),Z158⟩,⟨Z948,(R Z5197 u86 86),Z948,Z948⟩,⟨(R u104 Z2006 104),Z6117,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6810,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R Z4266 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1151 u24 24),(R (R (R Z5393 u48 48) u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2245 44),Z6263,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3198 u58 58),Z6986,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z512,(R Z4788 u86 86),Z512,Z512⟩,⟨Z1447,(R (R Z5747 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6426,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R (R Z7188 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z714,Z5006,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5991,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2692 100),Z6590,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3614,Z7442,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R Z7498 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z719,(R Z5022 u102 102),Z719,Z719⟩,⟨(R Z1736 u36 36),Z5998,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),Z6606,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3854,Z7688,(R Z166 u36 36)⟩,⟨Z960,(R Z5207 u86 86),Z960,Z960⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6123 u92 92),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6826 u92 92),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4294 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1174,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1174,Z1174⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6280,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R Z3203 u58 58),Z6995,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4869 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,(R Z5789 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6442,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R (R Z7520 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),(R (R Z5047 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z6032,Z1817,Z1817⟩,⟨Z2768,Z6695,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3881,Z7739,Z194⟩,⟨Z986,Z5267,Z986,Z986⟩,⟨Z2113,Z6155,Z2113,Z2113⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6905 u92 92),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4498 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),(R (R Z5503 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2341,Z6319,Z2341,Z2341⟩,⟨(R u63 Z3234 63),(R (R Z7039 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z602,Z4918,Z602,Z602⟩,⟨Z1515,(R (R Z5833 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2570 113),(R Z6478 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,Z7224,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R (R Z7553 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R (R Z5079 u86 86) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1892,Z6063,Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6735,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z4046,Z249,Z249⟩,⟨Z1046,(R Z5325 u86 86),Z1046,Z1046⟩,⟨(R u44 Z2149 44),(R Z6187 u92 92),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3061 127),Z6935,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R (R Z4636 u48 48) u112 112),Z459,Z459⟩,⟨Z1343,(R (R Z5643 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2368,(R (R Z6366 u24 24) u88 88),Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4939 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5864 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6520,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,Z7288,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7620,(R u65 Z117 65)⟩,⟨(R Z885 u26 26),Z5146,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1934,Z6095,Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4173 u48 48) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1093,(R Z5370 u86 86),Z1093,Z1093⟩,⟨(R u44 Z2193 44),Z6220,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3153 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z496,Z4748,Z496,Z496⟩,⟨Z1399,(R (R Z5704 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6396 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),Z7133,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z696,Z4980,Z696,Z696⟩,⟨(R Z1655 u92 92),(R (R Z5974 u24 24) u88 88),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2671 u36 36),Z6563,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R (R Z7398 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u1 Z12 1)⟩,⟨Z723,(R Z5027 u102 102),Z723,Z723⟩,⟨(R Z1763 u102 102),Z6007,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),Z6616,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z175,Z3861,Z7695,Z175⟩,⟨Z966,(R Z5238 u102 102),Z966,Z966⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6878,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,(R Z4306 u86 86),Z354,Z354⟩,⟨(R Z1180 u88 88),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R (R Z6295 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z550 79),Z4883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5797 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z6454 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R (R Z7205 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7527 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),Z5054,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6039,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2776,Z6713,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),Z3974,Z7763,(R u1 Z213 1)⟩,⟨Z1006,(R (R Z5288 u48 48) u112 112),Z1006,Z1006⟩,⟨Z2130,Z6162,Z2130,Z2130⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6909,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4534,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1319 90),(R Z5589 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2345,Z6336,Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4924,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u90 Z1527 90),Z5842,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2574 113),(R Z6483 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,(R Z7234 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R (R Z7562 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R (R Z5098 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z6068,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6749,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z263,Z4072,Z263,Z263⟩,⟨Z1065,(R Z5345 u86 86),Z1065,Z1065⟩,⟨(R u122 Z2168 122),Z6196,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3071,Z6940,Z3071,Z3071⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4680 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1356,(R Z5654 u102 102),Z1356,Z1356⟩,⟨Z2384,(R (R Z6372 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z7101,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4944 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5871 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6536,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R Z7295 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7640 u92 92),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),(R (R Z5179 u48 48) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1944,Z6104,Z1944,Z1944⟩,⟨(R u104 Z2888 104),(R (R Z6798 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4190 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1098 u24 24),(R (R Z5383 u86 86) u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2231,Z6228,Z2231,Z2231⟩,⟨(R u127 Z3164 127),(R Z6976 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z500,Z4766,Z500,Z500⟩,⟨Z1403,(R Z5723 u102 102),Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z6410,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7159,Z3318,Z3318⟩⟩,⟨⟨Z704,Z4989,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5979,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,Z6572,Z2682,Z2682⟩,⟨Z3582,(R (R Z7407 u24 24) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z5036,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),Z6016,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),Z6659,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z181,Z3873,Z7706,Z181⟩,⟨Z972,Z5247,Z972,Z972⟩,⟨Z2096,Z6136,Z2096,Z2096⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z6887 u24 24) u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4356 u48 48) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1251,Z5436,Z1251,Z1251⟩,⟨Z2319,(R Z6302 u92 92),Z2319,Z2319⟩,⟨(R u122 Z3216 122),Z7007,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4899 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z6459 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R (R Z7211 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R (R Z7533 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z757 79),Z5060,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1860 100),(R (R Z6046 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2800 u102 102),(R (R Z6717 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3998,Z7783,(R u65 Z227 65)⟩,⟨(R Z1019 u88 88),(R (R Z5303 u48 48) u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,Z6172,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6915,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5601,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2354,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4929,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),(R (R Z5849 u48 48) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,Z6494,Z2594,Z2594⟩,⟨Z3488,Z7246,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7591,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5125,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z6079,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6753,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z272,(R (R Z4108 u48 48) u112 112),Z272,Z272⟩,⟨(R Z1074 u86 86),(R (R Z5354 u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u122 Z2172 122),Z6202,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3108 122),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4712 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1382,(R Z5673 u102 102),Z1382,Z1382⟩,⟨(R Z2397 u112 112),(R (R Z6386 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3268 63),(R Z7108 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,(R Z4950 u86 86),Z688,Z688⟩,⟨Z1618,Z5958,Z1618,Z1618⟩,⟨Z2645,Z6546,Z2645,Z2645⟩,⟨Z3538,(R (R Z7309 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R Z7648 u92 92),Z146⟩,⟨Z917,(R (R Z5189 u48 48) u112 112),Z917,Z917⟩,⟨(R Z2001 u40 40),(R (R Z6114 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R (R Z6804 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4240 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,(R (R Z5388 u86 86) u102 102),Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R Z6248 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z6982,Z3177,Z3177⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4780 u48 48) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1413,Z5736,Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z7173,Z3324,Z3324⟩⟩,⟨⟨Z710,(R (R Z4998 u48 48) u112 112),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5986,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2689 100),Z6586,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3595,(R Z7423 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7514 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z5042,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),Z6023,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z185 100),Z3877,Z7721,(R u100 Z185 100)⟩,⟨Z979,Z5261,Z979,Z979⟩,⟨Z2108,Z6146,Z2108,Z2108⟩,⟨(R u122 Z3002 122),Z6898,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4456 u48 48) u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1260 u26 26),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨(R u122 Z3222 122),Z7025,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4910,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1508,(R Z5816 u102 102),Z1508,Z1508⟩,⟨(R u49 Z2548 49),(R Z6464 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R (R Z7540 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z5066,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R Z6054 u92 92),Z1873,Z1873⟩,⟨(R (R Z2804 u86 86) u102 102),Z6731,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z4030,Z7837,(R u65 Z238 65)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u44 Z2140 44),(R (R Z6180 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3050 127),Z6929,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2358,(R (R Z6359 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4934,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R (R Z5857 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2598 49),Z6499,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7255,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7602,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5136,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z6088,Z1930,Z1930⟩,⟨Z2859,(R (R Z6779 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),Z4142,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1083,(R Z5361 u86 86),Z1083,Z1083⟩,⟨(R u122 Z2182 122),Z6211,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3128 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z489,Z4733,Z489,Z489⟩,⟨(R Z1389 u92 92),Z5688,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6391 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z7122,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z692,(R Z4957 u102 102),Z692,Z692⟩,⟨(R Z1630 u24 24),Z5963,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,Z6556,Z2665,Z2665⟩,⟨Z3555,(R (R Z7318 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z162,Z3829,(R Z7665 u92 92),Z162⟩,⟨Z949,(R (R Z5199 u86 86) u102 102),Z949,Z949⟩,⟨(R u104 Z2007 104),Z6118,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6812,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4270 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R Z5395 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2246 44),Z6264,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3199 u58 58),Z6988,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4792 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R Z5748 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6428,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z7190 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z715,(R (R Z5008 u48 48) u112 112),Z715,Z715⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R u100 Z2693 100),Z6591,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3615,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7499 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z720,(R Z5023 u102 102),Z720,Z720⟩,⟨Z1737,Z5999,Z1737,Z1737⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3858,Z7689,(R Z167 u36 36)⟩,⟨Z961,(R (R Z5218 u48 48) u112 112),Z961,Z961⟩,⟨(R u104 Z2066 104),(R Z6124 u92 92),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6827 u92 92),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R Z5406 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6283,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u122 Z3208 122),Z6997,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1482,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6443,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R (R Z7202 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R (R Z7522 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),(R (R Z5051 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6034,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2769,Z6696,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z200 1),Z3882,Z7742,(R u1 Z200 1)⟩,⟨Z990,(R (R (R Z5281 u48 48) u102 102) u112 112),Z990,Z990⟩,⟨Z2115,Z6156,Z2115,Z2115⟩,⟨(R u122 Z3008 122),Z6906,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z406,(R (R Z4500 u48 48) u112 112),Z406,Z406⟩,⟨(R u90 Z1268 90),(R (R Z5504 u48 48) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,Z6320,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z7040,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4919,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1516,(R (R Z5834 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2571 113),(R Z6479 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3456,(R Z7227 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R (R Z7554 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),(R Z5081 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1893,Z6064,Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6737,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z251,Z4056,Z251,Z251⟩,⟨Z1048,(R Z5340 u86 86),Z1048,Z1048⟩,⟨(R u44 Z2151 44),(R Z6188 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3062 127),Z6936,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z463,(R (R Z4660 u48 48) u112 112),Z463,Z463⟩,⟨Z1344,(R (R Z5647 u48 48) u112 112),Z1344,Z1344⟩,⟨(R Z2370 u48 48),(R (R Z6367 u24 24) u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3259 127),Z7097,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4940 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5865 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6522,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,Z7290,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7627,(R u65 Z126 65)⟩,⟨(R Z886 u26 26),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1941,Z6096,Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6795 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R (R Z4174 u48 48) u112 112),Z300,Z300⟩,⟨Z1094,(R Z5371 u86 86),Z1094,Z1094⟩,⟨(R u44 Z2197 44),Z6222,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3154 127),(R Z6971 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4750,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1400,Z5707,Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z6402 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7134,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R Z4982 u102 102),Z697,Z697⟩,⟨(R Z1656 u88 88),(R (R Z5975 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2678,Z6564,Z2678,Z2678⟩,⟨Z3572,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),(R Z5028 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6622,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3862,Z7697,(R u100 Z176 100)⟩,⟨Z967,Z5240,Z967,Z967⟩,⟨Z2084,Z6132,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6879,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,(R Z4308 u86 86),Z364,Z364⟩,⟨Z1181,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1181,Z1181⟩,⟨Z2300,(R (R Z6296 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3212,Z7003,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4885 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R Z6455 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,(R (R Z7206 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R (R Z7528 u24 24) u88 88),Z35⟩,⟨(R u79 Z751 79),Z5055,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6040,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2778,Z6714,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3978,Z7764,(R u65 Z221 65)⟩,⟨Z1012,(R (R Z5294 u48 48) u112 112),Z1012,Z1012⟩,⟨Z2131,Z6163,Z2131,Z2131⟩,⟨(R u122 Z3012 122),Z6911,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z429,(R (R Z4538 u48 48) u112 112),Z429,Z429⟩,⟨(R u90 Z1320 90),Z5591,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7069,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4925,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1529,(R (R Z5843 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6486 u92 92),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3463,(R Z7236 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z7564 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R Z810 u112 112),Z5115,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1912,Z6070,Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R (R Z6750 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z264,Z4074,Z264,Z264⟩,⟨(R Z1070 u86 86),(R (R (R Z5348 u48 48) u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2169,Z6198,Z2169,Z2169⟩,⟨(R u44 Z3091 44),Z6942,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z481,(R (R Z4694 u48 48) u112 112),Z481,Z481⟩,⟨Z1364,Z5656,Z1364,Z1364⟩,⟨Z2393,(R (R Z6378 u24 24) u88 88),Z2393,Z2393⟩,⟨Z3264,Z7103,Z3264,Z3264⟩⟩,⟨⟨Z669,(R Z4945 u86 86),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5954,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6538,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z7305,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R Z7641 u92 92),(R u65 Z130 65)⟩,⟨(R u90 Z904 90),(R (R Z5183 u48 48) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1945 u40 40),Z6108,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2891 104),(R (R Z6800 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z315 15),Z4204,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1099 u24 24),(R (R Z5384 u86 86) u102 102),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2235,Z6235,Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R Z6978 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4768 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1404,(R Z5724 u102 102),Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6411,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7161,Z3319,Z3319⟩⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2683 100),Z6578,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3589,(R (R Z7408 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z734 15),(R (R Z5038 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),Z6018,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6660,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3874,Z7708,(R u100 Z182 100)⟩,⟨Z973,(R (R Z5254 u48 48) u112 112),Z973,Z973⟩,⟨Z2104,Z6138,Z2104,Z2104⟩,⟨(R u122 Z2997 122),(R Z6889 u92 92),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4422,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1254,(R (R Z5460 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2326,(R Z6303 u92 92),Z2326,Z2326⟩,⟨Z3217,Z7010,Z3217,Z3217⟩⟩,⟨⟨Z562,(R (R Z4900 u48 48) u112 112),Z562,Z562⟩,⟨Z1502,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2544 49),(R Z6460 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3403,(R (R Z7212 u24 24) u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R (R Z7535 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),Z5061,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6048 u24 24) u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2801 u86 86),(R Z6719 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,Z7791,(R u65 Z232 65)⟩,⟨(R Z1020 u92 92),(R (R Z5307 u48 48) u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2136,Z6174,Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6917,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5604 u48 48) u112 112),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2355,(R (R (R Z6355 u24 24) u88 88) u92 92),Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4930,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,Z5851,Z1536,Z1536⟩,⟨(R u49 Z2595 49),Z6495,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,Z7249,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7597,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5129 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z6080,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6762,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z4116,Z275,Z275⟩,⟨Z1075,(R Z5356 u86 86),Z1075,Z1075⟩,⟨(R u122 Z2179 122),Z6203,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z6948 u24 24) u88 88),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4716 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1383,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1383,Z1383⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6387 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7112 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4951 u86 86),Z689,Z689⟩,⟨(R Z1627 u24 24),Z5959,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,Z6547,Z2647,Z2647⟩,⟨Z3540,(R (R Z7310 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z147,Z3826,(R Z7649 u92 92),Z147⟩,⟨Z922,Z5190,Z922,Z922⟩,⟨(R Z2002 u40 40),(R (R Z6115 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),Z6807,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4248,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1141,(R (R Z5389 u86 86) u102 102),Z1141,Z1141⟩,⟨(R Z2240 u108 108),Z6255,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3186,Z6983,Z3186,Z3186⟩⟩,⟨⟨(R u90 Z505 90),Z4782,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1414,(R (R Z5739 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2525 113),Z6419,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7174 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z711,Z5001,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5987,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),Z6587,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3602,(R Z7432 u92 92),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7516 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R (R Z5043 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1799 100),Z6024,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2756,Z6667,Z2756,Z2756⟩⟩,⟨⟨(R u100 Z186 100),Z3878,Z7728,(R u100 Z186 100)⟩,⟨Z980,(R (R Z5264 u48 48) u112 112),Z980,Z980⟩,⟨Z2109,Z6147,Z2109,Z2109⟩,⟨(R u122 Z3003 122),Z6902,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z390,Z4464,Z390,Z390⟩,⟨(R u90 Z1262 90),(R Z5479 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨Z3223,Z7031,Z3223,Z3223⟩⟩,⟨⟨(R u44 Z581 44),Z4914,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1509,(R (R Z5819 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2551 49),(R Z6470 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,Z7219,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R (R Z7542 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),(R (R Z5069 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1875,(R Z6055 u92 92),Z1875,Z1875⟩,⟨(R (R Z2805 u86 86) u102 102),Z6732,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4034 u48 48) u112 112),Z7849,(R u65 Z239 65)⟩,⟨Z1025,Z5312,Z1025,Z1025⟩,⟨Z2141,Z6182,Z2141,Z2141⟩,⟨(R u127 Z3051 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5623 u102 102),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2365,(R (R Z6362 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u127 Z3255 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4935,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1545 90),(R (R Z5858 u48 48) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2609 49),Z6503,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,Z7268,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,Z7606,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,Z6090,Z1931,Z1931⟩,⟨Z2860,(R Z6781 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4146,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1084,(R (R Z5364 u86 86) u102 102),Z1084,Z1084⟩,⟨(R Z2184 u108 108),Z6212,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4735 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),(R (R Z5689 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7126,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,Z4960,Z693,Z693⟩,⟨(R Z1631 u24 24),Z5964,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2668 u36 36),Z6558,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3557,(R Z7341 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,(R Z7676 u92 92),(R Z163 u36 36)⟩,⟨Z950,(R Z5201 u86 86),Z950,Z950⟩,⟨(R u104 Z2009 104),Z6119,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),Z6814,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4278 u86 86) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R (R (R Z5399 u48 48) u86 86) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2252 44),Z6271,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3200 u58 58),Z6990,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1454,(R (R Z5749 u48 48) u112 112),Z1454,Z1454⟩,⟨(R u113 Z2529 113),Z6434,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩,⟨⟨Z716,Z5009,Z716,Z716⟩,⟨(R Z1733 u36 36),Z5994,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2695,Z6594,Z2695,Z2695⟩,⟨Z3616,(R (R Z7490 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u1 Z8 1)⟩,⟨Z721,(R (R (R Z5025 u48 48) u102 102) u112 112),Z721,Z721⟩,⟨(R u100 Z1752 100),Z6000,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),Z6608,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z172,Z3859,Z7691,Z172⟩,⟨Z964,Z5235,Z964,Z964⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6128,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2952 113),Z6836,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R (R (R Z4300 u48 48) u86 86) u112 112),Z349,Z349⟩,⟨(R Z1177 u88 88),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6288,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u122 Z3209 122),Z6998,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4874 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1493,(R Z5794 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2534 113),Z6444,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R (R Z7523 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R (R Z5052 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1847 100),Z6035,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2773,Z6702,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z201 1),Z3895,Z7755,(R u1 Z201 1)⟩,⟨Z999,(R Z5282 u102 102),Z999,Z999⟩,⟨Z2116,Z6158,Z2116,Z2116⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6907,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4502,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R (R Z5505 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2343,Z6326,Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7041 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4920,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1520,Z5838,Z1520,Z1520⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6480 u92 92),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3458,(R Z7228 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R (R Z7555 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1896,Z6066,Z1896,Z1896⟩,⟨(R u127 Z2834 127),Z6745,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,(R Z4058 u86 86),Z261,Z261⟩,⟨Z1063,(R Z5341 u86 86),Z1063,Z1063⟩,⟨Z2154,Z6194,Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6937,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,Z4668,Z466,Z466⟩,⟨Z1349,(R (R Z5648 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2380,(R (R Z6368 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3260 127),Z7098,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4941 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5869 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6534,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R (R Z7293 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7628,(R u65 Z127 65)⟩,⟨Z887,(R (R Z5168 u48 48) u112 112),Z887,Z887⟩,⟨Z1942,Z6102,Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6796 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4176 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1095,(R Z5372 u86 86),Z1095,Z1095⟩,⟨Z2229,Z6223,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z6972 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z498,Z4751,Z498,Z498⟩,⟨Z1401,(R Z5718 u102 102),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6404 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u112 112),Z7135,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z702,Z4984,Z702,Z702⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5976 u24 24) u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u100 Z2679 100),Z6570,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3575,(R (R Z7400 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z5030,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,Z6014,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6623,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3866,Z7701,(R u100 Z177 100)⟩,⟨Z969,(R (R Z5243 u48 48) u112 112),Z969,Z969⟩,⟨Z2086,Z6134,Z2086,Z2086⟩,⟨(R u113 Z2958 113),Z6881,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4310 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1235,(R Z5415 u86 86),Z1235,Z1235⟩,⟨Z2317,Z6299,Z2317,Z2317⟩,⟨(R u122 Z3214 122),Z7005,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4890 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R Z5799 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z6456 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R (R Z7207 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R (R Z7529 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),Z5056,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6042,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2781,Z6715,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3982,Z7766,(R u65 Z225 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5296,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2133,Z6164,Z2133,Z2133⟩,⟨Z3018,Z6913,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4540 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5597,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7070 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4926,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1530,(R (R Z5847 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6487 u92 92),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3465,Z7244,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7582,(R u65 Z68 65)⟩,⟨Z811,Z5116,Z811,Z811⟩,⟨(R Z1918 u102 102),Z6071,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6751,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z267,Z4080,Z267,Z267⟩,⟨(R Z1071 u86 86),(R Z5350 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u122 Z2170 122),Z6199,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3093 u58 58),Z6944,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4696 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1366,(R (R Z5659 u48 48) u112 112),Z1366,Z1366⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6379 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),Z7104,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R (R (R Z4948 u48 48) u86 86) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5955,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3531,(R (R Z7307 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7644 u92 92),Z139⟩,⟨(R u90 Z905 90),(R (R Z5187 u48 48) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1950 u40 40),Z6110,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2896,(R (R Z6802 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z317 15),Z4212,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1100 u24 24),(R (R Z5385 u86 86) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2236 u108 108),(R (R Z6238 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6979 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4775 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1411,(R (R Z5728 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩,⟨⟨Z706,(R Z4993 u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5982 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2685 100),Z6579,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3591,(R (R Z7409 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7512 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z739 15),Z5040,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1789 u36 36),Z6019,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6662,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3875,Z7710,(R u100 Z183 100)⟩,⟨Z974,Z5257,Z974,Z974⟩,⟨Z2105,Z6139,Z2105,Z2105⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6891,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4426,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1256 u26 26),(R Z5473 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2327,Z6310,Z2327,Z2327⟩,⟨(R u122 Z3220 122),Z7012,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z565,(R Z4905 u86 86),Z565,Z565⟩,⟨Z1503,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2545 49),(R Z6462 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R (R Z7213 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R (R Z7536 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),Z5062,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6050,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6728,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4006,Z7806,(R u65 Z233 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5308 u48 48) u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u44 Z2137 44),Z6176,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3045 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4593 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1331 90),Z5606,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2356,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2356,Z2356⟩,⟨(R u127 Z3252 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4932,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1538 90),(R (R Z5853 u48 48) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2596 49),Z6496,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z7253,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3742,Z7599,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z5131,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z6086,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,(R Z4126 u86 86),Z284,Z284⟩,⟨Z1081,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1081,Z1081⟩,⟨Z2180,Z6204,Z2180,Z2180⟩,⟨Z3124,(R (R Z6949 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z486,(R (R Z4718 u48 48) u112 112),Z486,Z486⟩,⟨Z1387,(R Z5679 u102 102),Z1387,Z1387⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6388 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R Z7114 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,Z4954,Z690,Z690⟩,⟨(R Z1628 u24 24),Z5960,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2652,Z6548,Z2652,Z2652⟩,⟨Z3542,(R (R Z7311 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z153,Z3827,(R Z7650 u92 92),Z153⟩,⟨Z941,(R Z5195 u86 86),Z941,Z941⟩,⟨(R u104 Z2004 104),(R (R Z6116 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2907 u88 88),Z6809,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4262 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1142,(R Z5390 u86 86),Z1142,Z1142⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z3197,Z6984,Z3197,Z3197⟩⟩,⟨⟨Z507,Z4783,Z507,Z507⟩,⟨(R Z1418 u26 26),(R (R Z5743 u48 48) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2526 113),Z6420,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z7186,Z3327,Z3327⟩⟩,⟨⟨Z712,(R Z5003 u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z6588,Z2691,Z2691⟩,⟨Z3613,Z7440,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7518 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z5045,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1800 100),Z6030,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2766,Z6668,Z2766,Z2766⟩⟩,⟨⟨(R u100 Z187 100),Z3879,Z7730,(R u100 Z187 100)⟩,⟨Z984,Z5265,Z984,Z984⟩,⟨Z2110,Z6148,Z2110,Z2110⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z6903 u24 24) u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u104 Z392 104),Z4470,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1264 90),(R (R Z5484 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,Z6315,Z2338,Z2338⟩,⟨Z3227,Z7032,Z3227,Z3227⟩⟩,⟨⟨(R u44 Z585 44),Z4915,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1510,(R (R Z5824 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R Z6471 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3420,Z7221,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R (R Z7543 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z5071,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1880,Z6058,Z1880,Z1880⟩,⟨Z2806,Z6733,Z2806,Z2806⟩⟩,⟨⟨Z244,(R (R Z4036 u48 48) u112 112),Z244,Z244⟩,⟨Z1031,(R Z5316 u86 86),Z1031,Z1031⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6933,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4610 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5628 u48 48) u112 112),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2366,(R (R Z6363 u24 24) u88 88),Z2366,Z2366⟩,⟨(R u127 Z3256 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4936,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),(R (R Z5859 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),Z6504,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7270,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,Z7609,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5141,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,Z6091,Z1932,Z1932⟩,⟨(R Z2881 u24 24),Z6791,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4154 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1085,(R Z5366 u86 86),Z1085,Z1085⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,Z4744,Z492,Z492⟩,⟨(R Z1392 u92 92),(R (R Z5698 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),Z7128,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z694,(R (R Z4962 u48 48) u112 112),Z694,Z694⟩,⟨(R (R Z1653 u88 88) u92 92),Z5968,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2669,Z6559,Z2669,Z2669⟩,⟨Z3559,Z7349,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3831,(R Z7683 u92 92),(R Z164 u36 36)⟩,⟨Z951,(R (R (R Z5204 u48 48) u86 86) u112 112),Z951,Z951⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6815,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4282 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,(R Z5401 u86 86),Z1167,Z1167⟩,⟨(R u44 Z2258 44),Z6272,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3201,Z6992,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z525 15),(R Z4797 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1464,Z5750,Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6436,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,Z7192,Z3355,Z3355⟩⟩,⟨⟨Z717,Z5010,Z717,Z717⟩,⟨(R Z1734 u36 36),Z5995,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2700,Z6595,Z2700,Z2700⟩,⟨Z3617,(R (R Z7491 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31330 ok31330)
