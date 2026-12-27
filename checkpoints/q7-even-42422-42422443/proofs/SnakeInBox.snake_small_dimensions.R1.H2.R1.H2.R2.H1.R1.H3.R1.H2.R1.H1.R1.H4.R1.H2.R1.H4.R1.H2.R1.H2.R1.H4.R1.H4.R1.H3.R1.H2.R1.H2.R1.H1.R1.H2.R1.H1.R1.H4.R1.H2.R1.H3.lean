import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1753140) (lf 57349) (lf 57349)) (node (lf 15771984011) (lf 1004413779926663224) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 882798990016774186) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067049149)) (node (node (lf 15944059559941) (lf 6862972514117985091624) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424767508519) (lf 134153237332076) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 1098999263142838320) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 1243022085866012676) (lf 9298239990318203011150) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953559197) (lf 9002920912068589207564) (lf 12953559197) (lf 12953559197)) (node (lf 7181262891) (lf 909828287046959160) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 1564827) (lf 945860936248999974) (lf 1564827) (lf 1564827)) (node (lf 15772246155) (lf 7674728321559367811092) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101522781798452) (lf 9003002010946742485066) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1135020366734786638))) (node (node (node (lf 7158066364012550996100) (lf 14228652096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 1004413780731969604) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653250196) (lf 9002947950159027896362) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056439)) (node (node (lf 10537246853) (lf 8855419032465845207080) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558581) (lf 747674507178983436) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 7305793456577180106802) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 3959660571) (lf 1004406080392364044) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728441) (lf 6936723450620822208532) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449731119) (lf 7305793462074738245692) (lf 7449731119) (lf 7449731119)) (lf 3482023)) (node (node (lf 12953329821) (lf 1044940128319766570) (lf 12953329821) (lf 12953329821)) (node (lf 120960239304844) (lf 7748569341049868779540) (lf 120960239304844) (lf 120960239304844)) (node (lf 16712130791) (lf 1098993765584830546) (lf 16712130791) (lf 16712130791)) (lf 783705503489703952))) (node (node (node (lf 1171591) (lf 16107880560) (lf 1171591) (lf 1171591)) (node (lf 62125695639569) (lf 1004418178912763974) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003407855819) (lf 990893079265738800) (lf 138003407855819) (lf 138003407855819)) (lf 1056833)) (node (node (lf 1187857) (lf 927841584031383604) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 1098955282677366796) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 936846586276347954) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 51129237020685) (lf 1004400583371014164) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369674949) (lf 909808493555744788) (lf 15369674949) (lf 15369674949)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665)) (lf 3359103)) (node (node (lf 100617059377319) (lf 122609640030256) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 882796790993518630) (lf 7583965263) (lf 7583965263)) (lf 1153058410315284712) (lf 8855364976076177129488))) (node (node (node (lf 11275468932) (lf 1134992876326256668) (lf 11275468932) (lf 11275468932)) (node (lf 31339638579221) (lf 990906280049344592) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766869) (lf 1044943972181000240) (lf 139103053766869) (lf 139103053766869)) (lf 3260685)) (node (node (lf 5570207763) (lf 1080983764853276724) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 9002839847275296391180) (lf 1548349) (lf 1548349)) (node (lf 13282160193960349040680) (lf 7453367412465659838520) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539279)) (node (node (lf 6936696433977169445004) (lf 1098983322371915796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 663623) (lf 7453313349478921994260) (lf 663623) (lf 663623)) (node (lf 111830139851395719213236274) (lf 8117513257211776352326) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 2031811)) (node (node (lf 57727649128487) (lf 909832140035276850) (lf 57727649128487) (lf 57727649128487)) (node (lf 1522279351784587282) (lf 8560136018197622521894) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 16846250203) (lf 113260972589096)))) (node (node (node (node (lf 90119) (lf 16912449588) (lf 90119) (lf 90119)) (node (lf 12684976269) (lf 105015709368376) (lf 12684976269) (lf 12684976269)) (node (lf 134704470319301) (lf 9002812842170206535722) (lf 134704470319301) (lf 134704470319301)) (lf 1153060609606975708)) (node (node (lf 1206980094371930122) (lf 819747494782468136) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93696104730989123407855654) (lf 6567707499954620760076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 6936804531906789441586) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 117108525670533) (lf 136354073329754) (lf 117108525670533) (lf 117108525670533)) (node (lf 532543) (lf 936825695555420172) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 8560226100085774745656) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 1826967) (lf 1044940128051331110) (lf 1826967) (lf 1826967)) (node (lf 14027415693) (lf 7453376399873705295892) (lf 14027415693) (lf 14027415693)) (node (lf 139104664576213) (lf 8117513262709334491216) (lf 139104664576213) (lf 139104664576213)) (lf 14228258832))) (node (node (node (lf 4630618117) (lf 16644571200) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 1004418178778546244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917328870719638) (lf 909824986230177840) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023663)) (node (node (lf 3154255887) (lf 116559909912622) (lf 3154255887) (lf 3154255887)) (node (lf 106115288719529) (lf 8117315066942334484492) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047258181) (lf 9002893911361545863218) (lf 7047258181) (lf 7047258181)) (lf 3195187)) (node (node (lf 10537361547) (lf 909832137485139980) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151776) (lf 747678909252026388) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194287) (lf 7674737350748855124028) (lf 16175194287) (lf 16175194287)) (lf 3178869)) (node (node (lf 1400995) (lf 105015708942384) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 9002947938064399990804) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880247) (lf 1099005860212736104) (lf 16577880247) (lf 16577880247)) (lf 1116988374763552784))) (node (node (node (lf 11208351879) (lf 16644784218) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 122608834936902) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 882808885621522480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018097)) (node (node (lf 82209907429036952849072140) (lf 1080966172666970164) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648939) (lf 8560090967907697573900) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040927463) (lf 8560280139982768406578) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 882810540257738772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 81371108605972) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419314385) (lf 936856481880997956) (lf 141303419314385) (lf 141303419314385)) (lf 10939924496)) (node (node (lf 100617059360903) (lf 127558314950704) (lf 100617059360903) (lf 100617059360903)) (node (lf 663569) (lf 91266713255974) (lf 663569) (lf 663569)) (lf 1153058410315186360) (lf 1117024658647810064))) (node (node (node (lf 5033271307) (lf 9297996768450533867548) (lf 5033271307) (lf 5033271307)) (node (lf 7852171315) (lf 122609506025552) (lf 7852171315) (lf 7852171315)) (node (lf 16980353237) (lf 111057922768944) (lf 16980353237) (lf 16980353237)) (lf 3490065)) (node (node (lf 10134659219) (lf 1117024661197946934) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 8560172032700990390284) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803301) (lf 8560172056890246201400) (lf 136905372803301) (lf 136905372803301)) (lf 3293523)) (node (node (lf 8117414155484147122316) (lf 122606686961702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094341) (lf 828743702544842772) (lf 7047094341) (lf 7047094341)) (node (lf 16443662515) (lf 9003002008747719229510) (lf 16443662515) (lf 16443662515)) (lf 92369915904040)) (node (node (lf 12416524455) (lf 1004423675128807474) (lf 12416524455) (lf 12416524455)) (node (lf 118211795902611) (lf 8560181054193896308774) (lf 118211795902611) (lf 118211795902611)) (lf 2072701) (lf 16644374568)))) (node (node (node (node (lf 1138821) (lf 131953610063926) (lf 1138821) (lf 1138821)) (node (lf 12617859212) (lf 882810542942093372) (lf 12617859212) (lf 12617859212)) (node (lf 121510330671253) (lf 7674674290458467172394) (lf 121510330671253) (lf 121510330671253)) (lf 1153060609204125884)) (node (node (lf 9731940491) (lf 1134999473396023336) (lf 9731940491) (lf 9731940491)) (node (lf 101717107859607) (lf 7305577262904345001996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 8117396152626348228658) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 1004393985764278284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 9002956940865608237068) (lf 1581247) (lf 1581247)) (node (lf 1639371844329750628) (lf 8560235107285029503032) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342697)) (node (node (lf 1318945) (lf 1098983323579875366) (lf 1318945) (lf 1318945)) (node (lf 14832771269) (lf 891794097328144404) (lf 14832771269) (lf 14832771269)) (node (lf 139104664461525) (lf 8560280156475442823248) (lf 139104664461525) (lf 139104664461525)) (lf 702640710196887568))) (node (node (node (lf 1155205) (lf 131955220676686) (lf 1155205) (lf 1155205)) (node (lf 35737416622121) (lf 107764958199876) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 1044932977064558640) (lf 1794139) (lf 1794139)) (lf 1958079)) (node (node (lf 9731956871) (lf 8855274920576303972398) (lf 9731956871) (lf 9731956871)) (node (lf 105565532897448) (lf 882782497342357516) (lf 105565532897448) (lf 105565532897448)) (node (lf 893029) (lf 7674755359649806499890) (lf 893029) (lf 893029)) (lf 3359035)) (node (node (lf 14698111123) (lf 105012756578316) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 8117333085738890510356) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 7748569363040101335100) (lf 16040911023) (lf 16040911023)) (lf 3342709)) (node (node (lf 160535408869380) (lf 122608700391472) (lf 160535408869380) (lf 160535408869380)) (node (lf 131405532684431) (lf 990873289130475540) (lf 131405532684431) (lf 131405532684431)) (lf 9150697582724241866934) (lf 1080943082922737680))) (node (node (node (lf 13356032135) (lf 756690502795198492) (lf 13356032135) (lf 13356032135)) (node (lf 133602945163411) (lf 1004423676739420234) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 103361341259824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 14026940559) (lf 1135012667535654964) (lf 14026940559) (lf 14026940559)) (node (lf 138001394393259) (lf 7231952416195958210572) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911047) (lf 9003056040948131495986) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 103914386186389) (lf 1004413777510744084) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575865442498) (lf 7305712375291212873748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140753663541456) (lf 9003056050843736145988) (lf 140753663541456) (lf 140753663541456)) (lf 1335348)) (node (node (lf 8486285992611741450374) (lf 134155384815664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448465) (lf 6936804525309719674918) (lf 14027448465) (lf 14027448465)) (lf 8389615675) (lf 14362574876))) (node (node (node (lf 11476770955) (lf 954876381169827868) (lf 11476770955) (lf 11476770955)) (node (lf 7852204085) (lf 115461539594322) (lf 7852204085) (lf 7852204085)) (node (lf 1827031) (lf 1044949469739221040) (lf 1827031) (lf 1827031)) (lf 3227925)) (node (node (lf 12013723795) (lf 954876383585747008) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 8560181039900245147660) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117024664621465828) (lf 7674737348549831868472) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490139)) (node (node (lf 10551816850932691550222) (lf 1004403883113906214) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12175328519692063694914) (lf 7453331363877431509012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315699) (lf 8560226109981379395658) (lf 16846315699) (lf 16846315699)) (lf 1134999476013858856)) (node (node (lf 127555698237606) (lf 1098983324385181746) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361377491) (lf 7748569350945473429542) (lf 133605361377491) (lf 133605361377491)) (lf 68727329366109) (lf 14228504622)))) (node (node (node (node (lf 1204359) (lf 14228602938) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1099000917242314812) (lf 26941189316623) (lf 26941189316623)) (node (lf 990909030104334484) (lf 8560199070791429079082) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105591)) (node (node (lf 9731940485) (lf 117661972627496) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925142) (lf 8117234002149041668108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 7231970451485188653106) (lf 1892515) (lf 1892515)) (lf 3195179)) (node (node (lf 12282159239) (lf 860285394758287372) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1098955282677858316) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 990893080339775544) (lf 1957999) (lf 1957999)) (lf 3309933)) (node (node (lf 4362346513) (lf 1004410480452206634) (lf 4362346513) (lf 4362346513)) (node (lf 120960239354052) (lf 8117477200926966628372) (lf 120960239354052) (lf 120960239354052)) (node (lf 1135041812513980628) (lf 9003056057440805912656) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 6420223621556246741008))) (node (node (node (lf 13221601413) (lf 16107864176) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 909835989198389318) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510733439179) (lf 891813885987192880) (lf 121510733439179) (lf 121510733439179)) (lf 1056893)) (node (node (lf 13892706443) (lf 8855364992568851546158) (lf 13892706443) (lf 13892706443)) (node (lf 136352328261800) (lf 945832893065068556) (lf 136352328261800) (lf 136352328261800)) (node (lf 16443580645) (lf 9002920932959310135346) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 8043618171440365453450) (lf 1004393986301149204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 828743699055116308) (lf 1663171) (lf 1663171)) (node (lf 62129722695761) (lf 9002947960054632546364) (lf 62129722695761) (lf 62129722695761)) (lf 3219847)) (node (node (lf 30239724216359) (lf 122609103093808) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 1098959680724369428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303956283625) (lf 8855301925681393827856))) (node (node (node (lf 9664774276) (lf 927827290380206108) (lf 9664774276) (lf 9664774276)) (node (lf 1089971177395601554) (lf 1098989367538040895) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605853) (lf 107759387836464) (lf 68725718605853) (lf 68725718605853)) (lf 3285391)) (node (node (lf 14027071633) (lf 1135020364117164084) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 7748461250260765179916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15503777959) (lf 8117414170323392626744) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 103914654638229) (lf 1044940126843371540) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 9002812830075578630164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255348851) (lf 8117504250012521594950) (lf 8255348851) (lf 8255348851)) (lf 1753251)) (node (node (lf 3288670247) (lf 882810542271004722) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 7674674288259443916838) (lf 1728595) (lf 1728595)) (lf 16980599003) (lf 95668786282536))) (node (node (node (lf 13624369291) (lf 8855419025868775440412) (lf 13624369291) (lf 13624369291)) (node (lf 7852171285) (lf 122610311331932) (lf 7852171285) (lf 7852171285)) (node (lf 1585337443753263136) (lf 115455969345584) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3490077)) (node (node (lf 14161436819) (lf 1080981571198910528) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 7748542315054057996300) (lf 12953559227) (lf 12953559227)) (node (lf 1117024664621449384) (lf 9002902921859335503928) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408225)) (node (node (lf 1564833) (lf 891817740720455718) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 8560136008302017871892) (lf 15772278987) (lf 15772278987)) (node (lf 1675407238955417700) (lf 8560235117180634153034) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 1080966176089964602)) (node (node (lf 11745452171) (lf 1004410481391730744) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 9002947947960004640806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 114852675792889672658288700) (lf 16644423726))))) (node (node (node (node (node (lf 90117) (lf 14630469684) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 1004417078461595704) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785989) (lf 936842186350526506) (lf 121510330785989) (lf 121510330785989)) (lf 141304224719037)) (node (node (lf 9887580933094851559428) (lf 7084333443002902364200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 134155384815724) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 127550597431344) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 10182836931262867980292) (lf 119861130461274) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980123837) (lf 7748569336651822268428) (lf 16980123837) (lf 16980123837)) (node (lf 16040943819) (lf 9002920936257845018680) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 1826971) (lf 1004418176765280294) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 8560172037099036901396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675407238955302964) (lf 1044946171472969802) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 95667175669776))) (node (node (node (lf 1089541) (lf 14362869824) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 936856487451033668) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 828760191729549360) (lf 118211661586583) (lf 118211661586583)) (lf 2056431)) (node (node (lf 1155205) (lf 9298239969427482083368) (lf 1155205) (lf 1155205)) (node (lf 35737953558569) (lf 6567788564747913576460) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 7674728338052042227762) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 6107144219) (lf 882810539720867852) (lf 6107144219) (lf 6107144219)) (node (lf 141300197728417) (lf 7453232284685629177876) (lf 141300197728417) (lf 141300197728417)) (node (lf 16175194347) (lf 7674728343549600366652) (lf 16175194347) (lf 16175194347)) (lf 3506545)) (node (node (lf 12953329809) (lf 1099000916034355242) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 8117504222524730900500) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1044956067077619804) (lf 16712130775) (lf 16712130775)) (lf 7084333429808762830864))) (node (node (node (lf 1237127) (lf 2031830) (lf 1237127) (lf 1237127)) (node (lf 62126769446929) (lf 1004423676470984774) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410684874907) (lf 1044936275599491120) (lf 120410684874907) (lf 120410684874907)) (lf 17249050873)) (node (node (lf 26939175854093) (lf 117659958427700) (lf 26939175854093) (lf 26939175854093)) (node (lf 94902964506261946789871642) (lf 7453286323483111211020) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274567) (lf 9002947954557074407474) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 51131384569877) (lf 860288693830090772) (lf 51131384569877) (lf 51131384569877)) (node (lf 14295801989) (lf 936830091722620948) (lf 14295801989) (lf 14295801989)) (node (lf 111225898279995991998988336) (lf 8560181070686570725444) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3383707)) (node (node (lf 96218610196615) (lf 120959097602096) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436465169) (lf 891803990382477350) (lf 5436465169) (lf 5436465169)) (lf 9445854497302812360888) (lf 1117005966949859344))) (node (node (node (lf 1138699) (lf 954863187030097948) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 1004423677142073424) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733455517) (lf 108858899480624) (lf 121510733455517) (lf 121510733455517)) (lf 3293453)) (node (node (lf 5570256915) (lf 1135026961187029044) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026805) (lf 8117414146134136815628) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803303) (lf 7674728341350577111096) (lf 136905372803303) (lf 136905372803303)) (lf 3162451)) (node (node (lf 8117288054694580748428) (lf 1099000914557960212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047094343) (lf 7674674278363839266836) (lf 7047094343) (lf 7047094343)) (node (lf 16577896691) (lf 945864780647383110) (lf 16577896691) (lf 16577896691)) (lf 756694358065217564)) (node (node (lf 3825606697) (lf 1004413779524010034) (lf 3825606697) (lf 3825606697)) (node (lf 12470512453668770955282) (lf 7305793449980110340134) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846250171) (lf 14228455464)))) (node (node (node (node (lf 155659) (lf 105565330604086) (lf 155659) (lf 155659)) (node (lf 12617859212) (lf 122607895412792) (lf 12617859212) (lf 12617859212)) (node (lf 117112149942421) (lf 7231952432688632627242) (lf 117112149942421) (lf 117112149942421)) (lf 1153060609606975676)) (node (node (lf 1206980094170578948) (lf 864783491727261736) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107957927) (lf 6789068428839538032652) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 7231952437086679138354) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 85771907383428) (lf 1135039061855010928) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 9002947933666353479692) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 936849884811231288) (lf 15772246187) (lf 15772246187)) (lf 3342691)) (node (node (lf 1564815) (lf 1044957720237375526) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 7674737328758622568468) (lf 14832722117) (lf 14832722117)) (node (lf 139104933028069) (lf 8560235120479169036368) (lf 139104933028069) (lf 139104933028069)) (lf 14362476560))) (node (node (node (lf 172037) (lf 138551351017536) (lf 172037) (lf 172037)) (node (lf 1071961176664260750) (lf 990899682979577924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951382) (lf 936846584397054000) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023647)) (node (node (lf 5301739535) (lf 1080959575597154350) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184567) (lf 8560036924712169029644) (lf 136902151184567) (lf 136902151184567)) (node (lf 860261) (lf 7674737345251296985138) (lf 860261) (lf 860261)) (lf 3309875)) (node (node (lf 12550643867) (lf 945832893065191436) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 9002758786880050085908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943823) (lf 8560181066288524214332) (lf 16040943823) (lf 16040943823)) (lf 3228021)) (node (node (lf 1466531) (lf 122607894986800) (lf 1466531) (lf 1466531)) (node (lf 131405666967755) (lf 8117513229723985657876) (lf 131405666967755) (lf 131405666967755)) (lf 16577781975) (lf 837748699420852240))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227335731) (lf 1099000917913403462) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8191345281055680184474) (lf 936852081955274800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018049)) (node (node (lf 10035389090458612408334) (lf 1135009369000722484) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 103916399648923) (lf 801717706734059532) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577798375) (lf 990889781804892210) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 85837127663780156267462668) (lf 1004410478975811604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 1098959680723877908) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153054011731804368) (lf 9002947964452679057476) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 927831143100301328)) (node (node (lf 127005875364007) (lf 12818677808) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 1098969576328527910) (lf 7583965201) (lf 7583965201)) (lf 1153058410180968632) (lf 10469408796))) (node (node (node (lf 5033517067) (lf 954868684588318748) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 1098992671106433104) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832803997) (lf 1098989367538040880) (lf 14832803997) (lf 14832803997)) (lf 3522833)) (node (node (lf 10403094675) (lf 954868686601584698) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 7674737324360576057356) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789388457) (lf 882806689282687032) (lf 132506789388457) (lf 132506789388457)) (lf 3342675)) (node (node (lf 8117414157133615890572) (lf 860285396503117862) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 860229) (lf 9002839851673342902292) (lf 860229) (lf 860229)) (node (lf 16577880275) (lf 1098987168515063878) (lf 16577880275) (lf 16577880275)) (lf 837761900606865448)) (node (node (lf 128105521160359) (lf 1044940128856637490) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 9002902911963730853926) (lf 133605361361107) (lf 133605361361107)) (lf 68727732019293) (lf 11677368366)))) (node (node (node (node (lf 1204357) (lf 16644489270) (lf 1204357) (lf 1204357)) (node (lf 1540236) (lf 1004410481660166204) (lf 1540236) (lf 1540236)) (node (lf 134705007206549) (lf 9002839863767970807850) (lf 134705007206549) (lf 134705007206549)) (lf 974959)) (node (node (lf 9731940491) (lf 8855301938875533361192) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 7453151215494289850380) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 8560118010396182773810) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 116558702747780) (lf 860280996711710732) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564859) (lf 990868891083964428) (lf 1564859) (lf 1564859)) (node (lf 1639378441600868458) (lf 945857084065988664) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178861)) (node (node (lf 2214830097) (lf 1099000915765919782) (lf 2214830097) (lf 2214830097)) (node (lf 14027366541) (lf 9002902902068126203924) (lf 14027366541) (lf 14027366541)) (node (lf 1135043461982863588) (lf 990906274479308880) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 954848892573417488))) (node (node (node (lf 1220741) (lf 16644685902) (lf 1220741) (lf 1220741)) (node (lf 26941189333009) (lf 122608700719172) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398278219) (lf 97863783039024) (lf 51133398278219) (lf 51133398278219)) (lf 1827007)) (node (node (lf 11745239183) (lf 954868685796278318) (lf 11745239183) (lf 11745239183)) (node (lf 1116998273120780456) (lf 891789696731316236) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852564549) (lf 8117477217419641045042) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 12550627467) (lf 122604942622732) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 765693307761541140) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 8117504244514963456060) (lf 16040714415) (lf 16040714415)) (lf 3252619)) (node (node (lf 1315106070263562244) (lf 108864469516336) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8781650092566125297862) (lf 9003001981259928535060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775554793) (lf 1134986279256490000))) (node (node (node (lf 11342585991) (lf 963862689703329820) (lf 11342585991) (lf 11342585991)) (node (lf 133603213598867) (lf 1044946177043005514) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 891820483057057840) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 10805715085) (lf 116562057609268) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 7305739392490930634764) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 1098976173398786098) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 121506572230805) (lf 1004417076045676564) (lf 121506572230805) (lf 121506572230805)) (node (lf 963883583311200390) (lf 7674647256766074994708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1153054011731804368) (lf 1098986069003436100) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 12886237248)) (node (node (lf 8486322021408760414342) (lf 860288695843356722) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178595473) (lf 7231952430489609371686) (lf 132505178595473) (lf 132505178595473)) (lf 8255135803) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 117661972529180) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 122609640243282) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 114356457701424) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 14161207443) (lf 8855365002464456196160) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 891789699281633292) (lf 68723839311901) (lf 68723839311901)) (node (lf 1080992019110461608) (lf 8117459206319666413624) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293533)) (node (node (lf 1319067) (lf 860290894061338662) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 7674692292762348781588) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 936859780415881290) (lf 16309182643) (lf 16309182643)) (lf 131948912074804)) (node (node (lf 1400875) (lf 1099000916571226162) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 8117504232420335550502) (lf 120410953375891) (lf 120410953375891)) (lf 68727329366077) (lf 14362722350)))) (node (node (node (node (lf 1335431) (lf 14362820666) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 891820491177246788) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269653364884) (lf 7748569353144496685098) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105583)) (node (node (lf 10537279629) (lf 981902377785966632) (lf 10537279629) (lf 10537279629)) (node (lf 9076653869361651826838) (lf 8559955859918876213260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 7674692309255023198258) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 14429642887) (lf 1004400582834143244) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 747678905225494548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 9003002001051137835064) (lf 7584211023) (lf 7584211023)) (lf 3342701)) (node (node (lf 270353) (lf 891817740988891178) (lf 270353) (lf 270353)) (node (lf 114362766885004) (lf 8560199058696801173524) (lf 114362766885004) (lf 114362766885004)) (node (lf 1135043461982748884) (lf 1098992666073202768) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 756683905725431824))) (node (node (node (lf 13221666949) (lf 2031828) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688721) (lf 1004413780866187334) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139091) (lf 909828284765110320) (lf 138003542139091) (lf 138003542139091)) (lf 8658067521)) (node (node (lf 11745222791) (lf 1080980470479323182) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 990868890009862156) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 7748569357542543196210) (lf 15638241477) (lf 15638241477)) (lf 3244349)) (node (node (lf 1286173) (lf 105013292957716) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 846758097833033748) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8560280145480326545468) (lf 62129722695729) (lf 62129722695729)) (lf 3391869)) (node (node (lf 10847144912193109426215) (lf 114362027737136) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8781650092016033906830) (lf 801731996492890150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303956283577) (lf 1116998270368350224))) (node (node (node (lf 92368641507460) (lf 116558701953052) (lf 92368641507460) (lf 92368641507460)) (node (lf 1089973376418857106) (lf 1099000918181838922) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369885) (lf 1098986069003108400) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 936836693155233932) (lf 119860995244084) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150620029082) (lf 8117396131735627300876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266164902) (lf 8560136028093227171896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)) (node (node (lf 103914386137229) (lf 81371108728852) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436399685) (lf 6936804515414115024916) (lf 5436399685) (lf 5436399685)) (node (lf 7852679251) (lf 8560226107782356140102) (lf 7852679251) (lf 7852679251)) (lf 1753283)) (node (node (lf 3825541159) (lf 1004410480989077554) (lf 3825541159) (lf 3825541159)) (node (lf 63228026183699) (lf 8117396146029278461990) (lf 63228026183699) (lf 63228026183699)) (lf 16980598971) (lf 11274715176))) (node (node (node (lf 13624500363) (lf 9298239962830412316700) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1099000919389798492) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1098993765584617520) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 8855419045659984740416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 8117477196528920117260) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 7674755362948341383224) (lf 1925227) (lf 1925227)) (lf 3473761)) (node (node (lf 1826977) (lf 1004411579695415334) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 846758101054357524) (lf 13893197963) (lf 13893197963)) (node (lf 13724936101522781798452) (lf 945866979670638666) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1080969474624847936)) (node (node (lf 15772016811) (lf 891817741928415288) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 8117513239619590307878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852675792889672121417788) (lf 12482723892))))) (node (node (node (node (node (lf 155653) (lf 16107044916) (lf 155653) (lf 155653)) (node (lf 129204361715851) (lf 1004418177973239864) (lf 129204361715851) (lf 129204361715851)) (node (lf 134705007206611) (lf 7453286339975785627690) (lf 134705007206611) (lf 134705007206611)) (lf 141304224522429)) (node (node (lf 9887580933094851559428) (lf 8855220874082240544808) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 6124985642184786214924) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 1099005860212703280) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 1243022086335799300) (lf 138552828133500) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 16980091037) (lf 8117504218126684389388) (lf 16980091037) (lf 16980091037)) (node (lf 16040943787) (lf 7748569360841078079544) (lf 16040943787) (lf 16040943787)) (lf 3228003)) (node (node (lf 1237135) (lf 990896932522786854) (lf 1237135) (lf 1237135)) (node (lf 14027415749) (lf 882786898073387028) (lf 14027415749) (lf 14027415749)) (node (lf 139104933028083) (lf 9003056054142271029322) (lf 139104933028083) (lf 139104933028083)) (lf 9664102416))) (node (node (node (lf 1409392645) (lf 119859653066816) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 1004417079266902084) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 882803388063301680) (lf 135804116066455) (lf 135804116066455)) (lf 2056415)) (node (node (lf 1286285) (lf 819750793317351470) (lf 1286285) (lf 1286285)) (node (lf 35737953542185) (lf 6789149493632830849036) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 8560172053591711318066) (lf 7315726437) (lf 7315726437)) (lf 3244337)) (node (node (lf 6107389979) (lf 1004410478438940684) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 7674593213570546450452) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194343) (lf 8560172059089269456956) (lf 16175194343) (lf 16175194343)) (lf 3539313)) (node (node (lf 105563922071696) (lf 105015306240048) (lf 105563922071696) (lf 105563922071696)) (node (lf 44535523139655) (lf 8560226080294565445652) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130743) (lf 9003056064037875679324) (lf 16712130743) (lf 16712130743)) (lf 954858788178214928))) (node (node (node (lf 1368199) (lf 16913186940) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795094032) (lf 1044943978019749958) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407855771) (lf 101162317971504) (lf 138003407855771) (lf 138003407855771)) (lf 17249050865)) (node (node (lf 26940249612301) (lf 864793387331960884) (lf 26940249612301) (lf 26940249612301)) (node (lf 94905178124558541550665754) (lf 7674647252368028483596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 8560235103986494619698) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 51131384569869) (lf 1004403881905946644) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 990873288056373268) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 111225898279995991730552880) (lf 8560199085085080240196) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408255)) (node (node (lf 127005338443943) (lf 122610311200816) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 936839987327270950) (lf 62127843434513) (lf 62127843434513)) (lf 1153058410315284664) (lf 1080980468466057232))) (node (node (node (lf 1812045835) (lf 7084387479601361141788) (lf 1812045835) (lf 1812045835)) (node (lf 4094074931) (lf 1044949475577888848) (lf 4094074931) (lf 4094074931)) (node (lf 16980353243) (lf 1098987168514752560) (lf 16980353243) (lf 16980353243)) (lf 3326221)) (node (node (lf 5570453523) (lf 1135039055815114804) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 7305793435686459179020) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789404841) (lf 7748515317645549535288) (lf 132506789404841) (lf 132506789404841)) (lf 3227987)) (node (node (lf 8117414157133615939732) (lf 860280998456541222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 860231) (lf 8117396136133673811988) (lf 860231) (lf 860231)) (node (lf 16846332147) (lf 9002956972751445442630) (lf 16846332147) (lf 16846332147)) (lf 927831143905607708)) (node (node (lf 7046832169) (lf 936853737799548978) (lf 7046832169) (lf 7046832169)) (node (lf 120410953392339) (lf 7674728331454972461094) (lf 120410953392339) (lf 120410953392339)) (lf 16846119099) (lf 14362673192)))) (node (node (node (node (lf 9518817189505810874372) (lf 14228570166) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1540266) (lf 1098983324787834936) (lf 1540266) (lf 1540266)) (node (lf 134704470319253) (lf 7305739408983605051434) (lf 134704470319253) (lf 134704470319253)) (lf 1153060609606779068)) (node (node (lf 1206980094371930116) (lf 117659018887208) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 101717107957911) (lf 6936642381429482881036) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 7453313365971596410930) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 116558702747794) (lf 9298239996915272777818) (lf 116558702747794) (lf 116558702747794)) (node (lf 516151) (lf 8117513225325939146764) (lf 516151) (lf 516151)) (node (lf 1126030764498567338) (lf 9002947957855609290808) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178857)) (node (node (lf 1826959) (lf 105014501408806) (lf 1826959) (lf 1826959)) (node (lf 13624713357) (lf 8117459186528457113620) (lf 13624713357) (lf 13624713357)) (node (lf 139104933028053) (lf 945870278205522000) (lf 139104933028053) (lf 139104933028053)) (lf 131951059927056))) (node (node (node (lf 4630683653) (lf 14228766798) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 1004423676336767044) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 945853783786012720) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023615)) (node (node (lf 5301985295) (lf 1135002771930906670) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297257) (lf 801717702841729036) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852630117) (lf 8560181060790966075442) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 14698127515) (lf 1004423672578670604) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 6567806583544469602324) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 7674755365147364638780) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 160532187643908) (lf 122608163455024) (lf 160532187643908) (lf 160532187643908)) (node (lf 131405666967751) (lf 945837292856688660) (lf 131405666967751) (lf 131405666967751)) (lf 16577781943) (lf 864770297587728400))) (node (node (node (lf 11208417415) (lf 16644964464) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854226) (lf 936859785985917002) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9224371956933029675162) (lf 990895278289027120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17248952513)) (node (node (lf 9731956877) (lf 116561117970484) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 9002812825677532119052) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257863) (lf 9003001997752602951730) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 85837127663781805736230924) (lf 1004411578487455764) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007486173319) (lf 6789203541226405904404) (lf 127007486173319) (lf 127007486173319)) (node (lf 140753663541480) (lf 8560280149878373056580) (lf 140753663541480) (lf 140753663541480)) (lf 1080953530431176720)) (node (node (lf 6715398561535624495238) (lf 14966161456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965201) (lf 7674647266661679644710) (lf 7583965201) (lf 7583965201)) (lf 2056315) (lf 105563585773596))) (node (node (node (lf 9597722763) (lf 8855301932278463594524) (lf 9597722763) (lf 9597722763)) (node (lf 4094107701) (lf 1099000918584492112) (lf 4094107701) (lf 4094107701)) (node (lf 1135028616763703452) (lf 945870276460675120) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3391763)) (node (node (lf 12013707411) (lf 8855301948771138011194) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 7748524300655548481548) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835899561) (lf 9002893914660080746552) (lf 136904835899561) (lf 136904835899561)) (lf 3359067)) (node (node (lf 270363) (lf 1004400584578973734) (lf 270363) (lf 270363)) (node (lf 860241) (lf 7231970434992514236436) (lf 860241) (lf 860241)) (node (lf 16577880243) (lf 7748569370736682729546) (lf 16577880243) (lf 16577880243)) (lf 864783498371137576)) (node (node (lf 15637749927) (lf 105015306715186) (lf 15637749927) (lf 15637749927)) (node (lf 120410819158163) (lf 8560199068592405823526) (lf 120410819158163) (lf 120410819158163)) (lf 70926889558109) (lf 100067235512366)))) (node (node (node (node (lf 1335429) (lf 138550679928886) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1004411581171810364) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 9002902914162754109482) (lf 134704470204565) (lf 134704470204565)) (lf 14093889000144529899582)) (node (node (lf 1155211) (lf 9298023796645367906344) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 7674512144379207122956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 828760195219259442) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 12282159251) (lf 105012756086796) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 9003001976861882023948) (lf 1564855) (lf 1564855)) (node (lf 1639378441399517284) (lf 9002956965054864048184) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244397)) (node (node (lf 4362346525) (lf 1004400584847409194) (lf 4362346525) (lf 4362346525)) (node (lf 14832771213) (lf 7674755343157132083220) (lf 14832771213) (lf 14832771213)) (node (lf 1135043461982863572) (lf 9003002014245277368400) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 8043483056850111528976))) (node (node (node (lf 1613957) (lf 1753300) (lf 1613957) (lf 1613957)) (node (lf 62125695688745) (lf 1098986074036666436) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765696388745191374874) (lf 1098976173398310960) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 9445859000902036996286)) (node (node (lf 13892722831) (lf 8855301942174068244526) (lf 13892722831) (lf 13892722831)) (node (lf 136352328261814) (lf 909804095509233676) (lf 136352328261814) (lf 136352328261814)) (node (lf 958565) (lf 8560199075189475590194) (lf 958565) (lf 958565)) (lf 3473723)) (node (node (lf 14698111115) (lf 1099000914021089292) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 9002776801278559600660) (lf 1614019) (lf 1614019)) (node (lf 8855513644349823500462) (lf 8560226102284798001212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251)) (node (node (lf 160535408967684) (lf 122608834625584) (lf 160535408967684) (lf 160535408967684)) (node (lf 8191291231262545068174) (lf 1044916484659019796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775554745) (lf 7084369458605781860368))) (node (node (node (lf 11342585989) (lf 837755296490618908) (lf 11342585989) (lf 11342585989)) (node (lf 837769598262853778) (lf 111063493083210) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389369947) (lf 936856480001851440) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 14026940557) (lf 981897974504865844) (lf 14026940557) (lf 14026940557)) (node (lf 138001260109995) (lf 7453313345080875483148) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 7453331383668640809016) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 121508719730843) (lf 1004418175557320724) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035941177349128326) (lf 8560090972305744085012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140753663492304) (lf 9002920943954426413126) (lf 140753663492304) (lf 140753663492304)) (lf 1736867)) (node (node (lf 8486322024707295297670) (lf 1004403883919212594) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174948497) (lf 7305739406784581795878) (lf 16174948497) (lf 16174948497)) (lf 16980599027) (lf 16644276252))) (node (node (node (lf 11476787339) (lf 981901277469032476) (lf 11476787339) (lf 11476787339)) (node (lf 4094074901) (lf 1099000918718709842) (lf 4094074901) (lf 4094074901)) (node (lf 761937) (lf 1098992666072973360) (lf 761937) (lf 761937)) (lf 3293461)) (node (node (lf 12013756563) (lf 981901279884951616) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810909) (lf 9002902897670079692812) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117020816129425576) (lf 8560181064089500958776) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163)) (node (node (lf 1319063) (lf 882810541465698342) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 7748479269057321205780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 9002947967751213940810) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927841589735833654)) (node (node (lf 1342130966160039946) (lf 1004406083345154104) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605092909203) (lf 8560226090190170095654) (lf 133605092909203) (lf 133605092909203)) (lf 68727329235005) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 16644522042) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 1004411581708681284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098995421161226388) (lf 8117504234619358806058) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105567)) (node (node (lf 10537279629) (lf 136353804517416) (lf 10537279629) (lf 10537279629)) (node (lf 9076653868811560468630) (lf 666609717912698892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 8560136024794692288562) (lf 1925315) (lf 1925315)) (lf 3359023)) (node (node (lf 14429905047) (lf 860288693293219852) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288176160) (lf 6567788569145960087572) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584210991) (lf 9003056044246666379320) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 532513) (lf 1004411579963850794) (lf 532513) (lf 532513)) (node (lf 120960239353996) (lf 909808495837659156) (lf 120960239353996) (lf 120960239353996)) (node (lf 7986798647) (lf 990907373990936658) (lf 7986798647) (lf 7986798647)) (lf 7084306408210998558736))) (node (node (node (lf 1105927) (lf 16913170556) (lf 1105927) (lf 1105927)) (node (lf 35737416572945) (lf 936857586962661446) (lf 35737416572945) (lf 35737416572945)) (node (lf 138003542139083) (lf 936849882931986480) (lf 138003542139083) (lf 138003542139083)) (lf 1056881)) (node (node (lf 13892706439) (lf 1117024660661076014) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 1044912086343614476) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 8117504239017405317170) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 51129237069837) (lf 122605479002132) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 882786895388868628) (lf 1613893) (lf 1613893)) (node (lf 70926084186161) (lf 990895279363031100) (lf 70926084186161) (lf 70926084186161)) (lf 3416479)) (node (node (lf 10847144907794660253702) (lf 122609505796144) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 828753594659766310) (lf 1712209) (lf 1712209)) (lf 136905641238713) (lf 954876380364521488))) (node (node (node (lf 11275387012) (lf 981870486713958428) (lf 11275387012) (lf 11275387012)) (node (lf 8929061901273685835922) (lf 945870276460675135) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846287716380) (lf 936857579513495600) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3178765)) (node (node (lf 1204243) (lf 131955623329844) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 8560117989505461846028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 9002857885863061717048) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 121506572181645) (lf 105013293449236) (lf 121506572181645) (lf 121506572181645)) (node (lf 581701) (lf 7231952420594004721684) (lf 581701) (lf 581701)) (node (lf 7852679219) (lf 936857581392625734) (lf 7852679219) (lf 7852679219)) (lf 16107462768)) (node (node (lf 7046766631) (lf 891817741525762098) (lf 7046766631) (lf 7046766631)) (node (lf 1522279352254488642) (lf 8560118003799113007142) (lf 1522279352254488642) (lf 1522279352254488642)) (lf 16846315739) (lf 100066832859176))) (node (node (node (lf 7453250302387237781643) (lf 783718697629237288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 127556167499880) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 1044956066809086000) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 1220629) (lf 1117024661869035584) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 8560199054298754662412) (lf 16980091067) (lf 16980091067)) (node (lf 7315742795) (lf 7748542339243313807416) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 1269911) (lf 909832139229970470) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 9002857866071852417044) (lf 15772377291) (lf 15772377291)) (node (lf 1675407238955417652) (lf 9002956974950468698186) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 981897979403911246)) (node (node (lf 12550758539) (lf 1004411580903374904) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 945847188461338662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105067245789) (lf 12885426228))))) (node (node (node (node (node (lf 548869) (lf 2031668) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 1044940129259290680) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 7674647268860702900266) (lf 121510330785941) (lf 121510330785941)) (lf 139104664395965)) (node (node (lf 1206973497100812292) (lf 9297942731852075089960) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93694038668630720082395158) (lf 666609713886167052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 13060808272824844976194) (lf 134148204101680) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3227941)) (node (node (lf 117108525670547) (lf 1135026967092887642) (lf 117108525670547) (lf 117108525670547)) (node (lf 1135012671898730652) (lf 8560226075896518934540) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250187) (lf 8117504242315940200504) (lf 16846250187) (lf 16846250187)) (lf 3260771)) (node (node (lf 1564823) (lf 1004423674323501094) (lf 1564823) (lf 1564823)) (node (lf 14832771275) (lf 9002893894868871446548) (lf 14832771275) (lf 14832771275)) (node (lf 136905641320661) (lf 1098989367538319434) (lf 136905641320661) (lf 136905641320661)) (lf 105562780467216))) (node (node (node (lf 106501) (lf 131954281152576) (lf 106501) (lf 106501)) (node (lf 855780147877691534) (lf 945863686705791044) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951430) (lf 891810587452260400) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056383)) (node (node (lf 1171471) (lf 864786790262145070) (lf 1171471) (lf 1171471)) (node (lf 1405158271937314856) (lf 7748380185467472363532) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 7852597349) (lf 882803390747803698) (lf 7852597349) (lf 7852597349)) (lf 3162419)) (node (node (lf 10537361555) (lf 1004411577950584844) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 8117315071340380995604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194319) (lf 9002893916859104002108) (lf 16175194319) (lf 16175194319)) (lf 3391859)) (node (node (lf 1368227) (lf 122607492284464) (lf 1368227) (lf 1368227)) (node (lf 12322920481182758551566) (lf 936830093601931284) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880279) (lf 1098999263142969436) (lf 16577880279) (lf 16577880279)) (lf 8855220860888101011472))) (node (node (node (lf 1630343) (lf 131956025983066) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 108864469827654) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 1098979471933243440) (lf 138003407790235) (lf 138003407790235)) (lf 17249050817)) (node (node (lf 44533509398541) (lf 116560715268148) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550600218) (lf 8117369110137863028748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 945853785531105330) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 85837127663781805736280084) (lf 1004406080929234964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 1044916484390125588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192074449) (lf 8560226106682844512324) (lf 132507192074449) (lf 132507192074449)) (lf 3506559)) (node (node (lf 127005875314855) (lf 127556167467056) (lf 127005875314855) (lf 127005875314855)) (node (lf 925777) (lf 1044926379994775590) (lf 925777) (lf 925777)) (lf 1121531563521933496) (lf 9298140877041540218896))) (node (node (node (lf 2885787659) (lf 954865386053386268) (lf 2885787659) (lf 2885787659)) (node (lf 3557187605) (lf 114362027966544) (lf 3557187605) (lf 3557187605)) (node (lf 14832853149) (lf 1044946171204288560) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 8855301946572114755638) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723839311931) (lf 7674728317161321299980) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835915945) (lf 8117450199120411656248) (lf 136904835915945) (lf 136904835915945)) (lf 3277139)) (node (node (lf 8117414157133615939724) (lf 105014500917286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 663621) (lf 8560117993903508357140) (lf 663621) (lf 663621)) (node (lf 16443662547) (lf 990900776921169990) (lf 16443662547) (lf 16443662547)) (lf 783718705078321192)) (node (node (lf 7046897705) (lf 1004418177570586674) (lf 7046897705) (lf 7046897705)) (node (lf 133605092925651) (lf 8560172046994641551398) (lf 133605092925651) (lf 133605092925651)) (lf 9298289549712696230074) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 14362787894) (lf 1106053) (lf 1106053)) (node (lf 1392780) (lf 1099000916973879352) (lf 1392780) (lf 1392780)) (node (lf 134705007206597) (lf 7453313361573549899818) (lf 134705007206597) (lf 134705007206597)) (lf 1139548161054572732)) (node (node (lf 86321394720907) (lf 1080956277062271016) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669491) (lf 7231790286609372577804) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 7674674294856513683506) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 116558232961156) (lf 860278797688422412) (lf 116558232961156) (lf 116558232961156)) (node (lf 516143) (lf 945832894810177548) (lf 516143) (lf 516143)) (node (lf 13429788193594314408036) (lf 8117513249515194957880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211625)) (node (node (lf 8191210140627507527822) (lf 122606687453222) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722061) (lf 8560181044298291658772) (lf 14832722061) (lf 14832722061)) (node (lf 136905641205973) (lf 9002956978249003581520) (lf 136905641205973) (lf 136905641205973)) (lf 16644177936))) (node (node (node (lf 565253) (lf 14362984526) (lf 565253) (lf 565253)) (node (lf 8781505959233624260750) (lf 1044942878508122180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 990889780730806320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958111)) (node (node (lf 9731956875) (lf 8855256906177794457646) (lf 9731956875) (lf 9731956875)) (node (lf 136902151184553) (lf 828739301008605196) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315693637) (lf 9002902918560800620594) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 12550627475) (lf 1044957718492545036) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 7674611227969055965204) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 8117477222917199183932) (lf 16040911055) (lf 16040911055)) (lf 3309941)) (node (node (lf 160535408967720) (lf 107764957872176) (lf 160535408967720) (lf 160535408967720)) (node (lf 131405532717255) (lf 8560280123490093989908) (lf 131405532717255) (lf 131405532717255)) (lf 16577650871) (lf 116557896646672))) (node (node (node (lf 13355901063) (lf 16913465468) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 1004418179181199434) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 1044938474622779440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1157563659344281792)) (node (node (lf 114908697059469) (lf 1080969471201902644) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399583387) (lf 6936804511016068513804) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257831) (lf 1044932977333436466) (lf 15638257831) (lf 15638257831)) (lf 3260741)) (node (node (lf 86322065875085) (lf 909808493555867668) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044231) (lf 7231925398996240449556) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507124957392) (lf 1044942872938086468) (lf 132507124957392) (lf 132507124957392)) (lf 11678277678)) (node (node (lf 8486322024707362447522) (lf 134153237332016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948559) (lf 9002812839971183280166) (lf 16174948559) (lf 16174948559)) (lf 8389615707) (lf 14228357148))) (node (node (node (lf 10403029131) (lf 9298023790048298139676) (lf 10403029131) (lf 10403029131)) (node (lf 3825639445) (lf 115455969345599) (lf 3825639445) (lf 3825639445)) (node (lf 1827035) (lf 990906273405468720) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 14161191059) (lf 9298023806540972556346) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977629) (lf 8117459182130410602508) (lf 35738221977629) (lf 35738221977629)) (node (lf 136905372803241) (lf 7453376419664914595896) (lf 136905372803241) (lf 136905372803241)) (lf 3391835)) (node (node (lf 188431) (lf 860288695038050342) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 7305757411287486660628) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 8117504252211544850506) (lf 16846315731) (lf 16846315731)) (lf 1080956280485314600)) (node (node (lf 15637881001) (lf 122607492759602) (lf 15637881001) (lf 15637881001)) (node (lf 133604958691475) (lf 9002920926362240368678) (lf 133604958691475) (lf 133604958691475)) (lf 70926889492573) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 1004417078730031164) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653364932) (lf 7674755355251759988778) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105595)) (node (node (lf 86321394720901) (lf 8855364989270316662824) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925158) (lf 7748299120674179547148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 9002839868166017318962) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 14429642899) (lf 122604942131212) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 1044912086612508684) (lf 1564847) (lf 1564847)) (node (lf 1639378441600868452) (lf 8560280143281303289912) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3260781)) (node (node (lf 270365) (lf 882810541734133802) (lf 270365) (lf 270365)) (node (lf 14832672909) (lf 7748542319452104507412) (lf 14832672909) (lf 14832672909)) (node (lf 1117027414004498644) (lf 1044949470007853136) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 9297861653864642740240))) (node (node (node (lf 10000375941) (lf 14631469146) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622097) (lf 1099000917779185732) (lf 35737416622097) (lf 35737416622097)) (node (lf 12765696388745191309338) (lf 882806686598234160) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2105473)) (node (node (lf 11745222795) (lf 1116998272381616174) (lf 11745222795) (lf 11745222795)) (node (lf 136351858475176) (lf 936825693676109836) (lf 136351858475176) (lf 136351858475176)) (node (lf 827461) (lf 909824988512075826) (lf 827461) (lf 827461)) (lf 3506491)) (node (node (lf 14698373275) (lf 860278798225293332) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 801722100888240148) (lf 1630403) (lf 1630403)) (node (lf 1974385) (lf 936852083834486844) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 1368103) (lf 111063492804656) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 9003056024455457079316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905775456441) (lf 954868683783012368))) (node (node (node (lf 92368641507460) (lf 864776894657495068) (lf 92368641507460) (lf 92368641507460)) (node (lf 1089973376620322978) (lf 122609103372362) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241869853) (lf 1044942872669356080) (lf 6241869853) (lf 6241869853)) (lf 3252619)) (node (node (lf 114909770817677) (lf 1080977167783411764) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001260044443) (lf 7674674273965792755724) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 7674692312553558081592) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 88521223348365) (lf 1004423673115541524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 801722104780570644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990771) (lf 7748569368537659473990) (lf 1990771) (lf 1990771)) (lf 1736899)) (node (node (lf 1384489) (lf 1004406082942500914) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 7453313359374526644262) (lf 131955422773392) (lf 131955422773392)) (lf 16980599019) (lf 138548935098396))) (node (node (node (lf 11476885643) (lf 1135023664799907868) (lf 11476885643) (lf 11476885643)) (node (lf 7852236853) (lf 120959097733212) (lf 7852236853) (lf 7852236853)) (node (lf 761889) (lf 990907372917112880) (lf 761889) (lf 761889)) (lf 3391773)) (node (node (lf 14161240211) (lf 1080980471687282752) (lf 14161240211) (lf 14161240211)) (node (lf 11658900734477227950108) (lf 7674755338759085572108) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1117024664621465768) (lf 891813888537444408) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375457)) (node (node (lf 1319055) (lf 1004410480183771174) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 8117414150532183326740) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 8117513259410799607882) (lf 2007157) (lf 2007157)) (lf 927843788759089210)) (node (node (lf 12550791339) (lf 882810542673657912) (lf 12550791339) (lf 12550791339)) (node (lf 133605361344659) (lf 936839989206581286) (lf 133605361344659) (lf 133605361344659)) (lf 68726792364093) (lf 131953073193006)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 909834889686761540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 936842188229836842) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105535)) (node (node (lf 1187981) (lf 1135024765116842024) (lf 1187981) (lf 1187981)) (node (lf 1515577) (lf 9002677717688710758412) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 9002857882564526833714) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 963870385950048390) (lf 1004403881369075724) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557171361) (lf 6789149498030877360148) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927727) (lf 1098979471933669432) (lf 7449927727) (lf 7449927727)) (lf 3457393)) (node (node (lf 10805813393) (lf 1004423674591936554) (lf 10805813393) (lf 10805813393)) (node (lf 120959836651660) (lf 9002920916466635718676) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130803) (lf 1044950569519480914) (lf 16712130803) (lf 16712130803)) (lf 8855193839290336739344))) (node (node (node (lf 4765048839) (lf 14631485530) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 1004417079401119814) (lf 62126769446953) (lf 62126769446953)) (node (lf 138003542139035) (lf 945857082320945200) (lf 138003542139035) (lf 138003542139035)) (lf 8657969217)) (node (node (lf 13892968591) (lf 864791188308672564) (lf 13892968591) (lf 13892968591)) (node (lf 32439015923739) (lf 76973062094860) (lf 32439015923739) (lf 32439015923739)) (node (lf 134155989721284) (lf 8560226096787239862322) (lf 134155989721284) (lf 134155989721284)) (lf 3375425)) (node (node (lf 33537050976269) (lf 860285395295158292) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 891794094777827348) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722499121) (lf 1044938474891575356) (lf 62129722499121) (lf 62129722499121)) (lf 3539325)) (node (node (lf 10847144912192706764806) (lf 115461539381296) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 663631) (lf 846767993437683750) (lf 663631) (lf 663631)) (lf 141303956185273) (lf 963883579619262480))) (node (node (node (lf 11275468934) (lf 1080949679992504348) (lf 11275468934) (lf 11275468934)) (node (lf 3825639475) (lf 945870283775557712) (lf 3825639475) (lf 3825639475)) (node (lf 14832853205) (lf 945864778902454320) (lf 14832853205) (lf 14832853205)) (lf 3244301)) (node (node (lf 3422724115) (lf 131955757547572) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 828739304498331660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584161833) (lf 7305793459875714990136) (lf 7584161833) (lf 7584161833)) (lf 3490127)) (node (node (lf 121508719730837) (lf 122605479493652) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047012421) (lf 7305739396888977145876) (lf 7047012421) (lf 7047012421)) (node (lf 7718199347) (lf 9002947965552190685254) (lf 7718199347) (lf 7718199347)) (lf 2031779)) (node (node (lf 31339370061863) (lf 1004411580500721714) (lf 31339370061863) (lf 31339370061863)) (node (lf 1522266157645053970) (lf 7674692302657953431590) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 16846315707) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 6715398561528040243240) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 1099005865245966440) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 120953527566384) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 1243022086335799314) (lf 1080981572138434638) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 139100906021021) (lf 909804097791148044) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 8117477220718175928376) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 1269903) (lf 1004413778718703654) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 7305793440084505690132) (lf 14698504331) (lf 14698504331)) (node (lf 1675403390463279156) (lf 8560280153176907939914) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 1080977171206242382)) (node (node (lf 15772115115) (lf 909832140437930040) (lf 15772115115) (lf 15772115115)) (node (lf 8929206032956583854226) (lf 9003001991155533185062) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139105067245757) (lf 1736756))))))
set_option maxRecDepth 524288 in
private def p25967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8438f469f8e421a7a2b0c73d0ac1039e39e80e68e171cf439d46ef8e7a1bba382c7430e091bb63a186ec8dbb1d0c36e46b18e861ac2384c71d0e591abe38e86ae8db31ccc36c46bb8e661aea352c7330d49197e399865e8d471ce435146818e6e1a02328c7370ca11b8e39b86e28c2b1d1430a47078e8e1852382c7410c2915863938560890f1c1c24347038e0a121a340c703090d19fe38584868cdb1c2424341718cfe05c232dc68102e1039e33680e6801b196c00646518ca2003233bc19708f21be439e86770242051c39d85d10bf21bdc3a186b104d60b12747c3831d1b0ea41d042c386160b0a162c30b05890b1e18582c686eb0cc41ba437186620dc21f1c33307c50d1619a83449cd3069c7344e71835239c2732c3131cc939ae19d8e6a9c6b066c71a4e3b834638ea712c5731c4937961968de49d1712c46fc4dff808e37fa6f1c1ab1bc5384e1858e129c3311bc70c410d862e0432114c317045108be18b822e877711cc1dd444988de11221c1c339070536d60d58db4876b11cc1da43b388e60eca1dcc47307710a5e18a829685370c5414d429d862a0a721fcc33b07f10b7e18982de85b30c4c16c41d3834e074a0e7c1a7039d07560d381d484ab06ac12a425983560962200c33b08010fee19d83fa839b069c0e64357866e0d5a217c471085d10b6238842c885711c42154295862a0a5214cc315053109760d5825c84af06ac12b425b8356096a103c1a9040d0d6619b835886ab0cdc1aa4351866e0d421a9c33706a50ffe19d83fe884f11c4213442988e210a2193c311064d0c96188832488a311bc228444d88de1132225c46f0895113e237844e9d070cdc7414e678676399a6efc4711bbd05ae0d5816a9bdb0c546f64e898972164a115c1cd03a6134c1154057844e02ec05980568cfb19f40b84735892a164a356c7350d591cbe397857e9d0f14a42a6416182560582397c6d10e5d3a1633a872e9d07014426c8358816f02ec05b802087fb0cec1fe4e81862e02cc0864e7f8242051a73ec0af031d19ee364867a868b00d41a24e7b899e13d273cc5250a46128a73bc0450066015a73ac6190c4218221fec57307f939ce322860a87fb03e41fe4e718672142c25142db86260b6a737c04500ad39b640987e9054620a2735c0ef07fd39a602281d29ccf11bc23883f889af135c2698634916f08ec45b4e658bb60b6a708c6451c21398e19d83fc9cc30cdc26683549cbf069c26781ce843f02a410f42dd86260b7272ec12b02cd396e0cf809b01b508b618b822c9cb30c440d083249caf08a472ac5310a5a128a729cdb3100d394631086170b91393e0148e4a9c9b16542b384189c9712bc19f46d18dea1b42724c0e1005609e46f08e479bb6040233ac6f50ce9391624984950bcd390e245848d0bcd36de26c8db69c83191c3064e3f879a066c05486678df61c8433380ca9c7b1474187823b0152087271dc0b301b538e632383289c6f18ec18d4e358c7a0f3423c4e3383460ca2718c6970d0538be70f86430c6938b619b847308e20d62715c5b70b7e18d2714c06b03e91a9e39b86a68f4708d411f87a29c4f12d42588d529c4b03e4200469d8e861a72711c6f91c431cf433b4e1f8bae17542514e1d8a0614d20e8c1a703a136de0d38db686570c4432582ab0655386e188832a876f11cc05f83b69c3317741f5844c9c2f11e436286fd8dfe1bf270ac64b0baa1614181860a9c27174c09282c49c23148c31a4e0f88de0c4c2f2863482d715cc07c825882d305a40b9816a9c1b12ac0d94e0b80ee126424b8493040e04bc0104e0981aa016a2e5c5290aa1171e2e586190b8d381e32286089c0b37bc3434e038276042a38ac5f10a29195e32b87150a2138060f281b09bff123c24483549bfb14ec2884dfb8be216026fcc027036937de29c8df589fa14426f9c4ff0a2137c63668def8e661c5232cc6590e5a16026f6c5af023a0a626f5c141011537a600b801100b11b5e36b87370d05379e06a80589bcb12cc016833e9bc715c42f2825a9bc312d413c81b49bbf16bc08e842a9bbb040c6edc6890ce71c743394dd98dae1cdc32e4dd78b6616e431a4dd5828202326e9c3cf0a2f149c2a8411382ee05d4116862905350436294822c80c3044c009810c80bf0184007805e8a27145c23e85128aab372c085454f8a9e186c2aa4dd189fa14526e7c38d1539373625185350aca18d26e5c0eb01d2063a1dbc533076d372618b822a8c2311cc29983ba8c1f183c30b86109a7f06ac69f46e5800e000c3724dc788e60eda36ac7370dad194e32986d48d2f1cdc34b4dc389fe370a6e2c0030e1f13fc0fa46e78cb21b9a32ac6550e1d1b9627e83728d531b6439986e48d231a4439c86a89b871c4c28a4227862e089a34cc6910e721a62347c7370d1d370619a83449b7f1bec6dec7210ccd36ee08b811b0041046608c811500410ca618883289b7302a411b80ca9b6f01440e9431d86120c726dac0ed04b1166e0298055004116562cd848d0b2936ce41482a1102534fe076856904b1327e1b68d2498a334fc64f8c509b6336c4136825f1935327e138825f193d34fe1368d3e98a3314469fc27704ca325a628cc8904d23372627cc510a7e14e46274c5198a2150469f4db1991e099466b4daf809201340c747a98472090c3d44dad806e04426d5c19d0635) (q (ReplayFast.packedGroup 6 0x1a1432a86871bde12ac29d8dda931b263429d81af0d0e1a146f786551bb7144424084e0930b00ac0808ddb036525e62af80e507c125d64b788bf03ae061c18a862d0622394c7a48f4b1e9a139c4c28975096e0d740d989790d16011c1ab867508563cfc49b8033081a3d3e077810e9e7f3cfc08049859e7a0c541888e530c4e06042c6840f081226142268803900611544044f4d83e222fa7a5c023005e00ac4ba89371da712f47694f49862a0c444b78e531e83187c31685c4930322fc0eb8313062a095c7738569126e264413c802b096a06cc34487091e8122fe1898315117e25ac12b816b1dce15a44c089371c922642799c1b51e6315fc797c7090d1122fe18a83111e660c547978311117e222418b8f309e8f00ec6e04f319e622292797c31506220ac47974f45897a0d127a1c55d0afd3d06189831504ae155c2b4857f13213cfe189831501ba037c12a896a9e5f3cbc1888f3b12dd3cf625d83449e771f6c15187fc9e730c5418882b09e6f187c18a862d06220ac42e14f2f9e5e25ac18a83111e67097c7994f358b1a0c1a799c2b112dd3cc611889669e5f0c4c18a82571dce15a449b827913213cb618a83171e5701140e6474587a61d12794c49506aa3ca2114c1a9034e08a23dfc3c9077e1efa794c3f5085d17ee32484ef0a9915b62b8856c8ba317442fd4f2796c609e46864437804202dc21b4f25805606b20e2cdc9045a07ec0e284a28a4302b42904f238dce121a790c6190c5215323a3c4550b9e18e40cb8ebd05ea1d1a78fc09d033e059a78ec1370bca113278dc6430b1a1712058c0af0162008278cc1210ba20b1278bc5ad05393c5618083289e27068c788c2af1e2119fe346867e9e23192c70d4f0f81ee00823ebc4550fad03de07b80f3031d3c3601a805c9e170f942134f098022005c02e4f0788b20dd2782c1eb09e93c0e189812b031d3c06096837d089d3bfe23580a1024e008277ec533017e0ee277dcee718a1388e0ce8e229d53174c75447c387920efc3e14ef9860a02941094e658256399227cc5690b2d13de27b848909f136fe6df80c89def0f942154ef39de604c412a4edd8a663b7277ac227030a0a72779c16b1de6095a6f1c25b1bc615cc2264ef38ae21132778c03300b13bbe08a82949cbb029417d8e5c9ddb15140db84dd03e1049e093810702c53bae1248e129dd309241624ee781da0952772c11d08591d1e3a385f8839308b40e181c9056d3b8e05b822c86ff0dfc1f2862108993b8619d833908953b7605f822c86ff0f94225842b06fe36ea370c03300b21af600c810a8cb7196c37046b78552386c30c861b1db919de22d8676886f07e46e442c7858e10dc35e86b69dbf01fc1074edb838208a411386291db53b760e0822d1db7061414d4ed989b201441ab4eb785f23ada6dcc0bf1b713b5e019870700413b5626a83569d3b176474e4ed3882a3702700c19d1c013aee076810e9d6f3aec0fb832902e605dc75b4129824e04a42cd4eb582423ad2768c1270252008275ac2ed1d6938e604f82128cd7068c71c44df89be19aa0b2c127020e0592767c6190c421832766c6650e353b2e2d386348a4314841d3456d8ada18d210ec52104393b2632a86849d8f186c1164eb982563ae2762c04700b13b0e37b869d1c7a07cc1084ec18ca21a0c0da4ebf8ac6165a185c1931d7a0bb41854ebd88b618e423c4ebb83ee185c30d82dd02fe3ab271fc23b1c7d3ae60fb8eb79d5a188c16e4eb58ba20b1a759c45102d60b6a39dc4bd1b810286050810902c51c161b783a68b3b046414d451f8bca114204cc09901220082185c5d102420c2c22d8639032e1bdc37c86b11c421c2c16382c5028e05242fd85f90e76019c27f855d01be144438986970d4e1a040fa824d0b3a147c3824eb1879a090c7004dfb8a3637ea39fc51d04721cfa757c0b31d5b07dc6e4473f9c961b1c2a1467b8cf61cfa755c1250ba60b1a754c125086d3a9e103820e9d4b02cc72d4ea3808a0742750c4cf03a13a7e26683b29d3b0ddc2274e9b89623a2c74cce050a2938460cb8e109d2f0ddc1db4e9586ee3a4e09b85e5089d3a4604f80da9caf065c23c4e4b832a38de31f831c9c5302cc6e44e238c820c72708ce351c460522700c6411c2e0c726fdc0ab074d378638e85448e4b027c1d046c78d8e1c926eac0b303ee14a46e44db98a6637226d5c4cf1cd11e8e25d84cd09e919ae065866b0a8910d62e784348e8f1c2c37c46678cce38d2383c0410086063a336c00d0cd905c60b887068cd719ac39247458a4e0ee23a1c0ab01951c0629482288d731ae4380474181f215cc12d473d801e0064088473b8bf212b42fd422b834e08aa39cc3171cad1cde0128dd48e6712b46fd4715895a1c52187c5d71c21087e187821e8e5b09043d14309861238da393c32d1c951c862808e288e3f19342a8411382f2044a37fc02b1bc11bd62558e00843b0c3c10e46f1833236e21b9c33106e50a261868288850f0c341434221861e0882364c3091b550c6e184831a867f0cb419f43e186660f821a3c32f068d0f7619983dc87bf0ccc1ef465b8d92196a363c6c90d8d1ae636486b88cd71b2433541718dfe05c233cc6ff0cf11b7e37f86de8d7b1bfc37846698dfe19a2346c6bd0d19199635e8664801b1bd400646f38dea1bca331c6f50cc51ba637a86e88e3b) (ReplayFast.packedGroup 6 0x11c42378a7e9503159c7334a7f81de0fea53ec33b1c4929de13c81b29223249c741891094e311c4239835f124e29ae023835290ef21dc22a8874940f13f42578a068faf069c0f847d38fae1f4a533c4090689298632485c894bf00fc0de4a55890a0f8a529c06909fa3d62330c6730cc129366ee8e8a8a9718a42a54a459d9206c2071c069010d019619980e300ca1942506c2c904b527c603484fd06e527ae14581d293a7391c7454693837a0914352869292b312dc01781b0929307640d8493f8d161b4401784b7067d1a46320847885671a444d982b3117e274c49f827913e10ace45f84b7005e0cfc369868d12b20acc49f4691936627644a4826700561a440da84b114611a464ec894901be099c23dc02b1c8d06ee4f58683036611fc23d824d0d2206ea4f5c68f0d4e28324e9c26904ce25824acc26713a5250e0728a44856712dc0178007062a0c440da81b104be075c0ee8943056616f44ac49d3896e00bc003831506220cfc369868d036a06c413781d703ba274c15985bd13d5291e3038306948b157c1f148bf896e00bc45f81b4947313fc28a4a358e121c5a513c0311bcd28360dd8483049927b634781bc9367091c4d984b7096a28d24d9c9b3125227b40178f35000e283413c8de50da61b3c3468709036615fc0ec855b137d28360178007067e1b4c34689dd036207644e749199232001a503c33f13f737c428849ed927600bc00381d913cb22fc0d849dd86260c544b749b392523cd41238007144e252401589dd136627840d981d9135d27862ad80e10d061b8c1f049dd84f228d24d9c247146924a618983151dcd24660ec81db1351244e0d988bf9ea21a2a32bc4ff0e29001e45f8f73000d165e034843306e9001e0038929117e3d844ee859706be27622cbc919000e26944898597125212ac1c281b113da2784343853b09fa195a48cc597000e00bc01389d9072624622cbc007117e3d842cb8f7313b9266e0d789319c0a14422cbc92906c622fc0038f7313c9001e49484ab000e165c498803907260e341cb899b065e130c48981b10d061a1c6f789b306c6293453084fd1ba21a042f8855f14d6297c25e84091b8126ce494899b0b2e24c41c98a069337165c498838d0726001c49484ab117e3d845238a3d147214e427e85110e361a344fd4931800e24a425588bf1ec224c448981b1141a1a1c4d98def12e613fc27e899b1ed228e2489c913117d28361b2892892bb022c22c8dd0926324c445f8f61148e165c00389290956272c0f281b10d16198c1b18a67070a0e4452a8a7700d2021c04580c102823e544ae4597800e24a425588bf0b2e27ee0d8891383ae3cb22cbc929095622fc7b086871bde165c1af8f75136627ec12f8a4712e63dac7b745978d0e37bc52289ae800f165c45f8929004e00bc2558f611e5a075c0d78007122a26cc4d7839306c626ea2cbc02f04be09a472f88bf0c3e0c543168317008a3dd40ea89f71f0628342448495082a17242cb4007804e00bc49486871bde291400389131261291649484ab146237f427f84fd1f01001e313818107260e341cb844f148a24a445f8f61062a0c5c02281d5092a001c27e8a3906c62932522c8bf12523d845238a0786c6299a003c6871bde1a0c45f89291eda00ac00384ab0d0215742af8dfd12ba2a04538840d1cd524a672f8a7d125212c450388bf1e5a075c0d786871bde14542f48315062e01140ea84c11ec2291419786830d0212542448f750c3e18b47b989eb0aba29fc2e48592940f397c45f8f75140e097c7bf49a19d0a06c2494c4ff09fa26847b48a52922725cc27f84fd12263da44944f95808a3bc27c9c23b0a213e4611d82430fdd397e45f8315062e07b472f4f839ee63e0c4a1826713a53e0e1378f829f1f15442784f7d89fa3df27c6c5f11ba13e2e2f88f5c9f130c447294f878bee3d727c2c49b040d3e0e12f8f73127d3e064cb8f69143d3dfe7b989ea9efb14dc2884f7b8caa138279dc0d51de122ce121823b1165222679d88889ef3170c4034f778936164a7bac1e91e593dbe7b784ff1ed2266a7b9c313062a0c5c12b8255092a00640ea4a3586260c5451a896f13b13dc603380869edf3d841af8a389edb0c5418b84c1008a07527b5c4fd005e3d840da86871bde14441af853b13653da618983171ecf142c03d820684d7129c1358f429ecb1ba43454f638c4e0604204840f08993d8618a83171ebf136402881d49ebb12c40da8f5b9c0a37427acc6830d161a1c36a86631bde0dcc04383c50a213d5e0348f4c9eab011c1ab406b80d614041ba4f5380d2022a7a8c6d1067d379e0238de69e9b1a2c331808a9e9719643444f3586260c54769c0f90ae60972742c65f010d26462ae80df1301262633a810093030404742857e92fb233c11b88aa92e712946fe496f8ad2095a4b5c2e51195259e766808a92cb019c045493782ba0182487c01d021d22fe45f81d7130225ac4b3826704be0994134893712de25cc4c88ed30b7a2624255897d02b6243c01381b112ca197e32f868692fb0c4c1888f3500c1259618983170276056c487808b00c6019c034896512fa142c1034ed3930225ac4b3825f1e9625ba4bac03b1da5259e4ba88bf03de259a7a5c31506220ad27a4c4bb1b8126360ae8dac90af215c42a82e710c1259e4c484ab117e075c4c689669e7f))) (q (q (ReplayFast.packedGroup 6 0x3d844da85410c3a0ef426e862f0aa625ec28086ab092611bc0f28dad0ca225444888a7f1eda37f47d78a43147610cc45088e1038e07a469f8fab04be3eca6d6cf6112f618741de84dd0c5e154c4da80450d561254319818d1502099c1378fb31f560a2c0f48257059208aa540c54108e60efc46b45018d56125c72f8a811ec21402540c47108de156c2ae8faf1c4a3eca280c97b1cbe129c35584950926130426e8e2d1ef219444a88dad122225745408dfd1f5e28ec19986810a023eb44ce4f799cbe09e401584a7136a079479881b29c5b129c3948e2d04f215fa716c72912f6129c355849509ba25442bf8a8184d209c47d98fab051636d24f5c273100d1aae3558fb315023eac716897b09ba3de44f5827112a2397c7de836b14393de63558fb3150238b430e862b09ba3eec50e8fb512a23de47dec61d0c5612f420a85c909f13eee3558fb315023eac0f384ab122700bc4894fb58d563ecc7648faf15023eac01581e7095606cc34586751cef038408046ab9c5a25ec022862f031a062431582470d563eac14c81d303aa075c6e484ab04be39dc72f8fb51f73037c4c24fb58956075c26084dd12a229fc7d7855f1f5b3dcc51d8331035e1a0c34084fd149139de30e862b09ba15dc7bc46ab9c5a25ec7d486ab12f607a4022847108de12ac133802b136a07940d986830d4e39dc2ab855f1f5e1004009805c9f3b0efc44b4dad83ca26d2355c97b09ba3e0c4a844c189ba130426284c31c5a25ec35589511b5a3ecc7da8f831f5536b626e84c1098a130c71686ab12a22a047d58fad1b5a397c20a8f9c8d57131426186ab098225ec4f5c26704de3ecc4f58faa9f6b097c3554fb388e211cc7da4dad8d56130c26284dd0ca22544488825f04da277c6d68a149f5b09c43554e7784f60a2c4ef80df04991aae26184c50d563eb472f4a819ec225ec4f5c1e9008a27aa355c4c3098a1aac7d78a8108123e72355cf9d1f66130c2628483098213747b0897b1f5207a402289eb04f6277c072824d0d5619d47db865112a2244420a8e77013a01827dbc02b02013e761b58f9c9f6b277c741896c9f6718ac26e861d0b923ec623888429f5f11c423989831d0629027d6c5770c3a18ac26e85c1100d3eae238847313fa3a0c4b8491188e211cc4884fa983d239a26d6c0ed02b636b27d3cfa704be09b44eb4fa793ea09944ea4a7f881a29fa497c92f12493e8e0228f0c9dbf0a2c12b4dfd88de11cc03983829bcf057c0304a5789fa1a02512ca57086629ca32dc65b10f524061df890093f724f451249b9880a2a024d6c5f10af1044600e81109213156c2bf465b88ae2432328c6511ee63b7a328c78b1212194401389ad0dea1a2c331865b14ae01a404380c714d20e441b58a328cb71e2c25580270dea1a1432a81e50a7637f432d84e0935b242432880270f1612ac4dc89cd09fa37f46f389ad02be3db44e889fb00c137f627e8069080e3e8c20884131f4d379e0bd861d05c20ca401384ab03623a2c0eb81e703ba09944d589691bce269a514c0ed02151bd601386f493f7242432884110f1612942038a29149e26e451083330a7627ec7274a2992121944208878b080e0cc41b584a514523e744d8855b1bfa1a043894fa786621a0c34586d1067e28a451b8f9d1f4b156c3404fa388de1a2c34386631bde022c28a813b0bd211b27cfc4ab03613db60af846f08263db249ec35f06d23d8451f4407880e29fa328c909127a19444a5835f0f1519461c8878b06c6254a1edc65107b61a027cdc53707ad242648489518f160d9449ecf611299242649e89511f363e7c3c5861d0c5617047ba890908660d947d0cf6114813e7e3c5836512ff3d8451d465b88e211cc26284c312fe3a0c51d43a78cb60e9a7cec47108e6131426189771d0628727cdc951127a1e2c30e84710c5611cc2e08f99144224242198a2906ca257450e849506a12426238846f12113e661b5878a9f0700cc0f48e6a9cbf11c423989931d06292a4aec47108de397a4a8c78b1ec20d94521493d92ba1e2c49e8f83097a3d1a49eca8112ae25444aa895f094a13f42cb86d50e2624f24aecf9912ae25444ae895e9bf312ac6fc49438866250a4aec0690f16129427e8f9b12aa10244a58029067e1b2c36986cd0daa19946f7895d06e93e6e27e878b0b2e1b5438984fd094a24f66fe893c9f3310547c14f978ad23e56076825a92bb01a44ae4f8380fe0e7a7c0c28b1a7d28362b48a0c9c5b011c716437189fa10cc1b84f7f88122a0232cc6590d9d3dd62058a7e9ee711bc2398f6f80f6142c1c14f6d8c0e11b27b5c56904b53d86238847314d53d6641683c110713d462378802939311bc4e44ec988e211bc53e4db388e211bc239835106a6124c00b838294e300bc4f247d38fa6115c22d884a939320dc22b87ce91ff386c6d9478b88e21e2c30e821d8c56172442140ad815a08723dfc47308e21efa40dc3c708e211cc1df88fe8f1711c4317861d0f161534420478b88e229c43f28473105e18bc30e83c10c7a27241208235047e1e2c3f988231c663abc40d4de19bc21b0a538c62f0c3a15344e4847108e620bc317818d0c3a05ec42083c10c7a07a411687f30472208c19482f910370c0440082e10606206c3e88677108924be538892e9cd7011402e4e67842e06f272fc0ef0801379e14582b094ff) (ReplayFast.packedGroup 6 0xc0c17c8f15066a1fda787c3350f0d25f6076903c91fb03b4052903c917b03e41ff47ad806201623d0c7ad0f4122de4be82430476229a3d6c7b104721eb21d8c0a50761228610b88a087630cd43e482a90762149c4218f0f05f20c0c3fbc7d5100e207442787c31ff91f2619a878f0f7720a411b87f88f531eec3d488fd046e22f23d4c7a9116d1eee3dd87c88f0f21343fc823b0f1d1e0e3fb8f910f0e08e43c147f7904e1e3411b87f6a0eb117c200841c8f771ea43dd4f0f8c360834194807120e90ec64218f0f0552025405183b120eb18a40b98175063e10ac106816b20e93c3e4218335034a025405183b18c520cec26486310c5e418427884911b76409c215834b07623c3a82bc2f904a939f627e899a8673009c81643359cfa027c82b8339066a42361ea839aa0af027c33d906500aa151c27590571085406e14f8fe11ca539f630d809f109638cc0d182f9041e39f482183bd109a186c71982f90cd63c5480d508b975e099c664501b900e1f54427901b103942260fe807c9cfb18c4317906f210a39f27fcc1331ff1421e14c81e90539421603b906ea10714fc6d1508184ca330a83fcc9b04d234e283ec06101f541ee69b853b1a6941e62b48258a0ef09a45ab50758c46082416d906ea0e7085c52f507187d210aa3e6c19d032e1f32837c505040d41b67728842a0d712ec81c506989a20d42425c84d105208e43fc4815902a207c775884aa04f0cec813486985c60bbc1788868a0cf083c10982fb040d40c62b49030a0cb06a4107506384220b6c10350618c62188c317861b1f9640e4245853480df01bc036818ea0bf03d41658254a0bb012c1aa505b883210842b38592a0b3105c077810aa06340c420e50578a4a149c7eb86291cf23ca421680b102ea036a82ac17f05bd414e22f8448a08705d4821504d826e4132828cea30539413e021811ea09b117c70c4fc988c63f2277ac1a9034e06ac77a504b80b200d41cd5049899213ca823c01b06a9411624a849b0a69049e04e846b01b63f3c0938163006602c2821c18501b541061f3842aa07f067c05a809d07a2036a81ec037021540ee2358168a07313242784e5f8a5e397a7e4c3eb1f9140de32e808aa06b0f9c819c42b084e046c1aa433b86760cdc213503183560cec2b984a28d6f0aa435b81138382044a817c03100b940b625881b0a05715cc20e50298352069c7ed50279b7610b2812c465089d19ee1ea854e828f173c09185f90cf6051a5fac1e503b22fd2811c11d053940860f28d98a03f011c1da501d833e1d6a731c44f089204c47314e178c82385c364501b8c7a19da80cc02f067d405e6e5811ea02b0b4c0c7501381ea063a808c6290e43186c2e44699842e297c34c8720a01f04dc09783fea01b047414d500b805e06ca804c035136927b64f68682a00f3f347f7c01900b1371627f85110e261c6c34b868d1b8a06c252fc4c714bd1bbe07a8fee8613065417983088d831bbc3605005804e05b47b85003804e02240b6c65f0361053636b83748297052c0b6814ca00300ac0d84fff84f222fa7fec6390ced3fee1aa80bb044d3f567f880511fa93fe6097859a809b01340e94ff78972171427b4ff5808610ba7f9c4650c113fc602881d091e70efc4794fef8596096a7f6c53b1a913fae7f585410a7e2ed27f5cba70a762e927f4c04500860a727f3c2c905393f9630d86290b8906f634c81bc9fc718a430d85c09fc3068c70d4fdf81ee1002046c66301c50226046800301113f760238e609fb702cc1134fd9844a14d27ebc04706a93f562998fbc875b0eb47de4fd382063826005808a949b00c40228e08933712c44cd49d3804e29324c8c02713a509ce1398990886f08a421b41c59caa07120e4c0bb039126b625689ac9e7f079479f473f8c7e1cfa33bc2eb0ced3eae07a8faa9b7f066c6df4a8188ae2a027e8c02703613c66014833e9bef12946fb4eb985f63ae2050c46b01413ac60cd8eb094cf12f45334f0185da3c6275ec4671e013a760cb8ebc9c9f119474e432d865a393a364c6410d911d1605a874493171aac4c54fcf82e605fc06d470f80ce1c3a7e6c033021d3b962d78ee49f97132426586349e2b068478a4fc9825a11327e3c03500b13f1631486230aea39e21f8c5dd07e13f0e0be817502c50fc609683f108ce1132794c019022e3ca27e0c50307051f061e483c7077e1f027dfc1ef00bd3ef626883549f77012c0c74fb5898a06f27d9cfb304ce09e46614fb3975209a45a94faf9f5e09a41338b929f5f2d4413c8cae9f5b3eb4668827916a93eb61348267176d3eae0c181811f0315b412d475b88e602d40c747598eb21d6c25140cb8d8a19a40654f79974609e46ca466b860619aa72fc52b094536fe11d80a9079a36fc71a4e3193e213f41d18f9b0a2138b630d86230c11389632185c09bfb0f4405a8ddd83463a426d6c3d50aa12a060918a7f832e05224d1ca5b1ee6268a52ac567080126d6022805892f715a42c94911805637740d948df886629542cb48a18dfe38c439046ab86ca14067b08501147e137435580c101aa24444da86f50d16198c32880250e6e038c521838714751aae7b08501147e11cc1eb862f0c3a13742a645019ec21aac50a89b50a8218741de84dd0c5e154c4bd85011142254413a8a80914311c446f826504da3ecc7c08faa8d57)) (q (ReplayFast.packedGroup 6 0x261c1198231046a06e44738dad0f69261e18b83131ece287c5188957124613f44d789870476265e25889310671261e4ab8923062e0c4c7b38a1f1462023619c8027011a1a2a4abc9af000e07641048a11136627641328a31096206bc3438def062e0c4c7b38a1f09fa266c28a853f0bee288c1ca8a2a927b0074008810a8f7f001c10b89968d9b372c7e6432d8f7e0cb43668a2d08e60e4c531892d813e1f0240dc47108e60d423dfc6cd145a0cb41c987198c5e18742a846cd896e00bc1968473127a0e2406a83d714a214dc4e28a7909fa144438d868d036225240eb8a4d130d0cb64968719145a12dc01389e52226075c36680c110361efc27984b914f229ec19688bf0da609e4134866512ae27a4044803301da380a3dfc9e50f7e444a40dc0c1125a14dc53c832d140e1b4c52886651ee63dc44cf46cd88e6206c36683d6903724f451646cd8a6e28b44968a79073e0cb47b986cd133e37bc6f9471993ca075c01a871910362f1c4e2805b03b201144c3481b93ca444c25d81d709e61efe26789c503b2261a38cc92d004e3dcc1c2899f14f2298c03384b1103614dc6f987190cc6021c06087be90370e1440d8a6293cb24b44f28a2d1486294453c83390d0e37bc7b9899f09fe12c41c2851114c614fc4e24a43948624b401381b10d161a1c3318def00d211cc04380c10f7e298c1eb8f7d14f144560f68fa293cb24b401384b713c9290e2588a78927b11cc531893d06b61e2c7ee8a42a2271e2c0f289c4a22318bc30e854ca21f1634712510d8ab60f8a885c13101f506f60de81f493db27b40d85109888a10fc20c51078c9a1532882ce65017e0142881c5a3084d44062c78587094543f618b85310c690d462668350826b04d487e4073806201ca87fc1a30649391e792802b01be391a28fc30706ee147a87ec1310041414e1be9052a1f7186c2939049207207bc2e250f9899a3d5287bc3771b8d294e5298e8a8a3f04dc28f50f58bba178425150f38a4e371a878c4b50bea09dc74e50ef816a0ee2876c68d067143ae81c84f1099a0ee2874c0b51cb504460088110a1cf132c2d384a2a1cb19142a850e3806a3b12870c0331d89437e01c8dc0a1bb067c06d497d82b625f286dc68d0dfd01ce039802080df01bc06987aca1b301c4010406d80da01cc6e3424d8abe0932323c647064d435e27e8374929312dc4a450d588b60bcc75850d38c7a11e270bc19d1c2d43462c2858b1cbd433e18a85a50c69431e1e980b3021a014602890c6a19b13a427184a2a197168c2e14daf9b5e0752864c27904d22d3a863c4d906a943167d683651f5d41762d5842c9e6712d4799456b8ade15ac31a4e619cc2133482e8051021915962b285630c69430e0f58e7aa183041c08480b68b9719242e550bf8b42167c25150bd8b4617026ecc0e31bb227c285dc64b1fc142ae3118647215542963218608978f0f541ce48938b0a3892442c5a308591eee1fb84508f331e64442879f046e224a3d2c7bb0f4922de85281e7178d220e26a86348f433f2c278479d916e1e823ccc79d048608e43cc479d910608ec3ce50699db208b42999068a17308a401080b7008a08b25eec1d903c62f72117c1a7045d29562108a550831411e24c9046a16f125482e50b580b6010402383b8a14b429462150b386ae012c6e350b18c46185c2a650af814a05a25dfc1b9177d42b66278c4aa157429c2a650a98c46185c2a850a789d2138c70f504189ca13ac70f41058d561e2a07fc105000a03fa806c4cd09e53fc627e89729a13338c1b58d089fb314147ec4fc98b4e4102794c5a71e513b862ee8fc89d7b16bc8064e6589b23fc226fc5e11d790bfe17f8e6487b70ccc1ed437f9dc20dfa1e5c3cb09bd3fd60238ff4978f076c5e34fd589a63f52852c1dd1779428e009801900b9428626484bb09e5427e06a82129ab7356c6a083651a8d356e1b5835d1ab5424e5fa9092a13b005400d805ca137011c7de509986ba0dac1b38d5aa12f06bc7978582875f13441d78fd69e1f0114787509582fa1132042c1410206002c042509398e207745e241cf89a6073a3ecc7e70fbe08e43ec4fd989a63f622bdc4850af5150e71b86c70a8519b601f866ca12312d46435085895636a27c8c4ab096212dc6a74f0f89a60742759c55d0b013a762ad85808fdf08d43f74e1d917e315a6f0c3af1c3922f62b988bc991300ac7ae4c61895e389a540ca8118c20d7462b4a8186ca0dac62948f78c7e378472543fb81ee0fea479c62909a240cc834486f878e23ca3e4c42d1085150e31f85428f870ddc1da409183f2024410746b9813e0e6a33bce9d0d723ad2230c6310c5e1414103908500ea063a1d8c4610c110cd619a861b1e2a1f2219ac67707620cd41078de920dd19de33b82fd10dd19de3e4884f0c723c3c29383b1066a201c3e187d50cee207640e82f9042522ee01f81be91673d9c107486f8762084a424c2e905d621ba419d02710851f1613a8ba88f7722cc47b823711751e963db87c504721e9236ecb5b04ce32221d8c3b100fe0cd4311878f0f0e1fe43dd85270fee20cc36e8f91109d1b7630d8f150faa201c311863905ea19dc74e881d0dee1be417c86dd1c420c9c194852115020aa40b9836f1d662122847c1f1006226d27c8c3030a9e0e5472047f7877a153a1d8cf0f0a4e186c1d887c9064e) (ReplayFast.packedGroup 6 0xc1c22086011d1d107e2228139060a390a19bc469083d0aae76e8fbd04590a4e33283171ec20cdc70a81a7220a014476c84d91faa36dc6dc87f9023a017c21587cf14560a4c0d182ab1d5e1d02149c317052619ac155429385261d023e7ce151db236dc08e87f90856014402f8047205e017401a90a30cca36e47ea84d9220a390406d819f1b8e3a5c1d087cf08da12fc7e48e709c9b18d42208aaa9c830f44028432b83460caa70ac665008e3b747de822d0166017a701c30704251996332805e955715ac1ff476f9ece0e7a0b0c2fb02c11d563fc829a8ccb19946fe8665008e017481783550926084c17c87548ccb19943b747f989aa16bc7aa476f8fd21dbc3328e650572294a099c13321111dbe33284f71fba1f6c1e985510c9a1fa441482310ff119963b7866507a23f72332c76f01aa199455583110c96380c1074aab8cca2aac3ec4e039e12239c555876f01b2011c1d68f610c6a1cb419487d891cf13542d18f548e5b142416882068ccb39940238e030cca1cb43b780d501a203640238f61075229ac1aa849300ba3c241c18387213e083c3aa8f69059e239c78e4e0380460172332ce650ede228c33287a69147011c786466581aa228c03480c1010e199436984b71e312aae1ea876e94ff12141ee48a383b2079455548958882107a3b7cf61008e22543b783110c96068c02e902f065200d47e790430eb63f7453f8a6b06aa3ef42e087b90912125431a85ff1c06166244ac6490aa21f6e293909a8edf011c3b780d300ba00cc01a8895201a122c25c8755041e084c16487db078e0d9c4cf88048fb73ecc3fe87db047e201244ac0471cca017401a88950fb20d9c3d3476f9cca027c06d80b51fba036c05a876f112921f643e888a912b424c3ec476f877e21bc1e388b904623e723b3c76f0ece08e43b6487d911e08e443e437f88be0dfa443c887114608e444a4e118ace1662701c40507410a4e14990149ba7185c2ba482789163dda102c2050a5a38a2408c8271021371608b87b89b7f159c1ff4dad8b4641c26d4c5850b16128a627c3011cb12fb617c8f9691df23bc2a08fec91df351c29f8d4e85d720ac1758816904f2014150882685eb0bd44774bdd989e41ea5dfc117085529fe26a85a306b129ee0d48047066e00c486c41f5842e13fc7da800903e926062348420916b169414e47b98b4610aa3d3c1e503b22f9a396c1e503b22fb211ec49b130108ce396823d046608c43dc423d8f4e08f445a4a798c8a154a531d0750841294e0f28bdc94a314a419a4a4d842601c41064a4382de20822a5c6190a9528c60b58c2a945f02cc1164a2d816a149c1e98dc694573894868858b1c5d288e3228e86943f16bc8114a1b986a099c5a54a1183fe178c16f498183f61ce23e7c4050f9d21960c780d900bd215e1d48050905b125424684f08fef09e44c847cf8ace10e41ff4757838208b20a4c12105da05221a5c52706960ee23aac01100623a9a382c2430f5d1ad672685928d6712c40ec82170a7e3712356c85710d22124432469f814a059a064c6c50dbe0f1428d80ab0e0a02ac1e286c50cd2032403f839c82231044088464788e23b2a309c495091a13d2161c56d04b90aae08e85af1bda0a740e082b88513156c07089808327372c087416f832620e441d864b02de1e246e9882d07861a7c1618fbf1076064c41c816f0f12192c6e9882d07861a7c16187ff0556203414487e314221f3c3aa87570c263a1c2a6883d0fe2073c17a8233177d184e32590ab1c2a39cc2c587be8513064c41c883b0c9613bc15783270fee1a7a0c9ca110f9e05bc3c48193079a1a7c309864721a601fc76187f10ffe3adc40c8a110f9e05bc3c483cd1ffa20f4174869f1076192c193828905560924406469f94221f3c18182f9107a1ffc7fe88188c8f05bc3c483cd14221f3c0c9861321a636fc37c87f11c423adc40c812114fe0ba43ff46139076192c50887cf08b6184c41e437d86fa398a309c45308ae20dc2ec860c85871934193428994221f3c0b787890512114c22b8e410bb220da144c1211c6a384437b807f0d6208440f982c2850f0c0c323422180a23b920b7c16f03e6027c10741b98c9a3f820b7c16f03460cac41d416f82de19ac41e416f901a068c50887cf1076192c7898e331c361f8c3ff82f9053e206475a82490d661ad4356869f02de027c3f88e3b077a19da0b7c1b9050e0a240b786130441284641d89f78c963c52026c0b31fb637240c78531009927a624484950b3122c625888b0849b039412649e5895606ba4ecc4e709da128a4e2d017031d26be24c849109e1267e8648ca904ce2e1a4c3c4b7095633a24abc4af095212cc6d448e78846063a32fc027036a197c04148b1804e294a457c493091613c2117c1a9045d22967728e651d79220618a8115202621fe2d282988f7f39e42a647b590fe26cc4ec89af0f6a1efc51883130c62187c18a8317145e153429d88b1115e0924455487f91ce26bc3da87bf06260c5c45281ef10fe2202452c7b5136627644d787bf000e0c5418b89f704fa097c452487f8f6a26cc4ec89af0f7e0c5418b887f049221f2491c3a91fb91ed64d789571246239c3da831706263d9c50f8a3109fa001c19c89970d0614ec34786d5145e297c4f88a1b07463f72473c9af03b2001a3dac9af000e18c430f83150622)))) (q (q (ReplayFast.packedGroup 6 0x189430e846f2222242c1c9860912022444534853b0be22434052845710f52446239892c920311cc4de89cd0a7217c4480490b8f1612ac238846f1216245c0ee8651028209e448880df01c227044d3490ba2221e2c25581e113a2114c312861d08e21824499853b0be2242a4e8c78b0ca2009c0a086f504f21a2c48886631c111e5e3c584ab08e627440f28797146e444453889350ca2050480180c1018e0f5c5364a7188e60e4c4968a6c8f2f079453847958f2e11543ca44a9895200b419f423384661f044de49c9927e3b2a4b8c35d13f924162de8fb08e5f1d644b881e312d11a7e38c83d500bd0c1618289c8896712cc3979018860b11c4237890308aa0c142388904860b0c14229817b03061a7a4e0ca7d138115862b0861493cf29d413489e69e3309e453a4eff9dfe258c13489409dff09e413389f292bb10844ae8416912b11a42c68e74887b10f444a4ef584f241da771c1f100bd196625985f10cb21c9a2d3c5a7022e10a273cc3cd1cf12d3613c8b4c9daf17647f94ed18b4617126e1cc2b04d231d2556caad04d22b022a2c63d0a89048e22c812280d701ac36a8dc29cf308ec0cd80cb8152032a378cb4b04d22cda334c6c50cd21bc2578c35d15e1397e25c85989caf013c7dd4e558c7a395a360c76702c502760cf809d08d6135e3bf8162886b06dc26b84cf02090c2605e80208247048c21a86c1061138be73283b700a1387e0238d428ccf0f340cd86668b4f109c77285a704b1373679781ae9b7718a430d85c29b5309b40d74c0389460c3c27849d987da00824b5c03b01de102c0874759899e1d62441c4d111050cee19d8da892930cec4b548b586763b8a11ec33b0479224e19d89d890930cec8804073867601ca3e7c33b21e91efe19d90e68f770cec3df4135867604d23ccc33b21711e0619d90c08eff0cec768477d867641023bdc33b214d1de619d90be8b3b0cec2ce4777867643423bac33b1ff104a619d81288ee30cec72f41278676049a3b6c33b1f8910de19d843681630cec05841c5867607123b5c33b1dfd1da619d8e548ecf0cec76b4099867602623b2c33b1cf11ce619d87388ec70cec717475d8676387a3a9c33b1b99046619d81188ea30cec6dd459b8676166a010c33b0041128e19d84a28adf14fc503443b8ade10ec200474f8be2144a3a6c02b0e9715743cc474985f6042a2a9c6230aa517960d581a711690b0624682c0891f147424744af80663c621e1c3190f9d08be1178766876317641d8434b805e252215fc59f057d0c3605e834a85ff1764812413182621eea16fc59f112502de19d8215002a02da042c02501090b0624a9030828f11640a342bf892a40d215ec2e310910a16257850e850702d46e3422f802a08c411a877a819306ac0d382ad1d85029e0ce8752802b1d3c0d381a91fb6005202bc61b02ee386a00ac74f045e00547de83d6802b1d3c00a90290e960afc1e18fbd0e9900563a7801520521d2200ac0a700ae1d3c0d581a7035208a4113861b0c4605fc0bb82df002a1dac3b683290ed23c5418187631ffa1dc200ac74f014e1d4c11481a9034e089c0bb861b06523c443a8861b094206ac00f8491002a3c54181810b0b263eca053c19b01821d3c11781a703520a141608243057a3ed471180c90452089c3148519014e3bd41418774857b1d3c14282c1048606ac0d48c2b057a300a160cfbd0eb90a163a782850356069c0d482290e02089c31190550ef10afe11781a703521c043bf4285833608bc0d58243050a380471180c90eee17943be845708aa1d9417f87808193114c12180c8850b06a4170820c85070c340d581a70352090c31f81991856300c5e282bf05820a0c14281709f7b069c0d4870080af1d3c0eb81a70352005402b474b8e9e08bc1e6874a9f6b3ac4700874b87821d2a7cec45b1c0108be05f8533045d3df60d4820c8bcb04dc2f24f77802a006c02c4f71855e017a6d0c41508163682734c4cf03da39a273fc5a109b5350e01a805a8bc70cec2ef85e321991e661348f3285db0bb446845e5835606a42f282de846708cc3cc4b2d8676161c2c781c48ec30abc143475983da13ca3abc64909de3a1a336c4c701c219b231dc5a5053518e65968269166917e60598756879709041e5449f85da39fa0cbc457032e18e40a3449d86da350a24bc213041e0be4103448f8c7e08e42a2433b891e0cec3b0448f893e123c24e84970eb1173e2e7863b0bf13c66209810e9d9712dc8054ec38b4a0a5a760c23b14bd3ad601380691d8119fe25884fd0cfe06d2434c4b714e11f3e43487ce9d5b11ac20b4e8d804e13f44cb824301c539ce27e84b1126206c2731c64b064d390e209839e9c83188430b85c49177131c45d4e158c42182a45bca53116d36ae4cf8faf06be3eb2688cc4f1e2a192c15b433b8b460cea2e8c2ed0ba128ae29383b28c2302fc308496b8912125427187be90d30bcc356486583ca078c68847cf8d5a21a44b546659d1a0e7a300c3cf00a10a4e1498e150fb6014430083cf0aa1180633282931c2a44143ed8ead008e017c81790c70426441472d86450c9a0c1a222c46b060d107e686826d1a710a4e33283171ec2011c14984f7099a3f7480688e71eaa3b7405f85330916123425d8dab023a3c24756805f205e428c195821304b60a64715842b083e1d6c432819f1b8e) (q (ReplayFast.packedGroup 6 0x11c40cb89d514fa28142ad8333031a0cb413c865103a2247c4fc838f141640640c18a00846711a44c641d1831a0cb43288397123d060e52b86ca820b05ec0cb89d5031a0cb40c484710c5611cc2b481830f1604140db829b1a7e096400c82330c0e074424484bd06b227e41af89fc83a3187431585c912f5060e0bd818d065a11cc0c1840f13f23f744b8418382f6065c4ea8183097215a40c6832d0b32181c1194183897205ec0cb89d50ad206ac0c6832d0c6618940c4861d030618ac7b68d3f1f2e104c14d82dd09f2166421a81ff0675065e1328267048e05ec0c6832d032e07444a289511dfe181c2bcc5bd0972164c0f78612843b003c35e41d1831a0cb47b68407048e09a44f38de7031a0cb47b68411146e12dc80c86cb0dc625e20cbc72b02f627d423881970b7a210a0cbc947031a0cb42098651126e24820bdc197054a0a7c30e847102f6386c4114197832e0a7c30e862b0b8a3ec20cbc26f08e20a7c3158189043a0a642b4818d065a15dc237826d03a215e432b889f1136065c23588528af3063419684710c0e08cc209889883a30a7c3158189043a0a6c0e881ed020908760e88105043a39a4137893883a30a7c0c6832d031218ac0db829b0af208cc2c0860704de097c4a88941097215a42cc8259081e00644a581d106ba253232bc61d0c56165472f85c88b0309bc13889628af30a7c3158189036e0a6c10e861d0b8a0a7c3158189036e0a6c14f861d02f623fa287c18d065a104451b835d1036292a280c03702ba28a210ec29f031a0cb469f8f6d1f4d06360c685010c3a11c410e43058daa1b8c46f424d88b6115442e4233846625141368946846709bc13a89f4840709f412641d188e211cc2668358831b11c4421818d09de1a7a0c6c18d03a2206c7d88501060a18ac78d8203014a11bc3e942038c56140430e85c503ae062414d82330406143c69f8579143a16044ef457988e20d744bb89db04fa097c461450f860a18ac2808f1b0af1080e182862b0a0218742e28f1b02f6114c0c1846f040508ce28089fd0a02060c0bd83050c5618742e28f1b08a611bc1ae89f904071054119418d83a20634317822d0c3a05ec2808e1b0a1e0c14315847309ee171478d820307ae035432b865903b21cba32cc47108de221c22a889a8caf1404315818905360c144d5896903b615e420a8d3f1362269c2c0c4b704be244a2bcc45302f6060c237823382c61f4a101c61d02f6140470d818d1d2211cc11941d183da07420e9c4ef1085074626781a70a1e1404182861d0c5613cc73d85c5109215e41ea8e6f0a020c14229862f031a0624238862b08de003c009834303a6074452a82991b92080c7cb4579899e143c38c84f28a1f12e44884501921a11c423985811d061aac52584b508de29242f885010e2e1c242bc86590ab6277c53e8a408a03243423884730b023a0c3558a4b149217c40db85010f16133c0f5891109e614dc25a850f0cae13f451d49178066042a395c72b143209944f9490d8b023e0c4864911860a114c24684bb12b924362c0830508a60d943c5890d0b020c142298341218616f420d83d90d9e3d4422986250c3a1822486c421097216f4861487b899e13ca355c1b70c66189430e8435020a12e42de8f048b031aac3c589050b011aae2c086ab03ba21ec7bf836d06ca3e84486897f070a36cc51f490d9ec228fc1c98f611492249c485c4fd0daf0ce436b859690f70dac3cbc36508e211cc5358a1c8e67009c799472b84d209dc4eb46cf88de11c477f8a7d1e3225522c0c79708e211cc2c086cf06a2292a367c5810e661e5c25a86cf10f6206c4a68a491eea17c4520855b0af21ca439586d50dc637bc32b8a3b0866240686b800b2219195e7b98657133921ee238847306a22872367c5810f2e11c423986cf0be20d4452446cf896a0c1480c86cf0e120cf42c0879708a6196420b847108e63b241a889de8cb312d41348eb28b031ccc43d890b121a0cbc1828453082e25741ec8ec90aae1604263898f12ee25b401782690cb1160625a8901203228cc4ed82690b021ca434084fd09fe28847b98998920312d436586cf0d021c242c08269120213f427f89171ee62652486c73310f60cbc182845313262a0c51b84c718c24064365895d0aae2432485c73310f60cbc182845312ba155c4858c610be2264c51b84c720321b2c486c68109fa13fc4d1490b8e6621ec1ae8a3290f721ec4af8f75121628941c2836114d121ee30e862508a6182443d89631eea29d4485843314b60d841c28a6c921711c4237883e90f717c423888448e671ccc25884b515051cce07e87970e6621ec7648eff1d9227cc06f802b117e06d451b868b103619d45258103028224d41c9836114d921ee07e887a8e6703f418284530e660f6420d473384f200ac4858983131e3b244b6855d121a1cca485c279121607644e685f11222160a48bc47108de278c53e8a4e922309e4015890d8e621a340da490b84f200ac0d986890d0e1c246f7890b0be23ee4480490b8b0212142ae8515120311c423789ef14fa29ca43dc30508a6106a3cbc78b0956262c3cb887b1202242c0f0890d13a22492486c78b20321b4c34686f5125d242e3c589b1122e077480c86510da609e43468eca920344444c5879710f61e2c4808473013e0f5a480c473125a27ea43dc78b08a6) (ReplayFast.packedGroup 6 0x24b449a466d882a24b20a6c76d0f2e014c06081ed03de075c7ee8f3d006a0e4c1c8838501a203641ea814d082a2a1c5a4808d16810536336814d16962a1c5a48b4104e21c0a0a6c1d70976102c4a284e71c8211244a58f410a1e41940108063029a31e46348c7f086620fa0a6c6e7190231ac63d8ac1086613f40a683388dcf09c40cb8ab515662a8455d84c70dcd252e2d19032928b13c442184cb084d1e5e79e8fdd0eda075c0f78797126a0e141c8839303da0f5c29b84ef129610544a2494b950e2d244a08b40928b19b44a2894784e2201a336cb39081619b24a2cc6b1582321c4a0c4fd132d24e602c89379086010c2144935987a2d0c20a840b18ea31b425a82711267156c2bf87290e621b8c34683e1125f00140d9466d98722ef462284c70cd912be42484ae8cdb311c3368c408f2f1db43e084ef077a3ddc7ee84bb006a37a43cb88830c3220ca3cbc7c11eee13bc3cb8842924f0d8461c476d8eda017a441c5230aa11db6786801b1e7a19bc7ee8043110e249c02080451242005c25d809f1bba220c49788b9041e084c42186490aa21d948378587059241343b68fc108062f1a497c66f1e1a006c79e81271fba249c10e892d86c22cfa441c883124f3c3402280430036005c3378fdd006a017c4938b43164a076449688850fc924b625d84f5099620ca493cf0d00363cf433781270439249661e81d917b1248608690a10459247e6c7840b1751246e48d8fdd1e1a010c443805f1e1a210c02080190cde1f443f2884508b6247c41181a32176036c2de8397207a3de4400491f9c2e078c700491b9e1a006c3378f3d024e017a489cf671e3a3dba417c3bf105d22e64378231047e0efc45c490d921a2eb2488c27916e524365d08a9711622e5a482c56d04b124065858d9b1b1e0384137899091af0efc1e388d691ff141c1c148df99622d4c65e8cc100563e1a461cbf717be17dc5f9489f912a15ea330c06902820094045866101fd19be44f805e8bc70c4c2f185008cdb30ec2438c3e865f0cbc336410381c2050401283050cde040a125c27d0495227e786801b006a011400c83d5214222d425d84f309260e4c06c8017213e083c1038313059e184a381c069032d1b9e2f8848709fa3a6c55c46d98e823a4c53e4487895a13f419884330ab61c0c24386d90dce2402336c55b095a01a401284fd0cd9226e280860906260c1a44cc89904de097c5a9489996c6099c647489781b60e5c049841b01ee0082440c8810c11206e04f904280b712ec44b803510360e141e883bb017a016a44bc5272091221e82e88850ecd220e1df87e0910311a479e4425884a3b5228bc3d30a2d214e08a80fa903743bc85a479f878e1e7c1df90ef112d1e8628581a90c3218a426587791f1d1e5e3df90268f170f948294767897613d23b1c223031d098e16487408407098c10147539e2e0454200472f885a221475f472b8066155228dc75102123f0a1e5c077031d02ae055851b079509ce25a802b04e51c961ea87248e33320c62c835f2136318a38bcabd15620d7c84d8ab28e0f12c40d74105820a395a367c10511051b0608286c08d9b041460146cb820a393235ec10515551aae08289c4832704140c942c3820a0b0a026c10500991a7e08290fc80df04140374659820a1b3232bc10511010fee08283fa8ca304147c04635820a1e822b5c1050ad5159608285648c6704146d7462f820a433a315c1051f9515b6082856c8c4b041478140f7820a03da30ec1050ecd184e0828706861f04141874581820a38aa2bdc1050ec515e60828dd68adf04143a94555820a1552287c1051b9514060828634831f04140c744f9820a12e42a887a0824f067c09344c1820a15ac7ef44af8ef217120a7c105029e1552239c1051cae0d52238c00b000a021a237c5f10af61452203c04503da3a821acc2f31c2d0cb67028df484673a146fc41979d16009c742418d892a12342794105820a11c44004189a146096a0c1c4111bcd05760af8916820b06240c1810502ba0d6423989511fba25340c6832d07220d844a9415d82ba065c0c6832d08e211cc0af80331bce28a420889db06ba29ac4ef41898306041407e823303120d6620e8471106906262398fdd031a0cb41c8818906c2041413c8a4a831304140c442338c3a041431585c11f61062613c8a6c820b04143c58189031a0cb43cb81d1881e3d120c4cf99020b05740c6832d0c0e15e4082415d832e0634196818903a208cc13a89510ca2104c25780ed00c2057448d423383a21e2c119836b142508ce0c6832d1ec20e4450a8363142d074608289050313065c0c489f3143209d44b180ed1f9a062450c81d104ea143c4b141d184ea065c4f98963031a0cb432885011269062613b8189032e275c13c894701da0634196847300663f7450a810f08220d745094189832e275c13c894701da063419686511242057481e4183831a0cb41ec89b9080e1b3a0bdc5bd057104160bd8105141e060c13b89f48307060c107817b0312065c4ea8105141e09e44a280ed031a08cc196418982f6282c0c189ab031a0cb40828a0f04f225140af846f08da104410789f9072a0e3c0178a030ade28020c1c17b020a283c13c8945032e27541648f95092a18ac0c48ee7053603b40c1862f006601140f684371d45060e0bd8105141e1e2c25384c108de))) (q (q (ReplayFast.packedGroup 6 0x1fe1b08d6a800b019479e8477082a10440a6876d03da075c7ee807f000a366c6d08da7072610cc1d38b18800b102c20a841109fa00146b28d691abe0e4c36b8af4800b102c20a8411018609b40628003000a009c073813d0866254a09ec40b082a2c441c9891e818b13f425881b10d061a2c34386d5027a198c6f78069132e038c28a90d7011614f4062814681871c1c341813d004e030a09ec0e702e20e4c09e891e82e32c4409ec43312a1039e6ca83931629030e25884fd0e0e1a1c6f785150d16198c34186d50d1e266c034870321ae022c11d845914be2ffa03fc0651e7a11dc2058411029a1db40f681d71fba12d413881710432009c03480c303661a2c3318087018201fc27e8f9b132d01fe034802704e212d40d9868b0cc6022c34186890e121a3c03f8331068e04f41018bfd14de00fc52f88bb0e661d2c2c18eb504360a0413f85590bda039c30a420384e212d410181b2843309c425a81af04e212d434186890dc61c2410c867d072624246c6467d868e25dc58742198d0e37bc34487090d0612d419884fd0a2a17c410c839315522c342638fa4843309c425a89091b1105c613884b502e208641c98d5d0ca63cbc3834219896a2bcc4998aee82e309c425a80270cfa06ca061c271096a009c03481b30d061a2c344868f0cc61c243cb808b0186031410c8d8914ba2fc409e8a5f11761ccc2c1821b050209fc2ac85ed02e108661388218874f009c4af40659e7a11dc20584110eda075c7ee8065074e0d8413884b5035e19f634487090ca715fc2c1855b1ac217c46b143a780ca09c425a8f3d08ee102c208876d03ae0e9c1c281af0d121c242bf85830ab636242f88d8c874f09c425a83a70ca60e4c6b68d730ab63cc43834653896a2bec57f8af90be21c1c7978e9c874f12d401381b31e661a24343855b0e1237bc6bb846f1af50d1e1388d9d162608662ad873280cb3cf423b840b082a10440a6876d03da075c7ee821900ca36041c283611b2908666b28beb1aaa0e341c28af51abe35ac06383390d6614fc341868b04323052032cf3d08ee102c20a80651afa0e141b0891e84331a4c4cb40659e7a11dc2058415082205343b681ed03ae0d8433e84b112262fbc52c8d75007e131c1c98b01004e0ce44f6868304360864329868f00ca0d1c45d827f074d244e1c6838516162fe4013803f098e27b410a82171226308233ecd87070a366a238c3e108e21d3a336c4c7090d11de0a6876d03da075c79e8fdd0cda0ef41c98391070a11da238c23b08e111de33e8b8916462e645ce8a93007e131c2588339004e1a0c344868713da1a3c3848def043608640df827f08ee2e7c138846e88ef194c4a78409172e01941a383a788ee0e9a33ec67d0d522a7c54c8a9d081212c44aa8a968d53256c258890d176210243548bac92b701a401381b10d061a2c343868f0daa198c6f787970116256c27e8df521ae145411d845912d9256e37186d517722ec42048bad0866257233ec331096a09c40d786830d161a1c34786e30cc637bc4b4802700d21e5c04580c3018a25c45d88b911652256c09e803f11763ad413f827d0cfa039c4bbc4330ab60f724b8c4fd1bea1c5411d896d971a297c593496995323e3454e46938dc6198c03d84710d25258e29f894d8672251e702874e921b12c425a8bb88d27121427d83e308620e0a336c14d0eda07b40eb890d0d26251c592803f098e19b44a6495f8d5206c434186d50dc6257653f85968d5310cc23e847f0b2e1aa41ee494d97462e845d384b1129a0e345ca89558866254434181b1000600144a9d0d70d520f7a4a8c6d50dc6435c00583de929b2e9c258839d152a009c4f68215042e244c597466d9e7a103c1cb866c928f0d843494945818e05b6013816d0f2d1a4e48686930eda00d47ee8b8b127324b449c490d8d261db47ee8a67121a2e2c5c9892d128d24d629f8e7c921b3cf42018a6707b21db40eb890d071a0d8448f8ba3174e2e5425a8271126717c47ad81ae921b3cf42018a6707b21db40eb8361121924b627787c0921b247c5d18a95096a09c401381b10e661a1c2428def0e2a2e9a349c76d03da075c79e8fdd01821a4c5c58b25013e2a54013890d07b2299c201891f174612d4802900303621d2c59781450d062d4c5b9868f059222ec13d8ed2921b3cf40eb904303da07bc214890d081e19b61c5866d17512436821841b1086161c31d8801113209b412b8b730592083a44bc75108511a4e04f8f3d0d2610243b681ed03de3f7482184290dcf210c2778f130c760f1c4084693818205343b681d71e7a1b9c34984b504e2027c1ce81af0d061a1c6f786e3112e243454e90051665243629f8df30e9e2cc244bc1a900f63dbc2cd843101ba0fb48868bab175a14fc3a74797804e038a349c76d03da2cac7ee8b93098e00fc37380c1029a075c79e8bb90a7e1acc59a8693035208543cb807b1ede3d9c2cd83ed1e391e5e3b6814d177207b459586b3166a06a44b086e700a63cf401a839d019a034c44b46e78eda075c79e8fdd08060e5c1c5866d06c22e4a336c4b504e224cc48642038ab63cc20a6c76d03da07bc7ee8f3d006a1e5c029814d03ae24d433686e704060d845e14203924e102c0eb836118be319425a82710ab615fc39487310d4e1a3410181b3184e009c0d580ed1566024c01046e783ae) (ReplayFast.packedGroup 6 0x31cc6cd8d731142307a13fc4f10e3e394a0d6c0190f590036032829f222a12ec01a820f04264194006838507163dbc3d0807b0b3a06b41648ef2835b083c0068f6f0716419488a800501fa3cf425d8035035a10240b88f1d09923d9c11688b5030a442a0d6c00d070a12ec10787a11ede3cf4032829f006a01ec88a90650b3a3da4285838b04260b8400280fd08360fac22183ed088239c401084c90c56184c45a83231ece0bf448d88931ca50036109820f00ca44540028f3d1fba00d413f839d0cde075c1408a6704c609bc00681ad162a09cc56341ad805606b434586751f6e037c5668acb1f162b0a006c00d054e05041d2868b1e490e9601286750cc63f4a153cd8104e632ca006c025066201a433081ad0d161a2433186af0f2e030400680df185e332c74682a6801b0e9400642819e7a09fc14043a5807a0162140c26f1e7a03f420d8577005606b434586751cee00ac0d686871bde1a0c34783db074a2c3c5868aed154e24ac1988f5d096213f42638a5f117617bc2f585110d02147413e82810ac10f6e01581ad0d0e37bc34586630cea1a0c3478fd3028235dc5fd8c771ac236740718a5f096213f47c9427f881e100c1c8826f04fe24040128e491b1a355c5f88d8f1ada31b425684fd0e0600fc26381df132e08ec4f643a78272063a1d2caf915fe03842588984868f39dc6b6432f824e010c02c427f96163924581421b9e9a06b20bdd04300b1049e31d829b099613c2032c06503de19bc78680410436377479e801b024e027c88a89210086005c19781ef02f60ac415c820f0b4a16fc396888104fd0cbe71c821a85ef22e43cf427f83de0ac41838fe7041d086e7df806481ff03fc33886730d761a2417b88c3005607640d642198bee17d46cd42038be232220d9c0fd0e9a237a0a6c20f059e084a09ec2791435030e38f82b880cb01940eb866f1fba445403f83611249021679e84bb0ece13cc3248883095d01fe5ea81d918710196061806507160e3403f8577000a03f479e9065041e01ec7b780850b360fb420d40859e7a001403f8065071a0e2c1078f6f0aee03f404284430835021679e80c300ca0e14002807f071a0e2c1078f6f0862021425d850b20ca386425184e50f81039e687814115b1030e002807f00ca0e341c2838b1e1a005c0618493070610c40428fdd0086221c264805f01821e7c271889c810b341c56b8d0b028e05042f8868b0de61172032c0e700fe44540028fdd00ca021413c802b027a31047c58c44827b051c3438def0d16198c015813d1a1634641c98adf00d237aa09ec4b509fa145409e85f11a0e0e4c56d4085828e1a1c6f7868b0cc619d4341868f04f233bc5eb8cff19f630ec52f839315aa3404042823b0e9d051e25a802b14ed039e03f9115000a3cf47ee8403072e0e44073836119de2b4c67b82791161039e5ec8cfb15ae33c4685832f1a0901fe88a80051e7a12ec03f838d070a0e2c0738409028e0534107817183523dbc2858e711e3a212470c8f6709e205fc086414d9e7a10247ee84cb084e139c42141479e7a10241c5838d222a3c3400b80411242030c24983831e3a22ca073cd0d1a36311c5708d1f018e03160a084b12005030e786801b002e0e2c1c2838d1e7a12ec3b384f30c9215447e087651c323f3c02f407f800a3cf47ee806500fe031420480c319f6341c682802b086603841ef86eb0d1a40b468540c38726039c61d8cef17ae030c67e8ad51a0200ac01f84c702820384258833913da400c341823b0dc6265c24283e081cf00ac0a38adf15b22b6c258843301ce06c20a3c0690056051c6898d1901c205041829036828f01a401584b109fa0ce4341868b0daa198c86b808b028233cc5ed8d0f007e131c1ed40c59a1a340c68d802b07262b8468f8069067205047a6407f881e0e4468640659fba249c7ee806506c233ba032c0051fba0d8467b802b0a7e39ca002cf3d1fba1db40eb81ef03da0534002807f028e0314032841506c233e20a3c39307220e140a38b610d522a2a0a3c4150816347c5708d151a06242c68d40e792a21a0a062cb63082a343203fc005029a1db40f681ef03ae3cf47ee807f018a039c0a38b6317b233c4208840b098e341c68284871a15051e1c98391028e2a2c09e8b68828f12d420581471a262b7c68c855b0866009c1ee8f650361051e09e8aa515a62b643368ada827b13f40138339132e1a0c34586870d1e198c6f780e30e2a08ec6798a5f17b5039e07380c319f633bc5eb8b61072612d401f84c708162b546808cfd004e0ce42ad89ed0d061a2c34386e30cc637bc23840c583ae0e341c28ad716c62f646788d0b004e0ce4205803f098e12d44f686831a0a085c371855b18220f742188f6e8187341c1c28cfe80ff00140a6876d03de075c7ee8f3d00fe031406180e788220e2c5b040c586c233bc1c68ad312c633da03fc005029a1db40f781d71fba3cf425a894508ea01fc20880c386c233ca03fca8b072e2d92032c36116bd00160a6876d03ae3cf47ee8477082210542058065000a01fc25a8271126a030c062855b0866039c32987290e621b8c346892f07c5039e219836f077a0e9446a84490c2e188c2a888d6818b0d846b140c386c2359a03fcfdd00fe0d846b4407f83ae01fc1b08d6480ff10cc03f853f096237d4389871b0daa1a3486b80030361)) (q (ReplayFast.packedGroup 6 0x97c65045e383c61efa21cd04308c21542151c2a3101901fe33d807f027b0014480872880ff083c33d8e691d021ae41ea8725211a06ec82185e3027a3f747b78439085e01fc44e45e3841e19ec7348e81211a3d9c28583d50d72419432484e90bc61f6c2b5c56b1237338c1ae8cf0827b43a451687451ece0a4c26690a3059230dc27a891709722ce409e88be80ff1e8c458835b00fd22c64588c368e9f0174023874e8fbb0a843ee48c5855e0c1a35cc9250d710bd63ba891285b73c2448d425383fe094c16d42ed85da231215ec2bd05e9249e3a8842a8a1b1d94286492583de19ea490c0550b361d4407b842e923f19144a4854d0a460cec7f1491ba0de083a489c077040d244604f9064887710ec21046b9856e0f5435c490b88c2083a35cd09d1202428c784854f000a16f427485b71216188c3b2809f0d721c947e08439056215d482b8212921719242a849018c92145a3bec77d0a01155e0e08e808a7b13bc3eb86450aae3c844a4853d061e0cea46fc3d52086101c0dd829a91ab0364068818e8b5716ac28048c38c922522460c0fd027922e62b380fa91673ebc1ae899e916307645e948a1859a095a3dfc76d0f7d1e8e49281e30f45025e0ee8b1a811f023c04b8020910322fc624467f9102079c0ed8be08cdb1884336456b86ce0d8466f4435800e10d2283c3310cfd10f628086cb0ad610f42834887a17a10243dc488197a2077466d4879826a112a03ec17d00fa046216cc2dd025e241416c4861862a0464010818f01ea0a72417c11f031d20a641b845510790fae30983ea893b356c84c83610939206e40382a510511aa608b86a88f9f14a478745e38ef2178a3dfcc5d06ba31523d1cbc503b630f23d0c313031d1db61b3836118a51d9e28780f708391d3e784883280f301e409a83828b631d4408c85b08e531ca400245078a0e179a399c03b1b8210441ce47298f46016a38fcfe30a9908861108a1e887710ec20e45b1899616c238ac4ef0cf51bce1b68c568dd712c4848468181a61a02373c26f04e22ea22d4c5a905311b5e03d839e8d7737b47af450d8a1a128a357c29320d91aa61f484288d27184c8174681819a143c2cd4635897217fc31a467d8aca15ac20e465b8cb6116c22a88788ce33f94517466f899a4172216c62d030e10b2336c50d0f7d198631681870f91047e00b811e8ca70dec6e345538c2e154a06bc19f02c5033e06b80cf031d13e600b84f88c8f225488745618ac22da2319c7790b81088e111829c8b4f05ac2d344f9801e13e22d5c6470b56128a30acca704ce2e12307c60f15ca0d94574460f86d62bc22fac6431dad17be234839e8bdb3bf47b745ad8d9e0d522d4c5ad0b52128a227c135089d14b610a80150a6214b42f5c8491fc5167628385008ac3099c64a45598b6a16ec28044259f5a0dac4cf411f803a047a027c04f0849155e30f86310a990c9e1938d2506ca3482193c35d06d634aa192c325064e05dc76344db89b61d7229ecdbb0bf514560db8007031e046431944f980321e6223dc3f308d911de2b38e708557011c02882aa888700142218edc88e3075c02f445d84de2612221c1ed000a0a4c02d43ed871a371a1f5c11f031d0f8e66e827916b5094e12984a287bf244469c43dd8ef215ea1edc1a301b50d1e02387ac864703b401042a78082407a140c4bd08123842101c4ab09622c5a0efc365156504567b58257022a049a0e9c7cf11fd06ce23d8f2482e30e94345411b84de201a07fc135089903760bc818b01b5021615182a5077e2302032c095073a003603d820e800b00341de8065053e44547ee84bb006a00147bb805f1bd224b410187c109ca09fc3148832800b001406e800d077a3cf401a809f20ca0e740428053041e3dbc03d89d8810b027c832800d077a00d40bd8065053e44547ee8f0d010a3c244438041099616746ee8e6d09c603fa002c0dd1e7a001407e841b001a019488a8fdd006a046c0208171013e24e402f417181ba00341de91151e7a12ec1ce820f02e23dbc2648f1d045a3d9a08dc3bd02f63f7420d811b053e0174373805882f7010c40d8058823710a421381870c32188431485b309f1037600683bd1fba3cf401a8403072e0374214811b02f5037606e8f3d001a100c1cb81d3077a3f743e09043085203fe1e3884081bb0e5c832800d077a019414f8fdd1e1a0214021905d105d0036032829f222a001479e8fdd097600d4006839707260e3404a80a5013e080c06e840901fe077c104802b053e36c41408e770ce61a240d942819b1236346b68f871a61077e015826f03661a0c345868f0dc619d41a381df03c60a046ab8bf120e6306a140c67504de00ac73b41df98de31b44a18c2a836709bc0158f25036a078c0d6c4b118e503fe79e839707260e34052803509760a7c04a809f040603742b4809f035a096206ec0fd04de106c07f8d931ade2fcc6ac8d9518de0cc40ef84c7005612c44c2867f04e603742ab8259197903fe07f8209050205ac0d942039eee046414d832f037718643148550836709bc01582a718ea2fe46108cc303c6085c06f827d037503fe137860f0406366c69b80ff03660aec3a04203864634b41018d388647050c2fb886081ff31cc69b814301fd0a9e01584b1036a1a1c6f782a7183a3e2c60b42a7896228e42f88d6f17e62284637428197ee) (ReplayFast.packedGroup 6 0x140c29785ea887b054436043af816a0f6a128c79b079a223a04bc0b10f9e0ae415885a5012e017c84e8f09214603047e790430fc20944149879f1dca0ebc4a485bd00b641242468a62875f0ebc77e87d8875f03043cf82b91f8225247f1862308be1134204849c84a30ae415885ed04a220c42de85bf01620ddc2d2805f213a3c248518fcf20861f8418a88a321f20ebc3dc843d0d79094605885ed0f9e025c15c805f06f2030484e85cb0f3e14bc1288fe28bdb0ac404b85ed0b963b943f245cb91461bca04bc2b9056216943e7809700be427478490a312b63f3c82187e10d960a4c2e58efd12e3101c4bf45cb85620a4c772805b0572428c78485bd0b962522365c0970d9620c602d87be8d97017c0588097057216f478482b10b4a42748518fcf20861f842df8315114643e41d787b90d9610f61d08469087a0a2c27145ed800a264a04bc2b90562169405880970526017c8518fcf13160e2c01a805d1fd2083c1458de30bda3d9a04bc2b90562169402f909d1e12428c7e790430fc21bcc01a805d1fd225a402f80351cd6228c3e780971fc643ba04bc8d7012e23021dfc3c7077e20c23f0c3150fc1258e249849691bf09bc1388b4a80af0ed402b83b282c3067c0b048ab900a08d43f54231919e08c4455486f9146016a042c86f010a0f0240dc26f16851f867c187e10539062640d87e88163017c06e839b0162068c01a8fcf12e102c646f839b1146016c0c480b0925f083c109899912550626321821303120e7430385c71fc6258a0c4c5ff127102c602f88df0736228c02d839d125e02c415885c7116e103c3f140b18426419401a90430b4a0a74058828b03112666752899583ee0c1a128c8490fc502c614e824f04a202c2497cfa3073519c673482b10ce124ae3f2892b10451f86019892f14511bce3f086f318a91f861b3836b18e10f0640883c10fc1264e7ee87be932303bc48b457b8b1615ea4c7c1a312e3184c02e48df931e25c446f498f9f46237e3e788df052613dc24e498d8fd241b415b8a5293170a4c24e48df91be25c47d188df8f9e13dc4c587e911be0d9c849498b9c5e12724c1ceb7208911861da83b31dfa05dc0c2846092ff10e414e49778516096a4b8c8a300b61f6c3f482b7116d025e0ee8097179525b65a1827918e9156628485050ab125a61458f6a92c718bc15842a5854a290a460cb4704f23212271c4e30de32304378495f92be33a41ae8cf48fbf385c3ef495f86ca0dac66f4911805e2442223c42d0b5510fe28088d51c8a111c21f48a19f0a09720fdc1fb114110fe21f839e92bb30f462183631871256e249848b09e525568158a62914b017c0608aaf186e00a4452835d187122965578c451fba248c1d18dd918751fde02382ab114a0d4a0cbcc591562316c59e819700161fda4a9c501145e1cb24a7c48d2091252641c8a43047e1f8a488c02700562a3a16bc2070626140416b88d48e9b24440ee8b47190a1d3461844e3917e138a4a2c047075924e631086170b8124ce31486230aea1dc2151c7e30546290a119ce1d117e2ac46008067046524be0cf861c925b12ac801422f8d7208ba495c2310fe524961b28c5c92232c6c5e5874d1775237e46f8c5692171dc41dc49018ed208b2119cab1167a009411948df83ba2f0245ccfa3116b22dc3f4422b9e5a011479580b3045522860e584a290670f441414103987e2abc61d8c4102062ce23edc8a320d91f3e03f805e8f171e2c13a826516a91e2e64e826716f11d7e5a3826718611d1635c8b2c845308a445a423d891608f2160c49b0581071635c81c48e731ae439c47298ae222822f0c5e10f15016e02d80048e2b0f146fd4117822e36b2098c5dd02611b9e4888f768d7340a47bb4693891a0ffa21ac1b7086919ee3af883286630cc475a404d862e0132037c01700dd178e31490fa812f09e404b8b4684a709d413b8b6a825f04bc12945cb87a6126c53145c5967a099c612450d80fe3ddc28645a983b62f02274cc5b04f22cf2271cc5b184a1d3459e43d58dce3c9a1e9c39b07060a6622f83a0837315a445c40c39fd2218203fc67b07aa01fc1e98315018605f40ba86932085030e06184e30b9606e41e9807f03764142061c09f01850a562d481a705290536109814d060d030e1ea81b9208601fc0dd829907a60a743e780c283730f540dc4439841e0a2c10341b9835601fc0dc86490aa2153c2748765049e148c2e583d3013e083c784820685ab22fc61b41b9813e0f540dc428b841e0b2410941b9851606e41e9807f208606ec2a7829b0f9e101c8728dd51d4a380a145c3d300fe0c54145828d05723a0432681a31c660be416a84390a8e3eac46a443980fe0a2c74083d3057219340d18e3305f20a34485854c85ab10e4107420ba146082c16a865081630c1c0588e5a8aaf15cc807874087a70f4c33d4517804e26821e9c1ef013e01fc33d855711bd01fe04f867b00fe083c83284e507a63f5c1ea85170376410c3e443d380aa014c27584e5145a1d141e98e7100f60d5c0dd859b07ea249a28bc71500fd0b7617e820684a73df412982dc827b03d40c7407f813e01fc10940e381c63b346fa407f8d7206e403f8e6d07aa410c0dd867b027a01fc83286b90c92138c274851711063f7425185c5110a15a42f1888d0e4b1c9412f8ca306ba32aa392c36706c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c4af42a3809a0a4c77290a3054602143e784f700be0b4c87f8fe105f2186412a8f0b084e0f441078f6f073e10146d5880685a701343e784f705460a4c0c4895e8557107421080f708be1002151c2b70d5e013214bc28d0e8229f409b88d484b32d9c1338c9284af440c44284050a3508d62c685870b7616d410782130ab20c7c17c8849092e1a7c29685e71cfe44243b141cb839639fa118c67d14c5068e107899504250136784805f009a427485181a3046208ce48b90ff02be10f2118c1a3009a00cc02e8043008e428c0878917213a017c04287cf04622214119805b12b608d42c7858d0b7221242d9904904ae24643f2425781a203640218625087d08d6042804d006639ac851810f00ba011c0d18231122e010c119805b0c76017c06880d90c4a3d0430981511df60e9a119c5c7082a2a02118c1a3009a00cc02e80470f9e13dc0c48c4306ca30e20d1c04d2146245c042805f01b200cc02e909d03460c44309815106521864325874e834701348518917010a017c019805d0086427415c82b10b4a1f840a8909e809b08cc01a8e6b1e1a010c118804d0c76228c02d88b700be42ec85188850b8e41e444682350d9501360428233213a00d4735823100be0364068825705620c443258329009a12f41a285871202083c2ac8496809b1f3c02f808501b20f4411990a3009a228c1188f0d0086221401a8e6b00b6068c3a6888c84af08cc4518231010a3c340218885070a0e4485185a51fd21b644b48f0d0b4a3fa485180351146016c7f1841b0f320d1424584388467017c04283d104b208cc11880d10f9e095c85d829705562a0425c904909e6125472f82d30af20a8c4d442d38bfa176447f839e85573f741554297a1461f3c18a85a50fee2a0425c85b9209215e43ac8565052e397c2ed825a84af017c04283d104b208cc11880d90b7616f412b82b106220ca45408047075a37fc2d685650bfe166212cc2330462017c04283d105a5013612c8255120a417c82282c900990b4e169808505aa171c15188a485ab0b4c851808501b2034415883110c960ca416b83eb20be138a169c08505aa29ac169823f0ffd0b4e18a90a3010a1f3c54085bf09c60a3446a820f05a6096c4a7865085af168c2e08fdd09c605ac881422b84563f6a12bc25705ab0c5408e8ddf0442155c46a42358fba208a108c0d901a20c542d280c311aa1bbc12d82d3042108ce118805f010a1f3c84e90a30466256c11a85bd097216e42d988490eb240348248a2f07a20b541d7904f05ae083a1d7c9691d850b5682e8187016108d611990a300be02141e884e31fba0b044aa8ee504b108ce02f808507a2095c042805f07a208cc11880d1046a42ec54082aba1461fdc0289079116e0cfc44482d4846b08c42d1808500be0f4411980d11e7216ec05882ab1fae124c11a8419073e0f947474235892610146ef8497056108ce11885c71e72428c042805f01b2034406084e3046a0b0412d8259051a063c169823306d613a21d3c2d5111222fc2d4433f8ebe0dac2e2425794d62a02118c83b0462095c4518f0d081224da12bc257056e1f3c27b8a811b6e22d212bc0850f9e13dc02f83d11502021402f80d105561fdc7eb8963057103d683c856901ea03c43d08256846308c415b82f7847e201a118c7db046108fe46f8b3904f2311a11ac8c11c3908c620e823105161d02118c6f1100d02c68818f0b080a0e7c2818382812f0c4418f82f9074d021602f8fcf01ba025c01a898f0f9e08c404b808500be410c0588235045e1d54451805b0fd2252444283410ef2443c4974235806a228c02d8e6b17e908c604b80851146016c4928c7083cf1ddc7f14097812e017c71d80b107b602bc35e4197846208fc11a88a6812f1f3c058809705260e840cb8189053e08bc02f87551e120f4c877852f06ee40fc3cf8fe4832f025c149808512360ae402f904301620ac418a81970b6e16fc28180970f9e079c78483d283cf0a4c77e837b12e1065e4c58097810a079c0cb87cf05ee12e404b42f798aa31d413888be83cf065c0428c7103ce315455b8c73127e0ce20cbc08518aa12dc61e82b90562169402f90430bca3f3c55b80290de616f463a833f0da61a3478490a30fc21bfc5a14097a01a1efa042c05f1f9e03740428035131e017c04288a300b6025c0cb90ef0c52186c2e488b8832f017c060808501620e2c03283af032e021401a88a300b6025c3e7901105ed0ebe04288a300b6025c45c4197810a228c02d809700be17b40cb83af21de40440c441978bda017c8218fcf01ba021401a8097131e00d4451805b0f9e39ac0cb45ed810a228c02d809712b910f61888917034210f472c43c1841e084c17e8f6685ef428c3cc82f6832f0f040c44085810a17b41d7805e810b025c3e7805f010a065c14990ef093a18a430d8ff72091065e02f80dd20863f3c042875b033e428c48b80c1012e1f3c379879b0f7e403425c88df06ce065a3cfc849067611b2042c0851e120a4c3e7849d12b60f4e1e989488eab142c107408580be410c04b87cf0f3e1efc04280510ea91e7e04b879b86ce30da1e0c8b70c760f02365cb3904ce308a35ec20f0a16125a0d1cfe3120a1bc204bc05f012e0c448218fcf03461d6c2f6c7cf077d17ae17c8f668b3b41142b245038a0616722e5c311120a09544c18258889b) (q (ReplayFast.packedGroup 6 0xf1c32d45a5878e0f243d84599862609522c1c0210612194a2c0cb830abb099c65244e989d20dac46045598aba09a42ac457d89a23d522accf4b035d01ce18480730769155e190864e88c308e44544353842e27b205fc0bf1ebd0bae402878504761faa075c0eb02d102fe6dc82ea817741a405d80bf06a50bae175805109123fea21bcf6708c107ee0fd827504ca2d4a05bc0b7044d089611284368a5b20e43c482431485146e2b385690b0e41f2282c49514fa1d4a075c10f01d6059a1d7c109075d13de46e870511990f0e76c8ddf1ebd0bb646688eb05d221aa175cdb900a21ce485b8226857b06dc00341cf85d60b8c178881e839b0bb435683c30579012673281cd039e01241dd42ed87860bb4356434986923b92184c0b9061111fe23f907e89bf09d413b8b868023004448744db82320a72269c61909a50b9e3fd880905ce1ff2269c6210c5216aa23fc27721010f7e31086290c5a16aa0e5c1cb07bd0fc626f83f10945118e3ae860a820b04140c78473017200821e5c075079511462898e050e0d0cae1d0832b07350a16142872680fb061403e443f82ee1e040b142859be20a1221ec8010542203a21dc5890b22128a1edc25d1da62efa1e9c4b1126206d21d7c107086d08a62948228875b12ec7a343a78962251c0d84351a1660d42195c37708d90a461488c8e86531054721431f899a0eea16dc73307350b5625d887a85a714142848578859b160c23f857c854709dc66b42979a3e09e41348b691b6a3252148c2691a19095e25d900c846b1dc41d9423384ce3262118c63904ce09e4604422f84ce32fa115c367193d08460a083a483f7326c1338b72839709dc3e2418da14a38b426d404d809a027c02f4189826a11420aac5a510c1054e29c8c7e829b14e45a4413d8c5a187c2e0412b81ee225a061c31500ba3bba058c4890e69021612d90450ca10176078813c809b0214058804d06220174786805f213a3c24851821d01b218740a8821280bb013418880b10066021402f909d1e12428c73580d101b208cc30e8917021e054c0a8812b0652186432582b701863e5c3a08416809b02c4019804d052602143e7822f00ba016c786805f1e12428c735821d01b2043c84f841502a2187479b898c80bb02c40198085029a39ac02e80430f9e13dc026822f00be034406c8f09031a428c48b86251f2a055431d810f0526221449586710b1e24020aac2b10b6e030a0a6c0b1006606240a681cb016200cc735805d008618ec02f804d0f9e065c0aa41cb809a0a4c0a680b1006601740218885010a017c06880d92146245c31287cf1cd63c2411782b1062a169446a80c302a63e5c14b8416832f14b45174189a146043a0a6c18905720b4c02640b1809a0a4c04287cf0162016c01a8f0d1cd6017c02180d9029a0c44309821103f60d1425e81cb0c960cac194905f110a065a108c0b100be053401a8e6b009a0a4c02d90bb131907ee0a680850162017c06c81cb0c960ca478683110c260cac82f8043009a0a4c44280411e12427401a8e6b00b61f3c0cb84bd0b0e16d448082f905b607ea0cbcfe3145e065c862888c832f065c45541cb816200d473581cb00990536058804d0526016c0a68345091a12f410885c7045508460428f0d0086428c784909d00be00d473582b904220ac20a6c0b100be1f3c02680351cd60a4c02d814d116e08ac8088a2f0fb108ae01a8e6b03970a4c02d898c829b0214058805f1e1a013484f80d90082010c8518f09213a00d4735829300b60ae479c82b10c261694108910f0186161c2b9814d0835065e0f28fac816302c402687cf129105561588a530fb102c6151808500be034402687cf016242ec11781cb032e163c2c381551cd216e42d990491e122404148831303f7083c4a9909e82ab0a8c02f80b12176013414987cf04621f3c02682a300be02c485d822f032e163c2c38769062e072c8518f090b1a021406c80d105263abc84f83070456095c1f5815514a9065e0e582a300be02c485d804d05261f3c0fd8235032d0a464ad8ea6846b10740b588b283f7072c0fd82a30162017c85d8670841718b430f85c283f70a8c05885c683971f3c151805f0162021406c80d1062a195c0e5858f03f616e43ac84f320923b0c315820b1ed507ee15181cb00be1f3c042804d016242ec068829303f608c2105c2cd041508c64af81e30fb107ee02685870b1e1f3c11789010ed207ec6e441cb80be0a8c3e78085009a02c406c80d10cae0a4c0e5422b825a0b520e5c5c71dca0634531414d8596055418340b18546017c04287cf029a0cac32583d11e12428c2e580b112b616f4210846b08d2125c042805f01b20a8c32583290656013414983bd045607cc17c88b310121f2c33b87fa8163017c151814d0656013432590a31e12427418882930162413c0e583110469072e7f182308163021478483d10c960c4402682930b4602c485e414d8f9e0a8c15885a5062a01341498ee52146072c042805f045e05340cb8f09053e0a442dd820f0ab20b5c103831f14aa383c26987d90f4e0dac1ae81d917d10c7e3e7804d010a0ef4229909f05c2385c47c87ef0fbd0a464aa8daa839716f421d8a63129e16020a6c5a5062a443c2968e29039628bc16b829108422354235814c832f065c43e42d78ab2212216ac46301ad0a8e151884285a7) (ReplayFast.packedGroup 6 0xb8403f881121a61bdc3588eab01e6119441240f3860e11ac23388f481d30324026800d1e2607b40f78ebd10450326074811501b20344026800d03da014c02a84dd026203240aa815d01e61fcc0fc8fda82bb01fc420413181d201fc42084dd009a045405380f3002a0f4406880d5077a00342768f1309ce07bc107909f033a114c86986f90e1604c40e2889303fe1fc439c84448263013408a80d5041e03a400a83d1001a13b427381ef093604c408f807703f2235430f84af0fe104c602681ef03da045406a820f001a03a406c909f09360a8c27384ed033a0e1c229815d01a2166c09881d3145e081c0de831307de0fea0e9c61b1fca12bc2bb833b107a173c48141bd801a167c24d8115009a427c06a820f09ce07b421c82f5040e15d418985b90f9d06760298055073e01ec7388f6f0b36074c1fb80fe81e70ef4079815d85c2427a074c11507a200342d1804d03da07bc75e812b022a03541de8f1309ba3f741079065213e03a4170815d01e61fb415087ea81e708e424786c71c4503a606c80d1062e07e449040a7822a01340068f1307a2029c3e6812901b2034406a8055033a208c0268fdd110a139c4a580f3085a029c2d190270f9a13b41f887c50b4e06f41cf86bd07020a6407441bd88d619646df88b282bb01fc408412b822a0f4402681ef03da003408a80d503ae03047ee812b02ba075c0de886919bd06f60d485b90b6613b427381d700fe0d743da8bd305a6224c2b785690ace08546458ce514be1a54374897882bb0574606835d1815057615f847d096e2b445e98cdf186e019c0de412b822a3f7402681ef03da04ac060804d03ae03540ae82bf0fbe304a15fd005155e2b445528ad3005e131c1a9415d896a12dc676412b822a01340f781ed001a0364068805300aa075c0d4812b057e05740aa802107aa21a43da879b133d0f56287838390d21ed20aec0d500c6007403d839f02ba1d54060891103621a2c33186d1010e2b445708de515150afe095804d0eaa06a403f811503de003427384ed01b2034406a8f1300a601540608383057e018c100807b03f214d41cf83dd02f604ec0af865f15a22b847ff8a8a870724745048f690e0627fa15fc0210ece1ffa14cc2bf112504ae84f8115801a01340f781ed013e410c0958fdd09da0a641c1872f0ad6200403f8725051604521c1c04d03de04ac14c8fdd00aa0e0c22383d507ea3aec392444780fe0efa1fac3d51d760a421c1c12b001a027c8218fdd110a200214cc12b013e0e6c14c8f6f041d0a5e25a81af0d121c242bf8f430ab632ea095c09f016a013400681ef1f9e410c06e80db033e04ac14b8fe5009a0034095801f21de43e41c183f51b890e0e141837911250a5e00f84ed0b6616e414b82830aca140c4494297803e146c3b8425d9f9219420bdc20f149a07f4183412b809a014c02a812b20ca0082095c37b07350036095817b01260974006839a84bb01fc00284bb016a43aa0bdc07f135e013402a8053004204ac41688af03da07bc0eb809f02f63f3c421883b0cde3af4354837f09e23f7412e84b9097637f421c8e53100e1f9414b82910a7e213212ec12b00fe22bc02681ed1dba00141c1839a825701fc4d7882d115e0134029805501aa0f447ee820f025601e403d8f6911aa16c433d412b908601341e88fdd01b2034403f89af00a6015412e80210cc204aa12ec83b003a01340f681ef1d7a01fc41680d501a204cc1e8820f03f24184002839f1fba26bc45785ef08d6117c2f3893d04ba12e42b8864f088d097612e88b3100d1f964348c368fc341b472947df90d212d4605900515a115c63358e88889f113c1ff42a38c46189c1688571145e3b0c15141bd898e06f23eec07f1eee247a383c17f0e0d1f6e2f882cd146a37423ecc6191ba51f3e107807f051607f40fb8a110a6a254a0a9c54102a5134674984d11bc11f160ce87fc8f73168c71247a7a0da0ad23d0c53b0489107620d839108391e7e2a09082837b085c01f81bc837f13140df479b8592194a3ccc4b11d320ce23c0cbdd21591dfe30387628d9f1b3c1ab45578c0a155a3b1c3c1073d1186466846111b91d6e77a8cd304ce2ee23aac4b71c4d1d4e1e388dc8e9f0f7c21744a792ae129c6a884ad1a9d129e25284a71aa51d3615088e88e73225478d4735915a239411c88d08e672ec41338cca8e0f061407d83088e0b07fc10643e9803a0fa449345a79dca169a369c1c11db91af60c881630f991abe5858279152916662cc8904886b10d40ea46ad989609d45a1412f803a04bc10342a3840e244c03a882e83eb0a8c40340e9821e3d3c074414f8302053a0f0c1e103e9058604d81608cdb1264461423d8d7208f2191c1ab064504562b481148c6b18a433645158c0618d20b9c1a70a29053e0b9814e8d3f0c542aa467184a628a4628414387c605140a18a8a8437009c10d41678efe059a20fc109020e00821f1cb5b19b2050456740e981d210ba129c65704a60f8a1efc61907bd0a8e1518271083d0a8e151841e8caf09bc136827116f9194e02e82548ca3371c1da852f06ad18ee0228d42809336dc30880488c731bbc0b146258056009c54a461d856a377c421422583860892305c0ef112d17f60f7804c8bdb073419345e582b2054430945cb80263fba2dfc309077116de5b682791a4d0d4e01f83528b53))) (q (q (ReplayFast.packedGroup 6 0xc5413e89a512de137413e89a5125224ec14f820a84fb001c13e84dd053e187c18a862d0b92204a105c9cf041627aa32fc1d710d118e629a886885670b1c15945ef82fe04b426045e7801a01622f1c9170022057c20b45d3813604a406b45cf94a2441a1efc3df124d16de25687da81c70094071429d8ff20a722d8c5a70db1167e344870904f224222ccc2c70d0104962e98124829f0b1c0a7438183520e021f4c01307d101be163806e851f18a4147457f855a013204bc301012d0cbe006832e80e700c403942d986260b620b3cf7d02cd156625a855885eb06a417a4351899a0d422bdc37710650cee19d90a48ae31634852415d9efa057218fc4bb0ade00141c2831e87c7381480041f58b8e07d20a1c271139104fe0a183e315b604fc5b2456d83523c747b388788a23003419344598ee20a0a218c00d00a110a600686f287eb3d142e3405180a2074a1bac0b303890d36215842909aa0d52196c52f07660d3414187ad20950b7610982dd041d02e629783b3052614bc1d984cd0a9e14bc6e380b907660d3414183b7065a124c3d487ad092d0cb60bb8f110f05094e76e84d91df9092e1258b8706d6094a15dc43121ad092e12582bb153e0e4c1968bb685772edc15d832d86da2ea215dc2bb177214d419c86830daa2edc255837485770e145cf40838182020a129cbb70497092c5c3832d06ce2ea2125c32d1752003400283f503ae07b40f78b4b1dba2cac5b58bb9121a1acc1258b35035e3f441298209153d092e3438def0d061a9c5a584b10a7e1acc6fa8511166a2e7c24284fb06f63d9c1c684390576015c12f824a865b00341968b87072600141fa8385153e2ee41d181d7173e27c487686da865b0cb400683fb03ae07b40f78b4b16562dac1a586830d1e172c6f48459172600fc2638a5f1176399c10a827b04fa2cd402b88a105921e1c731878288b30fec5a581ed16560d2c34186d5001a011c4918fdd0f5a2e7c1d18a9f13e22ee2196c00d065a07b402f432d801a15242a38b4b177215bc5c3845917262cac02f84c7007e14dc4b081d703de13942758b6b12b20cb43418b9f0d1e22ec733827d166a015c2b68e708adf0f3c002445997722d2c29b8293124607b45cf832d16550dd627e8069037a1e641ba839108b22eca173c25f00ad073e0e782e68ad7221c15a43d584f227220b1c17f02ee058a1c1c7510e9d0c7e81c831f09e10b1e16383d5000e07641c142c7858e273c1ea89b3134a0f543da8269117d14d60eb804c87ab01341ea8535058e187c31681ef0b8114d61638f4107ab20ec0c3862d08160f52163c2c7009910f621e8822858f075c4ba8382857b003415e88d4824b049416342bd857a074a0aec39102ba3c7a28dc7ad008a074a1fec5a707f9137e70087b689a701a44b344a981763bf2247d059130111960138e8506711116129880687ef03b43a48ee687bb047c1e5428f8c320a3c2cc42d589a6109a0f5c1eb05a90da605f8c17001a0db460c40bf81aa083a02bc05719a20da41b68cc280af015c1b4800d006602fc65484bb06b700142f18ec51eee00cc108c5cb0b7d02fe02b800d00660da4661835b1d8a32ba02bcc35017e2f3c0ec805710d232a202bc05700b70034871405780ae12c4669405786d2330c6578c35017e2f3c0ec835b195200fc2638b59005606c44f6868b042a003402d800503de325c13782111456015c3ce4211871a0e2c566821119990da61b48c34865b12c4196834a86d302fc5e78369195207644344369817e2f3c0ec8393070a0e445668cd3197233341abc339096213f403481bd0d061e6436a8f06817f30d42318cd1017e14ec66940bf99a6118c66880bf195e0d5c1b18cc286af0d5c2318cd1186a07941b48acd132e13f41c28cb886d30e4c1ab40bf986a0d5c1b48cc3017e32e427e846319a207944cb83dc86d302fc65c8c3508c633440f28df70e26111438d40bf817e30d41c28cc3018e0e345664357986a118c66881e5095632a44ac86871bde37d41af8cb9195e118c668836910ae330a05fcc3508c6334405f83f7195102fe2318cd1186a334c02680bf06ae0f761c98acc86af14ec0f2824589560f7205fc46319a2330c05f8363195d02fe0f4846319a230d4669853b008a079425584d906ae37b47af80bf042a091435186850dea06bc566820918a1111636a868d00a23e7c1d186e487ef01140f289590d160da41af86630da2330c657885707ee3cec2228acc88c707b402644458f2e32e2216c3930a9d0fee006805e87ef12a45ac43f59c3e016a0abc1e90099053e10e8041001e053c0ab861287e305040de43dd8672265c34284811ef50f56215884287031da483743539efa190c27384ed08c50b4630c8e14857f137c2db42a380fe3ddc3bd90b0853318e40b441d383e201320dec0271eae3f420cec64d1d0d0576094804c82ab00cc02689b503e104c62e382f6825705ac78e8ef2822b3b7473040f3836e001c0d3857a81d307b476e40c984c6287a053c2fb1d4d003604f820f009a015400684ed014e00141e880b51e7a014c0f781a9013e410c06490f90772242c2c38fe48193045c7e487710b05029e07480c9014e04ac08a80d901a203541de804d001a13b4273820f20ca427c1e8819d070e03cc18981f705a204cc0ff859b112603dc0de40f3841e07cc789881708a6) (ReplayFast.packedGroup 6 0x1c40dd83e902fa0e3c0c78405063229ec3b6418fa06610ac0c290f282fb108420c8477073101c6277804b09ca13ac01c807f1eee14dc2a48547072a187c21084a309f6142482d85e90c1a1a5c1428806809713bc27284eb007201fc7bb804b0a92151c41d861f072a0e2442186350ba6416a025c4ef107613bc27284eb007242a403f8f77108601c41c7804a80e306ec8548421061e1ad201cc07f1eee437c1c68393072e42a442180390097143424d83e71f9205f416a4039a152437c42181bb087601fc7bb83e9007201c43a8867b00423f2402584a31106193405282090e0a069409c818e88e7084c10782fb02be1dba145c28b060d0da6067897a82fb05f40ba818506d211ca163c83b041e39c41638fc885ef159417b43db9bbe0f6a303c2870d691546182865d1ea513463ca845b08ae1f1a1ffc0331de2179408542c385160b0a1acc26f06b10da61e790f2850b0da42e282850aa10ff67fa87ac81f3322c33e8b5c81e3027c10980cf8ad21bbc30386030bfe06ac35185710b161a9c31787650ee21da435580f911e60bf412d801301e237041078697019e024441c8a4304721efa07cc0f90e820ff426883fe8d5715a41648a0d003a0e02351c6a30d4f0bf44b746a39086377c17e87408d2f0bf434b44f3897215ac27946978ad2172c12d469580fe3ddc3b24631842a00543b4443583e2011421a45519866099c5a445318c0617fc25744d389de20ea1eac94515010da6017802b16790c6663a831196860f5462a42c780863bc2150c4d31ba108f606d80b5088d089e81f844683c3171c41d41c18972159425141878a6a0ce20a1c1db028504a60eb835680cf019c034836881af2dfc1b28b82817729442a840b3808e16fa048c0910099026e40682a10ffd02460c387f10166005441d809b0382035c0cf800d02523ae402a8157031e171c0ab80b30c6215e47a280910ea202ec4af83ed0ffd035e3f8809b1076290c18c815701ae003416385c681af027c0d1409b90761fc45218319002a026c059822703ee28bc2988623047a035c19d83071c71035e0598227145e027c0068fe303c2084a04dc7f10166290c00a819f013604a472d857901ae0ef42298311053e385a188c0b3145e0c4411346819e26013233ec2671c8d19be2588e9903611986002804503e1196680481f08bdf17bc125865784ce015a2f7c26916990b1670982c5024221d2003c0070bdd194e003901c87bb001c1ee42ab800e0aaa2f2c0070bc90f2e00383ca85ab001c16a4645800e1b3a31dc0070f350b5e00382d68c63001c3294105800e0412169c00705a50176003805c810b001c0424503800e140a2cec0070b3918b600389528c57001c4904627800e23522d5c0070b550fae00383ea8a2b001c28a461f800e19f2067c007019d16b600385ac8c27001c44f4611800e1caa260c007098111ce00384728bbf001c36045d3800e1b322e4c0070d55064e00381928587001c1614579800e19622b2c0070ac915ae003862a81ef001c07b4555800e184a287c0070af11406003855489bb001c28744af800e14020c7c007031d10ee77b83e521290c3e003807f1eee381c187843a891721dc22b845b120d0fb612f826f16aa2d3c1af8b5086c7097c1378b5486b309c4125431786ee184218aca4509c10c4e2cc804c862301fc2998fd9001a07c2163c58b0b0a0dd2061c0b30d723b6c0e080c303f2166a15ec5c909da12ba159c45b06b109f62d18ef684173c8400386450efa15320f0c1f7148d07761a08416836f07745bc846316422cec0ec81dd16f206dc5b6821307262dcc5bd853f0962001413583a3072e0e345ad8b7716e224d46fa86570e26299c36a837116e907760db8b6d03ba07845b941dd836e2db471c8b7b07260e141c88a8d16e22ddc1ab81d703ba18ec59041e19c720d8c8718b6e836f078423181b683c30dac5bc41c38d2e1a3c0f041b796422cec1a5868b0da200bc3938b7a825f3df425182070bbe04ba0c5c03b1451061e1708e388303070c05b4179896212ac64140dd88160eb204cc5e910523802003c2b3000e06dc318818b009a026406e817903e2438c09e800482f3037404c804d06220acc318818b062a0ad42fd90e307ae04f61c283ba81bb02641e8862d030e05e4026805301320acc06a800d006a0374313831306221f241c8813d0ae241941098415013a0c1a0bcc099030e060415e82b3001a0c4406e861f062a15ac5354099809a03740c581790c5a082c02980db001a09f42238a6506ca28f48238a6b07d2026213ec2b30c62062c1f6420b84160c4418b86310c3e15443c140dd809a09f415983450922122c7a28627062618c430f862d062e0c4404f8e3901ba083c1c88207113600442e9427d85660d142458f4506220c5c31383130c62187c3168de9040e083c1068397014a226a105c0070416077413e89c684d707bc437420b858e24ec10589a904d6273c4ee89a504ce13742de880689bb0acc4e3836d13760e141c98391136e272c48a8357138509ae163893b04f212d413589c704fa051c344859f0e1226fc79a8f43134909f615981d710dd09ae163893b04f212d4015800703ba3834344859f0e1226fc1358f351349082e13e820b053e3d02105c20b138e09f41598f3d12ea103c2c68f631276270c137880284fb0c547c4420b8626)) (q (ReplayFast.packedGroup 6 0xb0e346900085830e141bd8447156d0a8686b8dd1086617c455c8a671581004687180af003a00440268975158207a4550826b157a1314871803508162ae42438ab502160e1472d4179a1c6030402681d704d62afc0bc851682a7054c63e428584ea09dc125427f833e135a114c27105cd077e27a803709e104a67bb80350b9604a20eccefd086d06d61d98dc706a2045c1844187897641ac74f84f0827f366c5859021004e366479f8f9e825312ec4378005006e0c2487541038062084a073c1e509560c52044c17f087d016e1798f9c807b12c40de402583b2016c1c2839314ce0e44014802b007a12c402681d720021a0c34386d51bde009456d8ad5155e2b641b88ff10746001456e40258052076402d839114ce0e4c1c2802b007a12c4012804d03ae40043438def0d16198c34186d5011233fc39b80c121c50226258835713e237d462083a30a76001468b403d95be34046898d1901c204a2012c1d900b60e445338393070a00a4258802515b62b545578ad908662544341871320023fc40eb886f15b900960ec805b0722299c1c98385096200a40128c3f01ce33f40de81d710de2192012c1d900b60e445338393070a00a401e827504ce009425883bd01c2040c09f8551191a33540c3808912ca030460785cb1419061e331868b030d04fe6208cff037a075c0f2886f1a2d040e0148267004a04fc0a08cff192213f42b485a70dde112c29a883f0e8e19ba01ec029004a12c401a8103036a1a2c34383a51bde039c0a080e119fe0cc47f8803d0bce345a0ecc577070a0e4c02d802903b22b7c6808025072234640a082291ea507661c8805b095a0e4c01481df155e310461d8025028207620efc4ad03be2b6c67f802509fa09e40da83d30d0614ec36a8d1713e20e8c00241df83be2b5410ec21d0453198c34586fe843b0504012808b001609e44e941df8be212b46e890db0e3507662f882a083770094094c1410aa1016e68f80290722346c2588c4700b6075c0f2886f1a39016e1c28d0307260fc457040298376016c5b1802907222d72014cb690376016c5b18029072a2a2a014c05b16c600a40948b3900522d9c149835f16bd00a601481bb00b62d8c0ec8537070e281c5b041d9801a0fec0f68b1f16720d2c34186d50376016c5b183d707460e1c4f88b6083772ce40ec8b6703ca087459c81d916ce07940dd8a8b16ca016c5b18b6906ae0e145b041d9801a017c0ec8b5f03762a2c5b28b6900b62d8c0eb835716c20e141ae8b5c83b32da459c81bb15162d9402d8b630526248c0eb835716c106ee0dd8b5d03be2d9c59c886903b2118c58f41df83760dac5ae41bb80b60e4c5b1405b83be2d740dd836100b62d7a0ddc3bd0375077e19e81de843b21a45ae41df86ce2d72094c1d702522d740148b6916ce3e7c1af868716be37bc0f8885716723fc45b0412996d20e141c88b6116ca04a402641bb96ce0db45b1418f909218ca0b3c7ab0f2219dc3d941658726084a09ccf2114c104266c985f31b29023e0cf81651efa023c0b4810902cd046e01b854e810f150429f8b1680a30f4402840678182019c0434105820a045601b83fa820b0414324871e820b01fc7bb866d072a42c4324854d0a460cec79080950146029408283bd1092013408a811b053e409c41e8823056621ca08dc04d00fe423a08ac07f055e423a082c07f068d03e631085a30c8903be0ef8abc817742c4257407189aa0d3c1f48020809701041dd4039806e01fc7714037807207b4277804b006e210c41d807101761aa41148473021502ee2778039009600dc42181ed09d6139403f811508e60b1c16d83cf043a0d52038c033007100de01c803709de01fc7bb8843014a02543a88071079e02ec10e834c817700e405280ef207901c6052883b108601fc7bb81bb07d240f2025c03909ca13bc1d6840b0076210c03883930376012a038c4ef007213ac1d684e50ade046a01cc03909a603e41a184ef00e202ec32681bb215213ac272807f1eee210c1f4804b08060f9c1f28065094619ec3a8811b071a029428681a503fe04e4082417d8b96438c2df40f9807213bc03880bb0c9a134c52884eb09ca075c0be839b1086083c73883e70582377c13f8807056a22641b380f882fb13bc03881bb09a6139403f8f7710860fa404a80a3004219ec1868fd680e315bc01c83cf03de14dc27784e509d6294426985490c3e01fc7bb84a309f6172c7eb817d00e200c43d68389084237a4421867b0bc218d405281ff0c0e04e40d2855480e301c41cf417d83ae0e54434817d1336265c547826f15a105f65c2906d058619f4653403989de20ec0f780388237210c0dd83430096100c1f3839d00e339c4107404b80fe3ddc025403989de210c01c84eb09ca01fc7bb853703ae05f40dd811b0fca3114038834309f613f410784a318760f9c03d8926823713bc03f811b18e60f243c7411b83ae00e443484ef09d6139408d884300fe3ddc29b8b3d150e0d0c4cb84fb09fa083c2518b4100f61d447e4417d83ae14dc01c84eb09ca01fc7bb84ef0a92151c17b84a309f601c40be811b169105f60eb8537007213ac272807f1eee13bc2a4854705ee128c27d807102fa046c543417d89f614dc0eb899680e32abc4cb8c44809740cc493837b031d00e6277883b009613bc27284eb007201fc7bb81d71086) (ReplayFast.packedGroup 6 0x3741c5828281bb3ddc0be40b3883612f42dd85b50b0e0e741bd80dd1eee172c3b880b3004103760ab8213041e41943b8862c800f15fc0b583d901762444135829f004604ac5338165000e013402382af03d2016451780dd0c4a08f41df819f05060e2c09a812306da15ec2d48c7c82471cd42bd824d0f3e217c467812311c104d61b68fac81bb0e4406c80d120ca03dc09a400782ca2444135812b14ce24e405d8023000e22142d18175030a12bc026864b02d20e4406e8fc320ca05ec315400782ca2444135812b14ce24e405d8023000e12bc32581690722037406c80d1009a03dc8328053026b166c13f817a800f18640b28911025602ec0118169000e03762e58f7701ba0f5a003c57f01b20344026805301ee0fac2608137000e04d44628f7c82d304ac3128169031f43bc22341698c4a04ac05d80231eee08443e04165922209ac533893902ca100c2b84165922209ac5338e250b460b7c2fa83f8825724441358a671fc502ee48881650a4602ec03f8f770c9209ac0118fe3097a04aa0b2c9110c9209ac2a641398056009c54d8365152104ae0c78dc0817709ac2d086490a4a02ea07cc5870ee2143a079c6431db203e407990ca824301444af411f89ba166a071c0b10225034e235834481271a04403866b0d02024c069807f1bfa0efc7fe884e81a7027c40e4093813e1a0410983010fa9023e0908ee880e720b4744406f86da00b2036c283088d005e109812b00de10540db8409002e01b40028f7d011e013406a8157071a024c22381fb193634c469b8d351a5a2f7c2af802b00e503363e0802c811f01b4002839321c6038c11a406f827201bc10980a50dc101be09581390822102c0368035009a014c047806f069a05d40c2850080df04ac09c8411009a014c04780351efa084c03780cd01a6166434f811e827301b4002816502d2427c09c416980da111a0b2c06d000a038c0b28139836e1e0469c8d35039600b401580e709063cca071c3bd0a9e1f02022c65900bd005e03680050256005c2e38e51082a1024207858d036e01141c98169070a112409c80c10fa634f469d8c4d15c634bc25280e2827301b40028017008a04e41eb404580da001400b8045088e1f042a58a60808b005c095806d000a171c207858d0812394401a8f7d1a66011402390e301fe023c3e9404580da001411a4017825606b40368005081600d47be8289002e011c0228273112e19fc44e4289835a013477882131efa29342cc427380da19820d6c06d000a084c28d806d000a06b425e812b081e102413988431efa109c14d82d484e701b421840e38a76038a11ac2731a6903b61da844d077101b60b2806c80e71314283406d82563df4109806d046a0d0401a838d072e1dc4153807308360fbc1f383090ca101ce1c682a70c5200d4205893305ee03b42be80728127034c04982da846b084c01a838d054e0a22036c213025600d47be897514ce12f4207838d054e08d41968f5505ee18a403642f7924e024c1fe406d9efa01b42c1892707be045c14dcecf104d0a26419805884bb097422c427386ca34a211ac235076a159c2b48706835b171c2224187a02239fa095c1651e7a1e042a78838822712e40ef4101836e09bc36e404b808e012a06ec309027900b602680dd04e631d47a2802c81bb03741398c75005a12f40898b43081231b4070840f18de075c0808c710956117461e81870d5a099c61580cf12f60ab409587d2830f040463884ab01ba2d0c1398c75005a102463680e1130904061398c75005a03745a18101187a061c0eb8a67103631b407081ad1309061e437802c820309ac016c27318ea1bcc25c80dd1686315401682f7187a206c1448673020239dc06f8c6d185605ac3df87f921f2108c14d81ed030d0bde2fe86f285131a2476581d7030e1e8a139c53504e60374188427384e6013406e8b4304f2201c25a81d7055a051c344859f0e1231b47a18a3084e700d425a80dd168609e40158577187a04c443784bb04e60a2401b81ed065e0bda06ec0dd0a6a31c4255831518ea0c3c6158dc31e861cc434689e4861f0374638831518ea31cc1878535062e102c2088c6d18de156c4d687310d1a0ce41b28ab718ba011c0c5897d011e438a18bc30f00763aea18ac975061f1bcc06ec5fd187a0c5418780dd062e097c6158d3f1bbe43e43df4317861e22fc62a4315861e315406e8c6d18ea156c2fe8c3d04e212ca187c30f12ea31d2187c577061b12ec01d800d06b5037606e800d21c21efa037c06f0b310bde5188c6c85e713640e942e79a120d9c1b68ce885b7166c066805c836b43fc73183250f0d061e08a887a817306d405c81870a5621247f241b5836a061a160c2c1107208e452142c7896233aa160c0910a590a8626781de85330c5c1eb41718f1220841218838822702942358b431df204ec81d8ab7022631cc1ce83a10682102463680e113a6206c1338c3d185625ec2b482990b7616d40bb850305f6019410790671dbe0e04116411398ea2adc5a1813b12da05c437f40c38226030a0bcc56b03bd044632183b081df09ac07740af84d62af41b68ab680230044871804d00c603040eb846502f100460318179009a075c871826b04062af41608ab5015e0e4455d8011150e400434186870daa37bc15040af956a02bc1ce8e5b156e04446fb83e3150d)))) (q (q (q (ReplayFast.packedGroup 6 0x21c2ba86290c3e0242043c07101a200343108623045a055c2e1884280f30f440d4839f01ea3dbc2ee84410ada12fc1ba4071809a014c02a80d501a203640788071013a16540588827010e02f40d380bf01fe0f441cf807b00f21dac0d1817281ff02fc05e8157034e021c0788071009a014c02a80d501a203647f0861701eb0f441cf807b1ede008407b80fe817b0354107809d010e03c42ca8071009a014c02a80d501b206a405e84d70dae107a05ec0d101b218440d4800d03a6024c04e82b501e2209c026805300aa0354109817b03460a2c01082f501ee214a043c0f501e202742ca846b010e013402a80d5001a074c04982b5060e05ec83280bc81eb03c404e859508d6021c058804d00aa035406880d9034e03d40ab80f1013a02c41e88595080a3f8430c819081eb0c1c0bd81a30eea05ca05ec7750232189a043c0d5010e03c404e80b107a23f5c0388510813b071c0268055017e06a400680bd0b1e161c738884900a60354194809d07a23f5c78980f100e207fc18385ec817b048405e83d1017e06a402680f100e2034406c800d14d6054c07a83dd023e0fb440040bd817e06a40788071009a035408b859b00f602f426c8187220502f600680bd03a5048605e80f100e2003409040bd817e06a4026805300aa03540068157032e084c05e82fb1ece0ca404e40bd81aa03c402680bf053e055c006819700aa014c05e8e0b0c4e06a478983bd02f61d4410541c780fe03c44f48071001a0f447eb82c11501067e62c84651561061e202839e82a70ab40e3818681e3013402a80f10b1a1cec2c2858b01a203540e2877f042503c60a9815701e219ac15a8a1f213e180c2ff819f20d9054e41d85910b12034406c8ef90c22013406a800d00fe0f4423481c50426083c0f887631fb200940a9853080fb394c01240718422013402a84bd1b820354038807d017a083a03ec04d00aa12f41e880d500e2055c049838500fe25ec2c982b50c9e12842b184db210e01f40fc859c80e30844038804d097a0f44533800d0fae077c16a894b104d077e026839112ea00343eb909f03be210a108c071097a299c1c8897501aa124c24c82d50162084c0efc04d1e26015406a805301b2135c1c280d1077a0c1c3ba81330c4e04640ef829f04171f4441182b31089077e0268f13087a0092038c04d00aa12f46e083d114d6411c029835500e203541c880d912ea135c1c280d1026602c478981ad860e06b20e6c26f04be2d5a0bcc7ff054a1f8a017c5c7005e201a051c4e70b6616e403981a905a60af2039c5bd0972077c03984cd0996084c52680a30cf501ce2de80730b7a12e401b82b9064205e407141bb81c206ea0e5c4b7058d070e03f8f770ef6143a0e0c7770a6106b60e68016833f011c3224193878a1d0a089c1c10b72044a0c8d0331085063e1dc8389077506360ca84570d2106160198eba8303126c127820682f317fc0bc417d87920f1c3c6416b8b960ffa09fc13f005905a6464885f0f6223943b9830a82cb016402583d682b712c48424153908618642d7901a829701fc426413d917a377a02bc5ef04e2015a09cc03714a2082a09bc4ff12e6070c38941358f96116c404412b803a182a091c20d02b6083a039c51500e504462f2873c811f0ba404740fd877a063a007c00f030103e62c6811081db00d42f340dd81263dc206dc469091d033673a818c817b06a416b40578496015c13085ee8093012476e40bb896a12c46cd40b98e9a201a059c3d7019902be0c28222814f25dc24d8438810f0b84109402f84520a42011c02f004e2b9a00fc3790775006e7f1852b0a5e2122001c0b3004602e400680b50006006c02380ec8007008c05980b9016a021c00f80030046437408540878046000c05980b9009a3c4c05a800d01fa03b4473910f01763f3c82180db0ca606444c8842b017a170449c8637010e114c14f88230fa2084c170831b0d8a19e4013814a810f008c4c8800d00fe105c07f821305c20a7c07e88230fa20c6c3628679015e021c3e980a6810f009c0a580870cb502be01380ae817b25d420983a08177008c00180b3017202d400680ed0b8e404472889750826103414180ff0176142c03d8e8e817702cc0018023017200342e3840d016a03b46dc83c303a502e605c8ec51eee0ee407686290c36188c293852b0a5e17f405d82bd09e502ee2fe8fe51d8a0ee205cc0bd00b102ce0018023016602d4030819f032502ce0018023200d029e0138b04800f1e7c0a94003800e244400180230056009c01480b3001a3d24437800509763ddc543803703da110c19780bb0c4a02e41bd8dcf06f20e2c1bb821305ba029c29f865b153102ee00283a310de075c0068f7709760e1454e8a93096213f41b986db0d1a06bc6d4835904be005c07c8729151102ce003802b004e244400185c71536299c7a28a97081e2a640598385153a2a4c21990d70daa1c4c7f88a86816700ac0138a9b06da1892003c007122209ac01180b30176024c026805301ba37fc1aa834514d6411c249864707be02740bd40dd922209ac09c40bb922209ac8718138816702cc488826b004602ec7bb85cb0612438c09e8fe30a5614bc4248f4481770f44059c0070176244413580230c4a02cc7a283451fc6122424883bf01ba0a0c0c7837b11ce249c7aa40b3877e09ac059840f1fc6) (ReplayFast.packedGroup 6 0x2c1c0468d708077007431c802300a20e2c00086250a6a3e7c3438def00c600ec57b4063803a18e429a8001004618947cf86871bde1a94345866300a20e2c03f80c100ce11940d48063005a01347e790430a761e844b9859b042a13ec21c80fb080620e2028c01d0c72000429a800d00fa18947cf86850caa1a1c6f784a51bb60074028407d803a03045838d91018a2e9203cc15f042501de29985f8807b14cc757402f871635ca000c001004614d4017403b9fe200b2017c975005e07d44ba830c805f25d401d84110816005c2fe8f7d005e366409f8a4d06260d948708d5e805f00bc03b803d017609dc6e64077895609dc84b403d9b3236448788d8a807700ec4ba883b12d6043c75d8dc508fe2002017c219021100060118535000200bc7c18975061a171a017c975007600f403b80790816210c6ef83f7005d01e601e897503c101de0f487e8807b12ec15040018a6a008c000897517f200ec01e816b17ee25ac0c1809317e618742f8857f0ab20fdc5e6403d807a25d403c400180ee01f44b584ab007600b4000853b010a06ac0c28a2912fa04ec2f2841f1612018c01386f50d16198c041816a810b0a5c1348cc08003131427080e70e1a1c4400080270d1e1a340df8e67035e09ec13483f7180e0824562407d92ea00f4038813e80ef00f44ba8077041236646cb8b07004e0ce4344870912d6362c2ad874b135a32fc6c88411030901e62e381f10fd101de1078071829e017604f87ac80a314ec016403d801a05aa011c02d004600f4149403f80660c8a01ec02300a200f40748fdc807b008c028803d005a00fc14980370f0500fe011802d052600b401e803f00a200dc175827104de09b412f8d4b1702348c5f68ca2807f014467181ef007d014601688ef1a8e0144573803f03ae09146a4405981e602e2028c023007a0d1a027c10300b100fe01182930059008e026811b007e013c6718023007a00b43ce849d080e09bc138825f1702352c651803309720cbc69f403f807e338c027c1ef093900fe24e829f00463504016840717ca131c01f81b5009e101c5f2829f189e0a1c0eb803d005a0be4028816b17010146137802b02d227b411d821702cd008e02681d7004608546a0803d00a2338c28d80310b96013c0f680b717ca082452f8d230d1e1a0c6d440518bfa1272011cae7004614d46a482151a820ce4341868f14be055c5f24023805a338c0f18023042a350424e804d009e06c4341868f14be07b45f2404f8962352201ec09f001a351c0168ae70dea3cfc6a44025816a0972010c0a90476199a00ec0bf003a008406c804d0352034407b859b072201c406a800d0126009401e8939214a05ea01ec1a9003a0084012804d01b2034407b859b01260e1406a8133079601dc02a81ad05fe264401e804f0802047415a807c809f0f9c421403d8d263702012c391009a014c02a80d501b225ac26b402180e2034406c800d007a171c0108c4f00490086038800d007a171c06880d900423be4012c611083a20ea010c071001a00f42e3801d009a06a406880d90042030c0fc811f009e0092010c071001a00f42e3802100fe212a027c07f0c9e406a01ec01d07220e1402680550352014c43c802103ae035406880d9077a003414f809302ae013c09d8ef902ba135c17085790c3a0ab40cb863b1cba07cc03f803d1c2e1b2440186bf0d62205422a884704721fd201ec7fd1056205c412880b049211540928ac7007a332a027c0710042034406c807f0c2210741604021803a0e441c2804d00aa06a4029804f10f20084049807107a2035406880d9001a014420d811f002201dc30e9103055a1722028c3bd1b8220ec6ff893922064294411884501320bc4400404f809a01c400e8385072206a4029805501a2036400680f7009e370441d848d1272113a027c0d5009a00741c88071004203640d480d101ee166c00881570126014c02a800d0682102c13f804f019a05ea027c0930f4d008600e8071001a00840f0840b0261008600681d300a200741c881a900e2013402980550b8e210c0f081dd112e210c83682d5092608140ea401d801a036406880d5009a0154029807100f2021c010804f213e0074038800d094e01340eb80c10276400c06a800d0c1d00761c380d501a204cc00e806300e20f4402681d701b201fc060861100ba19ac2348605010a21a44cf8461033d017606a809302f5013e06a8213035200841008945009a01c400684bf07a229ac06c80d101aa01540298079003a0e1c09983cb084601742d58355092a013c1ed807f0c0a01442ab88c50bc611ac16084e280bb01340388055001a24e441d841d1d5a042a010c08701aa008439682128043036406881a9009a0154029802101ee0f44048861900ba249c535405d81b20344026805500a601c40d48021023e03dc20e805c8123013402983d10b5a024c00680d901a2035402a807100f206a401080f7023e02440ff805d066e11ac701405d809a01540d480d901a2014c0108071023e017445987fe812301c41e8800d01b2034406a804d00aa014c03c84bf010e06a4010811f00ba03dc1c3818901220bd4103838320c6058417e82ab08d9024603f8495093641143ec812f040e058417e861f08d9021e0268071001a12fc1e881a900a6015406880d9042a07e41ba8021023e017407b8f290fb2)) (q (ReplayFast.packedGroup 6 0x64162831b048e1b1437e8099031a20da04cc58b0132163477c887310c60d24110410390320b1400c880d048e37b441a408f85c60bbc4334019811e3bac43a40138026040a007c019001d045619a804c8223105c0c5841a81f7044400840ed8b46028203fcfeb022e2d1a025c1150fb9007e06c9078800b21bc00284bb04d63cf400e80ed01f60104273801f0b0e012c1c28fe50771012e07d8f3d003a03b402084bb000a21bc273801f0b0e09ac7f2804a803f01fc04f801e81f703cc020831f01f5045e0a6802c822709945a7403f8dce00fa015c6e70055019e37381c0808b1b9c033400380060112087c6e70225042e001816a8213000c0be41038dce04aa080c00302c902ce00180b281ff000c0b840898dce022207ec003053103ee001812881ef000c26840f58006137a079c0031f8d03c6001851a81d31b9c26d40d98006172a06bc0030b49035600184f681a3000c12840cd80061b82064c6e70c250316001878881871b9c2ef40c18dce224a05fc6e7109102f6373877a81771b9c3bc40b980061e9205ac0030f3902a6001878281431b9c813409f8dce1dc204ec0031bd1026e373876a81331b9c3ae40938dce0462048c00307ad023600181a4810f000c3d7408580061e1203fc6e7094501f600187bc80cb000c3c9405380061eda027c1cd0ac100fe32487ba806b000c0aa402f81ae0d741b58b8e805714f409c4025808e000c027401d8006438a008c0031de1003615a805e800f026c5214003803a001c0018428800f001c026809f006a4194006859b042600741ce818303d2014c8218fcf005e111c11380b50ca23b74141852b08720b7407d840308f5003604f8035041e00bc001801d03fa00440ec8446800f00bc006838b004a001c23a802e804b0e2c02681d7013e0094001800d0056320c6428abd129a31f2015c04d013e00940eb800300562b041228c868057009404f804d006a000c37581e903ae00ac55f8bc91fa213147bd86848057009404f804d041e01ec02981d7000601941d385f1004e00ac2288a87007e2ab2032c04d013e075c0018245157500d602681d7013e00940178003001a030403e86eb006a31146218aaf188e14e4013816d074e30ec1c58c40806b0094001809f009a075c017803500ca2b0464385390489019601a802500061bac03e804d03ae027c01780c104e206bc34486870d0a1c246f7865500ca2afc801816d18d20e2c63f814112122d244b58c7880cb14e46ed4035804a000c00686eb00fa01340eb809f0182320c6428abd04e23a2c0b686890d0e319c3848def071611bc63e4025813e01f4017801d006a111c05a84bd14ce25d47a28065001a01343eb8fcf2086074c029802506f60de42cd83df03723b644854065805e007402681e9041e41947e7904300fa25d453381d1088e01fc0328edd0a1610e407d859a8107187415a80c9108501f6001800d00f901fe1cd81d1073901f600e86f280ef01dc10983930c72349203bcd35002e08aa036c7811071017e03f805f006e3c84530806d00fe017c01b80450a9e173c1ea910680db01fc02f803703e2153c300807f00be00dc02287e112bd005625e836880030004036811500020cf400a802d04260e6c017820f0bd61e0a00ac001002a0d745754015800201b403b8ad7042a005400084cd1fba00341db853306f2044c585827108e2272203bc02d00020a4c0f7806d86d62c1a000cb0900022a540368b0b0a6a051c34586750d5e3edc06f8ac500161a2438486830daa27845818ae7059a17c4582838b08062bdc15d88bc80db000454a806d00e62b5c137807701c22c0c5338ae680ef14d40d9406d960e2b9c036836515d501b687180030059019e096827d06fe05d40504063898613145f14059820209b413a802880ab12d40ad403d971e099c656401b845e2e92001c07f003a000c752802f013e003471d804d04260154029844705c23b7429982531b720edc77e84a9007a01dc0ab822503e60dbc2bd806300360f1c173884d00b2045c1954063878e21b447688fb08ae049200dc02f078e000c00e802f088e013402a8db91dba08940ab84a9001a052c08b83f48007027c1098063005e007404f9043001a01fc0338157041e111c87480b5000601b403e801b21de0a0c473837b06f20f0431684390b76020c1c5836d06ce23bc6528d5104d22012041c02f001a0db43e98cc90e96369200dd065003501f687b87c304fa15f2036c09f005e024c832801d009a111c05a90e91f9e01b487b87c31c9e15f40bd851f07e6166a036c01d013e0034017806320ca111c03683c103ce0a0a036c01d21d200bc006807f08da122c003883880cf00bc03f83bf00c6007404f9043009a0034033806d05060dec1bc81f1087221fc7af406d91ce1c82033c01d202243ba031c06d00ce018c00e809f009a0cd4017800d00fa1274223837b06f20bcc7aa81f108721aea03ec01d001a0134017904300fe07c41078f670a160b2441c8341052a3d7c07e406d803a013419a806d005d019e00e809f009a0cd4049904302ae083c017801d00fe019c7b38283077d019e01782c9056a0a7407e4063878e00ba028c3951d2500ee00e8e30805f027c006801d0c72008c29a8001018200ec5848d97174e24b4255814102da00bc6c9403b801a007431c80230a6a0304028838b0076) (ReplayFast.packedGroup 6 0xa1a024c05f1c6a1bec6de819b11220904024819311b1012602f8eb7119638d437b86ed00920dbc754837711c501de03a8d111d6e017c71a86f70dda1bec0cd807710aa01e442c804906de0ddc754885c80f321441208dbd032501de75b805f042a01ac3fd8e350df21c2c71086f70d62066c31e81490ba2127c33b8f010102037c38789890d3501d6403816f055e3c440bb864b0e8a3b444004033814a068418090af006603aa034c04700b9015602a8ab880731b4c01c405b911601a402d8850801300243f3406d801203f2035c00901ad01a600480d080cf002428a40658012049a031c0090169018600480a880bf00244024013819a0294109815902a2048c0098107082610541cf807b0185004e02f80a50025017e00482c0802701e44ba8009106a02cc332801280ab001455e80e10022129429a845d155e0074077405386ee00e2028c4e90bfa08fa01dc009012100e600480b2806f002442640118022316401b801d18c500de0088c59000a0d946414011801200e46228011190e00dc25c886903b61d645e440118022311401cc5fd006f0dac64140118022050c5e4401186d601340f68c82801b039418286828013013408d8009020a210c00480371e42046c018809d144e0282004c0090eae14a401b819d1e4213e401c805f03d21c04086817f02ee01d404d8011001a058c0578467027a210a01cc009006e067451181a28013017c004821303d2083c2fd8037220e020a004c0090236251401b8f2100be027406c82ad014e29447f480f31501002610782130a46002404e80f320de125c83382cf006b02342aa4009806e149c00481d70a6e00d438c82450e2d00d6109861b006e42c421a811b021624442928fa9128a002429b80e706d6018a013c38900a1002e55182671509002602f8037001210b401a80370a6e075c01c800b1282368c0348027001200ec23e805512ea2ed40a08f530436197413382750daa333c03b8597019e0a046cf403b806a00dc29b81d70072002c4a08da3037a05140a0807702162ed2005c039004e00d4004803703ae14dc08d83851afe360c1d38339132e3614341868b0d0e12144ba86e30cc637bc5cd8513028217a4045828100160f846bc4039806e080c58b800903ae14dc2a7838515fa084c6fa810b0e360b0c54d4035801200dc1c8854e8013002401b81d70a6e046c05283891f22197c6a78d451bea1c6c34680cd20022e0a004c03703ae14dc004865f1a9e2ba44a08d44801300dc0eb85370a9e0e1c01a8039041e142c03d81e91f22084c08589110cbe2ba46a68be717060ce44cb81410d1612048018663011600244f68215046e125c21c855d0ff900e601b865f18ad00d601b865f1a9d004e0098fcc8053000c01a80238052008c02f81088053072c675805f013a30dc23188b101222f4c1d18edd00522b441078fd10d061a3c36a89f119c20f04285838707520ddc8338ce719be196c76080f68053118c02f80911dba2f4c4588c37005233ac0188a27072a02941c48cdf19ce33840808699099214ac08a8c0b017e082467686710b6d00a60148ceb186e118c0268039012a00ec011853f107100ee0188a27106a03b441d4029839633ac5688029186e083c231804d116200e47e886830d0e1b546f788390a7e008c048803b1076338427382d30756043a014cced15a2072c6758c370426118c02688b100723f4434186870daa37bc41c853f004600ec07d8ce100520e1c10e8ce6806b000c61b8ce919d607944c3803500523cfc8004003800a000a025c8070033006402580530f7220d2029c5fd00a5012e0298ef90032190c07c84690c8e225402586091c5a17542eb80c1056201841a1834103d6095c0648ee50a0a044420d893d01d1018600c8ef901b600cc4c040538032190c7688739106900fe026801905a20d4c712402b8ec2013200cc0190056190c257858d0b4620d2015c58b0b0a027c00c86430056114c30682e10b1a05bc3188695017220e43f885191df217a43e68f590c7a00fc029831d01960192029c2e108ae392c47b873f0d8a1afc25286df0d3a014c03e852100d602b2029c6691c9500fe2c68a42805716340b785850b1618c434a80b910721fc404f802b1eb2008407a402b8b1a16142c58695107218c43f8809f02de3be4015806510d621c40cc863f078a38fc23c402b8b1a05bc2c2858b0c621a5441c87f1013e00ac177805311e20f1401f402b803216340b785850b163be4321885b119a00ac17082e5118e019c306845300c1019e31784af05b207fc05d4061810e027c318869511ae1fc441c803f9c7e3952015c58d02de233477c885b032a021c00c85850b16190c2f4802b107203543a98eb11c96114c22b86c50d7e1b0c30688db0dbe1a7438e803f095e019c28c863111a6150c2a287f10e2a12940358e3c807f168c1be80ba805716142c58695038600fa00cc58d02de00644668ef910b6176c46382e50bb2236c04384571d620a8c41c40198bb616340b78ef90032023c17640198b1a05bc00c86b10d7e20843648e23053e05e401580fe803316340b785d90bb617fc2e6858d1df20184410808f003206dc0628819058a09840368cd7079a20e405e855280db3be42c685db0bfe208404780190c4601cc53c806c80330ef477c858d0f9a17642ed85cd0c82023c0818819053e))) (q (q (ReplayFast.packedGroup 5 0x460e88005003214d4008875f00422a1c5a28357003e2d02010c1d114ce00641338055185a30bc0dd8c29003f0e140374015802a15fc00f400f8006001c00280190a6a003c7d686f10eb614ec00481e90042092c1348b1d00462a2410481370461008e29a8244804309e432b400f800e003c1cb838d003a169c2d8841b1069003e003800301b202740798043008225dc2468573068a106c069846908be025c14540038006001e00c8535009a042c01680070bfa008c06e802100ba08240208047001e21a402285c48043001c01180dd02ae17f4010809d060602c441384971dba3f5c01d849c8047001c0ab85fd005a042c06c8019004600c410480b700c20cfa011c0190bfa3e4429a891103620cfc43486151e7e1602003c02d0216006429a800701e2008c12f826f10d22d3a003c10b005a00cc00c804f0042083c0038035005614ec01b403580ce038a003c04d007200d40518007005100d629a8019009e12c448881b1006a00ca01cc019009e12c429a8911036200cc76181ed006b3cfc015403380321b2c12f826f166d0086016810b003200842fe8424805b0364026802d1ed641e41658035055200cc4b4403581b200b483c80cf013a013401a803101e2024c071846309da019201ac0d912d200b608580d9009a006401685fd006a00fc01c805d04120104023800f00a2011608a849d031e00ea01fc2a920ad00e6085802d006a03641478157013a0ad4107828d0592098c12d849503023b747eb842f108500d6085802d01b201342bf82af20be0954164820f006701740528034805b00641ac80298a6a21a4014402584da0092015c36304b1008e29a804d03de00144348022804f009c13a8232804f044c0db402584de06da010c0570033021400c80250095006600c802500c6017c0088027005600842fb88088057017c00c802500c61ff40cd8e791c6d009e00c87ea804b009c0128808804f00ac4034025809a00643f58807055e27dc2f4805f0c7a01ac01286fd026a38d2012c23b0a3a1a843918eed043d006600c803908a60094403802b026900964fb8f15189e0c04019861b03920ebc85740198096017c3fe8243002200e440485f7003209340d1806b005a009c1c98307110100663fe805f0486006401c845310061ffc77080a5011207141a08053073d006602f87fd048600e4229819b0c7a201c022813b21aa115c00c803f11c602ac46c8e951d2e0c1c012806c808b201c00c8045100600e2022c7cb100e1ffc0228800807f016c4484039809a00fc02f86b70ffa090c01c403f80be01243fe8eb105c2201c01f82e1041a07dc0e7404980ea01dc024802b056e) (ReplayFast.packedGroup 4 0x140e88213072600345d784751749003600c8001002e09d41b68365003a2e2a005c009000e002c006807300d200ba006c00900e6000400c827500d20c9a005c001003200940144009800623f4003c0010425000e0008019050a14d400b8869057d000608580070002000c1c9800f002a001400c800900360d8400e803c801314d400c8007001e000c00a80010726002c002800d00fe00ac00481e904120db459781371649003625585350032001c0078003002a00041c9800b071a00141339001003e1a1c29d8def041237d46f98c0480170014037875e8003001c001800f002a001400c853514ce0744008802300020e140058a9b176a422c1ab8b9a8017006429a800d0a7600240f4824509562a240058a9715322a4c26283330abe250c27e8f22801b2a745ab8733173a2eb400686f48003001c0078003002a074400280190002422c23a801a8003001c002800f0006005400880230056000401086f480030db4000402b974e0db45da4023800e003c0018015002207445338005003214d41338023070a00ac25890011e7e2b24662908b037632d2015cacb198e1ccc0dd8cb6804700641338007001e000c00a801103a2001429a801f09624004345866300422b24845801b018e1cda010c007001e000c00a8f3f0021007e667836d1981)) (q (ReplayFast.packedGroup 1 0x60008019000a000c02c80730f16001c004802707260db40fd400980020064002800300b201cc1b5878a800b002400980190002002c00b82750012) (ReplayFast.packedGroup 0 0x8071000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25967 : (runProg 6 (evenMask 217) (s25967,get4 s25967 0) p25967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h48 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u48 (R u44 (R u36 Z2247 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2253 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2259 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2260 36) 44) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4973 u12 12) u43 43) u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1059 86),Z6464,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R Z7401 u88 88),Z2135,Z2135⟩,Z3213⟩,⟨⟨Z258,Z5210,Z258,Z258⟩,⟨Z1350,(R Z6710 u118 118),Z1350,Z1350⟩,⟨(R u49 Z2514 49),(R Z7563 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5836,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u86 Z1540 86),Z7015,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2719 49),(R Z7665 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),Z6270,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1907 102),Z7130,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2990 u42 42),Z7814,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5005 u12 12) u42 42) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z6540,Z1155,Z1155⟩,⟨(R Z2188 u108 108),Z7473,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u102 Z291 102),Z5304,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1395,(R Z6918 u88 88),Z1395,Z1395⟩,⟨(R u113 Z2538 113),Z7588,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨(R u15 Z621 15),Z6060,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1645,Z7057,Z1645,Z1645⟩,⟨(R u63 Z2826 63),Z7688,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩,⟨⟨(R u79 Z787 79),Z6338,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1976 102) u118 118),Z7152,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z3049 127),(R Z7842 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5044 u12 12) u43 43) u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1201,Z6580,Z1201,Z1201⟩,⟨Z2338,(R Z7508 u88 88),Z2338,Z2338⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z353,(R Z5513 u90 90),Z353,Z353⟩,⟨Z1465,(R Z6958 u88 88),Z1465,Z1465⟩,⟨Z2594,(R Z7616 u118 118),Z2594,Z2594⟩,Z3615⟩,⟨⟨Z689,Z6120,Z689,Z689⟩,⟨(R u102 Z1755 102),(R Z7087 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2878,Z7734,Z2878,Z2878⟩,Z3880⟩,⟨⟨Z948,(R Z6380 u88 88),Z948,Z948⟩,⟨(R u48 Z2038 48),(R Z7310 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3118 u108 108),Z4880⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R Z5114 u90 90),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1291,Z6638,Z1291,Z1291⟩,⟨Z2380,(R Z7536 u88 88),Z2380,Z2380⟩,Z3376⟩,⟨⟨(R u1 Z415 1),(R Z5578 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z6981,Z1500,Z1500⟩,⟨(R Z2669 u60 60),Z7644,(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3688⟩,⟨⟨Z718,Z6166,Z718,Z718⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7110,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2935,Z7783,Z2935,Z2935⟩,(R (R (R Z4116 u12 12) u60 60) u76 76)⟩,⟨⟨Z977,Z6418,Z977,Z977⟩,⟨(R (R Z2107 u42 42) u43 43),Z7350,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,(R u127 Z3164 127),(R (R Z4929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4978 u12 12) u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1110 86),(R Z6486 u118 118),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2170,Z7422,Z2170,Z2170⟩,(R Z3224 u118 118)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5222 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1363,Z6888,Z1363,Z1363⟩,⟨(R u113 Z2525 113),Z7567,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨Z503,(R (R Z5855 u43 43) u60 60),Z503,Z503⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7020 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),Z7670,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨(R u79 Z753 79),Z6282,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1954 102),Z7137,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2997,Z7819,Z2997,Z2997⟩,(R (R (R Z4744 u12 12) u42 42) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5010 u12 12) u60 60) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u88 88),Z6548,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2237 u108 108),(R Z7493 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5424 u42 42) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1425,Z6928,Z1425,Z1425⟩,⟨(R u49 Z2544 49),Z7596,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3555⟩,⟨⟨(R u79 Z646 79),Z6070,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1656 u88 88),(R Z7066 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2841 127),Z7698,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2004,Z7157,Z2004,Z2004⟩,⟨(R u127 Z3057 127),(R Z7852 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4811 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5049 u12 12) u60 60) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z6596 u118 118),Z1236,Z1236⟩,⟨Z2342,(R Z7512 u88 88),Z2342,Z2342⟩,(R u127 Z3295 127)⟩,⟨⟨Z377,(R Z5529 u90 90),Z377,Z377⟩,⟨Z1478,Z6968,Z1478,Z1478⟩,⟨(R u113 Z2621 113),Z7627,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨Z695,Z6130,Z695,Z695⟩,⟨Z1808,(R (R Z7093 u88 88) u118 118),Z1808,Z1808⟩,⟨Z2902,(R Z7752 u118 118),Z2902,Z2902⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z960,(R Z6392 u88 88),Z960,Z960⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z7318 u88 88) u118 118),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,(R Z3122 u108 108),(R Z4901 u60 60)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5137,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1297 18),(R Z6648 u118 118),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u102 Z2391 102),(R (R Z7544 u88 88) u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),(R Z5650 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,Z6998,Z1506,Z1506⟩,⟨Z2684,Z7649,Z2684,Z2684⟩,Z3704⟩,⟨⟨Z722,(R Z6240 u88 88),Z722,Z722⟩,⟨(R u36 Z1830 36),(R Z7116 u118 118),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2947 113),Z7793,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4198 u90 90)⟩,⟨⟨(R u68 Z1004 68),Z6436,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2113,Z7367,Z2113,Z2113⟩,Z3177,(R (R (R Z4935 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4988 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6494,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2180,Z7427,Z2180,Z2180⟩,(R Z3229 u118 118)⟩,⟨⟨(R u86 Z276 86),(R Z5234 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1375,Z6892,Z1375,Z1375⟩,⟨(R u113 Z2529 113),Z7574,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3500⟩,⟨⟨(R Z510 u90 90),Z6040,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7026,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7675,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3800⟩,⟨⟨Z758,Z6290,Z758,Z758⟩,⟨(R u102 Z1961 102),(R Z7143 u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3008,Z7827,Z3008,Z3008⟩,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5033 u12 12) u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1187,(R Z6562 u118 118),Z1187,Z1187⟩,⟨Z2295,(R Z7498 u88 88),Z2295,Z2295⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z331 79),Z5451,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6949 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7605,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R Z6094 u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7078,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),Z7712,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3849⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z6364 u88 88),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2022,(R Z7168 u118 118),Z2022,Z2022⟩,Z3068,(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5059 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1277,Z6616,Z1277,Z1277⟩,⟨Z2347,(R (R Z7520 u88 88) u118 118),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u68 Z386 68),(R Z5541 u90 90),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1482,Z6972,Z1482,Z1482⟩,⟨(R u113 Z2632 113),Z7631,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩,⟨⟨Z703,Z6140,Z703,Z703⟩,⟨(R Z1812 u100 100),Z7098,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7767,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R (R Z4066 u12 12) u76 76) u90 90)⟩,⟨⟨Z966,(R Z6400 u88 88),Z966,Z966⟩,⟨(R u102 Z2060 102),Z7332,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u63 Z3128 63),(R (R (R Z4915 u12 12) u43 43) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5165 u42 42),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1303 18),(R Z6666 u118 118),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7549 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3415⟩,⟨⟨(R u65 Z446 65),(R Z5725 u42 42),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,Z7006,Z1513,Z1513⟩,⟨(R Z2694 u100 100),Z7653,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3739⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6248,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1892 u38 38),Z7120,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2956 113),Z7800,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4250⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z6446,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2121,Z7377,Z2121,Z2121⟩,Z3194,(R (R (R Z4959 u12 12) u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4995 u12 12) u42 42) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z6532,Z1135,Z1135⟩,⟨(R Z2184 u108 108),Z7465,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u86 Z285 86),(R (R Z5292 u42 42) u43 43),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1390,Z6897,Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z7578,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3519⟩,⟨⟨(R u79 Z555 79),Z6050,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z7036 u118 118),Z1606,Z1606⟩,⟨Z2806,(R Z7683 u118 118),Z2806,Z2806⟩,Z3816⟩,⟨⟨(R u15 Z766 15),Z6312,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7148,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z3016 u90 90),Z7831,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5039 u12 12) u42 42) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z6570,Z1191,Z1191⟩,⟨Z2326,(R Z7503 u88 88),Z2326,Z2326⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z341 79),Z5485,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6953 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2569 113),Z7611,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3596⟩,⟨⟨Z669,Z6108,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7083 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2871,Z7717,Z2871,Z2871⟩,Z3868⟩,⟨⟨Z922,(R Z6372 u88 88),Z922,Z922⟩,⟨Z2028,(R Z7172 u118 118),Z2028,Z2028⟩,Z3108,Z4856⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z5107 u90 90),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R Z1285 u90 90),Z6625,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2358,(R (R Z7529 u88 88) u118 118),Z2358,Z2358⟩,Z3324⟩,⟨⟨(R u68 Z397 68),(R Z5565 u90 90),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1495,Z6976,Z1495,Z1495⟩,⟨(R u113 Z2636 113),Z7639,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨Z709,Z6158,Z709,Z709⟩,⟨Z1817,Z7106,Z1817,Z1817⟩,⟨(R u49 Z2917 49),Z7778,(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R (R (R Z4098 u12 12) u43 43) u76 76)⟩,⟨⟨(R u18 Z971 18),Z6410,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2083,Z7336,Z2083,Z2083⟩,(R u127 Z3153 127),(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5184,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1308 18),(R Z6696 u118 118),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7555 u88 88) u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3456⟩,⟨⟨(R u65 Z452 65),(R Z5740 u43 43),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1528 86),Z7010,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2699 u100 100),Z7659,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3759⟩,⟨⟨(R u79 Z745 79),Z6258,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),Z7125,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2986 u42 42) u60 60),Z7805,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩,Z4502⟩,⟨⟨(R u86 Z1052 86),Z6456,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,Z7382,Z2130,Z2130⟩,Z3200,(R (R (R Z4964 u12 12) u60 60) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4974 u12 12) u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,Z6468,Z1064,Z1064⟩,⟨Z2167,(R Z7404 u88 88),Z2167,Z2167⟩,Z3216⟩,⟨⟨(R Z268 u22 22),Z5211,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1355,(R Z6712 u118 118),Z1355,Z1355⟩,⟨(R u49 Z2515 49),(R (R Z7564 u88 88) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨(R Z484 u42 42),(R (R Z5838 u42 42) u43 43),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u86 Z1541 86),Z7016,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2738 113),Z7666,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),Z6272,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z7134,Z1923,Z1923⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z7815 u118 118),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5006 u12 12) u43 43) u76 76),Z35,Z35⟩,⟨Z1167,Z6542,Z1167,Z1167⟩,⟨Z2230,(R Z7489 u88 88),Z2230,Z2230⟩,(R u127 Z3254 127)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5311,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1399,Z6919,Z1399,Z1399⟩,⟨(R u113 Z2540 113),Z7590,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3546⟩,⟨⟨(R u15 Z622 15),Z6062,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1648,Z7060,Z1648,Z1648⟩,⟨(R u127 Z2834 127),Z7690,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3831⟩,⟨⟨(R u79 Z792 79),Z6348,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z7154,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7849 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4802⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z5045 u12 12) u43 43) u60 60) u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1202,Z6588,Z1202,Z1202⟩,⟨Z2339,(R Z7509 u88 88),Z2339,Z2339⟩,(R u127 Z3291 127)⟩,⟨⟨Z356,(R (R Z5515 u43 43) u90 90),Z356,Z356⟩,⟨Z1468,Z6963,Z1468,Z1468⟩,⟨(R u49 Z2597 49),Z7617,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨Z690,Z6122,Z690,Z690⟩,⟨(R u102 Z1756 102),(R Z7088 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2883,Z7738,Z2883,Z2883⟩,Z3881⟩,⟨⟨Z949,(R Z6386 u88 88),Z949,Z949⟩,⟨(R u48 Z2039 48),(R Z7311 u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3119,(R Z4881 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z5120 u42 42),Z194,Z194⟩,⟨Z1292,Z6640,Z1292,Z1292⟩,⟨Z2381,(R (R Z7537 u88 88) u118 118),Z2381,Z2381⟩,Z3378⟩,⟨⟨(R u1 Z424 1),(R Z5580 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1501,Z6988,Z1501,Z1501⟩,⟨Z2678,Z7645,Z2678,Z2678⟩,Z3697⟩,⟨⟨Z719,Z6168,Z719,Z719⟩,⟨(R u36 Z1824 36),Z7111,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2940 113),(R Z7785 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4122⟩,⟨⟨(R u18 Z981 18),Z6420,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z2108 u42 42),Z7353,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3165 127),(R (R (R Z4930 u12 12) u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4980 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z6488 u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2171,Z7424,Z2171,Z2171⟩,(R Z3225 u118 118)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5224 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1369,Z6889,Z1369,Z1369⟩,⟨(R u113 Z2526 113),Z7568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5861 u43 43),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7021,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),(R Z7671 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩,⟨⟨(R u79 Z754 79),Z6284,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),Z7138,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3002,Z7820,Z3002,Z3002⟩,(R (R (R Z4745 u12 12) u43 43) u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5011 u12 12) u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1179 u88 88),Z6554,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2238 u108 108),(R Z7494 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z309 15),(R Z5428 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1427,Z6929,Z1427,Z1427⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7598,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3560⟩,⟨⟨(R u79 Z647 79),Z6077,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1657 u88 88),Z7067,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2846 127),Z7702,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3845⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2006,Z7159,Z2006,Z2006⟩,(R u127 Z3061 127),(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5050 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1257 u17 17),Z6600,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2343,(R Z7515 u88 88),Z2343,Z2343⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z378 u4 4),(R Z5531 u90 90),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1479,(R Z6969 u118 118),Z1479,Z1479⟩,⟨(R u113 Z2622 113),(R Z7628 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨Z696,Z6132,Z696,Z696⟩,⟨Z1809,(R Z7094 u88 88),Z1809,Z1809⟩,⟨(R Z2906 u118 118),Z7753,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z4018⟩,⟨⟨Z961,(R (R Z6394 u88 88) u118 118),Z961,Z961⟩,⟨(R u36 Z2049 36),(R Z7319 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R Z3123 u108 108),(R (R (R Z4907 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5141 u42 42),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,Z6650,Z1298,Z1298⟩,⟨(R u102 Z2392 102),(R Z7545 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3399⟩,⟨⟨(R u65 Z437 65),(R Z5656 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,Z7002,Z1507,Z1507⟩,⟨Z2686,(R Z7650 u118 118),Z2686,Z2686⟩,Z3706⟩,⟨⟨Z723,Z6242,Z723,Z723⟩,⟨(R u44 (R u36 Z1832 36) 44),Z7117,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2952 113),(R Z7796 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4206⟩,⟨⟨Z1005,Z6438,Z1005,Z1005⟩,⟨Z2115,Z7369,Z2115,Z2115⟩,Z3185,(R (R (R Z4952 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4989 u12 12) u60 60) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z6496,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2181,Z7433,Z2181,Z2181⟩,(R u63 Z3241 63)⟩,⟨⟨(R u102 Z277 102),Z5265,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1381,Z6893,Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z7575,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3501⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6042,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7032 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7676 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3810⟩,⟨⟨(R u15 Z760 15),Z6292,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1963 102),Z7144,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z3013 u90 90),(R Z7828 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4761 u42 42)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5034 u12 12) u60 60) u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1188,(R Z6564 u118 118),Z1188,Z1188⟩,⟨Z2300,(R (R Z7499 u88 88) u118 118),Z2300,Z2300⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z334 79),(R Z5457 u42 42),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1442 u90 90),(R Z6950 u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2549 49),Z7608,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨(R u79 Z658 79),(R Z6096 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7080 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),Z7714,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z6366 u88 88),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2024,Z7169,Z2024,Z2024⟩,Z3099,(R Z4825 u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5067 u43 43),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1280,Z6618,Z1280,Z1280⟩,⟨Z2348,(R Z7522 u88 88),Z2348,Z2348⟩,Z3318⟩,⟨⟨(R u68 Z390 68),(R (R Z5559 u42 42) u90 90),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1490,Z6973,Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z7632 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩,⟨⟨Z704,Z6144,Z704,Z704⟩,⟨(R Z1813 u100 100),Z7100,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2910 u88 88),(R Z7768 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R (R Z4078 u12 12) u76 76)⟩,⟨⟨Z967,Z6402,Z967,Z967⟩,⟨Z2066,Z7333,Z2066,Z2066⟩,(R u63 Z3140 63),(R (R Z4916 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5172 u42 42) u43 43),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z6668 u118 118),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7550 u88 88) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3417⟩,⟨⟨(R u65 Z447 65),Z5729,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R Z7007 u118 118),Z1516,Z1516⟩,⟨(R Z2696 u100 100),Z7656,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3747⟩,⟨⟨(R u79 Z742 79),Z6250,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z7121,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7801 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4411 u90 90)⟩,⟨⟨Z1023,Z6448,Z1023,Z1023⟩,⟨Z2122,Z7379,Z2122,Z2122⟩,Z3195,(R (R (R Z4960 u12 12) u43 43) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4996 u12 12) u43 43) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1136,Z6534,Z1136,Z1136⟩,⟨(R Z2185 u108 108),Z7468,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u86 Z287 86),(R Z5298 u43 43),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1392,Z6898,Z1392,Z1392⟩,⟨(R u113 Z2534 113),Z7581,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524⟩,⟨⟨(R u79 Z556 79),Z6052,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z7054 u88 88),Z1629,Z1629⟩,⟨(R u63 Z2814 63),Z7684,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3817⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6314,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7149,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R Z3017 u90 90),(R Z7832 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5040 u12 12) u42 42) u60 60) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z6572,Z1192,Z1192⟩,⟨Z2327,(R Z7504 u88 88),Z2327,Z2327⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z343 79),(R Z5491 u42 42),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R Z6955 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2570 113),Z7612,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3601⟩,⟨⟨Z671,(R Z6114 u88 88),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7084 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2872,Z7727,Z2872,Z2872⟩,Z3874⟩,⟨⟨(R Z939 u17 17),(R Z6374 u88 88),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2029,(R Z7307 u88 88),Z2029,Z2029⟩,Z3110,(R Z4857 u60 60)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z5108 u42 42) u90 90),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1286 u90 90),Z6628,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u48 Z2364 48),(R Z7530 u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨(R Z403 u88 88),(R (R Z5567 u42 42) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1496,Z6978,Z1496,Z1496⟩,⟨Z2645,Z7640,Z2645,Z2645⟩,Z3670⟩,⟨⟨Z714,(R Z6161 u118 118),Z714,Z714⟩,⟨(R u36 Z1819 36),Z7107,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2920 49),Z7779,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4100 u12 12) u43 43) u76 76)⟩,⟨⟨(R u18 Z972 18),Z6412,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2102,Z7339,Z2102,Z2102⟩,(R u127 Z3154 127),(R (R (R Z4923 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5191,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z6700,Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z7556 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨Z455,Z5744,Z455,Z455⟩,⟨(R u86 Z1534 86),Z7012,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2700,Z7660,Z2700,Z2700⟩,Z3761⟩,⟨⟨(R u79 Z746 79),Z6260,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),(R Z7126 u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2987 u60 60),(R Z7806 u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4542⟩,⟨⟨(R u86 Z1053 86),Z6458,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,Z7384,Z2131,Z2131⟩,Z3201,(R (R (R Z4967 u12 12) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4976 u12 12) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1065,Z6472,Z1065,Z1065⟩,⟨Z2168,Z7415,Z2168,Z2168⟩,Z3219⟩,⟨⟨(R Z269 u38 38),Z5219,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1356,Z6885,Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R Z7565 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z5842 u42 42) u43 43),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u86 Z1546 86),Z7018,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2739 113),Z7667,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3769⟩,⟨⟨(R u79 Z751 79),Z6278,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1951 102),(R Z7135 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2992,Z7816,Z2992,Z2992⟩,(R (R (R Z4737 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5007 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,Z6544,Z1168,Z1168⟩,⟨Z2235,(R Z7491 u88 88),Z2235,Z2235⟩,(R u127 Z3255 127)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5418 u90 90),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1405,Z6920,Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z7594,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3547⟩,⟨⟨(R u15 Z634 15),Z6064,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),Z7061,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2837 127),Z7694,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3832⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6350 u88 88),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1978,Z7155,Z1978,Z1978⟩,⟨(R u127 Z3051 127),Z7850,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4806 u42 42)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5046 u12 12) u43 43) u76 76),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1205 u22 22),Z6590,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2340,(R (R Z7510 u88 88) u118 118),Z2340,Z2340⟩,(R u127 Z3292 127)⟩,⟨⟨Z367,(R Z5521 u90 90),Z367,Z367⟩,⟨Z1470,Z6964,Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z7620,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨Z691,Z6124,Z691,Z691⟩,⟨(R Z1762 u100 100),(R Z7091 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2884,Z7745,Z2884,Z2884⟩,Z3882⟩,⟨⟨Z950,(R Z6388 u88 88),Z950,Z950⟩,⟨Z2040,(R Z7313 u88 88),Z2040,Z2040⟩,(R Z3120 u108 108),(R Z4886 u42 42)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5127,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u18 Z1293 18),Z6642,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u102 Z2382 102),(R Z7538 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3380⟩,⟨⟨(R u1 Z426 1),(R Z5585 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z6992,Z1503,Z1503⟩,⟨Z2680,Z7646,Z2680,Z2680⟩,Z3701⟩,⟨⟨Z720,Z6234,Z720,Z720⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7114,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2943 113),Z7786,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4158⟩,⟨⟨(R u18 Z983 18),Z6422,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2110,Z7355,Z2110,Z2110⟩,(R u127 Z3166 127),(R (R (R Z4931 u12 12) u43 43) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z4984 u12 12) u42 42) u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z6490,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2172,Z7425,Z2172,Z2172⟩,(R Z3227 u118 118)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5229 u43 43) u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1370,Z6890,Z1370,Z1370⟩,⟨(R u113 Z2527 113),Z7570,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5867,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7023,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2750 u118 118),Z7672,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3793⟩,⟨⟨(R u79 Z755 79),(R Z6286 u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1957 102),Z7141,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3003,(R Z7821 u118 118),Z3003,Z3003⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5029 u12 12) u42 42) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),Z6556,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2240 u108 108),(R Z7495 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z320 15),(R Z5430 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1429,(R Z6946 u88 88),Z1429,Z1429⟩,⟨(R u49 Z2546 49),Z7602,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R u79 Z648 79),Z6088,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7069,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2847 127),Z7705,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z6360 u88 88),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z2009,(R Z7161 u118 118),Z2009,Z2009⟩,(R u127 Z3062 127),(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u17 17),Z6602,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2344,(R Z7518 u88 88),Z2344,Z2344⟩,(R u127 Z3299 127)⟩,⟨⟨(R u68 Z380 68),(R (R Z5535 u42 42) u90 90),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1480,Z6970,Z1480,Z1480⟩,⟨(R u113 Z2623 113),Z7629,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3635⟩,⟨⟨Z697,Z6136,Z697,Z697⟩,⟨Z1810,Z7095,Z1810,Z1810⟩,⟨(R (R Z2907 u88 88) u118 118),Z7763,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z4038⟩,⟨⟨Z964,(R (R Z6396 u88 88) u118 118),Z964,Z964⟩,⟨(R u48 Z2050 48),Z7325,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3124,(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5145,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1299 18),Z6652,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2397 u112 112),(R Z7546 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3403⟩,⟨⟨(R u65 Z440 65),Z5660,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z7003,Z1510,Z1510⟩,⟨Z2688,Z7651,Z2688,Z2688⟩,Z3733⟩,⟨⟨(R u15 Z726 15),Z6244,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7118,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2953 113),Z7797,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4210⟩,⟨⟨(R u68 Z1006 68),(R Z6442 u118 118),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2116,Z7374,Z2116,Z2116⟩,Z3189,(R (R Z4953 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4990 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z6500,Z1129,Z1129⟩,⟨Z2182,Z7460,Z2182,Z2182⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5267,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1388,Z6894,Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z7576 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨(R u79 Z550 79),(R Z6046 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7033,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7677,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3813⟩,⟨⟨(R u15 Z761 15),Z6300,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1965 102),Z7145,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z3014 u90 90),Z7829,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4763⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z5036 u12 12) u42 42) u43 43) u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1189,Z6566,Z1189,Z1189⟩,⟨(R Z2318 u47 47),(R Z7500 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z335 79),Z5461,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6951 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7609,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3594⟩,⟨⟨(R u79 Z659 79),Z6100,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7081,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2855,Z7715,Z2855,Z2855⟩,Z3861⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z6368 u88 88),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2025,(R Z7170 u118 118),Z2025,Z2025⟩,Z3101,Z4827⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z5103 u90 90),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1282 u90 90),(R Z6622 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2351 48),(R Z7524 u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩,⟨⟨(R u68 Z392 68),(R Z5561 u90 90),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1491,Z6974,Z1491,Z1491⟩,⟨(R u113 Z2634 113),Z7635,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩,⟨⟨Z707,Z6148,Z707,Z707⟩,⟨(R Z1814 u100 100),Z7104,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7775,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R (R (R Z4094 u12 12) u42 42) u76 76)⟩,⟨⟨Z969,Z6404,Z969,Z969⟩,⟨(R u102 Z2072 102),Z7334,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3151 127),(R (R (R Z4919 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5173 u42 42),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1305 18),Z6672,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z7551 u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3418⟩,⟨⟨(R u65 Z449 65),(R Z5733 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,Z7008,Z1519,Z1519⟩,⟨(R Z2697 u100 100),Z7657,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3756⟩,⟨⟨(R u79 Z743 79),Z6254,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z7122,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,Z7802,Z2961,Z2961⟩,Z4438⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6452,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2125,Z7380,Z2125,Z2125⟩,Z3196,(R (R Z4961 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5000 u12 12) u60 60) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1153,Z6536,Z1153,Z1153⟩,⟨(R Z2186 u108 108),Z7470,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u102 Z288 102),(R (R Z5301 u43 43) u60 60),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1393,(R Z6899 u118 118),Z1393,Z1393⟩,⟨(R u113 Z2535 113),Z7585,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3536⟩,⟨⟨(R u79 Z557 79),Z6054,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1630,Z7055,Z1630,Z1630⟩,⟨(R u63 Z2815 63),Z7686,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z6316,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z7150 u118 118),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3036 63),(R Z7838 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4773⟩⟩,⟨⟨⟨Z88,(R (R (R Z5041 u12 12) u42 42) u76 76),Z88,Z88⟩,⟨Z1199,Z6574,Z1199,Z1199⟩,⟨Z2329,(R Z7505 u88 88),Z2329,Z2329⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z344 79),(R Z5506 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,(R Z6956 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2575 113),Z7614,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3613⟩,⟨⟨Z680,(R Z6116 u88 88),Z680,Z680⟩,⟨Z1712,(R Z7085 u88 88),Z1712,Z1712⟩,⟨Z2874,(R Z7728 u118 118),Z2874,Z2874⟩,Z3875⟩,⟨⟨(R Z940 u17 17),(R Z6376 u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2030,(R Z7308 u88 88),Z2030,Z2030⟩,Z3112,(R Z4876 u42 42)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R Z5110 u90 90),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1287,Z6629,Z1287,Z1287⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7532 u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3372⟩,⟨⟨Z406,(R (R Z5569 u42 42) u90 90),Z406,Z406⟩,⟨Z1497,Z6979,Z1497,Z1497⟩,⟨Z2647,Z7642,Z2647,Z2647⟩,Z3680⟩,⟨⟨Z715,(R Z6162 u118 118),Z715,Z715⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7108,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2921 49),(R Z7780 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4110 u12 12) u76 76)⟩,⟨⟨(R u18 Z974 18),Z6414,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z2104 u42 42) u43 43),Z7340,(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,(R u127 Z3162 127),(R (R Z4924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z244,(R Z5208 u90 90),Z244,Z244⟩,⟨Z1343,(R Z6702 u118 118),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z7561 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3462⟩,⟨⟨Z459,(R Z5750 u60 60),Z459,Z459⟩,⟨(R u86 Z1535 86),Z7013,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2706 49),Z7661,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),Z6262,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z7127,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2988 u42 42) u60 60),Z7807,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩,Z4630⟩,⟨⟨(R u86 Z1057 86),Z6460,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,(R Z7386 u118 118),Z2133,Z2133⟩,Z3209,(R (R (R Z4968 u12 12) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4977 u12 12) u60 60) u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1075,Z6482,Z1075,Z1075⟩,⟨Z2169,Z7416,Z2169,Z2169⟩,Z3222⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5221,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1362,(R Z6887 u88 88),Z1362,Z1362⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7566 u88 88) u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3491⟩,⟨⟨Z492,(R Z5846 u42 42),Z492,Z492⟩,⟨(R Z1549 u90 90),Z7019,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2743 113),Z7669,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3771⟩,⟨⟨(R u79 Z752 79),Z6280,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1952 102),Z7136,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2994,(R Z7817 u118 118),Z2994,Z2994⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5009 u12 12) u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1176 u88 88),Z6546,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2236 u108 108),(R Z7492 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3256 127)⟩,⟨⟨Z300,(R Z5420 u90 90),Z300,Z300⟩,⟨(R (R Z1420 u12 12) u60 60),Z6926,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R u49 Z2543 49),(R Z7595 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3553⟩,⟨⟨(R u79 Z645 79),Z6068,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),Z7064,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2840 127),Z7696,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3835⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6352 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u47 47),(R Z7156 u118 118),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3056 127),(R Z7851 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4810⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5048 u12 12) u76 76),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R Z6594 u118 118),Z1235,Z1235⟩,⟨Z2341,(R Z7511 u88 88),Z2341,Z2341⟩,(R u127 Z3294 127)⟩,⟨⟨Z369,(R (R Z5525 u42 42) u90 90),Z369,Z369⟩,⟨Z1471,Z6967,Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R Z7621 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨Z694,Z6128,Z694,Z694⟩,⟨(R Z1791 u43 43),(R Z7092 u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2891,Z7751,Z2891,Z2891⟩,Z3885⟩,⟨⟨Z952,(R Z6390 u88 88),Z952,Z952⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z7317 u88 88),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,(R Z3121 u108 108),Z4897⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5131 u42 42),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1296 18),(R Z6646 u118 118),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u102 Z2383 102),(R Z7543 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3395⟩,⟨⟨Z429,Z5605,Z429,Z429⟩,⟨Z1504,Z6994,Z1504,Z1504⟩,⟨Z2682,Z7648,Z2682,Z2682⟩,Z3703⟩,⟨⟨Z721,(R Z6238 u88 88),Z721,Z721⟩,⟨(R u44 (R u36 Z1829 36) 44),Z7115,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2946 113),(R Z7792 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4194⟩,⟨⟨(R u18 Z985 18),Z6428,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2112,Z7359,Z2112,Z2112⟩,Z3175,(R (R Z4934 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4985 u12 12) u43 43) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z6492,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2179,Z7426,Z2179,Z2179⟩,(R Z3228 u118 118)⟩,⟨⟨Z275,(R Z5232 u90 90),Z275,Z275⟩,⟨Z1371,Z6891,Z1371,Z1371⟩,⟨(R u113 Z2528 113),Z7571,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6038,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7025 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2774 u38 38),Z7674,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3794⟩,⟨⟨(R u79 Z757 79),(R Z6288 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1959 102),Z7142,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3005,Z7822,Z3005,Z3005⟩,(R (R (R Z4749 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R (R Z5030 u12 12) u43 43) u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1181,Z6558,Z1181,Z1181⟩,⟨Z2241,(R Z7497 u88 88),Z2241,Z2241⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z328 79),Z5440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1438,(R Z6947 u88 88),Z1438,Z1438⟩,⟨(R u49 Z2547 49),Z7604,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3585⟩,⟨⟨(R u79 Z656 79),Z6092,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7075,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),Z7708,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z6362 u88 88),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z2015,Z7167,Z2015,Z2015⟩,(R u127 Z3063 127),(R (R Z4819 u42 42) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5056 u12 12) u60 60) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,Z6608,Z1274,Z1274⟩,⟨Z2345,(R Z7519 u88 88),Z2345,Z2345⟩,(R Z3316 u112 112)⟩,⟨⟨Z383,(R Z5539 u90 90),Z383,Z383⟩,⟨Z1481,Z6971,Z1481,Z1481⟩,⟨(R u113 Z2624 113),(R Z7630 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3637⟩,⟨⟨Z702,Z6137,Z702,Z702⟩,⟨Z1811,Z7097,Z1811,Z1811⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7766 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨Z965,(R Z6398 u88 88),Z965,Z965⟩,⟨(R u102 Z2059 102),Z7331,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3127 63),(R (R (R Z4914 u12 12) u42 42) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5147,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1302 18),(R Z6665 u118 118),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7548 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨(R u65 Z441 65),Z5662,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1512,Z7005,Z1512,Z1512⟩,⟨Z2691,Z7652,Z2691,Z2691⟩,Z3735⟩,⟨⟨(R u15 Z735 15),Z6246,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,Z7119,Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z7799,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4242⟩,⟨⟨(R u68 Z1016 68),(R Z6444 u118 118),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2119,Z7376,Z2119,Z2119⟩,Z3191,(R (R Z4955 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4991 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z6508,Z1130,Z1130⟩,⟨(R Z2183 u108 108),Z7461,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z284,Z5289,Z284,Z284⟩,⟨Z1389,Z6895,Z1389,Z1389⟩,⟨(R u113 Z2532 113),Z7577,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R u79 Z551 79),(R Z6048 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7034 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7682,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3814⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6310,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1968 102),Z7146,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3015 u90 90),(R Z7830 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5037 u12 12) u42 42) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z6568,Z1190,Z1190⟩,⟨(R Z2319 u47 47),(R Z7502 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3264⟩,⟨⟨(R u79 Z340 79),(R Z5462 u60 60),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6952 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7610 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3595⟩,⟨⟨(R u79 Z660 79),Z6106,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7082 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2859,(R Z7716 u118 118),Z2859,Z2859⟩,Z3866⟩,⟨⟨Z917,(R Z6370 u88 88),Z917,Z917⟩,⟨Z2027,Z7171,Z2027,Z2027⟩,Z3106,(R Z4852 u42 42)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z5104 u90 90),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1283 u90 90),(R Z6624 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2352 48),(R Z7528 u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3322⟩,⟨⟨Z394,(R Z5563 u90 90),Z394,Z394⟩,⟨Z1493,Z6975,Z1493,Z1493⟩,⟨(R u113 Z2635 113),Z7636,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨Z708,Z6156,Z708,Z708⟩,⟨(R Z1815 u100 100),(R Z7105 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2912,Z7776,Z2912,Z2912⟩,(R (R (R Z4096 u12 12) u42 42) u76 76)⟩,⟨⟨Z970,Z6408,Z970,Z970⟩,⟨(R (R Z2081 u100 100) u112 112),Z7335,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3152 127),(R (R Z4920 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5177 u42 42),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1306 18),(R Z6694 u118 118),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u48 (R u44 Z2467 44) 48),(R Z7553 u88 88),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3452⟩,⟨⟨(R u65 Z450 65),(R Z5735 u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1525 u22 22),Z7009,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2698 u100 100),(R Z7658 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3758⟩,⟨⟨(R u79 Z744 79),Z6256,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z7124,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2965,Z7804,Z2965,Z2965⟩,Z4482⟩,⟨⟨(R u86 Z1051 86),Z6454,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2128,(R Z7381 u118 118),Z2128,Z2128⟩,Z3197,(R (R Z4963 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5001 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z6538,Z1154,Z1154⟩,⟨Z2187,(R Z7472 u118 118),Z2187,Z2187⟩,(R u127 Z3252 127)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5302 u43 43),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1394,Z6900,Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z7587,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨(R Z562 u76 76),Z6056,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1644,Z7056,Z1644,Z1644⟩,⟨(R u63 Z2824 63),(R Z7687 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3829⟩,⟨⟨(R u79 Z786 79),Z6336,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7151,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z3045 127),(R Z7840 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4781⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5042 u12 12) u43 43) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z6576,Z1200,Z1200⟩,⟨Z2331,(R Z7506 u88 88),Z2331,Z2331⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z346 79),(R Z5510 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1464,(R (R Z6957 u88 88) u118 118),Z1464,Z1464⟩,⟨(R (R Z2593 u82 82) u118 118),Z7615,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3614⟩,⟨⟨Z688,Z6118,Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7086 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2875,(R Z7730 u118 118),Z2875,Z2875⟩,Z3879⟩,⟨⟨(R Z941 u17 17),(R Z6378 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z7309 u88 88),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,Z3115,(R Z4877 u43 43)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R Z5112 u90 90),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u18 Z1290 18),Z6630,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u102 Z2379 102),(R Z7533 u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3375⟩,⟨⟨(R u1 Z414 1),(R (R Z5574 u43 43) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z6980 u118 118),Z1499,Z1499⟩,⟨(R u36 Z2666 36),Z7643,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3686⟩,⟨⟨Z716,(R Z6164 u118 118),Z716,Z716⟩,⟨(R u36 Z1821 36),Z7109,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2932 49),Z7781,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z4114 u12 12) u60 60) u76 76)⟩,⟨⟨Z975,Z6416,Z975,Z975⟩,⟨(R (R Z2105 u42 42) u43 43),Z7346,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,(R u127 Z3163 127),(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5209,Z247,Z247⟩,⟨Z1349,Z6706,Z1349,Z1349⟩,⟨(R u49 Z2511 49),(R (R Z7562 u88 88) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z5825 u43 43),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1536,(R Z7014 u118 118),Z1536,Z1536⟩,⟨(R u49 Z2707 49),Z7663,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),Z6264,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z7128,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2989 u42 42) u60 60),Z7812,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,Z4638⟩,⟨⟨(R u86 Z1058 86),Z6462,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2134,Z7394,Z2134,Z2134⟩,Z3210,(R (R (R (R Z4972 u12 12) u42 42) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25967 ok25967)
