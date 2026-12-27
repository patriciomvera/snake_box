import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 6936777489418304241676) (lf 57349)) (node (lf 4362346513) (lf 1008885487811264528) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 927843783054721082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 115455096930340) (lf 8255266891) (lf 8255266891))) (node (node (lf 9740205143286557491204) (lf 3449251) (lf 6936804515414115024916) (lf 9740205143286557491204)) (node (lf 1433647) (lf 109955995140120) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 8855446071655795523656) (lf 13893197967) (lf 13893197967)) (node (lf 16980549875) (lf 122607895281720) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 95668450983982) (lf 107758314094628) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 1116978477548437532) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967193) (lf 1004384089891045384) (lf 8120967193) (lf 8120967193)) (node (lf 139105000128700) (lf 1044957723190165586) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6107389979) (lf 1117015865977405536) (lf 7748515317645549535288) (lf 6107389979)) (node (lf 68723570860061) (lf 1116992771199516724) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 105012756447244) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 7453313342881852227592) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3293523) (lf 7748479264659274694668) (lf 1204359)) (node (lf 6778429477) (lf 9150566924451595370512) (lf 6778429477) (lf 6778429477)) (node (lf 110514274869385) (lf 1080973869248479296) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594113032268) (lf 1004410480183771174) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 9002902902068126203924) (lf 10403029131)) (node (lf 1974447) (lf 1135017065582231576) (lf 1974447) (lf 1974447)) (node (lf 131955221397648) (lf 1008926169741606988) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577781975) (lf 122608163717180) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 9002812839971183280166) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1134992876326453276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331803290) (lf 1004410478170505224) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056383) (lf 6272523563778688778248) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 1134986279256260624) (lf 891816086486958140) (lf 51131384569869)) (node (lf 16912982172) (lf 963880277192015924) (lf 16912982172) (lf 16912982172)) (node (lf 7852564517) (lf 860285395295158292) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 9002902895471056437256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8560199054298754662412) (lf 2483200005)) (node (lf 1908903) (lf 1134992876326060056) (lf 1908903) (lf 1908903)) (node (lf 99740291179273090748661770) (lf 1008923970718318656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211049) (lf 1004418177033715754) (lf 7584211049) (lf 7584211049))) (node (node (lf 5167620109) (lf 100066497314840) (lf 846770192460890148) (lf 5167620109)) (node (lf 133603213631667) (lf 1008926169741606936) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400389) (lf 9298140911126400680014) (lf 16443400389) (lf 16443400389)) (node (lf 136905641238713) (lf 1044942872669577284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182836931263069331474) (lf 138549404860480) (lf 7231970447087142141994) (lf 10182836931263069331474)) (node (lf 16711622839) (lf 900815587817979950) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1098983321566609416) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 7231790284410349322248) (lf 8657969217) (lf 8657969217))) (node (node (lf 846764701413228692) (lf 9297942718657935556624) (lf 909835982554611782) (lf 846764701413228692)) (node (lf 614467) (lf 1117010363385823284) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 945860935041040404) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 9002677717688710758412) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 1098959680723779604) (lf 10134560903)) (node (lf 129205167022219) (lf 117653515960344) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688525) (lf 1080973869248512072) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 105015306584114) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 119859854393368) (lf 882806686598234148) (lf 5301985295)) (node (lf 33538930286629) (lf 85767007666204) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 9298276025712291807322) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 1098987173548294214) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 963883583041880142) (lf 8560136024794692288562) (lf 14429905047)) (node (lf 138001260109979) (lf 963865983540887598) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 1004400582834143244) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 6936741458422261956616) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 79169937997840) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 1080963973643763766) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 105015306240036) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 6936723446222775697420) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 9002812825677532119052) (lf 548869)) (node (lf 15100813469) (lf 7896134284241535614992) (lf 15100813469) (lf 15100813469)) (node (lf 4899528773) (lf 9150485882748046737466) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 14966030372) (lf 16846250187) (lf 16846250187))) (node (node (lf 13490004103) (lf 3391869) (lf 8560117993903508357140) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 119852807749656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101190345) (lf 9298239987019668127816) (lf 15101190345) (lf 15101190345)) (node (lf 16980549861) (lf 1098983324787834936) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520417976457) (lf 1116999921649516590) (lf 1044943972181000228) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 7896107269240841109532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956272664) (lf 1004393985495842824) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1007727) (lf 127556167467100) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 702640708586242064) (lf 8560181064089500958776) (lf 14698127515)) (node (lf 4362575901) (lf 1116994970222805044) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 1044912086343999500) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 7231970428395444469768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3211609) (lf 7305793435686459179020) (lf 1597579)) (node (lf 10846928735012479320070) (lf 9298275985030361579536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012101) (lf 117653516156992) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 122606687322150) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 927831143100301328) (lf 1098959680724238356) (lf 13624270987)) (node (lf 1466419) (lf 123151745384472) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1080987063388209228) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1098983325056270396) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1008913531397734458) (lf 8560136018197622521894) (lf 14161191059)) (node (lf 35737953558581) (lf 8855401011470265925660) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 909832137216704520) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 7231754255613330292744) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 7379400270195359711248) (lf 945859282015502396) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1135017065582231604) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 860288693830090772) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 9003056017858387312648) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 1044912086343974924) (lf 10000343173)) (node (lf 1908921) (lf 95662612267032) (lf 1908921) (lf 1908921)) (node (lf 120410416439435) (lf 1008926169741606976) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974505) (lf 1098983323848310826) (lf 1974505) (lf 1974505))) (node (node (lf 702640716170477700) (lf 107214866432024) (lf 945849385739436068) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 1080987063388209176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16376283332) (lf 8855419057754612645974) (lf 16376283332) (lf 16376283332)) (node (lf 1121531563521933496) (lf 909835989198389318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537312403) (lf 1008916278633300040) (lf 7305793452179133595690) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 95662612414510) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 666609717040283660) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 765686706262540296) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 79169937899536) (lf 945866978596896842) (lf 270363)) (node (lf 1663171) (lf 1117012562409111604) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 81370236551188) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 828739301008506892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 747678908178284564) (lf 13355835527)) (node (lf 1053944578863022218) (lf 136347495333912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167947789) (lf 8043708267617806041160) (lf 5167947789) (lf 5167947789)) (node (lf 16309182643) (lf 1044957721042681906) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 136352529055768) (lf 101161244229668) (lf 11745222795)) (node (lf 64325255864357) (lf 819740898383806492) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 9298276037806919712880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 1004418179181199434) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910025) (lf 1117005970372755534) (lf 8560181060790966075442) (lf 1677910025)) (node (lf 9224227824150619963546) (lf 9150512897748741242926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843811) (lf 882810539720867852) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 765686709618032648) (lf 3260681) (lf 3260681))) (node (node (lf 1237135) (lf 1116971880478670864) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 8855337975369133785142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 122607894986788) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 7453313345080875483148) (lf 286739)) (node (lf 303139) (lf 9298086833846011674640) (lf 303139) (lf 303139)) (node (lf 4899528713) (lf 1135009369000869946) (lf 4899528713) (lf 4899528713)) (node (lf 8389533803) (lf 134153237332004) (lf 8389533803) (lf 8389533803))) (node (node (lf 900799099506311300) (lf 3383707) (lf 7453331363877431509012) (lf 900799099506311300)) (node (lf 11745452175) (lf 138546787123224) (lf 11745452175) (lf 11745452175)) (node (lf 15101190289) (lf 1008919572671742028) (lf 15101190289) (lf 15101190289)) (node (lf 7986896951) (lf 882808887433527356) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187981) (lf 117660831105076) (lf 1044950569250865188) (lf 1187981)) (node (lf 135802102669479) (lf 9150485866255372320796) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 801715506838388744) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 134148203995228) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 79169132363792) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 8389107765) (lf 113254932676660) (lf 8389107765) (lf 8389107765)) (node (lf 860261) (lf 1099000914021089292) (lf 860261) (lf 860261)) (node (lf 3473695) (lf 8560136001704948105224) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3359067) (lf 8560172032700990390284) (lf 1089541)) (node (lf 12282355879) (lf 85766202163224) (lf 12282355879) (lf 12282355879)) (node (lf 1044945627757707400) (lf 136347495530560) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 860285396771553322) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 1080953530431176720) (lf 846767993437601828) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 963883575726948376) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470512451469747699730) (lf 1135039055815114828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121131065) (lf 1004411581708681284) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161240211) (lf 10939367488) (lf 6789203553321033809962) (lf 14161240211)) (node (lf 66524816023607) (lf 9150566931048665137180) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 945830694914506760) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 630578720796672008) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 9150287701274697891856) (lf 9003056046445689634876) (lf 103914386186389)) (node (lf 1564847) (lf 123151745384500) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 6567707499954620760076) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 801722100888141844) (lf 13221666949)) (node (lf 3959808043) (lf 1008901980485435416) (lf 3959808043) (lf 3959808043)) (node (lf 981897982089117834) (lf 1135030259721961536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 860290894866645042) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798148) (lf 109962102112280) (lf 828760191729549348) (lf 85771571798148)) (node (lf 31339638579221) (lf 1135039055815114776) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154513055892) (lf 9150593984532266614870) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 945864779774967878) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 113260637044812) (lf 1044928579018391594) (lf 1677910035)) (node (lf 103916399648939) (lf 1116988373153087534) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 122604942032908) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281824) (lf 882780298319003656) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 188431) (lf 819734301314039824) (lf 188431) (lf 188431)) (node (lf 11953832472922519257092) (lf 1135030259721961524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 1044957719029415956) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 909804095509135372) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 6936741465019331723284) (lf 7305658333200028598407)) (node (lf 352293) (lf 100060658843672) (lf 352293) (lf 352293)) (node (lf 61028197556295) (lf 8265105225299742343240) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 882806688410271800) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 85767007526940) (lf 891816085010481188) (lf 13892968591)) (node (lf 64325524299797) (lf 837755297698627612) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272585) (lf 122609640030271) (lf 6510272585) (lf 6510272585)) (node (lf 8389369917) (lf 1044946171204460618) (lf 8389369917) (lf 8389369917))) (node (node (lf 31338296188937) (lf 1117010366271782998) (lf 9003056040948131495986) (lf 31338296188937)) (node (lf 4362575931) (lf 9150593962542034059310) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 891789698409218060) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 7231925392399170682888) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 8043681215233716191248) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 981884780365316150) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712081641) (lf 122608700391460) (lf 16712081641) (lf 16712081641)) (node (lf 3260741) (lf 6936741460621285212172) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 9002839847275296391180) (lf 1204357)) (node (lf 1368227) (lf 9150548910053085855760) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 927851479636181056) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389533773) (lf 1004400584578973734) (lf 8389533773) (lf 8389533773))) (node (node (lf 5033287691) (lf 3539327) (lf 882786896999645204) (lf 5033287691)) (node (lf 16040452239) (lf 981894675969933336) (lf 16040452239) (lf 16040452239)) (node (lf 16174882961) (lf 1008923970718318668) (lf 16174882961) (lf 16174882961)) (node (lf 16712130775) (lf 945859282216828988) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 100066497396790) (lf 6789167522324991524902) (lf 1204243)) (node (lf 135801968418967) (lf 981870486714155036) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 860290892048072712) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1099005867393450088) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 963849490866044944) (lf 7453367414664683094076) (lf 18143888187405)) (node (lf 12685099164) (lf 131948912050228) (lf 12685099164) (lf 12685099164)) (node (lf 958565) (lf 747678908379611156) (lf 958565) (lf 958565)) (node (lf 3195173) (lf 882780299929878536) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 891789698207891468) (lf 4630585349)) (node (lf 127005875364007) (lf 981870486713761816) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1008919572671742016) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 891817740988891178) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957189) (lf 95668450738200) (lf 91265639432228) (lf 1140957189)) (node (lf 92487031319406406334308386) (lf 1008923970718318616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134419) (lf 8855401038958056620110) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554793) (lf 1004418178778546244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944596496403) (lf 123156241842240) (lf 7305739408983605051434) (lf 15944596496403)) (node (lf 66524279119897) (lf 9150666010240467468316) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492374438441861196) (lf 122604674056200) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034801) (lf 6272559592575707807752) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638221) (lf 783705505100316688) (lf 909834883042984004) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 963883575726948404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 891794096455729172) (lf 16040927463) (lf 16040927463)) (node (lf 3522863) (lf 7305577262904345001996) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 891794094777729044) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 4295393304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 927851479636213832) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 1004411580500721714) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 113262784528408) (lf 97862709297188) (lf 5301739535)) (node (lf 64325524299827) (lf 783712102170083356) (lf 64325524299827) (lf 64325524299827)) (node (lf 7986667591) (lf 8855446081551400173658) (lf 7986667591) (lf 7986667591)) (node (lf 16980599027) (lf 122608834805830) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 123158389325900) (lf 8560118010396182773810) (lf 12282159251)) (node (lf 138001394393259) (lf 8265042160611307880494) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 860280996711710732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1098953083654012936) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 8043618164838932889616) (lf 1319063) (lf 1319063)) (node (lf 15369576645) (lf 900819985864589366) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 122606686879780) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473723) (lf 1098955282677268492) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 7231925398996240449556) (lf 40133852274697)) (node (lf 499749) (lf 1116992771199516696) (lf 499749) (lf 499749)) (node (lf 12322920488879339945998) (lf 8265123239698251857992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798452) (lf 1004411580903374904) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035172900632860393480) (lf 1008895937198424092) (lf 1044938474622779428) (lf 10035172900632860393480)) (node (lf 93091568025196665124454420) (lf 927827290380304412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839069209) (lf 630578720997998600) (lf 5839069209) (lf 5839069209)) (node (lf 140754468946164) (lf 115455097012306) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 1008926176385433690) (lf 8560136028093227171896) (lf 3959660571)) (node (lf 33539064504349) (lf 900819985864507444) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 1004413776973873164) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 9002812823478508863496) (lf 3195157) (lf 3195157))) (node (node (lf 6509830173) (lf 9298059812248247402512) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 111063492804644) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 765688908641288204) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7231925394598193938444) (lf 90117)) (node (lf 6509830161) (lf 1080943082922934288) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 963872580610555962) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 122609640030244) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740205143287027277830) (lf 3539321) (lf 7231952420594004721684) (lf 9740205143287027277830)) (node (lf 25841409253391) (lf 5100797976) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028069) (lf 1044940129259290680) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956877) (lf 963865988708352046) (lf 1044942872669356068) (lf 9731956877)) (node (lf 65424633159703) (lf 1134992876326354972) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120770585) (lf 105012487553032) (lf 8120770585) (lf 8120770585)) (node (lf 140754468896956) (lf 1098993770618060882) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10537361555) (lf 1135030262339436640) (lf 882806688208945208) (lf 10537361555)) (node (lf 4362575925) (lf 102258876825652) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 76972190040076) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 828737104401334280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3342675) (lf 846753701934104588) (lf 1335431)) (node (lf 10773348927598900822020) (lf 9298140877041540218896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 1117002666804314176) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 89619861864464) (lf 909808494763917332) (lf 11476770955)) (node (lf 16174669969) (lf 113254932774936) (lf 16174669969) (lf 16174669969)) (node (lf 131956429406352) (lf 1080983764853276748) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781943) (lf 1044940129527726140) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 102265520652346) (lf 6936804525309719674918) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7896134290838605381660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 891817738707189768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 6567671468958578475016) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 6420169578360718196752) (lf 8560181066288524214332) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 1008916274136809524) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 801722103908155412) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 909801897694150664) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 9002920912068589207564) (lf 4630683653)) (node (lf 12416508041) (lf 95661001654296) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233316286277107722) (lf 1080981565829988416) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8657969257) (lf 122606955757610) (lf 8657969257) (lf 8657969257))) (node (node (lf 86321394720907) (lf 100060054863896) (lf 882798990016725028) (lf 86321394720907)) (node (lf 837769598262853778) (lf 1080983764853276696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14161584277) (lf 9150593980134220103758) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284712) (lf 1044957722250641476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836929063844724740) (lf 109962102145096) (lf 7453331375972059414570) (lf 10182836929063844724740)) (node (lf 16644513974) (lf 1116988373152989230) (lf 16644513974) (lf 16644513974)) (node (lf 794719) (lf 1098953083654496264) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 666607517815701512) (lf 8657838145) (lf 8657838145))) (node (node (lf 846764701413228684) (lf 819734300642934800) (lf 945864779573641286) (lf 846764701413228684)) (node (lf 680003) (lf 1135024762163740724) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 945837291984273428) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 747674506507878412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 6567788569145960087572) (lf 11208302727)) (node (lf 837765199679471754) (lf 119852807651352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167996941) (lf 1117002666804346952) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 122607492628530) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 123156241842200) (lf 891813885987192868) (lf 9731956875)) (node (lf 33538930286613) (lf 1008892084880834588) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164759) (lf 9150666047623862812768) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 1008919577168183374) (lf 9002857882564526833714) (lf 963870385950048390)) (node (lf 138001260044443) (lf 1008901980485681198) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 860288693293219852) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 927820693310537744) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 1116992771199598646) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915977) (lf 97862910623780) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473729) (lf 7231871351402665394188) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3342667) (lf 6936804511016068513804) (lf 90119)) (node (lf 15100813457) (lf 8043708236831480463376) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 963872580610654266) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 127556167467044) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731907717) (lf 3416479) (lf 9002839851673342902292) (lf 9731907717)) (node (lf 11142328850567594819598) (lf 123151745286168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174932169) (lf 9298276015816687157320) (lf 16174932169) (lf 16174932169)) (node (lf 1135043461982863588) (lf 1098979471933562936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731940489) (lf 1135002774548742190) (lf 1098987168514752548) (lf 9731940489)) (node (lf 101717107957927) (lf 8043681221830785957916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248285069336) (lf 860280996443275272) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 974959) (lf 127550328922204) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 783705503086870544) (lf 9002902921859335503928) (lf 14698111123)) (node (lf 8389140541) (lf 1135009369000722484) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 1044957718492545036) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 7305757404690416893960) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3277145) (lf 7453367388276404027404) (lf 1335443)) (node (lf 10847144912193109418018) (lf 783712100156669976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490495625) (lf 119852807848000) (lf 13490495625) (lf 13490495625)) (node (lf 16175194347) (lf 1044926379995160614) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 9003056024455457079316) (lf 11476885643)) (node (lf 32439284441139) (lf 131948912148504) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 1117015860944044108) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147497) (lf 1098981670956818492) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013723795) (lf 1080966176089964602) (lf 9002857875967457067046) (lf 12013723795)) (node (lf 31339772813337) (lf 9150548916650155622428) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 909801897895477256) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 7305541231908302716936) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 702640711807500304) (lf 8560235109484052758588) (lf 85837127663780156267462668)) (node (lf 516143) (lf 113254932774964) (lf 516143) (lf 516143)) (node (lf 134155989721284) (lf 828743701672427540) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162411) (lf 666609713080860684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 9003056020057410568204) (lf 13221568645)) (node (lf 1908873) (lf 927837185984806936) (lf 1908873) (lf 1908873)) (node (lf 129206509461643) (lf 1135026961187029056) (lf 129206509461643) (lf 129206509461643)) (node (lf 2105585) (lf 1098971775352168490) (lf 2105585) (lf 2105585))) (node (node (lf 79174300680324) (lf 4295254040) (lf 93464662720548) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 1117015860944044056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14094467220) (lf 9150566962934502342742) (lf 14094467220) (lf 14094467220)) (node (lf 1153058410315186360) (lf 909835982755938374) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 1080973872671359048) (lf 8560172049193664806954) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 927837185984954414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 1004384090159480844) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 801715503818375176) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 981863889644191760) (lf 1044946171204436042) (lf 270351)) (node (lf 1728707) (lf 1135026961187029044) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 122605479362580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473719) (lf 846753699786424332) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 9002758786880050085908) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 138546787024920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755149) (lf 8265069196502723313736) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 138551552344088) (lf 1044936275599491108) (lf 13892706443)) (node (lf 64325255864341) (lf 819740899189112860) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 122605479125012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 111057050501194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 981902379597906006) (lf 9002902918560800620594) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 9298086850338686091310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 882782499154460684) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 8560054936911655288840) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 1134986279256588304) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 9150485880549023481910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016101) (lf 105015977410596) (lf 16712016101) (lf 16712016101)) (node (lf 3178821) (lf 9002758782482003574796) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7748461250260765179916) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8043744265628499492880) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 9150593969139103825978) (lf 57729259986953) (lf 57729259986953)) (node (lf 925803) (lf 134148203995172) (lf 925803) (lf 925803))) (node (node (lf 1138699) (lf 3441023) (lf 8560136008302017871892) (lf 1138699)) (node (lf 16040452267) (lf 109956263641112) (lf 16040452267) (lf 16040452267)) (node (lf 16174932113) (lf 1117005965339246668) (lf 16174932113) (lf 16174932113)) (node (lf 7986667575) (lf 891817742196850748) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 123156241842228) (lf 127550328897572) (lf 10805715081)) (node (lf 135802102669463) (lf 9298059818845317169180) (lf 135802102669463) (lf 135802102669463)) (node (lf 104575551798932480008470554) (lf 1004400582565707784) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 134155384815708) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 900799095143333904) (lf 1098979471933538360) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 117653516058676) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 105013292859412) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 9002857859474782650376) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3391835) (lf 9002893890470824935436) (lf 872488965)) (node (lf 15503581351) (lf 900805692213133336) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 138546787221568) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 860288695306485802) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 891803990382395428) (lf 1155085)) (node (lf 63225475784723) (lf 1008919572671741976) (lf 63225475784723) (lf 63225475784723)) (node (lf 12470512453668770955282) (lf 1135043453861691468) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658034793) (lf 909834883244310596) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161436819) (lf 13086851136) (lf 9002812842170206535722) (lf 14161436819)) (node (lf 66524279136281) (lf 9298140883638609985564) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555702301) (lf 1004418174752014344) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067569) (lf 8559919828922833928200) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 9297861653864642740240) (lf 7453376426261984362564) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 131948912148532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 882786897200971796) (lf 7047274535) (lf 7047274535)) (node (lf 3440943) (lf 6789068428839538032652) (lf 3440943) (lf 3440943)))) (node (node (node (lf 882786900221427845) (lf 3228003) (lf 828743699055018004) (lf 882786900221427845)) (node (lf 3154468875) (lf 1116988373152940056) (lf 3154468875) (lf 3154468875)) (node (lf 1053955576127045770) (lf 1117024657037197376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 882803389875388466) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 5100560408) (lf 846774590507466788) (lf 1171471)) (node (lf 64325255864371) (lf 1135043453861691416) (lf 64325255864371) (lf 64325255864371)) (node (lf 16376168596) (lf 9298167937122211463254) (lf 16376168596) (lf 16376168596)) (node (lf 8389615675) (lf 1004418178912763974) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 117658683621452) (lf 6936804531906789441586) (lf 3691192343)) (node (lf 103916399648923) (lf 1135002771931004974) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 860278797688422412) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 891787497707962376) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 8264961079325340647440) (lf 778255) (lf 778255)) (node (lf 97926681079912863791333380) (lf 1117024657037197364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 1098983322371915796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326265) (lf 945832893064970252) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1122313) (lf 3178869) (lf 9002776801278559600660) (lf 1122313)) (node (lf 499755) (lf 963870381587218456) (lf 499755) (lf 499755)) (node (lf 43435743043599) (lf 8855401035659521736776) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187077582389300) (lf 1004410481391730744) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7600842263877932630150) (lf 89620667269148) (lf 909830483788398628) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 9297996768450533867548) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967255) (lf 14966030399) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672658288700) (lf 1044957722653294666) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214797321) (lf 1117010368419266646) (lf 7231970454783723536440) (lf 2214797321)) (node (lf 35738222026781) (lf 9298167915131978907694) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 1004411577950584844) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 7305712368694143107080) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 8265042144118633463824) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 1008906378532192310) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145161) (lf 108864469516324) (lf 16175145161) (lf 16175145161)) (node (lf 3293509) (lf 7231889365801174908940) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 7231970430594467725324) (lf 1335429)) (node (lf 1400995) (lf 9298122862643030704144) (lf 1400995) (lf 1400995)) (node (lf 7047028745) (lf 963880277192015936) (lf 7047028745) (lf 7047028745)) (node (lf 1024113) (lf 1004403883113906214) (lf 1024113) (lf 1024113))) (node (node (lf 5033385995) (lf 734172510832263184) (lf 8560172037099036901396) (lf 5033385995)) (node (lf 96218744414351) (lf 1008916274136809496) (lf 96218744414351) (lf 96218744414351)) (node (lf 16175079569) (lf 1080981565829988428) (lf 16175079569) (lf 16175079569)) (node (lf 16712130743) (lf 1004418178241675324) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 100066497495094) (lf 6936741474914936373286) (lf 3422724115)) (node (lf 135801968320663) (lf 1008892084881031196) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868874) (lf 846751503112175624) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 981863889643962384) (lf 882808887232200764) (lf 33537050976269)) (node (lf 16912982202) (lf 136347495432244) (lf 16912982202) (lf 16912982202)) (node (lf 827461) (lf 1004393986301149204) (lf 827461) (lf 827461)) (node (lf 3260709) (lf 8560172030501967134728) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 8560181039900245147660) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1008892084880637976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081278475) (lf 1117005965339246656) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 1004411579963850794) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 107214061027352) (lf 1044926379994693668) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 1080981565829988376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 9150548944137946316878) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554745) (lf 107758515617860) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004497941) (lf 131952334995520) (lf 828755796099006506) (lf 29139004497941)) (node (lf 66524816023577) (lf 9298275991627431346204) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406604316) (lf 1044940126038065160) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034785) (lf 6567707497755597504520) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386137229) (lf 8043564121643404345360) (lf 8560199085085080240196) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 1117005965339246644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 1004411578487455764) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 7453151215494289850380) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 909808493555646484) (lf 2617368583)) (node (lf 102816082649227) (lf 109955995041816) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167996997) (lf 963880277192048712) (lf 5167996997) (lf 5167996997)) (node (lf 16846332147) (lf 1004413779524010034) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 117653515821080) (lf 1044932977064558628) (lf 5301723147)) (node (lf 29140480991253) (lf 837755296490618908) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 9150593986731289870426) (lf 5839052823) (lf 5839052823)) (node (lf 16980599019) (lf 1044943978019749958) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 131952334995532) (lf 9002839868166017318962) (lf 14429642899)) (node (lf 138001394393243) (lf 9150485876150976970798) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821409) (lf 1004396184787566604) (lf 17248821409) (lf 17248821409)) (node (lf 3285391) (lf 6936723444023752441864) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 8264979093723850162192) (lf 1319055) (lf 1319055)) (node (lf 13490495621) (lf 100060658925622) (lf 13490495621) (lf 13490495621)) (node (lf 13282196222757368004680) (lf 105014769303588) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3342709) (lf 7305712375291212873748) (lf 9739988966106397196292)) (node (lf 303117) (lf 1135007169977434136) (lf 303117) (lf 303117)) (node (lf 12322920488879339913230) (lf 8855419050058031251528) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566708) (lf 1004413779926663224) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224988445433233416) (lf 1080953531236483100) (lf 1098981670956531748) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 963856087936139292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120885273) (lf 1004379691844468744) (lf 8120885273) (lf 8120885273)) (node (lf 1153060609606975676) (lf 122609640112210) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107144219) (lf 1080983768276009050) (lf 9002857885863061717048) (lf 6107144219)) (node (lf 68723570860085) (lf 100060658843700) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 945860934504169484) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 6936804508817045258248) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 927820693310636048) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 9298276005921082507318) (lf 127007486173319) (lf 127007486173319)) (node (lf 876619) (lf 111057050353700) (lf 876619) (lf 876619)) (node (lf 3227975) (lf 8560054939110678544396) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7305712370893166362636) (lf 155653)) (node (lf 6510092321) (lf 1116971880478769168) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 1008908577555349562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 12818546724) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205143287027277828) (lf 3187075) (lf 7305739396888977145876) (lf 9740205143287027277828)) (node (lf 11142112669538808283150) (lf 113254932676632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893165199) (lf 9298167929425630068808) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 1044936275599810616) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956873) (lf 981880387217866798) (lf 1098986069003108388) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 900805692481929244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272712) (lf 74773166325768) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1056879) (lf 1098993765584724050) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1135030264486920288) (lf 8560172056890246201400) (lf 10537361547)) (node (lf 35738221977629) (lf 900822184887795764) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 122604942491660) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 8560117987306438590472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3539287) (lf 8560136003903971360780) (lf 1204363)) (node (lf 1368103) (lf 9150593946049359642640) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1135017065582231616) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 900809545336029200) (lf 9002920916466635718676) (lf 13624254603)) (node (lf 1974417) (lf 117653516156952) (lf 1974417) (lf 1974417)) (node (lf 1080987069697294480) (lf 1117012562409111628) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577650871) (lf 1044938474623066172) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 102265520750650) (lf 7305739406784581795878) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 891787499385962504) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 6789032397843495747592) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 702640710196887568) (lf 909830484996472892) (lf 85837127537679366701088780)) (node (lf 532543) (lf 1080973869248479284) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1004400583371014164) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 945830694713180168) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 945832893736435724) (lf 4630814725)) (node (lf 15637733513) (lf 95661806960664) (lf 15637733513) (lf 15637733513)) (node (lf 99740291233317385788735498) (lf 1117010363385823296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 1044940128319766570) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720901) (lf 107214597963800) (lf 891806189405683748) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 1117012562409111576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443400341) (lf 9298167932724164952142) (lf 16443400341) (lf 16443400341)) (node (lf 9445854497302812360888) (lf 1098986069003329604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931262867980292) (lf 963880282359513160) (lf 846770194608521258) (lf 10182836931262867980292)) (node (lf 1531963) (lf 837765193303277614) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1099000913752653832) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 9002677715489687502856) (lf 17249050873) (lf 17249050873))) (node (node (lf 846763051944411276) (lf 837748699420852240) (lf 1044943972181180486) (lf 846763051944411276)) (node (lf 1614019) (lf 1008926169741606964) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1004418175557320724) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 765688905285795852) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 6789149498030877360148) (lf 13355786375)) (node (lf 1053944579064422562) (lf 123151745187864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241755205) (lf 1135017065582264392) (lf 6241755205) (lf 6241755205)) (node (lf 16846315731) (lf 1044940128856637490) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 123158389325848) (lf 909828284765110308) (lf 9731956871)) (node (lf 64325524332597) (lf 1116978477548339228) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 945866985240674378) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 1008919579315667022) (lf 8560172053591711318066) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 1116988373153185838) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1004403881369075724) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 7305676339897124077576) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 981863889644290064) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 1135007169977516086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016103) (lf 122607492284452) (lf 16712016103) (lf 16712016103)) (node (lf 3506497) (lf 7305658327697637818380) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3375437) (lf 7231952416195958210572) (lf 155655)) (node (lf 123156108116112) (lf 8265069165716397735952) (lf 123156108116112) (lf 123156108116112)) (node (lf 40136939708425) (lf 1008908577555447866) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 127550328922148) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004101) (lf 3539325) (lf 7231970434992514236436) (lf 13490004101)) (node (lf 91277957943849737030778894) (lf 131948912050200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893181585) (lf 963883575726948428) (lf 13893181585) (lf 13893181585)) (node (lf 2023543) (lf 1099000916973879352) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 10939269172) (lf 111056849027108) (lf 9731940489)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 765686709819359240) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 127558314950748) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 79168327057424) (lf 909828285973217336) (lf 12550627467)) (node (lf 68723839311901) (lf 109955995140148) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1098983321835044876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 7453331357280361742344) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3293529) (lf 7748515293456293724172) (lf 1597587)) (node (lf 10847144907794593103878) (lf 85765396856856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 123151745384512) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 1044957720237375526) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 765703198936973348) (lf 13624369291)) (node (lf 30240126951443) (lf 136347495530520) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668972421186) (lf 1135030259721961548) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121131113) (lf 891820491177246788) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161207443) (lf 1116999922454822970) (lf 7453367402570055188518) (lf 14161207443)) (node (lf 66524279136309) (lf 9298122869240100470812) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 1004413776705437704) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 7453115184498247565320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 7600761199080276983824) (lf 1044938474623041596) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 117653516156980) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 860290892853379092) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 6124985642184786214924) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 747678904554389524) (lf 10000375941)) (node (lf 127555698213000) (lf 963865983540641816) (lf 127555698213000) (lf 127555698213000)) (node (lf 129207314768011) (lf 1080987063388209216) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 860288695843356722) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798154) (lf 10939269144) (lf 1044928579017981988) (lf 85771571798154)) (node (lf 33538930286643) (lf 1135030259721961496) (lf 33538930286643) (lf 33538930286643)) (node (lf 16376283284) (lf 9298140915524447191126) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410180968632) (lf 1004413780866187334) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85771907383428) (lf 1117002666804314147) (lf 8560181056392919564330) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 981880382318706734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 105012755988492) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 828737101985251336) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 1008885487811067920) (lf 1044950569250947154) (lf 778273)) (node (lf 1613893) (lf 1080987063388209204) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 882782497342259212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 6567806583544469602324) (lf 13355901063)) (node (lf 4093992997) (lf 100059853537304) (lf 4093992997) (lf 4093992997)) (node (lf 12249052438445024641036) (lf 9150512912042392404040) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727597867123) (lf 1099000916571226162) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 1098979471933243428) (lf 11745222791)) (node (lf 33538661720085) (lf 9150404801462079504412) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 12818571300) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 122609103241290) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 1008923975214694486) (lf 9002920932959310135346) (lf 1677893641)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 942115) (lf 1004410478438940684) (lf 942115) (lf 942115)) (node (lf 3326217) (lf 6789203534629336137736) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 900799095412162576) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9298059833138968330294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 107764957872164) (lf 15638241481) (lf 15638241481)) (node (lf 3195205) (lf 6567806579146423091212) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 828739303424589836) (lf 1106053)) (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 7047028805) (lf 9298167921729048674362) (lf 7047028805) (lf 7047028805)) (node (lf 876621) (lf 860280998456541222) (lf 876621) (lf 876621))) (node (node (lf 2885787659) (lf 3473791) (lf 9002857866071852417044) (lf 2885787659)) (node (lf 11745419407) (lf 927851479636181016) (lf 11745419407) (lf 11745419407)) (node (lf 16175079625) (lf 1135020364117164108) (lf 16175079625) (lf 16175079625)) (node (lf 16712130803) (lf 1004411581171810364) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187977) (lf 123158389325876) (lf 134148203970596) (lf 1187977)) (node (lf 100617327796375) (lf 927827290380402716) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 860288693024784392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1099005865245966440) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 79169937670160) (lf 9003056044246666379320) (lf 1286173)) (node (lf 8389107741) (lf 119852807749684) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 81370236092436) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 7305793433487435923464) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7453376395475658784780) (lf 1409359877)) (node (lf 12282290311) (lf 85767007469592) (lf 12282290311) (lf 12282290311)) (node (lf 50033081294923) (lf 963883575726948416) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 882810541734133802) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 1134996725959720976) (lf 909818389160312868) (lf 15944059559947)) (node (lf 63225878470707) (lf 1117005965339246616) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698602707) (lf 8043744299713359953998) (lf 14698602707) (lf 14698602707)) (node (lf 8121032761) (lf 1004413780731969604) (lf 8121032761) (lf 8121032761))) (node (node (lf 7748434236364146507923) (lf 113260637044800) (lf 6936804527508742930474) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 9150593952646429409308) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057693) (lf 105012488011784) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 9002641686692668473352) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 783705504295010320) (lf 891820484533469252) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 136347495530548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 1004410478975811604) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 6936642381429482881036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3260771) (lf 846758097832935444) (lf 1105927)) (node (lf 7181033515) (lf 1135002771930857496) (lf 7181033515) (lf 7181033515)) (node (lf 1053962173196812426) (lf 1135039055815114816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 1004410480989077554) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 10939367448) (lf 882803388063301668) (lf 1140973575)) (node (lf 33538661834789) (lf 783712101364776988) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 108864469696582) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838675991) (lf 119857706909772) (lf 7231952437086679138354) (lf 5838675991)) (node (lf 138001394393267) (lf 900815588086579246) (lf 138001394393267) (lf 138001394393267)) (node (lf 8657838173) (lf 747674510333100044) (lf 8657838173) (lf 8657838173)) (node (lf 3187075) (lf 74772964999176) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 9150404794865009737744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 1135039055815114804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 1099000914557960212) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 76971988254732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3195253) (lf 6789203541226405904404) (lf 13745036271621)) (node (lf 352269) (lf 1008906378532012056) (lf 352269) (lf 352269)) (node (lf 12322920488879339946054) (lf 9150548940839411433544) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936103172250681396) (lf 891817741928415288) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187857) (lf 85767007789084) (lf 945859281344233508) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 900805692213428252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272537) (lf 134155384815679) (lf 6510272537) (lf 6510272537)) (node (lf 139105067245757) (lf 1099000918181838922) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3825410057) (lf 1135024766928781398) (lf 7305757431078695960632) (lf 3825410057)) (node (lf 68723839311931) (lf 837769590141796404) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 909832137485139980) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 801715506637062152) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 8855337954478412857360) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 1116992771199696950) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016073) (lf 108858027065380) (lf 16712016073) (lf 16712016073)) (node (lf 3342661) (lf 7305676342096147333132) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 7305757406889440149516) (lf 1597573)) (node (lf 1466531) (lf 8265123208911926280208) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 981894675969933376) (lf 13490512069) (lf 13490512069)) (node (lf 925773) (lf 1004406082137194534) (lf 925773) (lf 925773))) (node (node (lf 5033517067) (lf 783715955024183312) (lf 9002893894868871446548) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1080973869248479256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429406408) (lf 1117010363385823308) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577880279) (lf 105015977672764) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 1008906383028650038) (lf 6789203551122010554406) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1080949679992700956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 882810539452432392) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056431) (lf 630578717038575624) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 1008885487810838544) (lf 8560172059089269456956) (lf 51129237020685)) (node (lf 138551150198940) (lf 138546787123252) (lf 138551150198940) (lf 138551150198940)) (node (lf 827429) (lf 860280997248581652) (lf 827429) (lf 827429)) (node (lf 3309861) (lf 891787499184635912) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 7748542315054057996300) (lf 2483134469)) (node (lf 1515687) (lf 1080949679992307736) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385855918146) (lf 1135020364117164096) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 909832139498405930) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 13086654488) (lf 801734195516096548) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 1117010363385823256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 141303956283625) (lf 122608700588100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83417800140907063963435012) (lf 131954482479168) (lf 8560118005998136262698) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 837765192095268910) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492374438441861148) (lf 1044909887320743944) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034753) (lf 6789068426640514777096) (lf 8658034753) (lf 8658034753))) (node (node (lf 6936696433977169445004) (lf 8264925050528321617936) (lf 9002920942854914785348) (lf 6936696433977169445004)) (node (lf 565315) (lf 1008923970718318644) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 909808494965243924) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 7748299120674179547148) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 81370034765844) (lf 4765048839)) (node (lf 129205167055019) (lf 5100699672) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 981894675969966152) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 945860937054306354) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239495) (lf 117658683621400) (lf 1098976173398310948) (lf 3154239495)) (node (lf 64324987412517) (lf 85766202359836) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 9298167939321234718810) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 1044943972181205062) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 136350381572172) (lf 7231970451485188653106) (lf 12282159239)) (node (lf 102816351084699) (lf 9298059828740921819182) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 860285394758287372) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293443) (lf 747672311108517896) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 9297996761853464100880) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 981884780365217846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044872) (lf 93464864047140) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375425) (lf 6567788564747913576460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 8560090972305744085012) (lf 79791760533807327459983364)) (node (lf 499725) (lf 102259682131992) (lf 499725) (lf 499725)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 945860937456959544) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784716) (lf 95668450787374) (lf 891820483057057828) (lf 1224996691971784716)) (node (lf 1499191) (lf 981870486714056732) (lf 1499191) (lf 1499191)) (node (lf 8120967241) (lf 860268901815189512) (lf 8120967241) (lf 8120967241)) (node (lf 1153060609606975676) (lf 1044950575089516626) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 1117012567442522202) (lf 7305793459875714990136) (lf 3959644179)) (node (lf 4094124061) (lf 1008906378532012084) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 945832893937762316) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 7231952413996934955016) (lf 3293461) (lf 3293461))) (node (node (lf 4362346521) (lf 963849490866470928) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 900822184887844922) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876587) (lf 122609103093796) (lf 876587) (lf 876587)) (node (lf 3260743) (lf 9002776796880513089548) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 8560090967907697573900) (lf 286725)) (node (lf 10805813393) (lf 1134986279256686608) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 1135009369000771642) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 6376095780) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907719) (lf 3219847) (lf 828743701471100948) (lf 9731907719)) (node (lf 11142328850567594852390) (lf 117653516058648) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 9150666034429723279432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 1044957721445335096) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187983) (lf 1008901984982138926) (lf 108857825738788) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 7600959364060951412764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145536024) (lf 122604673597448) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1056863) (lf 1099000918718709842) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1135039058432458864) (lf 891813887463702584) (lf 12550643867)) (node (lf 68723839311925) (lf 1008908577555300404) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 1044940126306500620) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 9002839845076273135624) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3178841) (lf 9002857861673805905932) (lf 1335435)) (node (lf 56628540203047) (lf 9298167898639304491024) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 113254932774976) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 1004418176765280294) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 89619861962768) (lf 945837291782946836) (lf 11476787339)) (node (lf 16107552912) (lf 119852807847960) (lf 16107552912) (lf 16107552912)) (node (lf 131956429357200) (lf 1135026961187029068) (lf 131956429357200) (lf 131956429357200)) (node (lf 9150697582724241866934) (lf 1044957721713770556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 1008908582051905594) (lf 846767995585265702) (lf 12013707411)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 6936606350433440595976) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 702640711002193936) (lf 8560199080687033729084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1117002666804314164) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 828743699524943892) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1044909887320719368) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 8560235083095773691916) (lf 9463472261)) (node (lf 1515657) (lf 900815587817930776) (lf 1515657) (lf 1515657)) (node (lf 129207314800843) (lf 1135024762163740736) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 1044957720505810986) (lf 1974511) (lf 1974511))) (node (node (lf 702640716170477700) (lf 102259078152216) (lf 909820588183601188) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 1135026961187029016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443285653) (lf 8265123247394833252438) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284664) (lf 1099000917779185732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931263069331460) (lf 963880284506996808) (lf 8560136020396645777450) (lf 10182836931263069331460)) (node (lf 33539064487979) (lf 900815587818078254) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 860268902083624972) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 747672307484622856) (lf 17249050865) (lf 17249050865))) (node (node (lf 846764701413179532) (lf 79169132593168) (lf 9003056051943247773766) (lf 846764701413179532)) (node (lf 1630403) (lf 1080983764853276724) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 105013293318164) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 801717702841630732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 6936723450620822208532) (lf 11208351879)) (node (lf 1053937981793255562) (lf 131948911951896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458639373) (lf 7896134315027861192776) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 1044932977064927282) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 136350381572120) (lf 945857082320945188) (lf 13892722831)) (node (lf 31339638464533) (lf 1134992876326256668) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 9298276029010826690656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 945866978798223434) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 1080977171206242382) (lf 9002893911361545863218) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 8265069182209072152622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 860290892316508172) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 7453250292487068925960) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 1008885487811166224) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 8265042165009354391606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 105015708942372) (lf 15638257865) (lf 15638257865)) (node (lf 3522881) (lf 7453232280287582666764) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 7305739392490930634764) (lf 155659)) (node (lf 1335331) (lf 9150512881256066826256) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 1116994970222952506) (lf 7047028807) (lf 7047028807)) (node (lf 1126030764498567338) (lf 127558314950692) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13490069641) (lf 3359103) (lf 7305757411287486660628) (lf 13490069641)) (node (lf 11745452199) (lf 136347495432216) (lf 11745452199) (lf 11745452199)) (node (lf 16175079631) (lf 981897974504865868) (lf 16175079631) (lf 16175079631)) (node (lf 8121147447) (lf 882810542942093372) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 10939367476) (lf 1044946171204288548) (lf 10805715085)) (node (lf 135802102669491) (lf 8855337961075482624028) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 860285394489851912) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 134153237332060) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 819734300642705424) (lf 945857082992246840) (lf 14698111115)) (node (lf 4094074909) (lf 5100798004) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1098955282677751820) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 846751502910849032) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 882782498953134092) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 819740897712504856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012041) (lf 131948912148544) (lf 15638012041) (lf 15638012041)) (node (lf 16175194319) (lf 1099000915765919782) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 828753594659684388) (lf 13624500363)) (node (lf 63225610018867) (lf 138546787221528) (lf 63225610018867) (lf 63225610018867)) (node (lf 12470404365078690807826) (lf 1117024657037197388) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 891820484734795844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 109962102112320) (lf 891803991859052582) (lf 12013756563)) (node (lf 35737953558553) (lf 8265123215508996046876) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 945860934235734024) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 7748263089678137262088) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 8264843985735028801552) (lf 1098981670956793916) (lf 86322065875085)) (node (lf 1564855) (lf 119852807847988) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 1004406080929234964) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 6272559594774731063308) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 765693303332306964) (lf 13221601413)) (node (lf 1400875) (lf 981880382318559256) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 1117015860944044096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 1004403883919212594) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771370446980) (lf 109955994902552) (lf 1098971775351734308) (lf 85771370446980)) (node (lf 31339638579237) (lf 1117024657037197336) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154513055892) (lf 8855446079352376918102) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 945864786217418822) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1117002669690388552) (lf 8560199070791429079082) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1008901980485582894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 76972189581324) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 846751500763168776) (lf 17248952545) (lf 17248952545))) (node (node (lf 221199) (lf 1116971880478572560) (lf 221199) (lf 221199)) (node (lf 11953940561512800755778) (lf 1117015860944044084) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642343) (lf 1044916484390510612) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 891789696731217932) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 6789167512429386874900) (lf 13356032135)) (node (lf 2885984269) (lf 900819985864507416) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 8043744296414825070664) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 860290895269298232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 89620667170844) (lf 882808885621522468) (lf 13892706439)) (node (lf 64325524299813) (lf 837755296893321244) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 122606687084582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566557) (lf 1044946177043005514) (lf 8389566557) (lf 8389566557))) (node (node (lf 3825410069) (lf 1008923977362178134) (lf 1098976173398655026) (lf 3825410069)) (node (lf 35738222026805) (lf 9150548926545760272430) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 891817738975625228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 6936777487219280986120) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 7600959357463881646096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 963870381587398710) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 107758515421220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 6789167508031340363788) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 8560117989505461846028) (lf 1138821)) (node (lf 417827) (lf 8855401004873196158992) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 109956263641152) (lf 4899512329) (lf 4899512329)) (node (lf 925797) (lf 1004396186532397094) (lf 925797) (lf 925797))) (node (node (lf 5033271307) (lf 3506559) (lf 7453367392674450538516) (lf 5033271307)) (node (lf 16040452263) (lf 963880277192015896) (lf 16040452263) (lf 16040452263)) (node (lf 15101141137) (lf 981902372551442508) (lf 15101141137) (lf 15101141137)) (node (lf 16712130791) (lf 1004413780195098684) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 131952334995508) (lf 1099005860212703268) (lf 1319057)) (node (lf 135801968418983) (lf 963856087936237596) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 828737104602660872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 1099005860212703327) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 927820693310210064) (lf 7305793462074738245692) (lf 15944730714125)) (node (lf 139100906021021) (lf 123151745286196) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 122605478903828) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 7453367386077380771848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7748524300655548481548) (lf 2483101701)) (node (lf 15503646887) (lf 963856087935844376) (lf 15503646887) (lf 15503646887)) (node (lf 58829174317131) (lf 981897974504865856) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911055) (lf 882798991828877354) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932939) (lf 95660598911000) (lf 945847186716147748) (lf 42333143932939)) (node (lf 63225610002451) (lf 981902372551442456) (lf 63225610002451) (lf 63225610002451)) (node (lf 16309215443) (lf 8265105228598277226574) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 945863680263340100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 119857706909760) (lf 7231952432688632627242) (lf 1220629)) (node (lf 66524816023605) (lf 9298167905236374257692) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 74773166784520) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 666607514057605128) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 7379481334988652527632) (lf 8560181070686570725444) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 138546787221556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 891817739512496148) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 7231790286609372577804) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 882786895388770324) (lf 2617319431)) (node (lf 32438747488267) (lf 100059182432280) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 1135043453861691456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 891817741525762098) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 13086851096) (lf 891810587452260388) (lf 3154255887)) (node (lf 33538661834773) (lf 7379481341585722294300) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151175) (lf 9298276023513268551766) (lf 5839151175) (lf 5839151175)) (node (lf 8255135803) (lf 108858027245638) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 123156241842252) (lf 7305739413381651562546) (lf 5838921751)) (node (lf 103916399583387) (lf 7600959373956556062766) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321697) (lf 1004393985764278284) (lf 6510321697) (lf 6510321697)) (node (lf 3195139) (lf 1044909887320260616) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 9297978747454954586128) (lf 1319067) (lf 1319067)) (node (lf 11953940561512599404548) (lf 1135043453861691444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 105014500835364) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391803) (lf 1044912086343516172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338245) (lf 3277173) (lf 6936777493816350752788) (lf 40133315338245)) (node (lf 4093943821) (lf 1080963973643681816) (lf 4093943821) (lf 4093943821)) (node (lf 12322848423038629232654) (lf 9298122893429356281928) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13724918087124272316468) (lf 891813887665029176) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 103360267517988) (lf 9346855575561)) (node (lf 93091568007182266614972436) (lf 85767007764508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120885321) (lf 860264503768612872) (lf 8120885321) (lf 8120885321)) (node (lf 141304224719037) (lf 115461539463250) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84626873552489231146975240) (lf 1008926174237950042) (lf 846777891189915704) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 100059853537332) (lf 4094124085) (lf 4094124085)) (node (lf 1876163) (lf 909804096918732812) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 8560090965708674318344) (lf 3522833) (lf 3522833))) (node (node (lf 4362346525) (lf 9150485859658302554128) (lf 4362346525) (lf 4362346525)) (node (lf 127007083520135) (lf 9150593966940080570422) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063176) (lf 122608834625572) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 7453250294686092181516) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 7453331359479384997900) (lf 1138823)) (node (lf 3557072901) (lf 8855419019271705673744) (lf 3557072901) (lf 3557072901)) (node (lf 128106595147973) (lf 1008916274136809536) (lf 128106595147973) (lf 128106595147973)) (node (lf 1024077) (lf 882796792805621798) (lf 1024077) (lf 1024077))) (node (node (lf 9597722763) (lf 89619861766160) (lf 891794096254402580) (lf 9597722763)) (node (lf 1433745) (lf 1117002666804314136) (lf 1433745) (lf 1433745)) (node (lf 123159128375440) (lf 1135024762163740748) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577880247) (lf 103360469106748) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 1008913531129298998) (lf 6936777503711955402790) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 1116978477548535836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 882780300131205128) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056415) (lf 6124949611188743929864) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 1116971880478343184) (lf 9002893916859104002108) (lf 51131384569877)) (node (lf 138551150198940) (lf 109956263641140) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8560181037701221892104) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 909804096717406220) (lf 4630618117)) (node (lf 1368201) (lf 1116978477548142616) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 981902372551442496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 1004413778987139114) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 100059182293016) (lf 828755793682972708) (lf 5167521805)) (node (lf 102816619585683) (lf 1135024762163740696) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 8265123242996786741326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 1044942878508122180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182728842672787832836) (lf 136350381572160) (lf 9002839863767970807850) (lf 10182728842672787832836)) (node (lf 11511308769138242404376) (lf 95661807009838) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 12839492374438441746460) (lf 1044957718224109576) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8657969249) (lf 6936642379230459625480) (lf 8657969249) (lf 8657969249))) (node (node (lf 720662262378037388) (lf 9150368766067990708240) (lf 1044942872669552708) (lf 720662262378037388)) (node (lf 581699) (lf 1080981565829988404) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1004413777510744084) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 8559955859918876213260) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 1044916484390027284) (lf 9597689991)) (node (lf 129204361715851) (lf 113254932578328) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241755211) (lf 1008916274136842312) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 1004418177570586674) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 117660831105048) (lf 846777889042399268) (lf 5301723143)) (node (lf 64324987412501) (lf 900805692213329948) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 9298239996915272777818) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 1044957722384859206) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 138549404860492) (lf 846774592655032370) (lf 14429642887)) (node (lf 138001260109995) (lf 927837185985052718) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 801717705861644300) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 6789167505832317108232) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 900799095143661584) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 1008906378532094006) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 122606955348004) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408193) (lf 6789149493632830849036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9002812830075578630164) (lf 9740205138888510980100)) (node (lf 1351112876378849292) (lf 1008908577555300376) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 16040714443) (lf 9298140907827865796680) (lf 16040714443) (lf 16040714443)) (node (lf 16712114419) (lf 1004418177973239864) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784712) (lf 95668450885678) (lf 909834881834975268) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 1008892084880932892) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510157849) (lf 666607518017028104) (lf 6510157849) (lf 6510157849)) (node (lf 140754468946108) (lf 1044950569250971730) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 6107127827) (lf 1117015863829921888) (lf 7453367412465659838520) (lf 6107127827)) (node (lf 8389107771) (lf 1080963973643681844) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 7305739390291907379208) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 981863889644388368) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 102259682181178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960523) (lf 115461539381284) (lf 7449960523) (lf 7449960523)) (node (lf 3293511) (lf 6789203536828359393292) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p37027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130c873478f8f1e075295ac04307a94ace93183d4a56315f434552af90e619da3e4c8810f914ab633b83d50fe621e2955c291014e099a954c77d10f14a9e031806f08614a9603785c908094a8e07680e9005d0f561de83d4a54307e442681a70f171fa43c5529f8c5a18ac2c6487f910221fa7a1d29f1e86067c0d08f1a9e873d0c0cd8f30a53f3cfc793819d1f1d410e22d846920854a76389871b0df14a6e1de80430286498c1ea52998a9e1a841f984eca52f10c423e8404a52b0f24306858ca52701343d44367875a0d9a2e3c5c70b861cb215dc21705754a4636f8366a45b1d1c916528f8b6201642ed928d81024a2e430876b90821daa944c0d705150da61d68368a50f0eb436f8368a50b061c0e152838c1a02bc13452818b2a176a93fc6390c6a1632285c4d70a1549f62188483080949ee4f680bb160949e62818c70a4ef2cac05d8a18a4eb13ec27a84f9190549c60ba816d1f6540ae815927108b640ba939c4190b2a0f52938c45f205540fe23f8456a05740fc232902aa4df3d7c0b6906e970329b4937927116ee0cec5c05271865e0ccc5cd526f94da29a452b833114b149b638d926b8e221b2a934cca31962149c6545267807e0f5a932c65d09950f5e2cd83d68fe721043f9477d90821df2931c7f50eff1f6c3bf52618c4a0eac06b828887731cd41d2820507160ee292fc737076d49762a1873f0ab1496e06887450e5949661e385510a9e101292bc16d02851eee44287baa4ab186c30e8caca4a704cc25f430787520c1a928c7670fd948ce1d29232a49f00e41e9524d878e01a40788404a497029422852498312061422852478a9e47a4017818303dd49163ee87af91221eba921c8450f0b222c3c248698c8a21a440740d18db61b642c640cd819a005c0685241814a114a91fc1cf01f948f636e86fea47705ec28b5239814a115291bc6e10976147a91ac543040a48cc2ac87e51093212c4245233840a0eea918c04d00ee00ba1a6c6d703020d32917c3ad0dce48b6315872c8abb152c2ae522b8a9a0eb4374872ca45301441ee52278bc61b0a37ec6850df9071e3348133058d07160e281d7038d489616f811b0289488e2cb8222a44316dc02e83eaa43f01fc3cc8767910e1d9a90ec11101951b3636f872c8d931b3438986c8a4371d1c37c5219a41e1faa1e7c3bd079d485e2bb8571084a1002905c047241548561de83d6a427031c0d781b503dd482e08680ca90cb21f443241098372042406352098d4a05841904803900622143f55203821a02428ffc6670dd20b228fbc11d028947d6352816109d5441e1e1864f023a12ca863c14520bb1e6c3bdc8670ef5416e0ea883311161e3a40fc6b90d7a1cb23fcc04f07b91fde36e851e8f53028c063475f87921d7a3d0c07702991d7e30680af08a51d662c987670ed61d643af887510c219dc2b285da8eab028c147826680ef049409181ee800f16cc00385db00eb482c3d0400380ee01d406c80f5103e47d43d490c70b2200dc01a80310196029482d905d20b216c48ff87f70ff21d543ac885b100a176430e8002a0bb1074052905b20ba117c54950c7a3ea1ea401b803101a2032c0dd80a3014a131c38091f7083a441c86392030005481e2a8863b090d441e2c88803100a1d543ac885b10e61fe48ff91072412442a901d0c708be43dc900c2732195431e863827321e547de549861f154147d601b803500621ea48fa91f320bd47d63d480370062034406581bb014647cc381d0f904e64332380c7010e221c0a8efc21d23bd1ea601c8037006a415c01880d1019606ec0518009a1de09cc86140038012000c8fa47638ec61ea28f8c7a70fff21043ff481f81ae01dc06c8039006e00cc01a8fab1f9a47dc7e1920723e248042b88591006e00cc90187550d5a207c3778fd4a3ef47c42d980070f421e9c3aa875f10b61ffc8ff91f690d322444345211910a200a907c7550fed001e00380010b6608b2906c7f72417221442d47ab910a1eaa904c6ef0d5a47ea903c4c71fb148168fc8804a403164401b803300723f341e28031001200041ee841d1f9e3f542d883e90d5a1bbc9005203806e00cc01c8fcd078a002400187f7100647fc7e7806f083a100423e8fd124063f52900d2010fed480e2fd845f08811f4e3b187d2a4031d5440fc85b10e647ea3adc75b103d47fe004800123fb16c41f4485d8eb221728fdc5db0aca19c28f9c5a723e51ef63ad87bca3f31d643fc51f7807200dc01980311f9a3f3c1e2841d07ba163c2d485db0d5a3f628fac5fb088147c601c8037006600c48f88fcd23e63f5a3d1c8870f4547ce1e2842907b947c67e685a71fad47be44287a0a3db16cc2ed51eb908e1dce4368772a3d3056c0af802ea3cf05740ac802ea3cb1b740c4851ea3c7035c07f51e1874a0ee25f1c127058d29b68f08be306720cb45364be3a3c22f8c1958a8ea3c30cdc194833514f1477e093865f058d47760ec81e10385476e5568cab09ea32728ecc46308d245fa8ebc469233147560ed81e30385408e23484652045474e8ea91d323ae43ec1679162a3ab475417282cd05c243728ebc2d305d2434a8e9d1d323ab475416c82ef21a1475687682d522b5474e86f915305ba45ea8e8c06700d607ba1e8c3bd07a1473e8e791d1006600dc7d551d1a39e3cdc01e8f1aa39f00d401d80411e39) (ReplayFast.packedGroup 6 0x4c9e39a8558a5bf05e4944c6d3069d2f065e082a5139e4b7c944532190ee1f7a96fcb9b04022f0496f848f176a2eec06c93210e0a1cdc5eb80bf01fa1dbc407932588f210cc21a8bc926471b74976532186da2e6c5e08bb5091e2eec06c931f840202fc97e5289939e4a245e7531b84a20d3a944c36d04062e6c933874317824b7c5da853117ae4b645d380bf09164a2497e4bc1a5be2f04104931b263b1d242ae531b97a62ed430c8bd6a63308045cd531780f203fa5e0d2df06da2f3c98b8b9b040a499c5da8525179215348f284b5178213d4534531797ae2f3c1b68bb50a622e6c989c20524cd4b7e98a8bd3054a273c1508b4301ae2b945cd81f707420e6405d92df179e0db498080fd0e0a1dbc4078bb52626123c5dd53138dbe4c4a98ac61d17694b7e57292df17694c4e23c8433086a4bec5e45311839e4bf2987c223261b1e7c3fa530b8f5e1dba984d1e706454c1e070847aa5974b843f287750e8207dc9658bb5017a4bf406c8bbb09122e9c03c8a68a47748ec07e52438a6a490a982c6e90a45490e0fc80bb257e490c42381cf0ee603f2969c62325a54c0e06c847b08261912980c0d725f94bfe02680c8a5fb478496d80fca5f70644290478f8f0a1e3a446c78b11194be60c086d7069d4bde3c380fca5eb48dc91c52f38d021be2978d2db23c14bbe39b91e0a5db062429052eb8c4611e2974c5c908054b9e0bd852f0da2145a921c1f924854b963d78288a5c706443748520a5c307dc96e52df86da07e4299926717354b763a091e0a5b71dd43f252d9840a499c278852517822f2496bc54f096a479296ac74323c1490e95f92430351499e3a19266a5a7036423c52d190d61912967c6dd0a414b363f38870a597040405e8bb4a59348ec07f52c7901e1dba962c62905154b0e07f923b0c891e1e3b98786a5831d6c3f852af90324aba94bc6d10a294a3e43b8844a4cf499c8f0528981b22eea939c3b724cf1f9492fc8490ab1495e02f806103dd493e3ae8792a47f48fc0d4485983aa216291dc77710e148d61f784eca45b1b44440522781b203fa912c1610d4a47d425b832502660b22911c1330cd20b22909c5990de547f60269212a3f70f2494b503f879240fa8f1c59323f52266209928e912f00d492b4895874a48d2449c46924cd224601c927291171b6c916488987564a22443c3a524bd0f5e1de83d6910b0ef492748818a8a48ea43ec3bf23f921b610892228213011c084484b80864892420c697244d1bf63a286fc8eab086c3aa43bb874a0eea144c3ab0511096610a8258888b0f0422248358402478a2acc5430ab10f961df83e487d70efc1f5430987520c22117c213045d08ae109822a845b084c1164229842608a2145c3ab05150a161d5828488830f04220430587520c121a5c3a706950a361d5828c850f0eac14342238422088a15ec21705790ae610b82b8876f0e941db43b5874a0ed21d9c3a507650f4e1de83d28fd3010c1e844b1878612c21f3c3bf07cd0fa61df83e887db0efc1f644ad878612b2257c3c3095d144e2a285128a2f151428b44798a9211e23c6c7e90f191f9e3f487e68f9f1fa43e747b98fd21ee23bbc7e90eed075642581d48f13212c3c44815909620523edc84b10691dd6425877480271f6c009479f8fb61e7a3b6c7db0ed91f063ed87c08ebb21043ae483f908220fa416c84110592086420882090d721b4435481390da204a3dac86d0f691f1644087c490ef222c4444833911620ca3ebc88b0fad1f0e44587c28f5b222c3d64855912221523b0c8910ec120c64488830901f224440747d591221f52433c86710ed20f6433883c9057219c41547d190ce1f4241dc87d1075201e43e88069053221c414484f910a213a3a9c8850ea5206644288188e1f2254387488f91321c3a42cc8970e1d215e449870e90ab223c387456f90aa15ba429c8530add2146428856e909f213c2b7479590b215ba3c9c8570add07563c981d48f231e440ea478d8f2a07523b0c78d03a9004e3b080128ebb1d7400947578eae004a3a9c75300250d261d38348869f0e9c1a745158a8a145226ec54709b911de2a4847688eb152423a447b8a9211ea21fc3c1087d110e1e08442887b0f0421e44b3878612ca955c21b25551fde2a687f6a52b086c94a5291875a4a4295fc20324b94af63a19232a4930f24924524b8792492a929c66924a548e61e49238a57708242ae521780ca485a8ffc21d23fd0d361d3834ca4830f249205221877e4882914c3c524511fe61e287f8a46f153491b429d87620a72243c551090d098e10d826284cf086c1334265843609921eec3c507b9146e2a6851a88af0f2422b445187921142227c3c9089d2f8e10e8be2863f0ebc18f4323875e0c8a192c3af06490dae1d6836a86cb0eb41b2423b843208ea134c21b04d10b0e10e82c2858f087416344bf879612fa201c3c7080513be2a784ee89db153c27644eb8a9e13aa18ec3af06390c861d783208597087416542c5843a0b12164c21d059109ae10d826a880b0f1c2024401878e10021fec3c707f90ffe1e383fe88a70f24229445587921152273c54f09cd13a62a784e88a471534291451f8a9a147a28ec54d0a3914862a68520a54b0f1c952528384364a0a8fac54f23e9071e10e81c6a4130ebc90451f3809e47ca95cc5a50d151e064408780a56f)) (q (ReplayFast.packedGroup 6 0x367271ec3ad076209ac71e8d0304de342aa16c19d1a6950ae32894049c7b0efc1d683af05960ec41358059285a115471e8461012e3814a1584131e1150ae1088059077e0eb41d782cb2856483c3a983eb023a046c26a84bf1cb950b638c8727284e1b0ca178f151c1650b4708542f8e321c9c3618e651cd650b620d816d0d5a2a7a78ac21105b6046ca16886d0446168478a542d8f2e1e743a9877d016e0512a14c3ad076209ac6c38d471ade357467b8d4d2852104c16d805908a621b42378797241e21f2a15c765017e01fa71ece3d04de37e2a14cd871a8e35bc6ae8d7519ee35346ac83bf042e0b6c08d8059013a21b43ae879ca84f1c840f284c10a3d50961d783b128471724037823a9d133a2435a86b11e293a2674186ad1d1150862f786c2a83f0ebc1d8941d889e1144a0dc57b003e08eaa0cc5a7085248a2a0bc091282b007c064541382220a9aa08c79f0445503e0ba8080a81b11f43af540b8b620f92a04c0650805501e04e8603088550163568676873f06541cf5403822a0242a00c3ad075e04cc33482ca885b10b49ffc04b07b90e7e376839ea7fb314c1998be0a7f70ec49fcc649054d4fde1d683b127d94fd6328811b27ea0aec3df87bb0efa21cc0a1833b0ced4fd6198832f02864aa433b53f383760e626ebc65f0589354e6a98dd6a7e3105c1ea53ef808a21b43ce87f3082a0f5256dcadd15b60dd45734e158d861ab41514d53875a0ec4138827b1c2a354c9f6c0a304c54fae20d85dea7d3050c82e886ca7cf104c2d893e580b20faa9f1c04127c3050c9efd05d04454f7602293aaa7b7195c09084b0a7b305bc0a153d794ca4f56531852714d54f4e38c87270d952de65bc8a5b065e2e329e8c8670f354f3e1c388868da70e9c3698854a79b1d0497ec20125f94f2e3f3888e8cc7199c33153c98b521fe29e3c6810d1249fa9e2c55d27871c4c27653258b9a4c94218533f81c24cfa994c75b0add4a3e29386d10e6a07e49948393251d4f0610381c2a77f105494053bd80ae00e4040925107a14eee0c886e90a3d03963a286850d8d038e07180e5005d4ee63a692baa76f4b6c1dd53b58d460c929d9c7350a4e15629d8c74d0ab94ebe1018ae4a75b1a4c0ab8308a5bf0e5412892dea757168c1ea53a98a0213d466b52318146086c91853a18666054c347830899cb4954672861f195149e693a8acb153613dc55c5275a4ea49e4668539da73a4e829d3c4ff09fa28fa9cec4ff27394e960b084eea747149c52053a1a73e31d42808a96a73f13cc27a8a9ea73b13f42788abca37340ac2318469237104c628091da825b04c409681eea73713cc51b4b338a6214cc2928b32a73318745685397896a139a9cad3950a6214d451a5395955e14cc520539383fa0e1c39b8335076d4e461d6818703dd4e3e0c38368a71b08c414e52d5840a1f7496a534f82ae4d3a9c5c3712713094497c5387836e01da9c2d35f23a54e061a7938123c14e0e102825106e21b5c0c092d5069e4e063eb87dea4bf497c1e95315872e4c529bfc20525a94a460c39290a6fb080493087410f5e1f741dd523f83ea1dd43c4923ea6f74ca48f5d1eb01f94de60ab869303aa1f3418347918f2203f29bbc047018d4dd625a84eaa6d34da40c582c2a6e7015c1175369838e4da416253718c1609a29b7c13b03e6069a9b6c1f926514dae3858306a6d3199c28f5367809202429b2c15906394d8e40988468307060c0a481bea6c30aac1a6535f824e0b0a9aec16109d94a3e94786f296d3036406b8b68a6b712fc2685359a51e15629abc71b0a3d4d561e583c90a394d4e27a8ccaa6a3061c0e0534f8d260c1a9a2c18f0a414ce6048932d804205323c6c78d102d4c9603980fea633015c2d9924ea5f70aa419052d990ba2142933c4b523e9497e2ed8bd790ba1fb25e9c7210dfd2f3e0249257005d2f2625484ca97830e245c44bbb8b8a100a5dac78503512e9e26387009737099c131860d25f52e268f081a916871e243f24ae581b203f24e7d30d07a90a8e4e78bd309362f3c1518b9b040a2f044e78bd309362f3c5da931915ca2e9c1c58bd706e22e240c39287049e1d1c3a1849317762d0c31480e105121edc5e4925e974f273c5e98499174e2ed424d8bcf24ce4b649a253198a664cb2923c0c5248d4a260bc9288a597060c0c2802ea5130e0494449cf939e4b2c99c8bd30c96123c5da8bbb263203645e080bf01fa1dbc4078b9b26922f5c37f93250dbe1c145c48371263d1e463b98790902320cc4085339a596273c5e78bd30c962ed405f8bc92672080c5e080d701fa1dbc3b987af108e1564382873505122f5c127825117124c560c3928697932f04298852517ae48f45e44bd3a62a2f4a9a6c183029207023bbc0d7102e1ddc3dc926104ea03f29a5c7130e361bfa9a4c73707164c7a9a3c74926694d162988bd6a6871a743965341886a4cfe31484788cc7198c396533d8c520a2299dc5db266f21743cc532f8dce0da2965c9cf15ca2ed499792cb0c96123c5dd933726730a845a1533783ea02f406c80fd0ee61f8c3b7880f178218a423c843517922e6c977923d17ad4b2e5e9932f139e2b945cd838925954cd636f86fea667078c943437382f20dcc0d452ef871a4bba998d2c701f94cbe4e78ae5176a07d45e7853317364cb61c49266a657035c07e53298a6a) (q (ReplayFast.packedGroup 6 0x5004469816d1b8205b438c87271db637cca14865f0d863b843568aac9b8350041d683af09ae3bf46eb8e7c91a7370426b8db6916f22dc45fc037006a364a45bd4250b7e10a471e84d7080e22dc45f8dcc916f01641df83ad075e0ec40b68a8314fa292453888d301021d9c3cc88b71cca046c3ab82510126098c72248b7916e3bdc70884c11bfd3bde1d7859710da226419b82ab0d523b3e1a18e4c9c7b3b6c6db8df31cae00d476745bfa84a0eb41d783b124520f7400a8019006208ec2be85bf059638f476d8db71be6395c767c16d27d138f60ee871908222a4c27a8d2f8aba317a605c79704452fbe26a91db09e613ec55448db8af6114a44bc32f066630c2285c0b71aa650940f583af0e4e0ec427688970b7e08ec00a8aa507ba17d42858c9c912f02dc44b87271aa650940f584ed154a0eb438c83af0a163274361867f0589225e05b87271aa650940f584ed154a05b43938d53284a07ac2768aa5075e2fbc1d68c0b0e32142c64e86c3098e2eb41558da08a171c9c6a9942503d613b438c81dd0a02157464c44dd82360b7c3e792a9112d02de6a98e3d07ba08fc05b84290e4e50940f584ed080e0eb438c81dd075e3b3c26e850b19fa34ec2d888db1a821304a138d2f0aba135c08e8ef70d5219fc1628d0f1a06195c2cb84b10bb6217440d4ef799fa047426b8d350b623a2468786570962206c8fc83e508de507c694850d156e332c772c501198d3a261d683af1bad236e2d885930d5a176c42d885f1032219c3e78d0f280234bc26b811d0c9e12c23e7c59305be50aa285c3bf1c7a0f742148ecf080e1c8438c81dd03ca01643e788db0a1637346a38dd30b62164c35685db10b6483c43e83eb08de135c6e094011b4215746e382170ca23c5442785210bf24902285c059080e0ebc01a816d01021da43bd882b1dca0d0c0b683af1d123a0c2858a6d1dfa225ca00811b1cc93b9601a816d116e39f4a008e6b27d2384273ac23d1d11236e21487cf080e1c640ee84c1284e157446d803500b205b40408765241e206473a8efd09ae047476ac3eb0aca12c273ac5b110fa0fac23784d7283e3bdc7728693086a13cc56048db8e4e50940f584ed075e37346e084d711b61ad41a18da88f9f016420383ad0e320ebc39386a90d8619fc26082c50f9e37346e08da10b62135c09086571cbb0fac2588a798eb61ff23e7c4070f9d20962cb933b10d91f3e01a805902da02043b4882b0a163bf472e93e91bfd13766a994250e32077476d8d231b6e00d426e855d104a19fc3e74825a84a3b54a13816d075e1a4c35a83431ce91f3ea148df28d272b142928aca89bb354ca128db702da00d476d872703d613b438c83af0d863b842c986ad157a29e4547869302ae1334254940109ba395c41282df0f9e4fd49d64ecf9c7a0f7411f8407284a1c8438c81dd03ca1c9c26384c30d86147c2ae93791e063b6c7708ed51d9e164c356864f1e12509443d879f1be60eb41d7803710da0b749af8e569e2b164c2ed885f10ce3c2633885310a56336a781c1dd0e3215740f287210a3e1c9c361942503d613b47818f091dfa135c78a87190e4e1b0c1d794409e07016438c87270d8650940f584ed075e50f478184d711b651061a18e88a87f00dc436543d8b62164c35685db10b6483c43e83eb08de135ca0f8ee5086a50ee562943989ea336a9bcc1dd0e3215740f287210a3e1c9c36181eb09da4de2a1bc5a1285b0b741114e7d80b202043b2920f0b6222dc1f584d71e0502de6a98e3d07ba02dc21584c70482130c38c87270d8607742ae81e50e42147ca1281eb09da39f49bccd231a76350469a8d2f0d5a135c78accd10a4a332a73ec7190e4e1b0c0ee855d03ca1c8428f942503d613b41d7823d1d12236c5c08e7509ae39f246dcabd19a2311466581750e86149444a48cb89f6140450a48c79432267c27a8a24816f354c71e83dd0482101c6a99425016e37346db842b19fa00cc45fc8bf02ea08f46d448bf80b216c40408765241e0fac26b8dc10982374c45bc5930d5a226205bcd53047e1c9c6a9942503d613b405b8d23033306640b7823d1a290666059942d1a76077438c81e50e4e066469784c1037e35043619436833307740f284d7037e28da05bc1eb00761c9c6a9942509da101c1d683af1e2a05b4463805901021d943b4877b287202dc08c82c31bc1065e2a480e103a902de90783bf00760e8c1d783b1027e050c0cc8197016e1d4c2b488b711b622fc46583e901c2151c1949378a87300ec04087690ef6046c46180b7027d231ea128df29187046c10b83ad075e02043b287690ea61dec46188c70556050aa1bc6ad147d50be4c7833113213c56a1283af076250bc11d8055003e008478a816d00760eb41d783b127d209bc161943384c638c278ac03b080e0eb41d78edb02da3c54040855f0ece1e6411182db05863992a17c4070b5a50bc76d8f1582da01641df803b01021d9490783eb09ae3bf4a0084c11e2a3992a17c57d0af600ec20383ad076250a4a1794330f3a21b416d826f286b0994718543380b200ec3b5943182da0202a17c3ad075e0b12a14c3ad075e05b49f482c51cad4fa608d82db27d138f6a1283ad075e0ec400a8017003200c4028804b009e0f6c11d857b0afa16b42df826b059650a471e8e3904de37ca71ec3ad076209ac71e8d9304de) (ReplayFast.packedGroup 6 0x4f7c702439f8ca20b6c08d839e9bc3047c70884d127ee4fd4732894d27ee38c46f082711c91378608d8de0929b25346d082f31cd539969fb8e6527e74fcc9fac2711b394fce16d8e309ccb168c02282230f3a1df43f992151b8e381408d8e3184e238c2702c3ad075e05140ca8e049c23047c6bacd6927ee35d2702c39d1bff1a141a14de18ca20e7a6edc5a10ca2088c15d8d938f761e5a1cfc0410b420e7c1114ced8ec21f725f3c1f717112cf608880cc873f0eb43ce879b0efa219c0a2839f0cf127162d193ee929b0b7416d8dd291073c2469a47c18242195c25947bf8d821054732430184da4fdc71842278fce220a08fc4d11bc237b46a687bf1bce2f9c08f8d931bd60b5c6f683bd016e0eb41d783b127ee376c1a38b3d16ea089c12482471a1e382c681841911221fb442e828386861aa42ed411f89a237b43df8be71bd6379c6f087210e320ebc08f828306f60aac1b786ff17c90a0e6f582d91c220a0c38c81dd098a37fc702855d024237b405b83ad075e0d0c35486c10d0a343c70585b3082a4efc42d886110321fcc25983cf0a56149460a42838cae253208fc4d11bc2047c3288657129a384208fcbe71bd613446f08ded1a9a1efc6f393f71bb60d1c1248d0f077a02dc1d883ad167a0ebc5ba8301044e0a0c5c18d4d19da084c1d18111138a17f41008791023e1e5615e87c10f294f4639e83ba97cf13446f08ded0f7e379c6a683ad17ce4fcc6c94be78086046c1d6839917ce06543fa877f027e091c0b68d0297cf381452bc46507ad1efe2cd87be917f143425947bf9bc222fc6a68d9327a2295c1938719075e1c9c3df86c717011efe05b82ff0e3207741d784c51bfe157432b812102ea0aec68187bf104212c427c84d709ea37cc2128be6a7a30eb416693f31bd54de6928808094af02dc17f83af14ad22fe6f0811b00860b440b781430ef61fc445f9214a6771d8c3fa4f09821a3c2299bc019004a487296cc4230bed4aa600c80250195480e02380911e2b007c0654f09808e505a781c0191dfb00940644ef787aa3bbe96084b09b5309246d44dc788ca371a770c54709613b6e2de8eac80f7015c0b5807a9d9f06540634ec9875a0ebc9af4ebfa82221ea756c6490bed3a4e02b808089a30eb41d7935f09a13a3e35786769d070064012811101911346a0083ad075e0b1432f84d09cfb011c9014e75822238f272bc50d088539162098d0a9c7b0ec41534e3980fe4a2c2ec4e358d6a176a6bac2711c69347668e8039006635a268ecd1d007e33da2dfcd590b7e35d26fcc5b10bb1354e111930d07a502de6a98241016d375e5ec8333184537062c1826a9b6f3784a008dfe9b630ba41114d4180720f54928807e9a5f483c3f583d49a5300e43fa87ed0eda217404083332501348e1d683af07620994a0d826283331dac68540b7816e0664687cd0f0b2e16546f64d0f9d7e168c7054199816e06646a94d0b80b20202604c5830d1525362628dfe8baf4cdc2eb485f808a273c111419983320eb41d8885f1bc225342bd8271286925361d683af076208ec00f82712865217e1d683af07620b14161857d004208ea0ccc1991d7e382c11f8d3b284a3b6c206804510be3bbc22d88850fea1e7c11e8223059e3a0a461c0a304d5217e2df82711c8906660cc885f1186253411f8d28929b16fc11f82711a15230e2198721075a1cac1d783b1118615ec307823b003e098a461c3ad076209c4132823f1a15217e0cc823f1a050666a1283ad03323ab46f980450832217c764845b07a61fd43cf886d05b60b5413d8db71d264fcc6b7485fa84a16fc1388e38833306646f680390b62104c02c885f10c2176c45f83d30fd61fd4907876d07d613ec04048bf88ca381242fc03908261fcc1ea41998b62104c02c803710be06641d6886d05b60b546d88e8f073209ec0dd8d6890bf22fc209885f110922fe01b85b1082601641d887f50fda1db442e807f0bb203d431f82a690bf16c420983bf11221fb442e861d0bb116fe1d683b10a171834057826a83331e5c3ce8799241e1dac42e83eb010213ec2ed40b7816e0f646a980b70b1e169c2d483b1075e15c411d8063075a15cc00f857500420b2c02a83ad076209aca1281991a82348c69d8d031a16343c2fe83bf0b62103c35682110ca2095e96c85da833350940cc872703d613b42858e7504ad0ad699b85d884af104438c87270d860eb41d8826b075e31d44a68b5b18122fac26b82b51c163bf47228e65006e130c12b8dcd02da230a15ac411077e0eb41d8826b0b62176c42d920f10fa11bc22985bf1cd6392415a85fd109d16fe20885b10bb6217c43385bf1bfe37e46f084c308be1f3c6e345bf882216c42ed88630f3e0ebc01b889910da05d416e8ece8a173b6c6f98e571dc200dc32882dd0d5a19dc9e8886c83331c6439386c303d613b40cc850b1db63b8420d86ad18c5142e38c81dd0822316c63184f31a5d066638c87270d8635046918d3b0d5a103c63140b79aa650940f587270a1613b42df80b724521fe41ee804b1a4633f40cc8cf6816f354c2df850b016e22fa469cbef193204c455248bf885608f469d8719075e1c9c3658d150d6a22da2dfc2411aa5142e05b8d530b7e142a45bcaad112f225c5fa45bf8b7e10a438c81dd0e4e22dc26386c30aba2fba45bc5bf0852101ca1288bf116e)))) (q (q (ReplayFast.packedGroup 6 0x34fc27a84fb1c5a3a1c3fa877f28e6153c2a68dd109960f2c9298e69026221c42a5854d1c1e04ec1518685178a14bc5e84e0f823651cc76180431c1d362e4388d3f09ea38b474387f1107a1fd43bf94731d86153c2a681950a7e362c6e884cb00860f2c9298e690236383ea2a81449b1706ec3788ea69a7f38b474387eb103234fc0268e0f1b1605340dd8f189b1704c42628f010232049c6c54f1984f23a9a743d4731d863c64a2883d09c5b51cc7618459289134fe2a694730996153c098865d097e00844388dd102da34fc023816f1d0e3b0c78c920f021a024421282431dbe48847165473826221c42638dd102da34fca23c5a928b93bce02e85b707d1362e7348657096104c6098854d0aa2511c6c5924b1de6117c7864a698a0232ea098c8710e2e152c2a787250d8629a40988c989dcb152c2a7854d09f63b92a38c425283551be0329258a8db17ec22f850d0879517e2a7855128bd3c6678c84091dbd51a65d88ae10a522ebaa2fc06508420ffaa2ec42b27fd516e2a7854d0aa2114422780250b0612faa2ac2db1c1d51062a6855127bf02bc3068456a77b197c1644f198a9e1544203841707fe019469f4e478a96154472340df88f61c142ac40db81b6037c3a94a698e2e152c3928a689c8f2acc2798ab494d31b0c5f7487194d221c4786854b159a1534a2e8ac694d33c647238ea7072229a2723cf0d0a96153443893a3277a0e6c9eb81bb1ba2383c13882db1c8e0d4473453d7a882362a78ccf0d0a96153443893a31e324f5c6e893bd27be06ec6c58e0f05ba39a41378e47287b0d441cd53df9e1a21c49de8f191d4e0bbc707413da7be04f29ebcf0d10e23c649de82f31c1d4ef62a5854d27ad21c670793bd1ba251544388a6905b639a4a358f0128b63c349de8dd114d20b6c734946b1e021534342946928be3bcc2868ac5287a2a62a35c54f0a9a50aaa34d3bd28cf1074265545f8a9e15342a883fd07fe15ec00f8456a77b3c34438854d0aa2517c7079455098a131c7808ec30b3a135c2328045242a3b7c3f593bd103251960128021024e4964734857b0f82115c2868ef2a8c70d441cc545f9c1e517c0dd827b1b1551862339214a8bf1c7c38b86fea77b15442a792a51c5a053400a804d00920ffc6c58d3f080e119c9de545d8a4a2aba9d1d3a328ba2b0429a8ac6a8bb14a42978acc94d33c34438854b0a9a2994531852714d61a142798a68a8b7135c76f48718a96153c2a688711d0e2adc55c8f0d0a4e2afca2e868528b5517638b854f0e4a1b14a2dcabd14c20cdc5435449a8923bcaa2cc0e12679515e2a7854d192e149c64f54558e3e1c5c37c545388c2067458b544fa89e153c2a68ccd0a522cb2a28c0451c1d513e2a7854d0a4e14d45925263a4c604faa26c507289720a43f654498a9a154492584691b15511e2358f0ca88b1d04311820128874b441dd544184f6383a968d2d10fc521c6707854f0a962ae42a88ab1064e510455d86230e7e191443887e7257a2a1aa20c2a505422a1c4cc8a4d0e8608141dd80d90fca1f743ba87af265609bc99e5321a6421bcaa1ec54b0a9e13dc27e8503157149d6354854b0a9e140493a5435825212faa19c2db1ac12ef627d8bbca8570f2c929542985e6088aa12c2fd0685507e6b992a51aad506e03283fea6231d2495d4b898a6e02f40fa8733071a4c445c454178dd206441b452e980de4ba29d1ca39274628eaa08c74b0d951b363a386cca80b0f3c71acbd70bb1232e20a85951c69231e46588c6a7eb164ca0253f3868a09a29ecc05d0459395e04b84611cad4e969d282dd05be3cda9d2cf3b05e63d2a787c5bd08013c262c182689ccb0d449414e61896200341f54e4d94f212b2724c6dd0a3538c633886190ba9384630684549b27364c15e4de18b66015c1164dad812e17ec6d64dd38b62104c02c83e89b9b16cc9b94dc78b62104c2ed4dad88c611026d4c30b058d36862048d9d88d20f4a68cc6a5274934562b9857108fa10044a6c01f08a5220e01e80371e510d1e6ae8d81068e13146bd43478b4601141a384650f820e7e9609214868f143413885be8603047c2688e11073e0c0468a834711060b5416d8dac91070d1c2d18045110636b4111811b0f3a1df43f9814507aa065420384171e123462441c0450b46088c3ce87f3242a0f543be83471b8e046c0a28195033e101c20b8882868f168c0228da11ca20bb4111879d0efa1fcc1a383d48f7f140c59a43479b3a0ebc7188e4d0f7e0d0a180c94d1a2a0d1c1808e509b3b067c73043478b4601141a38dd31d52046c111879d0efa05140cf8f0e90971d0c2ac4347816e0eb41d7884b1b5a4fdc6ce89c5068e37345ba82ff1b51212e32885a3008a02dc1d7811b1096088c3cb879b0f76219c15d867705fe1aa41a18e6e9097046c32885a3008a212c1114d1584f2359a425c7970f3a1e6c3dd877d10ce0af442583810cf10e7e708811f09a20e7c2d180451bc24fdc9f985a3008a38143ce87f3242a371c0228e050f3a1df41d68d151c9a38c40ca83989c6305bc0a34e058b4601141114d158236168c02280b70f3a1df43f9814502860f5468a82ff1c0934560ca8407082e3c2468a4e058e3207741d7855d09fe2df26f0cd5d1a8e358c08d82db04461e743be93d8873f047c70885a3008a13446f08d5d1a8e046c16d839f1b1a) (q (ReplayFast.packedGroup 6 0x95c6cf855f0aca4fbc28888710bfe131ca1c8e7910e621ec40c879f04460014259850d1e0133d62e68abd1a8a0ac42d985b11b4a1ad42af8565098a130ca1c8511008a33d2562ce59254a386255ec5b10b6636940b787250b9a1c5c36586b50a962b2c2a78abd0a9a2b145f785251e013a3e2a785511c4e4a947694e798abe15947474e1b847e388a70ac54f0aa20ff492c840700aa0202693c54f0aa2349c9528d089bab19ac38b87250b9a38526ddc2b104ae367c1748da51b5e36d611e8e229b5f01342a78551254a496470e801f0376033a6d2c54f0aa239e49528e1a9b3f153c2a8941e9b3747bc3b24d9780ae176c03a822c9a8b153c2a88d4499d7028c1334cd18a9e1544a0d4cbb809a1c7c0f381271cd200bc051836903760532601c76d10012ef63298bbd14c9194e279850114c118062a7854d0d6a135c66545fd898e0ac612b8d4b255a04c43008d97042217f41588dd51d8e04c466885970782214442e82571a9604440988d970b2e33442a5855109461ab431f85d4856304c430085fd0262365c2cb821119a2095c6a582b10ae616a46da83bd008a115c6df845b07a61fac3fa91ef109e1e7c1388d9f04f236bc3aa8d9b0446028c134826705020d446d282af0455115e2a68551014a115a2fec5fb0bfa36fca208d9e8c0332ec3008db4856304c46cb82571a96153c2a68dbb1b8a0f2c929865d098212fc6d28db50032009408885971b9611941e787eb042233441de884f0fea1e7c32a86530fda21743f8883d008a33ac2a781df03ce150406381950382088c2ec928105620b3c32086430c361aa442a853f0d161f7427983972466300a6ddc2571a963bd46da804f1b9621c46df845f0a1a153c2a683dd192e135c20e8dbaa55b21c46df4f078146487277ac4a9079a132a771c11109453b1e2a7854d0c9e19446e2942b1b49356e6ad94411af13ac609086570f29095e13d82572882377e13a8dde8c2318442ea4ea7882a497a746c32326bd39b6012814c997732ec2058dba9cc30a9c11e829c9caf049c0a64e5597ae0f52723cea70fd937de20c88849b170ba41514d29883234a26a2c5b30b6234066ec92a51bed33d620a92ac9977153c2a8840708320ffc0328d0084af02cc0ef81e71b16095c6e58dbf037e32ea668c54f0aa216cc2d88d9b254a36ea65dc4611baa04c438b854b0e4a1b0c3568cbb0f1b2c7c2948caa8c03106c2078d0128be36ea255cb110a52320a12bcd8b0956095c300878d08c21c5c39286c30a96153c8ed4cbb8a9a32923c6c4ab1b16095c3008461098604c4356854b0a9a3c1c2868ca10a9e15342798c968c0304c477a878d0d5a18023c6c7170e4a1b0a300c13109863ba430086770836103c696945f1d9919de2a5854f19064e7c63a46018a96153c2a6841d1d9a135c6658cd10a4a32722ffc54f0aa216cc2d88e25254a3b322b1c78d08f1155e2b585631cc114462a785510b6616c421cce21254a3ac212bc4ab1b1604c438b854f0e4a154436184391d6a3b1c35685571c42144428682571d72101c20794351d6215f41fe42578b66084c35685930782143475c94351976193412b45579d8e1ab42c983c10a9e15342a892a51d6216c420785110a1a3ae41e59253286a395465d864d042e095a288c54b0a9e153472344738a22143c42c44718a96153c2a0854d0aa231b46418c7d18ea11cc23885570aaa144428784db09b2216221cc7251b161c5c36184ab026210e4356867727ad10e609884390b6616c4a1c44398262105401f859528c21fac9088ef51cae1fb442e87f50eda483c1de87250e2e1b0c2a7854d27ae1acc35586b51d1a1324a1a857d0bfe0f2c92983df1cda085c42784391c5e180493a82431a163512300c243086110e62a5854d24423bcc27984fb08722b022ffccf523de04c42a785410aa250e47718213109e180c2ff8601111e1ee41fe9259084a01546a285d900fe498411646778b2a15942d985b12872132401f854f0a9a15441e5925328c21fc4433867728764a9472c82dd1bed50ee70c82dd1bb150e62a785511c5e4a9477153d7807e16541de854b0a9e15349eb8ef528c21fac9088e5709920f2c9298e6d042e213c65d8e47a876332a65dc54b0a9e154421c8cc3197613d472354358a9e1534a1a4e578a9e15342b5864d1cae50d478353d7807e1654a3087f110ce132478cc5950a9e153409484bf0c9a397637786708957362c0988eed1e26025c2c98f011cba12ac75e845d242a1fb442e86ad277d12ae0988f130b261c5c39284c31df61b0c35684ab0836103c69c945f1db112ae78083c10a96153c2a685511e1a135c76c92a528be38a469c821300ae176c42d88610ea61dac255943901013c362a7854d0aa2332c65d8435193939767808001000a00fc0198ebd1a72130ca2f8efb1db2193c26b840f1cb93c062a785510b6616c471492a51db13b7e147823a9b17362c7434ec38a1a1f02753c85d0ba93a1e13d8d969cd3197c707c1270591362e26284c70a96153c2a68e0f1d723ad475e850d08c6362a707ce0f1c5b09ec7044e0f877a224c3f592111c1e09ec6fe4e0f8bf6395c6e8c27b1c05362e64b8ca109ea2a9a69fc30b23bd04c609893d690e315342a8924a82633c34098854d0aa238b474387eb103234fc6c58871098a013478084d71dbe51940a6487190e2) (ReplayFast.packedGroup 6 0x12fc6f881190b2e010422b93e10bfa11c2680c11d27c52f2665d8137179117f60b785fc997710e4207847107be173412b82b11ada131475c84d71d7a32ec67ac23f086132ee2a7854d18de14344388eb498eb197c34549478082431c11147cf83764a4a2abc2e7044512ae147826288e310e438b854b0a9e1c942e6840f0956155c71087cf08e234240b68a9b152e135c9cf8e2710f7130436147cf8a9e15342a882570562355c26188711c4e389426b8c6718de10d462d4557895610e420780950e2e1c942e6859519ea1f3c12b82b11aae376410885571c4e1314361887b0ced155e1df854f09ae25144a383d50fd6483c40c855707d6213c02a864f0cae38bc65d8e188f9f38a421c840f0956152c2a7854d0f9e31bc638852518b51f3e67a8439081e16541ea87f50efe12ac2a5854f0a9a135c71383cb24a6386408d87cf158a351494d4ac589ea04ec5d147cf8236367a255c439081e0f7c04a854f0a9a17342558e25158a3884218859518ea0f2c9298e1919ea0f543fa87f10efe219c68082b10f9e38bc32e8e29097e1164693811b1b5e355c0ce8d3f027d36be2a68c750a9e0f2c9298e190872103c5628e210b2a173467a83d50fe2219c2558d0105621f3c717865d097e046c04a8e2507be10c46938025003238a422c87f50efe043469f8ecf027d34fe2ca84fb1d4d349e71483d50fea1dfc3f5920f07d600346938d3f1aae3c0c0ca8d9f828a351616d8dd89a7f152c2a781df03ce02cc0ce81bf027e2c9ca2785010d0a49da693ce290a9e077c0f3810d1aae06fca294d01898a38a4717887b1e3133d60228dd898eb2b1471085950872103c04a8e2709ae31d440d875b23f21fc41f58cef80020f5263ace27158a38842558e2508b610e456284d71c4216542558e25081e02541e787eb241e48441f585570016110c2868e28958b38a42558e2508721c5c39285cd08562b1426184c71c4e1b0c43d84d71e192b1668484390a9e15342e682b102da2b142608e2709ae143455b4ac58e2e152c2a787250a9a1734361887b0d26476a55ed329096112aea208e1710e2355c1378dd888e310e420781370e2e152c2a781df03ce1c942a685cd1c5211c471288711aae06fc0ce8b09161a2c2c279852709562c4c34286c288e310e42078cef026e153c0ef81e71c5211c47178abd0982355c0df8e27033a135c5844471881e1c5c39285cd0cd61ab43618470957b21c4712854f0a9a38a421584c11c4e135c2868c6e90f71ab4717445785ce115c71085fd848639ca22bc439081e0b6c17387170a9e1c942e682471c9e1b2ca358e7f09ae10ac54b927518e910e621c84568acf4a6c09f939f0d0a4a3c55044578a9e154468044398b2e153c2a685cd1a7e0ac422b8e8f0796494c26284c3158a50e421c82dd27dd115e2e68d3f04ae367c158887b1a4e00dc2cb8211012a0f0c55e94390c9e33d47118457109e1e5c11182ef0ace15f46dd44578bf2115c2fe8ecc99eb153c2a892a51a892af61e18d3f0b9a0ac455e84c708712af669f85cd04ae367c158887b1a4e00dc2cb854f0aa222443fa879f044635149528abd19ea09c40dd8e3b1b4b04449494d458b9a34fc15882571b3e013413882791c2e33d408881bb0f5110e62a78551087133d62a7855119e934fe43d8d270836165c04a8d3f0bb218fc2a5855104f63b8c6cf4d3f90f6349c0b6803727d22b14a358e8f023a106c430877d0ed604fc042819501ea02ec0668d9e90f721ec70d4abd85aa0b845628d3f1b490ad615a822290f7109466845ff83764bfa2fec6030eaa38ea2b4c0412851159e16e82e9158a36941858be28a231eec10b884f057a17e49f940958b5a16cc2d880951a4e51bc7118569158a159c28845698b9a16b42d985b1012a349ca3785691a8a0ac42fe85ff1b4a2af417094391d2a39a41a882711c7517fea378e588ad316cc2d880951a4e17f47118d4505ce14461218da4812b17f42d885b3012a2b1428882db1a8914462d685b30b6214447118095158a17f42e682570562367c6a282d51b5d14462d985b1012a2b1420d80730bfa157c2a785510b9a4a946a282db05ba0b5412b82b128723a546cf81bb098e1444218856924ea3b4c33b4569806e0f543fa876d04e2021471d80f52525159e2fe82cf1a8902562d885b30e2e152c392854d0b9a02546d286cb02ea1ad455686931e0102562fe85b10b66375404a887b287102566ea85fd0cbe02541768d44812b16cc2d8946b1d1e375408e816d006a159c2b485ad0a9e15446da92a524b238542ff8e1d00aa00843b28d9f0ea60b2404a83511c2d17fe2d985b128d63a3c08e816d006a159c2b485ad0a9e154495292591c2a387402a80210eca1d4c16483511c2e027443885fe9bab16c42d985ad0b9a095c1588d9f1a8a3754a1c91df0616388c13c8dae9bab17346a285b30b6217f42d682ef1b752b162a7855115892af62fe82e91a8921ee1798d448bfb16cc2d885fd1baa50e22fec87b0b6216cc2e68abd1cf23b1c2fe4ed38d0a0e8273ccabd1cf23b4c6a247798ece1de2769c5b30b62349c20d855f0b9a00dc111879d0efa1dac040800d1da539e643d85b10b6639e2769c5fd0082050a763c16d1a4e39e6a2f8e598486388a67ace95254a387255ec5110abe4fbc6a2487b8b6616c467a8e8f1b4a173455e8d450562))) (q (ReplayFast.packedGroup 6 0x49ca82cccf120bd33d667a905886131f2418452b58832104c87e52ad82be08ea94dc04524294a3e02c8eb91bf149de03b8162a4eb13fc2808c22a3b34764806845b2021494e2db83eca487116c1eb523382c20c8a8f2c0210121476e2db93d89dfb04bc77e488783ee0e34443483390661f7a6c9c6511b2546969d28f4505b63de20d5c1ab039206b28cdc4b5277546669408bd797ae0f3a886cce3159e13d466a510b951a0ce462950d785be413a82cd10b20b20b7c86b4eef81423bba87fc04b0121431e30d8c32a143186c30e8c64a0f706441b5505ba4a2021281fd2bb0199407e2328fcc9fa3015c73d4f198b663784786c0750bb13c069d28f589dfb0d4c1644ef789fe14046434ef5802a5052777c1b3018d3b9622d88849d6301347584ecf8f4e1ffc9104e35802e38d26a0c0591a813b1e01a8f508dab1b542214eb9a51601fa758c1bb1d4f3bf40a64e95825a12fa747c231064539fe73f910108be43fa73fc45b08ca443273dc0391cf5109e21380651e1d39ee03f8e79a4a22212739c18706cd39763f98dae9cb3407c22d901a9c9f393c87f84631f99393e234845b1fa138ee05180ca9c6b007c0484e2f861a38b609582c6831b0da49c7818d019d389e01c841900ae37846cd807e9c4b01942004e239c6a0f4a710c3c31d6138762ca8ea69c37181481f434789a20d1a70cc5991cb9368601f8da09bb70b746ed4e1780824fa270ac2012601159e29485668aaf01042ab42438b2a090a366c3ad0d99232e2d988ca832f0eac0cb4df781c24d026f8c201265537a61ca92429ba3168c6e84d0982ba34226f2c38925c1220e02288829bb307dc9774893877a224a448c3bd112137562a691e49ba301141e94dbb843a086c6dac39b0742061c1b54daf8b2a37da6cfc59f27e135a6352935c9acb16e42dd872c885b169c2164d618d1e0c1a6abc55926c611ea6a2c4b51a7f062428f4d3380da0ffa693c1e103b206fa690c5c10801344e03481ee9a1308d41914d0781b211da67accf505ba0b6c8504cf5a0f60bcc8b54cf199e245c4179907c99e30b7416d90aa868f0d1c6b44ccd8cc60b2265dc55101ce07ba46fc219078e172406848dd91ba237c2c64bc983ee08040fe898897831aa45f78c990a022a92562c97109ea25fa55ecabd08ca116c8d24abda336117c8cc4ab985560bd254dc62301b21f943f18775102a21ac98180fe953318cc2c64a9783f21d0c5e048958e86225254ac0d9119f188c23d48bf814609a233bc7150e3a1be2300c7450d8517f629292be8acf05ec0fc81a88a270cc41978aca86e707dc05d80d925ee0dca21cc6510575090e20592b48017090c0058e2d1b09095e0b68ab8801710e4121800b0a96153c0ef81e70a9a095c26b84c7037e10ec22b8c990a5a331a22bc54f0a9a14cc2948c968877152c2a7854d162e2c942928b2684af090c00584c11ba235fa121c00b0b5251742e6800b0b52130421c84c70486095c21d82b10a961534699816d08ae2a9c5f78aa90d0a11c62938aae88af173400584390982131c12b85a9048621c422f8ee888770ac42a5854f0a9a517421d8d3284af16a426084c704860ac443884d728ba152c2a7854d04ae34b421dc16d154a2adc2928ab884af152c2a7854d0a1a331c64b8ab70a623b9466686851e19090e15888710a9e15342a88efb1dda135ca2e8d3902da2a9455b84351561036e08e88be8017002c2e680db0562131412b84570b2a10e420782431ac235fc6a886570242135c0228ef68487002c2e680db0562131421c840f08ae165423883df012a10ec21888710a2601141ea87eb0fda206442e8243098a02549df86b51cfe39ec7278ec31d01144e1df8de51c0637f410b84d70cae04842fd8abc8877173412b843b0872103c23883bf0a26090c2b38de51c0617f426b865702423bba2b3c595008a0f543f587f510321db46858d331a26135c9ed443b8b2a10e42078471077e10ec93a85130486159c43087f30bfa01141ea45fd9122341a2b3c595012a175431f854b0aa20444252443b887211c41ef85cd19e9002e2e680db056210e4207825708ae11c48ef830b0016165404a8d511aca011435a8566801710e420784570b9a036c158847123be0c2c2628595012a21c42fe8de91cfe39ec02284d70bf6116c1ea87eb241e48441f5800b0876110a2fec4390b9a115c06d82b1081e131423891df061621c439287170d9617f47018dfd0c02143470445fd8d6a165404a80450acf39549df45138e4a173438b86cb081e153c2a686770d6a39fc6b284d710e231bc73d843b8a1a3a021f1c54f0a9a051632e84be81b711c411f84570872103c2ca804307aa1fd43bf813707be173421880db0996153432e854f097e04641e592530a9605b46898d0705b605145628ba081b710e41ef85cd0862115c207859500860f543fa877f0fd611c438b854b0a9e1c942a68551152e2a6454a8a9b119e17f42b380db0232047408d8e5f273e197c6d486ca81b70f8c1df813f01b61d4c0fc817b0876150426d84d719e2416c28945678a962a6c2a68a990a9e2a5c02183d50fea1dfc335865d097e04642b345fd826e153c2a68529099604fc32e8119097d115e21c840f07be152c2a7854d0b9a32ec22b8d21086205b454b8a9915364e7c3428aa10a4e3af222bccbb0a9e15345e48eb90cba) (q (ReplayFast.packedGroup 6 0x287e10092f101f1282e2c0947693b327645c6838b175127661c183911849272e978810093770e1c39b932127251eb6304844e869f1a1438041478dba051c4f2434ba412488c8fa427f8d0a18020a3c6dd1376051c36e86cf0dbe27640e48a1f0c9209fa0e4c37104a21d0431281c90512072c0e7938083931ec43d787d70fba0d3c0e492dc84ff1bd436e86df13b20dc412886cf13fe2884505945922861ec43d787ad0fae1f741a5834f0392118c1d9827f059e272a510c6dd0e36122c24789f1143a13f43008a20a287516499f8ff1902a1eda0a3c6db0dbe099436e89bb13b20dc4128914513fe117c235914324723fc2005c00b026105060a3800502814fc601a93f080f700d403d4da18b363682a60c73b298152e60fd94cca8c31a74a3054298e7252e29ecc69b28514afe19992bea60f1a749ec52918c524c1a6cfc0391b3d12ee37084baa4671a949194795872e4a42239c54508e5158e2a48562842f085c3ca527da9ba49f2690c4831a41430e8618caeaa2b09ec85f50c399521404555478d8f1a3292562d0c3158a239a861d0c311c613ec4b650c38a0213cc46e4ff39fe609ec13a90c29fe73fcc1388fcca183544486055138c0a113aa88c27d04e609e47e250c1a1823f2c1388ff0a18309ec860463d8b7218f2a87c3ef1ad154360f0851eaa17485429c950990761fba6a9c5a3008a354a621c4f51885541e54184f5185153cea798c4ea27b09c489e5505a17e09d47e4505b8b2e104c02c905aa18309d413e90c09e433c8413a827b1e91540e795840b1e65273e2d18045139d42ce02b80592165446613891188cf3193c33c54e1a9c2318a790cf2104e23c7290fc0570b3a416e01b921f04452216442803920b53f9602c80571fc93d060208f40a9b716741114f5f9ebe09c47a65137a26e09c487054a9a9b652a2a5ac7d527154b463a092d125c12bb613d90ea945f28bc57647d9a71609443dac7d90f6a5162a54d4b529515406812827b21f153fe1be8bfe945f0cec51754fd8036009c06754fb84a25162a7cc5d30c892fde39185c1283e52b2289c51317ee0cec53a54f783fa07dc51954f58e820eeaa79cc4109f62a2aa78c4ed24f153be198833b14e153b61c483b2a9d7103481d54e984320932a73c5010a06307aa72c16d2101538e2d98824a59b4b3496e54e18a022a4aa6fcb0d0a0228caa6ec3c7078a10c2a6dd4b503fa07dc51d54d98266133a28ac6d102f614bc28a4aed95da0cbc51f4bf78a262fda5fdcad3065e2feaa6bc5310ab15356302847f089d46e629b8a00a05740ac23591b8a9a7017411754d183b215721bcc37906f62c0aa60c73d29812d9e06c80d716cd1f2e3da87caa99f4f8493c41ad827606b2a41d48318654d8e9b192f3253d4ca67808cf119ea4a8499454cd83fa07cc4d35153a102454c16d90dea987530c54054cba99653344f483391321533619a8337133d532e15189c706762632929c05d24a550be023809093ab2754a17833b066627424eac9e9133e0cbc4ea4d578e6a355a5b7c4f516dd2db628084fb16d9532609484c8a98f488c73484caa98b006c01380c8a9870ce45c652f38e3a1c54979428d81c20a32517ca31066228baa60c73118a152fe9de9223099d52f62808503129144364a7897f09fe239a1dbc73d076d2aee88694bd15762b22a5ec50109f6333a55dc4f3157552ee32f82c6a9731cec39e8c4ca7fb29dc1988a8c97f32fe49fe54b7897213aaa5ac20503f207fc51854b3a966105420d8f88a967467420b8f90a96335a493c54af8b4e50e2885d10b173152b62e083fca957082c2ae54a38ae2528a9dfc023003e005411a91e700e14e769df8aa8a4f34e7493c53e1a8364f82579c36f070a0e1c57954a9951607cc57f54a786760cdc52d54758e7a1d04643527da4fa170421841ad870a51d45a181aca94b1cac38e87290e2a3594a1c94a38ae618f2a50c73719cd527e29b852f194152762cd8e7aa93707dc1c294751686068aa4cc60508a50286050809f03dd525e02780c6a92b01a420054938c0e099aa48c2ab269d523e05581eea91b523466a84f1190d523627e84f318e5522e26584d30cba1a2aa44c21b043a24dc83d8922a90f007c2005485829e0c925d7c5310a4e2ebaa41c52f1855520627b8a60a8ff01840b1547d8c3618745db547b8e2a1c8ca105479902a1f92a3bc023080151d60fb8385076d51ce2be85830c7951be19a82a2a8cb1b4c3ee5451a8a20c92a30c4b709d5517e0f087f6a8ab139c26084309c43085c710545183c20daaa27c04d0299512610c821d063d50ee3038ceaa87316e42fb4a998c6e2a6225dc4bb1a7d50d69e38676a85308c41a09232a83f13ac273815f0801506e1e583c709cd505610e83cb0cd216329f9c7150e4617d436553ef880a01b419253e9a212103488153e1a3d213b29ecc4b709cd4f5e07981eea77f317c9d2c503195520464088df6911b1b440bd86f3111a069a9cfc11d128d4d8e3448676a6bf14cc0d5535d86a209929a0c025004203ca981c16106494a866788cf508263c0282cd2a10ab133c667890592606445a994c05927ce4696601807e9e034694780530385be0bcc86d53019d9e476a7bbcf5705ba3dda97bc1d70a3d3bde77b8c810a06338a5fcc33b065e2fe2977c20719754afe0a98d608eaf1d9c3ab52738e86) (ReplayFast.packedGroup 6 0x51c6373836aa8d705d4685540f80ae503a726ce4d27cd4d0e2e4823d241208ea987c01f002e500a789d28b0bb538c624f82a50939345623e953e91b702bc30682668903553c3fe40a98152120422846119806342a2b6c57d0aea17da008c4d70b620efc356864f0ada004400683eb0ffa483c8fc886710b6214430886709047345423e83dd002a005c46d84008adb193c2d8859909ae1ab4258881b103221744398e3080fb05b408e83c30076016420884d7104615b42b283eb10021dfc3b68013027e02d403e482382da047401d805909ae12c47898822a4ef11f4200526580b2104426b9577095d41de235827b21b13c4e3bf876d027e02f403e419983321e7277dc00d027d3bb616e82ef05e641da772cee505b60bb48b14ee5a12a0b5483f4ed983ee53d43f2877504023afe06c8af3817603f24e5c201071202ec4e54381a5b603ea0d4c179070206a2577d2650d152b6e34286f886f32b6c579837915dd3af615292a89d43153c9a14e818cc60b2a731c0c117cd390e0b086a504620c920e5c4e5080904065fc8ace81f703ec0e581009c531cdc0bd852f17cd382606c93cc9bdb098c053948e9b971a6c3654d85926624c401748d791ae23540174d759aea51bc5564d75866e0cec52e4d3995062f6c1958b8e99e717942f5858c868f0d1c6a64cd1a4ee07ba608c27d1f91302e1c58371182121c68a5916705b642723c8c5a30b2e46122d6c61d0c3e33a22a0c571080514462bd85730bed12ae10d94dc884f17c43a583410d950f5e6f68d7504f637b215ec47d084d0aee2d985d882cb07f4100899c813716cc17f85db10b647bc3dd822f001a0aea005c00b1c11026626b93e680170f5c2558eed10e234e42d685111d7a168c02283bd057a08446798541016609e4772845b1d421fac3fa876d00160444040949d03f63ac46e5946b02ca1d4c04d80990f21002e02b800b048238a2255d441095521c62a888711db2153ca38487189560af4438800b00ba04c404a85ad0a223af42d18c0b1ba2354c3f587ed23de217411785db065a091c7404c0ba8823bb422e8d850146482a438c42f0a96154413d8d85021a192425245ad8a223af420385ad1a72334476c840b049604c22d6c4070a9e154420c840d0262063c76c451187ae0af42608efb0b52153c2a68871009e3bb41ee945d098e107469c8dcb1db205b428884d7156e10d455245119a72130477d854f0aa205b426b8ab0857b0af4255c2711c850af615e83d784f6361215ecf132b2a0bcca35959328823bb41e095910b42028c1eb930f1cc6302c3dd8511057a16b475f8345095638a2605c2f300821684605530f81460bcc02094411dda0f04ac885a104220d4413482630bf215ec1478e291d7e213c6054ebf8a9e154404a85b702623b6420f83fc87af3af4aca8f1305e60104a208eed0b42116c98783d68cf3168475f8678ab2b564c6e5827b1b0a028c0dd811125fd564e13c8ea0a8d7047408d946aab231944327946b9cc651ac77d44b38c9e12caac7c18904120702ac6c69909cd562e343867f0b1956261d886390e59561e7918f3505ba3c720c7c5bd07f9062e0c7818aaaaf011caab55858dd23512ac1c6e10b1a111c2904c3f8a8a151c61f833b156d56062a38b16aaff196c32e8d3eaafb06443748366835b0cd40d6418b831600baabdc4b5260e4e5c274871b0d4207848f4858d089a148aa8fd51f0b194c160c893048dc31b84372858caaf312d4650557794f20f9a960c59f258155d621f819d101220f429d55738f3e20baab8c4b5191d55be9918ca0aadb15242a2809d0c061112ab5c5490a8a151c2a18cc707de32faab4c2a50199551e21e95470a71559e3a59526aacb1d34a935563814a482aab0c2791d21557e052804d0195557605280caaab70bcca1f443f8a92151421f52c187aa4b04aacc64f0a8a151c25645398a8a150c29c5557814a00ba29cc6ef0a7155562a3854302da141caa58819104d554e53c954aaaa320ac3fe443d8a9215142fd843ca81715242a3940aaa9f20ac283443f812e10fa1e8c04307a24b04aa5554d833a14eaaa5c5450a8e04742575549887e551e9088838aa8b01641f353eb8d6a4faa221c5fb088534a62d980570fd634a48f79372a5e303849785273840a49caaa1c3af0d361cb2708c0af1c2154fe0379544a7d3006c01380caa3a3474411d514baa7e0bcc16e9078a29345248a584131ec54ad6aa192b527d155162e48400aa873d5c7a8840b1ea5550635084eca903140ca40537186b24dc2a9fd05705be4352332c6630589198633286610e5954f632d86590e5954ee0fa8395017606a2a9cc6df06d554de91c86e70c1a0da2a9ac2012a670e2c8f055318292052c951552f84020dc48f052c581c24b12a96c6970d2a1632a95c69901c94ede10093b6aa531c2c9c952c3840203643a086232585549e34c86c2aa4b17bca0853b7a76e03fa2f1c5e32a4911262248486aa4b17a406855238e8a1be286bcfab05be3f1a85ed0d72179548610381beaa3f009c22a551d8cfa1802a8dc4e100da100a042c69909d9020e0428001010554661fe94ad2a2f171439654f99aca17da6eacdd50dba131437c54dd84320a72a66d283053905162698145099551de10091e0a7271ce4a7c538184a2450a978c629267e3fc41454a21a76e03f209ec0410279))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac2968372874f060430e88b112ce24ec4c380d926910556249829f09260554150818109410556453849302aa53141d388f3092606044a880d9043602eca8893cd126105560c08155074f12544ad418181e218ec2554155914e009c2c3845312a2152431180d91172055424d84aa82ab087410c930312a600ac01180270436006c0f181e9064a1a3438d869b25da0dac4ae88d712aa249439c815503f60e9c36b818110b122e64a886230a920824453821d0432086c48d849b053a078c2ae931127721cbc388895f12ba24c41b5868f04020cc41dd94651249126e38a92ba8927126c24994128937124c153849b120e24042c38579004e006c248849708a622761ee902a893723fc48088fd0935124e48088fd11fe124c483849ba62614cc298852511da242c48292d7120613d445c44939202124c44e80bf121215e401385870436006c24a848f07ba114c7f98e4f08b609c47fb44938926126c4834493920223f447f80270b0e4c4c29985310a4a124c476490991fa23fc9f4849b120e4c4ca7e93e90936241c48080270b0e14c42928493921624142498453264523f647f838311f91ef68d790f705ba457a379c52f0de51e9629993128c4f087483a82dd20a5158e0c88908887318d414e44378e7a4eda15cc209037d05f60c3839b038905c611785650571059e328840d0b6e167c01c83bd00ae084c16982ff12661e9c3d287a30ffe1dac3f987bd10a23bcc685807f07a610e415c8627086e03640b8816702fa158a4bcc01d0d0a1c6c2f1860086cb0d9c1b289758c1633aa4b9c20512df188c474496b814a4bfa4b2cc85161a14bc63c49598b66165c2ed4929808624a249ec7230e2a1b0a496c6970b9524a693183d492431cdc99083b4923f0e1c59049158a6a2252488c1f903ee07d44f34909843a086c374836a91d72f241d948e98e82510a472ca9b29e9238603c93b691bb167c1ea48d9872e4cd2464c41322f923163a59420917b3dfc2058f849177103420c91888f8718943e147cd883245323e3c495054d1f0e112828a8f1f1a6c1914757807239e22c4c0bf275d16160bd852d0712398a2bbd043237a118c81943cb8eae02021e4c1fd29e90f1e9068dc6878b0e5c3a39334805b413c83682dd20e500a611292c4803b00b41e2801d0796132c09b814d005256bcada80292b5e0f1c1e58d190b1200b41e282c709921e543358b810aee0f1c1e5802909d20764a0d87130aba1c8c1e481e9090e1e3c38d851b029e1a34ad78d190b0a23a4490897d054624b40ff818105560c1c3e687c7032e1f0c4848ab906de24f22c2c577078e0f2c01484e903b2506c389855d0e460f240f484870f1e152438d851b029e1a3468c85010e76231447088bd11920ea436b82ab1ac21f1c3e487c310ae2ae4314836f127a22ea2bbc3c7079600a427481d928361c4c2ae814f2b5e346401683c5003a23944c0891f06661324265866b026e477c2bb8985029a24543ca8929055635843e387c306ee2ae22bbc3cb078a00a4ad784c90b1215dc2bfc6ed0d1500a62bf802912de56cc98893b92b6900a6ad9802912ca4c44ada402980524d541e283cb09924ee4335868511ca25e448a89850da226ecade89588aff0f141e58553099219ac2bf84f511b256cc342935511d622f4ae285270e6a00a4102838726b21bca2bfc3cb078a132433585890aee16142bf88dd0a0225ccad9868526aa25d4488896b0a4e570c014496591ca13ec4c048d989e613d4474478f92ca1e3c46c4e29871a38a2ae9c49d094e57460738486ab9f17d436455cd8e6e4edaae5c3e1252157263a08644a45b10d491655c7a1da44fc1379018834f07dc0bd81a68de71b4439b86f2ab8b238427a8978ab8716242bb85850afe23744b589750da226ea5f3c0bb17cd3b0e0f3872c873f01142d18459073e3b0aae0c69b063d56fe0c38364ab7b26142958978ab774ee434555b98eea37c2694cd291b5d56de0dd80c6884f1a6c21354d385d2217a73cce79010147ae38d87110d8d4166088902a926716dca6940299266044401489329ddb080c07e4ee5840625a68f5855892670f141e4902b126525867768ee48f1f140427a89692b5e25823c3c15307521e3c9b745678f0e159a39fc73f02f604ec82c55b58b1215dc1e283cb0d161322ad9c02d078a00741e5814d099500a6014801d019556c63a792ba927b0a84499861d127956be34c941aab5b07840ec81c0a40348048a2d14504e243da900c27924014d560c49354a36b46fc7cc8413236956ae9d7930b28b1481e0789206ab530a8413355a7a77a488c09787f6ab4b17bcab355a3ab460bbc77255a3ab46418416c9050ab470b5c17890dcab43568428184fd14c956865d1850114b5502619185c50d4a502282cc1f90a5241628a5c5c50d325022220c46f088121c68a58870a7af02849eb559f871226ca604c5731811310e5468c4318992dfe09991f494ef29dc5bf832f06562e62a5bc699296d567639187150d95566e2ce859b0b22440a5f0c71309d52dfe5338329151929de5bf8a77066a2f82accc5c50d321012acbc1bb289d565682f82d721b5564e2ca85b31c45564687586ad21d955de0b0840490bf168c42f554f8d3213aaa6ec1f90a52156206fc0d901bd523eac5952681371944169809aa5674acc0a053038d4a4c0a438c8712209) (ReplayFast.packedGroup 6 0x87410c8649091609344a28587a6060d0a0eac013127e122c27e892e8057123c49c815501ae251c1b6848f12fe255c39e931e8047256c009894706da0554484848f0916161c0118939123a255c1008329017e0ecc96d932a8047006c0aa802b0046009c10181d51b0a02fc99587730d0a211c4989327128107560aa894706da1d0c9bf8e150fca1dd405f81d48b0f4fa400d857907ba251c1b6821b114622bc453931308ca3fca0eac1550056008c013801b114e250c0ea88d6875714bc41941f9896a13a20eac0791069004e0aa81f901ae07540098587128e0db436983ab11de1d0c98f88f28757080c4a3836d02aa0eac05d932b0ee6211c3f1936d26fe250449186df29111b4e0aa80d7128e0db449388f912724e4c39787370e7a260c4bf86df15b5159e3c2953a8757080c4a3836d02aa02ec2b3932a83f307540098587113622bc4508563115a14a44a3836d2626228a0eac1d503f10c0e12887b525bd07e60098587128e0db40aa889b115222bc0fc817904a2450ca2c84330f6e1ec440a81970fae4a4498d86cf0dae22b426d851b096a22aa0eac0130b0e05540ea896311f209440fa80bb28b24c2c99541d582aa035c009894706da075447b87d9126907564a3836d02aa0944ad5945901761ebc96a88ee8027161c4a3836d02aa004c45488af11461524314874326fe4c4c3f287dd102a4cfc948843303aa22d429388ad0312158c28e88a1096a23fc36941d5928e05541cb932311424e0c4564013928e0554405889d0026260c4b18397124e09448a1945908661ec499187d7271625da009c15501ae251c1b6874300264c7c4a8401382aa251c1b687431c2a4dfc3f28775106a00cc3ee87af102a4c4c314933f252251649628461012e004c28788048027104402c83c1128e0db49bf87e70fba1d0c101854302aa035c1d5820f111e136491088010ff6004c403940702fe1d840ea830302d2230244ec94706da055449a8941072e248c128914328b210cc3d893230fae4e2449b480b928e0db40aa880b127222744b1480b82aa251c1b6873512364dfc9898e150fca1f7429885270eea20543d7883500662544402d33f252251649628411280e202c402876d23f2342c9e6c4f52441246e1018155126a246c4918563126e4ecc42188470f5e1dcca2c8275275d246e1a286ed0736251a3ecc7432725161e4ad87d9003615e424a83dd0046009c063894706da055410e802b043619247f9858712a2229c4798d851286038405d81f5272637c439e876f0ee625743d7880f0fc62424a2c92c525220ecc48d827108160bfc86d45878b0e009c229902aa78f102481d48119022398a3ecd3e90b0e009c2298155050215e400d82a70fb212541ee902b128e0db40aa802b0046009c00d8d8512a2229c4af889d91f61cdc3ee8e150f5e09d4a2c47d98b0e009c229894702aa00ac011801b072e4c8c44e8d8512a224943ec8954913b006c2bc84951139344e0368d12a47f02f491f53bf8d0a1d1454d48ed866e23b29c9c0bb25f94d8e93f81bea6b343ec16f90d2a6ab03bc017529787124c4a443c4b528be4dd2419c17b252e20cc443469d89ce35a434e82c6800300040068142851b18a414652c98aba07649ba4ecf83f601e496493928bbf3b3c49945dd8bbe157c2ee5343806a50c22e0c5c12a2d47c68f891daa66b090414e401d803a523a679c01d19e54c8600e958aa6130074aab52cf803a547a965c01d2b051b8600e86e0a5470074abd418b803a062a94fc01d2a61491e00e9246a4ff007496545e3803a178a931c01d2a59496e00e9308a47b00749b15231803a4efa54cc01d153148b600e9434a41b00749e340e3803a038a8f4c01d2461479e00e927e979f00745e751bd803a4a7a8d7c01d24b5034600e80d0a25b00748f350d7803a47a2017c01d005d163600e858c977b2ef41514ac5a1ae3f624b8c01d103e182cac5458b8b1615e42c38581158925b623184692259253e3fb839c928b25b44a7894909e625124b6c96d09fa13c44b8496d92fe13dc4b64fdb84e209ec7ed514d9f8609d48564a978a522a5a10bc11b0ca2085a836c21b2a09410e01f8fd49fef17bc7c2c69928213b0e0f28ec29cf308041dd46f3871a1bca731c52b245936ee31295c89a330db4ad14ab980de4d0a54dc6dd0df126ee6dd8946839717140e549878b2e155a0b2c20502c9261634a951c9303028c9b84823883a208a4bec01d05020554951488d8a5e22320d6c1fd035924c64a08531126125ee34c827e92cf1d2491e495381ea254a48cc93f12122462346c2d520c507562a181550756087410c874326fe1f943ee81d50d1a21524adc15512a70a0415349478436430408893e89277046c16d894692570a944ad490b8a5e4dba181c7dd0f5e1f941d580d70402222418181d49213087410c83412b81241e22f8f988d1b1a34a424905a23609c48584493a7d221620aac493053e0552481c0bf1261240634286c891ff136445541818b9a09320aac4930302055415084a291fb54e41cc48fb8e6e54d2476c20111d1239606c93b6917308043a088e49163174c968485984363c82255c0d9086d126e10094f486e71c7437f4155892605541508372874f162c2bc95ba86e70a7c0c083a70c3a1d242c3802708a6087410d88b112ce4aec98e88fb03ae4b3ca9c893b12f6)) (q (ReplayFast.packedGroup 6 0x3aa416e8e50930701243d0497fa1ae052c6934977815607ba4b8d0a112c731844adc61f1911255622984510c12147a4a8c1ef24fe1e824a2c6990d95250e4a1817502da414a4a1cf4d02de3cda005c00b1a25170600585c09283002c4b84665801619923d0c00b0f4124fe00593d69273002c6684937801637b249ac00b1d0124c60059588925f002c6664927801653e2050c00b014119860058660924b002ca9e492380165462490c00b23a1247600595429237002c6b246cd80161b32331c00b0cc524660059386922f002c9c84913801647a2096c00b0259243e0058bce921b002c92b490b801647f2445c00b1115171e00585c69213002c8d7481f8016207a481c00b245d01de00580768e5b002c39641ef801607ba47fc00b0cc23a5247cd2630d8d23de00581af0f4123be0058d130801115e599845691cf236c97148d78b2a0f52466d20f0fd63682460c5b7109d22d660d84f5150122ce601849e915f00dc9d59251115b00dc74948ab804a09a2454c4110e2d229e2078716914b26744cc84f3133d227600a932c8e4b263c19489908023012472b400b8022002a38fc22504991c5e26b849f14f24f6a1f1c5a305ce0f8a2a8c0490299153e64281e7154115362ca91988a97010c95944b38bce163224fc4d724411266221800f09650f8e94d930d1c09079e27a84ff18ed077e70285a3261a4a6a04ac3a501b223ec1008cec802322742a58011176215342a780952856152c008889d1942127c2a8849924962294138827903ce143474b81df1c7d079e2a6854f28563a6c72081df86a2028c1508262812b1c9424f81df03ce025438b84c507c63af40df47178a961534008889d19421c5c24cc4990e3e510413d8dde8e3f09ec4524717812a152c2a68011113a32842a8924b114a09e438b850d1d36397c0dd82db1b891c5e74b8e5b03760b6c6df44999aa235fc138850d1ab502562a5889d002212643428cab0e3e1c5c37f81e7114e0254a20836b0731229e44e80110a962c6c26283e31d0622a44538d509153067474348a7a866352a04ac54b0a9a004444e8ca1114a152c2a68011113a328413d8b1b02f61c7c38b84990dfe30b419b873d29360b6c04a850d1cb522966fe850d1c051c962a58011113a127c554854f0a96326439288d309f2231462f48a39aea30c45418339171d2276008854b0a9e1534469889d0e3e1c5c56d48a1940e149c4ff489f85422b6244dcc2b0a4e30ca24fc0110a9a127c44d889d88e2004427a94569137152c672449f8022152c2a7871f0e2e2b6c469447188e22a9a24cc0110a96153422b8cad194214bc58d445784ae2c842938b188563186c59042578a5214d4653413180462eda04ac399012a0b6c72f835104e2390204ac0110a961534a344011812a15342a88011089d025604a854b0aa23b8c12b40958a9615342a8863f08ae113c22f86490262095c08884990b22127c203841d08563b346968059026202542ec885b10c2483c3b5809926863ba426182b0901b005478a47d980b21f62394cb590a622d7222bc7290e3e0044307825708ae1266232845f1d69115e02785730ff2126471d425788d6117c6bc40118ae615ec2a6855128b6492c2288457002e007c1ee9259080e095c2358d731b2235fc2cc8429002204c221dc1370999095e22b84c703ce077c0df854b0a9e11ac6b98d4b1afe517426b8cfb0876095a22bc46508d635b221dc4570875145e342929c88db05ec21a846d101a203c41884790e12145a443c531112920ce06c933c835b1cdc29b80bd0359202e4058ab509e62ac2405c4f514d120160dc87a88fb3135c0b6811d0a0e209c90788191da91a760939596878f0f1c9f346278d3a056c27445798d5a10541e787f10fda219c42e91e283230644374941706ce236c0e3930480472ebc5d8852b1789004e011889f0046004c48685790e821d0c48b848f122515e60aa80d7128e0db498f890e8ac7094406b87b70fca0a24382952e855b0a24384931a841f02ec9bd402392b6008c10782ad0ac6233419b88e68ac70c9c249c5f10d910ab619c832b066a246212ac5312625083e4ad880b0ac6004c01185790436006c9f48627048e0924249848b07ba566c7f983bd00721f640aa825304aa09c410e820f04323f0c7e38fd700ae16cc15646278046189c80c47d9843a086c7f68ffd05ba3f122b1c8050fb2256c0118013128e0db40aa848f1066080c2b186f9072e1b7448183b3017e1f7449294b512a9158e4a3839b0ac6251c1b68903017e4c4c4af852712a920ce05f8956900b1f644ad880510171c443a389ba900b228c4ad8013100a081440548059146004c4ad8023128e0db41d987e50fba21243ea8805116a0e6c2b188ad2766202e24788ae900b05541408947072e22849c581470df11f664ad8023128e0e641d086df24351e8e7e4901905ba3ffa313c62720d91d76179907485671a6436342ad8566373415682af249d0ace3d387a30eba0acc42847b5a3de21746e6828385fa0a0a313c0230f6a251c10e8027003609bc16e82f31ffe56dc31347b5843a086c89890bf05ba44fa36bc6d10a5e2482369c17b12150756a9387111a8900ae54d8713110d008e4ad80130046123c01588af116613f424588a48057251c009895b0046123c1b6815501ae00ac10181d526fe1f943ba80ff00e6) (q (ReplayFast.packedGroup 6 0x55eaac1c1b31cbd33b6728839a98ff4924815462b8c5a18aa4b2c96519da2c4c2948c7e9b2307946c8557b83c202c489655579bae2b741c58ae6aaa30dc41c48af0aa8739bc719826d1bcd0d1e1a38300aa7b0ebc896802f03de04bc19253fd95024ff454545d78bae21b2a9cc2c71b6954d6a838c2caa6314b42948c5e8bab16542ea552f80863eaaa96c6a10b9551060ad9440aa3f1634898c6a12261451e1d681eea2371a14a9147038e0609e43818271228d3c362d98f0d1b9942b6856827104f2446aa8ec5971d2d44d689a827121bd54662bd8404a51f0114ac94ffb84e209ec7fd4f618b2e4a3a7a4cf611e9209cc7a74f6184e209e47b0528f806e4a3a5ebd0e304f6403a2eacbd70ba9545e2d18fd0aa2b05b49d140cf809e033aa88c3f5005d541649984d505fa302a856d0ad04e642c2a81c4f518b553f630582649e4b3c9413d8f4ca9f309e413d900aa9df0a8c52e94eb8a022ec28ebd399123939668eb8e58a9cb16a41ee54c59fae09d486653c784c646bc49b51d788c6475a9dad3b5075e4e641ab93c6a76b0ebc13289370c164ed27f7cfef04ea54527f7cfc904e23fbaa5ac26504c615cca18549b98be4c4c60b548fa73252141d685c1290a0d5c4775489a56a09ec9934379a9120de2605c5bb0d4d2ffe6058bff06fe30caa44c389072a0df4603548780e249faa42c26504c615eca43547b8e8e1bea5f5cbeb153e29bc1988a809baf0e0c1c783911605333615f839a97d7375c197833b17d522de54594e7189d225e45b889729de2a0a44bcccd112d51a627e8a8e9e7305bc0ba8f38a8cb137c26552718d3e0c8292cd27124b1517e1a882c50b0622faa2dc25d06a2515e34f8324a887183c2c65441897213a2a1aca5116da2dc2a19cefd03dd4ace2d286f5124d1b8e1b586e325653506052848690e333d44388f011a8233d4438840d1e0150c600b83dca8431c8c38a86c6a83f1b8c3738cf296ff2dfc904541b875a1cb498fc903263d504e371836aa7d31c6c9f45149a29224daa03c72703d653c29fec4f1150d4fc627c8ccea48f030c92353998c164e629f4c60f0d3d4f7e77b8acf153a13f4564507b8dd241ea8f6c1b923d94f5e2d985b1224918ae315932128f546be00f91aea78f07bc9dac3130e5924fe0d980a1127e4eae00a80caa7330d641325391ab3210c29c3c6dd0f5a40aa9c1c95520554dee34f872ca6b343b486882df20a54c9e9939503083253aa99ec00b07fd4cb6741944ea64f40a481884131e51189e0e3862688db14b42364c47988e314298fc6e30b193a8675086a10b194c6e29a8ae09387271c4c6832f13854c369869029081e40c2986c415278d43f698690fd081e440a986c41508124422623ca9109ea311a76aced518ad44c61f985ca9b37366c0404bdf97be44c462753059e0233c49478cf4a5bf122c95252d583fe2642959c6e70b194abe1d885c1249949c6938816f1e354a6e808845f202949669388f24a4af1ab480b4ccd999a495a7ddcfb708b63eea92bc33317b5493e30f9398918f1704200469f8d461a7c2c648a5918e22927b5cf6b04e23d5a917c6e1031614828fec28102aa18e431a9321127947b695480cb02c602828f4c6090e59478e35d86bf0e59474620d840f1e5546be01281629d9b24640db81b11d9946661ab8398a2930d5c0f748b5916a307a898c3331515432e1ca8a909f8b05d47e24bbb80da2eea862c0a701e51abe35786b50d6246c2850d0a1233a103c8cb50a1881210548d14f658072165494747cda29242843e68f64a143102c2068f6aa0db030405f89a89fdb02ec57a46afa2f61ab48bc409b8d5e164c04d4fcf8b9603421b2c0a306ca098a76acbe506662a424d3ced5134d3f160b78f3e9ed353947bd4f639ece3da422c8f629e2b1d1437d4ee983c6076c0e04ee38e361c443624e9b9dc63a6c57a4ee387160e245894ed58716567a494c16d27e224a43fa800d0eda4d0a035c0a300d64bfa4d3c9a7072a27aa485c04f1c7501ae051890b036a01ac4894ecd82c607ba75ed17b05e64202668cd9f0d5a33443f64eb5890e128a74dc3951849388e2ca8e229d2f015c2d98e389d2b0bac87d4e938142032a2f8c5f10e9649b42138e878b8e08ea740c127005d397e087810303dd396e2ce85911fad39461038e41830e06fa09ac1e303d204d271fd3bd058a05646d04e038e8a37f606886f89bdb13042744ddf857e09840174dc5ab420a8a6dfc18b0a3d2fe6370851a82032fe49fe81009b431e3c19185bb0bed364639085209b0b463c0ce90128ad316842b44d7fa55e12c26a8cd51250535e69dd850a9ae7435c2744d6daaa214126b2c82b0a09356e34c941e91f34c8447c4d51a7764f7a6a5c663058d344e689827104f63fd2696c4f919a50d8e1b1826890a71b84290426b86c609aa286d22325c650aa24cc5990bf60f04286864f10a615bc403875b0931041608281ee9a433f24874819d20a5344e7e78275218933ee86582751fa933b629a85271615334642e85dc977713945dd4ccd865e0cec5fa4ca7840e245a63bc96126b2415255bc4f30a022ada601c35124452f3e396800b1a412f162d1929a966725f414e4b19851e236a56dc06b00ce07ba099c1330cd236a253cc059082629e2550c59323d929e60b58035010129a69da8159097d26ee0d781ee931f) (ReplayFast.packedGroup 6 0x11a48da52db875a4eecb00494d87fa0ffc2bd894c9193232479984151e51232620b841b206122f615293b9019922ee46488bb11792f668ee81c323aa521a3e6c7cd04e24ad25bccb792bb22a041958bd8a3db0334065801f23d93fb67f689de8d8b145c36251f187162902375c35f0dd53e662348f98a30b4614a5395db0545350604f8d409f033df422d8f809de747c47794a2f81760cce5178ae914620ccc5805185a986308a464d18511923df273cce7925b637c2abdc1e92af52b2e0ed929f037d2996532966915962a2ab34c339066a313a886d10d08d2119480a47ada71e505c3d656678b96506a532c2a3172e0cec5324acb866e2b2a8c6ca910672315a8bfd17f08ca4632b32c149035e002c01753fd897a34fa89ac52f19b542fe85f9134988319241264a75abb229ce53a8a6109fe13c41948a72916b22d49fe84ff1881598e55f8acd09e62b4ab30c0bf1be1597e551929114915976618965b985a1404541565983c601c2b2bc96702894a3694685d8acab3c0ca2756538d021a242c6518388ca43a28bfd18308be45fa886d18308d640327bfcf7f221a3df2b28d5c51619593e3a782a5207d1bae30586ea95db2bb480b564dabaa0b1ab25c63b09453e5620d8f9497772eec24356498b7a121a4a0c21b1281432686482751fa5591e2118070ac8b097c14e54cd8c76481c07894cc9cbb1a7c1914e279bc2389c3d380bf1cb901d66f080751541590e31d9642a757100c00f93aaac8703c414e53ab854a4eac201564193e602ec58652dfa5be10c2a70d4e118bd588612e9620ac7f1a7c18f50cf9fb209d486750bf84e609e485f563d8222242ab1dc111094d58e6555861b155d58de30d8ad2ac6b181c305881ea18f431c617410f8206043c03b4d658fe21ab46b25633a492070aa7cc27120dd3046b1494f9182119ee67384fb19a519d633d85610ce91de63bc8140a4af495c80c563183764cb2998c0d9266158be051962d8526524a7bfc41708123dfa530c4f109fe298248ec74b12393af675e90deac5757541645629a01609ec86f48b7a4ea22dab13d5c32be953d66a581c7024e1332a14d4f507762e1ea148ce286eb2e1c1ba8bd0ab87101cae14007800e538a85ec2db22b900b601690bd05b60bcc89955fba77657eab12d03104f6440ab11c3f902890dee602837b18a1177e26b85de856b165c2d982b4ac4325f421c4fcf8cee3f3ab0fcc29150613ec618435986b20e6ab0ecc93191a13ec551491f923e2e3c570838d176d586e186961986a607ba882c27b2095346668c82ef05aa459a68cd10505b2435263bcd1918ed247e48f8c3307262bda48fc385123d2a3ea6790f8950f2a1c2798a8e837b07840de56178d921304ac65615843a49fab09c7270e321b0ab08c1b9036607ba9f4c72327d14ac62b892b0ac1f0b24a39892eabab04acaea560da2620342b05d04d033e42e2316c62d0b95372e3a68dcaac131a6c361560783125482b02ce4f05ce3eea85ed0bd219d57c6af89320ac07422487582db22b13eee7dd846308d2425a5dfcbcd14ce13d45df56018c0a113aaffd4bb0cbe451e097812b228e0b12afecaab193613ec65755fb9a7e0e728f4c74111c94626a5c91888c0b18148f4546f867651baafcc6f52bd92d865b084f516c557de54284f518690e561ca8389173957d60898c5eabe704a42a854d9824e5362af8c60b0c0e478a8c4c13b111945f68be9185081246228bec40f082a45f2af7c0452bdd2c4e2998b12a6f7076c2434dc1875e4dea165c35d1b820b2aae1c1132b862aa2a97c03f2a5d57be01e80411f6d57b638d87110d8556bead78b1cabd7160c13355e98afa12faaf3ccb318620e3458f55e5932a281427d89fcab5f32c461783ab1945194e32982a2a99f533c17682d520f9533e8b082db21253d9686a905705ae43ba723c5951c8e0f520dec1d9037924a620b89289a47102c7b2406b9a4601aa668c41519a150b601b942c9bbf086c6ef546b882251aa04ac54901294e4e1c493929ec3104c7b042578a66095a99ac63b266952de33395ae82b7056ca5b41cb80da072a047c08d0112023c009802e8b8f08942e3478783e61e1a5efcbdf299d2f9e1c48be681bf080c06f51258bb237e42d99124abc70bb4177908aabc3505ca155443854a004ca2150d985de0b6486c55df986614d457b5271a4e2086418e55d7abae305a146c7af101e0a3499f824f0866183aaeec73b18ad496ea24925aabb70cd454f54bd99562ec419b8c2ca21b10448be4bdfa21a52f447184fd11a12df619d833114f5144e2898bde94eb2df4532832914e92df6197833516f957665bc8329066a29baaebc4fd1861463622d918cabab04bc0f74d8188ca11a46c055c988c646325a1cb430355310654584f91881571651d84f9164d570e27c8c989cc71a248de4b95971e2e747318b94ab7b435c27554698a0213fc6315443a37a510a93ad27528d22a020ffc1ff150556ee234845b1e5956de265812d0289540e29885331605044e08984f109fe2a92089d5031525041608981049d433a8439655b5a4c609faad9c7470dfd56be1aa82c4815b02b422855ab81860314017524786aa24ba653c3a1194e0e6a0afc15f248d568e0fb83baab431a1413f871b28f5567e39e83b4ab173e442078f8a91fb23f41d045c7816e171aac4cd270296)))) (q (q (ReplayFast.packedGroup 6 0x57b442096090cc24e4412382a1097e4bb40c8928323f620348604d19a992132424a84d306860ebc3258647047a198498184bf2afa2ef44698d190722408caaf8abca72357cc44e939086f7564c1bd53efa8564fbc9114ffd84e23ff29a0c8ff268212fa9f7d22b061e55f22bec4310afa171420246e383ae1b8a96fc16525aa2a2a8a0c3af2c021144227831101d13e5e13891408afb10c4a1592df0afa4fba7bac4651ee9241e4838f96a147119422d90a29e533e5c2318f28aaaf009425c95bc8c4f35a43134ac5958a3eb42b48feaa9b316541e7515da9b2352a68ccd1922b90e561ca9556ace75b541cc489bace63f62098c89b0a6204c296ac20325a9352eb4f8d4a9d2703340268e9295f7255428e460396022bfc2798afa84b3180c12c5659813e03ca498c6a312614d8e0298d27037e59649b156d5a0f60c3c9154bc3978613d45e856d3979228c2b3cc19d0665008e0119678996f150c2a38549196d5b4628f8256ad9f14d42998a06ad9b26bc4d5853113655a062e3823aa7370cac5f24bcb8d6a387259bc7132d01115e624852b185904c644d85251895008e09880230a4a2f2a12bc25708ae2c6c59b852b165d431651d939b147d22864508a1d2d9a2802450d0c511415b362958a2695c714c429b8ae2ad631cb42e586e0a2bf457c8d491a1235a229c8935645971e49cc5d8549fa93e0a8a862c5310a4a288a14dc29b218904d614e81351665562605884e895fb2bfc2928afcaa6701f48c753858bce594a24cc45f09311e860f287a0a67b4e141784b6d9dea4cf212bc25716d91eb63af87ac859702ac16553c183124f0259dc711167550b62d0942caa3f1a84b584deb8c6e37aaa2dc74d12894cd639b953281d303a4b22530581e24cd2740c21d1d0124ae49580129297004c152894aa5674a849824e3f8cbe38fa923c1e92b1131fe0d98c7e99c31bdc95948f78436516a3d0c1d711ed0b7e1d787a0842f0b7c10b4b3b8e3a491a59ad62d115512de25b951e9663338459a8b3b0a4e2cc25f1c2f117c6474a058c1e103d202c20d0d1770342067c7d956cba0b63e3ab64d27f03855b1e74781e927195b1611e9643054d39b600b8e6cad8758b4396439187060ddc1c88c06a26b052c0a4802e99c344d429a852919c145de8409177033a402ab5dd57b064159d606080bf135d15e62c98578915722ac3965287854e08f4b3a524da49a0a9a097c2c7058a04bc94355e384620a9a4d2c0bf13493af614c82a69d2b08c49194a4394860a8a563c525158d0bc617896bb1d7a3a5482a4ebd85ca0b8c83042f19d7a578c87682f120a559be389966ead832cd42968cdaad7f1a7c2c68a990bce08dc1f885caad7b14cc2928b30ad770b9c17082e921295ae618f831d29a31c4ca6856b78862122420256b5846e0c8a521cb510676290aa4fcadd067628b25b6d49f16d95ac61f984e6ad5f08f4192524da49a4a9414e5483a9062bdab28ca07135614bc4ff4b03ad625abc58140c99dd20322ae2d5c52ca22c2427a8a32ad535aa425356b39dfa06fab58c52d0a6e312a3bcc16d0ef15abe2958afcad5b10746b4568980261074b4484a2ad570d0c8fa9278ad53107475a56a7836e06c448651e580324792b52c2a3175a13ec52e56a38b661532b50c30f06aa1cb28cfd08d05e6467ab4fc3ad0585062e0c58522a2cb13f427f8aaca137426c16d91648a7f20f429f533d80263c0c9844cbb99764cf2b32c749263a1b740ee891aaa7b48c4a9e5435836a59925b7cc7717792db6656852d19b92936a1a8b6d149a294a5b6d43516da2dbab4ec0a700d203caa64d4c909a51de63bc8080a26b44d46734a69982a3a82526c4f30a0229322bec57d285629a2b4dc03900863cda087d44f021e5952aefd2e923ea508aa81d5032bbd5a66292853316154cee99d8dccad2f3024a2b8342ad2b1214218435383c20d4c1925693ad2202f451bc50309ee28dab48c50309ee26621b0c30d061e0d8476181eead1f3084644838d161d5a36b4690f886f70dec8d5568d8d5a43eaae2d5c509fe13c451b568ba3be071c2655689a6aa121a334c66909914d560759354ad0f2f640a581c4ad0b2a646f5568395321282b40c7150b9559fe25094ab093937ae1fc952c9a770f5c20b84151a75263e4c78deaacfb0bb4177909c816302c486b567b8d5a538ab06c6ad1d454576877915d05ba467a1b0c1ef06c258aa8ffd12d0649305638e960c86f7469c8b0919d073e43e21bad1ff1a7d0dbe1ba837b070e0dbc60a50d98e2643621bac375172d59e60118bd0acef062428e5675ac86128a86cc71b0e463a827a5c3f109451ef686c87bc85b33d6416c8f4aace71ab47eb56718a32051288ac4cf038e31da86cd0d9222a0b548b7566f8e361c8c3938ea0a28f451c1635551a1ee41540ce8fca8c1318249204a5f8546297c19d8b9096a32cfc5a8833914893a4e0da8e92926b11942358f2886c702ac1b148ab8c160d7c45589348a471b842915487838647541fe9486a9ff5544a7f8af6a51b015c2d9928cacdb0a0478c566b91b640aab34ca0101762c6ab20c6b10d6a412a107c203041d576e7f693132c815766226802ea987121447754a7801607bc47780eb005d25de0538976a4f7028497f51f1824e24ba836d06d24f5432e86591f11461432e1c490ca8e4b1c944e151b588d6) (q (ReplayFast.packedGroup 6 0x521a62acc7d005a31540838117036207bc63f8342995f40ac4694c7d847a045c1a18107005a31540d881ef18fa0c340b08491092e0ff424b82a5263a32bc7b98970995f0a94151948112e131f61a18107022e00b462a81b103de05841528c7d0eb131fe0b0876698fb00b40888107022e315498e8343036207bc189830d02c201dc1cd8db5282641ec38884bf18fa05842c59279248e123496d4c7d83620d0c0f7830d1b6a1c4495d4c55805a041c08b807706860a7c11e8e6d029a0e841cc801b00a2586c2d5930318aa466413388db0af6160c42984bf099131561cc86df253a51425f7c72d06223a1a49bd1dd250a24da5b7c89519c92b169f88ac8805b092401646018b4e0f722a0c54107b90ffe8cf90ee837b3d5c0b6905e83272c446118c7d1c52322a055c61d18a900b6193823d020e0a7c0888117005a064c05590c1037a0ffc1a08ac5083a57b478a8395222a1802562d5ed1e2a282e152924f12e213fc672460195c618021ffd0c116de0d0a055c193005a045c088829f092e1244505874d2aca0ffc00580ab2181282e2488497032600b408b8111020e08f456243fd8686282c5f786a307f92b1686094ab0e26282e1a18bef174a34cc1924601854a51f4b4f4193805a064c20e84d2832704440c995ed2a4618023ccc3a11a4e329a0c9c193022e041c11e9279068647d498181612c32488a300cced07410d6e94e8600832700b408b8111053e041c07a84970922282c3cc874d2aca523c1ff83fd1a6632ec4918ffb002a007c0108571194e0d6c36e859103260f745624799805a045c088829f020e1e62562cf2100a651cc63f8ff324fe015473d4799a63a124424b82a5158a32bc3cc8f1325a932be1528cae9e273fec20d8f20958b125c15289710a06493a3ccd1491a660b2e27084cc805b045c088829f020e00b456283410f3243040de95ed1e2a0e541658c772d790b2e8a386272bd60b2a0dec1bd126e06f448b4799854a125c248874d2636559486093c72bda3c541b38799030e0e52562c02d022e0444083823d06862b148608b6f97de2dbc5d2c30d174933d672c964497df4c0c0b08ba586ba07ba562c497263a1e64438c1c507291e66152915d12e11d9e152875991a601fe30e8aba805b04448e78117053e041c11e8f13068248c4016807f29621d6410e830d061e07bc1a983992c2a0f6c9b1475981ea33c49948591256618745f7407fa39e52c4203807f061a45243ac407fa6062ef2016c2fd0222473c08b810701ea12448f88ba519ea3c0467892a100b201fc2c887650ece47bc3cc8dcd158a09d401688710922125c08b8111020e0a949da94b50e9239441d04ba5a606125c1519481054a2e7c30e8ba4a76b4ed4a4994a3286147c6152830d23e21d2465351f1861a5754b0782c128653c4e08891cf022e0a7c08380f506861aa47899399229207840df91f09e2719c46898ffb1e4216c402c807f0b223c4a82dcc9128b22d8a3acc0f51a263fec79096c100ba416c03f90cf0d5a1d62473c8e720f55b5e2808ce4ad970a9424b94ab0e925b2c4b856d5897e57ae8d795eaad970a9492785030b5b16b4657ccb30c3632ba927c2a5249e0a94b1c56c19a263fec790905b229928ce5888b0909f628cab5ec0f515c65652661ccc328b22dc2b4fcb9924e62f3268ccd192d81310e1528c42ac9b58ac19246eb8cc61bac39655f399ca49cc8634fcf8df24a747e755bb8b6608ba75cceb90bb552b63a494aa9e5317042014ec3882e10547ab40ab87fa52b42e280aa84d756ec79440ab81563b0c305826aab7b025c2215595a34246b4b6590f6a27744ec13890e8a2a3444c1389150ab171c041ca555f84fa3d3aa39cf211fe610647fd435d81560d74784962a89df59bc277412f8cbe04ba98dd5d528e52f4e38c8bd285b30b6416a82ef1ef10e566eb8394a17b42f48774ae787060e3c57a4ae3a6362b8c573531b976e4c6c5d85531838e1322a39d64d28e6352aa8ccd1308123fcaa64cf211fe6103468954c58a2e03921d5cc8f184e0eac64a4a8fa99e5654547547ba9362c14a988c5ca2073d4420d9102a7df25e478a51c784c6099400f9518a2d34d2c13f4fa18a2e09fa7bbcf77206211948244f7788d611a48df4bd192e6324a4a7d3bb129d19c67fd8f210826344a2c9c5930ce12b9e573853317a13dce7b98f7708223e827d4d3bb250609a4372851a9eef3ddc7d44fa1a212471c16e91689ee7103c20d8f531ee60b747d0460387060e3c301539184fa3f5a9a0c27b204d3fee7fd94c49ea7106c2078f528ce31ab433852df87420e6436f9522859707bcaea82caa5ab322c30c8c86a3e3548c1d0515dab16106c20891a2a047320466784f719c534662a996bd0f1930560b292d48cc3059496f81fb13cd15f63308700832306443a384d30be608f4150848b0c8e16ac2be8a9b0026132438086f9036e1c8436c8c15268115f60c887470542134c996857d0cc30e6436f86f88afb51ec36f94fd21810646269857d1d920644325864707365a848ae457d8322134c2f98247047a10c4245864b0c8e0e841cd81b1036e0eb4264800b0afa0d0cacc88c48afb10c4981857d080a1a8c91544b7a83647c20c8c013099217cc0c892230266071c187864b0c8e240c9f785ab096d06462f994c90992122c2698d192b4a1d2c4629613127a) (ReplayFast.packedGroup 6 0x39d43248ec90e321c9c0f686c30e420eb466286fb0e560a8c1bf960d1d511cae1d68391131d07b605984c7023e077438c855d03d61c9c26284eb0e5607b49fb83af23be331471985f5198229d653a88b48e5709240f6c3af23be39bc6628d3b080e4fdc1d6872b03da02cc1a186a9098e1a141eb811f02224f7442f8e610fda0e4431f885d0bba3a8a737c3af23be4f4c719d3f7075e33145c095429a7702cc263811f07ae0ebc8ef80b7044a07ac38c81dd0e4e38cc1268d3b198a131442f93dd09d615743f6885d068622d4354838312b23a8a719c10b240533169fb81e5037623f2660ce3304da39ba5c5c39106ff0dfc5ce837117150dfe1bf838b170514ae10083b30fca1dd407e80d919823314648852b197d331612a8527191d330664a8cc10a4a33128b1c25b054d456e147824ca26702cc07d5121a73a4594a7050dd8c9258d44a08483052618f286cc1e103ca452243dc23b003e35ca331c69910f656321b0c66306c141fe13d82791fc1417616e967aa0130bc41514f798b1a479c0744e6ba35e25da6d8c713061e352a198c741074a0cc434793cb093531de86c84e6930f009400b825b16651f46abd93e90645168655c92e8878f135c1e344218b4200dc6d8433d80ca1084048410fa1ba043c0888c76821f437463b90dd067a459c022810f0f3a1fcc3e88015008e3de44c3924322d9261e86e833d22ce01142ce810f0f3a1fcc1ea8419081a45c467a916a8fa3437471d87d08507105ca07410fa1ba31dc087917121ba04448f991670b4639ac8b182712266028c2ff907f0aae09248ad410fa1ba0cf48b38e05021e402420a898705063de2735c27921b90a0e141846522dd261e088824721ba456c8e989871d6241fa087c33d22ce105419e916721ba45bc2338045021e44842cb83d30fda21741418f79048e232c8ad4283a1ba01142cb83d30fda21743f591ef021e44842d98d291b9a0a0c8ad433da1ba0cf463bc27b20110cf686e811112161f42087c10f051e44cc13890dc821f043c804827b21b9043e735833d26a631dc8b1810f20fe41740cf916e98ef043c63b5353867a4d4c11e91d2a6a7065486e833d22c641740d7836504da44ca82ec23f1ef209048b8907f20ba05ac11e915aa0bb437482e943e8fa309c4899433d847a456c120917121ba08fc7bc963120fe261c173816b0f3a1e6c3b587d114f245aca1182fd0d6a0cf282ed05d02814ca644e805f002a1e840da890c96a306e4a619610956f131427543818702126a529c47d0861290e5218b51066e0cd452946938a4a2adc9a98692a6374f84aab9510a5ef05941dd52df8e7a1ada1ffd67d07fd4b6e96d8abca1474aa41645099ad6607127d5c9e1169230c46178fab150508ce119829ca12f428c84c845f212d4b6e13c8e7e992f151c2a28c96a5ab48c41a152cd854e0a5412646c58df21b14964c6db0db233ca959d1e7054d4a86a849214a50b06ec3804c558386061462a4bd9928e2f6293bd6af06852e161b88b8482bf251c0af91dc977707a45dd5273a25642c416e911ea48f4ec425246b1ab221ad43589116a3e3589c06095c49a330ebcb0983428f1b34643c651b3822a00b28a3d4cd054d0d861b091469f5f09247d7519f838e4eec9b451698e024dc4a914191854a064288ac9172c9940a61358411082e46cc2319028a0f738c4ad884a08be717cc2184faf848231027d5c0d70c4a3b3a787c4231e1d3c2616182c5004a3c227cfd0e104f64032466c8cd24413dcea24831f0cbe163278ad3712d853a1e7d782711f5539ceaf7952e9b774b346dd41ff83fe30b40fe8aa883ff08140ff4dbf985a2aa419a8bb096f70cbc19a8b7a86e71c541b94d33829606fc02784ca99eb16f4211927699bf11940ef4cbb896a4b242ae871b25ed1996396830f0cc9329e4fb80bb162131f602f80f2988701949b34b0387f213b2334c4170cd1282e27c8b2a8f7b2c0ca41466988123e7a0d2c1f5017a0692055d0c70c3e02aa24ed4df16210dae1ed805285bf093c860415b9e6241242099038805b0924016811102b6081c14f8c7c805b0b7c1ad815b05be00b49dc95ed07361ef40d88111053e0d0411e81071232127481588db2a7219a41b5449d820e329caf6893d0992071c6da88db093a148421884e12da91276152849d2c4e37aca8d95d08f7b056c01682df064e57b4a9184c31a7e4ee41b682a514161074ac68cbb0f7a337c9398c470c32310a66fc5310a4a187466f4cbb854a57cc15292690f7a11c427a861b193d1ef61528ce482b700b416f834118fe33d4087815b128e4fbcaf683950f7a123473683270992071c14f8cbb1736430265dc25708a232ea3dec947113a03d42618051083a395c6df82570f79056e15295ed22d20e540ad94b312e1056e4a3889d01ea130c02883dd029a395c6df857102b6095c20187bd8f7a565267ad2df05bd31fe1528491092e1d34b3f42df84920b7a62ac947226924de13382630c1639ca16fc34305be3154088802d064e08f4083829f022e01dc63f90c1174a24dc46d8e6d04ce098c305957d06ce0784192934b072a095c65dc7bd19e931fe028814d18fb24dc86043fd8c16099a16fc34318aa1c04088820b092e124401682a5047a041c16f90c107fa52244b842df892e1244105823d020e251c261805107ba0b7c8fa91dd0ae2))) (q (ReplayFast.packedGroup 6 0xd0a0b3c167075a0e6a0f6c09b085210ac2104167813602dc11284290856093468c809b0852107405b8225075a1c640ee81e50762131c74481c12152142c260855d17a636441bc825722bd047e7a294b92da5026e0b3809b023e0c040f68d86823f026c0b388ca8137047c1238347013609ec6814347823e026c18081ed045f091c67b411f823e16fc08f827b1bcd047e08f84d107ad047e18081ed068e047c11782e91b19134601f80b70b66343c5e5422f816e16cc1eb84d1068e047c180804510da07b43cb8d8d1aba47bc17f822e9a1f02cc6c04b758b2a497a04dc3d70072059c05b83af16ea13441a3811f060207b46c38d8d1aba106416e809b29c6358c354834296eb059c05b83d700e608941d788cb16ea03d41d186a916ef0d0c1264b7587ae059c68788cb1c7a02dc20c80390c7e230405f8e96919709ec70545bf860207b46b144419196105472a44218e3e02da1d1c057007216542d984191d710d1e8a7834682cf09240b383d7016e0ebc6f3824b1a060e8c14184170eca2fac90791ef084637cc499849f05fe36da1d1c1670496340c1248de707ae0ebc2fa841716f1059e0b39151016e0eb41d7827b068e36346b384d11aba0b741248d6305fe2ddc1b88b7482cf45441eb824b27f603d40b38d4d1a0602dc02b8469082e52720b3d3fb01ea0924125915104f634741eb80b70e320e8c0ee83b1068e36346b184d119ee35741748421243e09c417f81670f2e101c6ac85bf1bb635bc908845b0bf6003c220948ea2a302cc8a7c1ed06011de601a87789237246c36550d98e82568a855c27904e6413a854d0c1022203344a3880d009e49fc0e04f9780ae42743568f96a13b106c9a14f97a5162a822bbd40d0aed3dd623e92409ee338c40c884a29cf73dd47b848c18832564a3ffc0b109da550438d944284b307dc9e8409d813a09623d9ce112afa4a0a1dfc3bf11811e4e02b803908323a5c30e8e7a8013002413c8f968ce71a149f7430986121eca328c3f308611856aaf8f1c8517189414542f985f60be419392fa8ac702fcadc85628adf0ebc352888a845f376c006822e89ef034437f43e9842e11ac7bc88232389085e7eb8f79104640ec10b8fbf098e412c1df859d04223de430f861504f23fec27b90250ebe4a0c7f4846f06a216dc02e900705ba19442b7879310ce1ffc1f4867289ef2c647fd42179ef2208c10b903a87d30fa427b83ec9c43016420883e8842f0efc2ce8f790c2a09e47fd90252506236c1a28351051e401c7f482db0b6e085c710904b0982411a7bccf7908be116c8df8463209204444859150a12b189c2864f799ef2410423591ca9ef33de48dd84652395422e32384a6a0e704342158faf9d264d9a7bcd10f009e09c4783914e804f009c7bc4ac783c64362073c0e7158d3a4e0f69328850700e41414e7383da3a4a6d8c0192aad1e860f187a08fb310443ec491383da244a5cdc3fd17352a6e3a48a9a982b1c8c6d84bbb84963eba581c72317751a863508b0288930f3473940eb81d61122330c6611677154c60a429b80ce0a6a390c72116750e9e98883a681d318d407440c7809a031c4ddc1b503da26ea835cc752d2d41864a396869c7f0e4c8c44881a57a50a23c1c5a51c7d1cc6a2496ba8e1f0134a1a4709928e5b221bbc37725f111e61d487310d1e1c3a0d2c0d902f610d40d28783101e20c423c870911013f064bb8266896717b42594f4583e607d40fb89909d93456c15341a1834245dc80a819b210d2e8e1708d52880313ac27485c5080117a634385e90d912e865d18ba109ea296a73ac19d2b89320e641873b0e7a307a641cc830e86308a399c7330e821cdc6584733985e1ccc6194d29a4da567430747b5a0c234a48b78fc1213a42a485587b51e8a042c0238247047e422c83585b31d922f2a3dad0a92156425473a87b50c3a41ca854d061212a3f0484e824b048209247a2906b211605d445750959f82427420b841522cd41ce830916f1f8242742cd83d31aa61fd43f6876d10ba45c4855907321523d12839d0ab20c209e484a827120e601cc8b55171a2de092c12082491e8a41aca07908aa2d739d48ad916aa2df3f0484e804520c145b6088955ca2d74fb48b7908aa2cb48dc96550a5821a0cf6025833c9f8342947e048998d6a05d444c50a5a0c20444485827120e539d611e8e748f6b42ac3da908b0d921ad40ba8ace8f6b4184694916b22ca3ebc8558f4520c21ed411e908b213a1064150916d20e6236c9f690a508b6354c178916f859e0d44087516ba2de3f068b58fc0a2df45b483982a5121545b61389060a2cb41846949165054a20328b2c2a522d63f048b2942ea2d709ec83051679e8a092c8555165a2ca10ac84e5165822a101c830824b215609ec7e080471d9237443f6885d2153091c11f908b119641aa764c46908b63f04aae90a49d53011caae4e75a0c21ed63da8d2984f63f023dace7520d604442cb85b304e241cc485909d083236bc69487eb0fda1ed48454e7584f63f04088827120e6242c84e8465215139be167810e96272c4c29b853116192c4e5898c849c670fe4ac64d3b973e0cd45494cc583c6076c0df4cc1a5b6228a563c01303da076c0f4809f01de44d493d437b80720dea4c7d4392c9217da395c15d06391bee009913488e311c42988ac686ff1fac3da87ec83db) (q (ReplayFast.packedGroup 6 0x151cab88c8c91bb101c1e8803f2582273c3f5920f1d723b4421188dd1dfd3ae6203940b081a3bfc2178d309d5712d465b4ea38d5a35b66b6940a9d4338dc74ed56d1d653a5e08a8cf89d17151c2a186ad082a1414a2594d891bb151c2a188dc9d1315142a184612a993a1e2a285431a5634dc23095749ceb102476b4d65a432502a46ec4151aca237241fc83f0a79392e3a682b29c27102ca054d9d8dd24bb26c7c5450a86328430e8cd887a30f447094d438b360f524e7c59b1b390f467448d8f1d8a350c20b8d8f1d8a273c1e8440d8a92151c02c840d07cd17fe22d843c87a30f4478b81110b3a39d402687b50aae092474543d19b1e3b146a18419287e09c413c8e4b1d56044405185ff1e221ed423282db07a2043c6018f049b1f09ec6c7804f022239d26a1cd431d0e3a2613d8d8e9d0f011c0868e7584e238ec725417185fe0b3c0b84e6b86360c4c62048698e1a39ac4348c2e9cd7150c616854718521514615874f197521a62a48c270a8630b42a38c290912305c2a28c2b03a639ac4f08a831d9e21a46184e6b8a92309c2a18491185921a63a68cba86130c2444445db90a218948fc885d27ca176c43492909cbf3c742348f509caf51f45d9861f17a9395648b8d0e9c8b126ca3c8a949443080451046699c8a10543344e459c8a10442078f9a9c8b3e548db4dd39ba601648d24e3da0fe3f0a705c3510cc92fbe11b823501a22fba27bd34b0b9613da453cfff202e404c80788a71fbd28de51b8a329be7004c15391e71cc10a5e14b82a69bcf1d2437f4ddb9b82352a517ca2f13a9371e743827504f6413a6d7cdaf0836417c6dbc27b1f7d36be79b827b1e351d769ac875d0f6a364616d810e8ebb0b743ae4d8d8e921be436f870126220e62505c6390465246e5058a3e833350fc01b819880f701ec48d4d8780f643726c0c07b25dd35ee03d8e6a9adf01ecb534b5180f62d424bbc07b12ed24fe03d893e9acf01ec88a4c7780f631da6b1c07b1e29057e03d815e8ccb01ec3324d6180f63ca25d2c07b17490d8603d83609abb01ecb0d4bef80f62fba1aec07b06b91bae03d86ea9ab301ecaf84d4d80f65a8225bc07b096d351e03d93c69a6b01ec8f64d1d80f65ac259ac07b166922ae03d88aa8e1f01ec3874a6980f629a268cc07b294d343e03d962a9a0701eca7a494180f6250267ec07b2c6933de03d95d499c301ecb08460580f618125e9c07b2c012f3e03d95b6820b01ec0824bcb80f63a825d5c07b22912dee03d958295cf01ec6704adf80f63b32463c07b118d2b6e03d91e28be301ec2f84a9780f62b6a4c1c07b179d259603d8e5e92a301ec4a8494d80f6260a47fc07b11fd23be03d88ee801701ec00545c180f6170249cc07b127124be03d892e924f01ec49340a180f60282492c07b1249248e03d8922924301ec490491980f62462096c07b0259243e03d890e921b01ec486488b80f6222a484c07b1211207e03d881e80ef01ec03b472d80f61cb20f7c07b03dd232e0bd8a9690db4dd425a950c8fa701ec15280132436222cb2947cb82224ee477a47c7859e0b9c83e47bf85d21ed23c9c1fb262d1dee38d931e8ed30974a0a47278552390a1dbc33b076d1c660fb8a828c8701ec8d9463194ba0ca453845bf96f634e22dbc6cb0bd623e2285d2bb09451346a818c2c893b1d14342807b0d3246cc363442188fa25321ebcb8f17662eac8f489c88763508c8fa92a4875b0eb420884091f110eb68cb84171f150d7e82a835f20aa0cb484683ad04e2242c83843af809e55721afc27b1f690cfe35687b4865b0cfc79f83ad20aa09ec7da80471c7609c483841578b6e017402282130b360ef46e8928f16ea354c3f5861304e2483c8f7884f10fa0fac8ed893328b20cb415781570f96358219fd0550072166c1d79093083209ec1389071076236bc3f587f50fda483c8f787d30eda21741af908f067e419c94787931bc222b406b926103f64c2c07e433f851e508c11e82fd210205d435a93eb067e0204041864301aa4bf21d8c27120e20ebc84984190b36116c30e90911632236cb369066875f092420b908102ea09044579066875b04447da827b20a90d7e9f38e4509f6371a016c07b00590d1e1af94fc859b3ed47e582e7201508be5738b8d07122b7a0f5c0511cad07960f2827d04f643ea0f2cfd904f2409a0eec07b1f81059e17082cd05c6414205bc42f2c8d026e318964a80f70d1c03d822f02ce026c05b822503d60eb438c81dd03ca0ebc393855d280e49e4275824d0982130c19e8dc5021654841cc933c868f08bc03d93d2845f0d1c04d81670b521fe41d8822f068e026c0ee84c703ca06fc39381eb098213ac1d882470e3207742ae816719fa39d469a43b1868e026c0b384c703d61c640ee87270982509c2ae84eb24f21a1403d8167075a07740f2839b17163a740e08ea3083625921a3c07b1a310c0620d8f96828712749d387bf147501ee0f2830127f60ec4a90814300f6059c0f5871903ba1c9c2ae84eb23e1050e9fd82a50136169c0b3871903ba1c9c260855d04921b1c2fb85bd280d01ee180807b0762351a03dc301049633dc9fd80f5016e00d41a382491ac601ec0b587690ef6050c1738d4c8763026c2d3816724510d1e08d811d1aba50046bd4301a3e6026a0f6c4970f8d059e0b381ed0e4e026c21483af04fe) (ReplayFast.packedGroup 6 0x1af435c860511f120fe388886c907315142a38b25192e02f450945ff9646323405e8a088aff062415c412182421186767842c824317fc1e885490a8a151c2a185a90242118441c883f0afe31e46358c71129255fc0c492cb153206fc1fc937a8aff349c1e8841d0afd20fe0908d270a9215142a38209037e062441f841d09124aec9e18cb4907f0f442a2854718de13045f092ba9073048469383d10a8a151c4118839041206fc9248189091237b463748398242208c69383d10aff37b421685470a8611ac64c44619e0a10b2090c3d10b5210b4a2e8461083a10a409084c10afe33fc6928d312aa610f22bfc57f09021f06aaa8ed08aff0f442d485450a8e150c6dc8dcf1b92370c4878e4d0ffa1934415883d0a0a14f4354857e824310b423083d10b525174216841d07a215242a285470a86130441f8cff1b92370c6dc812124ca368c08c93bd0c4e4eec6638489196911861e885a928ba15142a383dd0982006400d8839107e33fc6e48dc30242368c32f93bd058e4eec8fa8c6e824315242a281210f82499440e8db9100e208c6de8461087d20fe0ce8d372aaa3be241cc3d10b5215242a285470a862c1c5868b091616286c1fc882317f117fe2ff842c9053131c75746f19d9a243c70f82451a3d17fe76784c707a110f6a05890f1a7910b61e8843d1a9210b42638d6a885b1bc46b8842d0bfe35f41e6843d1a920f442a485450a8e353c9ee87eb242220643e084ad095e357c2b5800f1cd25a2c22293bb23ea35dc23e8cb48de31bc490787eb0ffa1d6c204843d1a920f442a28547098a35f425684af0ac200141ea46f188123b34206940b1aaa33e41228d88885b105420b8d8919f235b421645ff887a35242ccc4c507a114e632b81211dc110f621e8d6b03a61c1c2cc8d771b0617fc3f588192a9635f429c84650de23c547628491091211f44348d7125fa10244f645ff887a35ac0218a571b05167e20a88d68b3310f46b58043100510f61e885490982360c6be954b103a201c21e946d1aed10f61e885a91046517421e45398a8a150c021859b08ca542a21eccf9090235c2216c2bd100635da121c40b1aca090a1e8c599087a17fc6a4853907a2360c2cf8d77104635c475184811b1210b467c45ff8b3210f429c83d10bfe35f432795591b06206437788730b2650646c4443d8a7220e441483d11d4620fc21e8dc91b72167c4118dbc887b0f4446e882f0f3e209c90885392ab621e44118dfb087a381a43cc3d111ba20bc3cf955b1d4637d241fc3d110723a8c356882910f220fc6dc48798a720f4441188791a6e167c6954879a14a14e241fc3d10a8a150c6928ed7021a1bbc2cf8df51d960bcc5b68675032a20fc43c4839905214e48f983d11b9e3c2c2cf8ef110463b7424095631a7912062a3854302da1044240890e9053044429c91f31052383413c96311d4920a629c91f320e620e44b583d12ab2206c41488dd8a8e150c46e496b87a2193c69e86ad2ab220644398e191a6d243e2a485472a8920e62ff8e0104f23ac474c45ff898614e221ec45f087914e629c83d10bfe00e459685ff0a7200e465c8cc910720134401883baaba3baa41cc5ff0a7200e41e8883b07a22cb46e445ff87a23aec2cf8eb30b3235ac66484d312d606ec6ee4539999216641e885391ad63aec68f859f1d523aca2cfc45f2a8d14e674b8cc9002614e469b859f1b92381c02288031dd602944b581af036a0524487459f9992010c4018ea91dd514e61e8859f08ca14e45968e8b107220f402292110fe217fc1e784091c1a34146fd82bd1be93a5e2cc8cb91adb01146a74cc9999204442cc8e96999316646648d6c9bbb55846f74b2d8b3e2cb2664c039199114e623285389adb04446b54cc9822232e61e8859f0b32360c596c465254214e2594c0a501463a8250bc039008633fa41dc5470a86367c0b684172899200e2ff88032485166641d83d1007e166423492150fe220f46b68f0490773c4441d89fd1e0a0f442a386ef08d609ec13a8ddd1c223ca454d8f1493fb09ec6fd48dd8d5a106c282483b9e220f4446e8ee72ab2207441d8d6d1dd5237676788dd0a8e150c4118cc913fa2ca464c846b1dae0f442669419142d2ca627484e703c24d5a4fec82313fa286e9cb8713197527f654d882307a215242a389fd191a32f4235861919723b5c3248a179d463c2a4fec547091e124466d8b2913fa286c30c8a169653151c5948c9f0dde3c12594c0bd165a18645944cdb841234fc388855c999315242a285470a86336c64b8cc7196a123c30e8cc899b7208c66d8f3f89d253442734cdb8a8a150c63c958d1583336c2818ac09e5312d464f4f179806394a788cf1107a13c562a285470a8655e464c4f1188c615246d68809107a14e4782c27b1c0d3b362a4854724a53a2604b85490a8a1184aa48e889d47151c2a1840f1d4531a625a8c689adb11ac29c48dd91ba101c1e885490a8e35b47668ecf085210ac76e8d3d00b20f9c3fe875b0852556477f8d8f08d63c2a767c27b1bdd3b3620e84231d8135b66b6841d07a2237435684070a8e150c28288271032556475b8d8f08d63aea6b6c3d10d5a101c2a385431ada141441388192ab23b446c7846b1dad35b635684070a8e150c6b649cf9aca273a46ec8dd08d2363e2a385431d8a122c2448d8f096a3262762c5490a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf40d6cdcd1b31066e1e884c71ca603ae8ef820b1cd100162a485450a8e10240cd84af095a0014075419b8a92151c40d875b23f21fc41f283e70abe33ba0c4ce931d01048611f8e2a81d700342b08d2f07cd01ee09080eb00f6066c0c484150812105c6e78db9057a33fa0c4c189085a01ec075819b1b92119c1b7854518b90626075819b00f610b40c48dcf11261fac90781ad080236e20d6c0eb033610b403d8dc908ce048423e8420831310b403d80eb03363724233836f024206242a48547082a06b46dc846108fa319a0cdc42d00f611a40c48421091e12440cd442181d601ec1e68ec50995066e216807b06de11a40c48121094211f4210842d00f611a40c4886901d6151c64b8c9b0afe066c58b442190d215140e987071ad2118462e8aa717e227fc19788e086df04840c485490a8e12241b78ec50aa23232200c40d1d9a33fc1228d98835b01ec2ca842d007e102c6b283d2824310b420081ad087e48443f580eb00f62f140908d94835b1004075807b085a15142a18eeb1b7a067429d883d0fe22f146fd41898a8a150c0d6818918f201ec2168ca108ce111c21041898a8a150c0c481ad165e152465f842d091a235c65044478a8a150c2a481ad197e11f473a807a884315142a1845d035b06242a181ad088e10841b78b1a888f0a942a1836f1401108605d842c835b15242a1836f1922150c1b78ca9035a3c547249254835b150c1b7844708fa33942a385431932255c1e88f150d121fdc0f084ee833710b4386819d03363b5c0d692d083131084075807b079a1c342a281cd03a61c1c2a38543038a349c1b6836f194232640c48d811552280443491e10fca1f8c3ba886b0f26317c24583ef19524c94322451b8c961cb2210c5450a86152465f8cb701d601ec1e684b5099503ae28f842101d60f442a38543098a100428d851d0e3607849ba8c988a3f108407585450a8611762008ca0884303ac03d83d10a8a1314200845d091e12244348421154e325c6518c5d23ea17fc1978bf08843151c971851b08c21c4462d84211935117607584010a92151c22e84611919117607584010a921514647440180f610b422e84671dd503ae1b783d10a8a150c26280eb0802154441c847d09ce13a438d81e10a3e328241cc36f07a2131407584010aa215242a18c908bff1c340e6841511d115462a485451e7e11f4647846199761c4c41f440180f61c342a485470802323464d8c97185212249dd8c5b08421c443a68d3f193a5604a7f88b08843151c614870d25765604a7f841525a110062a38543193103ae1b785470a8603ac64c874f080103ae1b785490a8a03ac247874f1976323a075c2a500260f44262836f00f60f342a485450a863244650847f08fa03ac245844703f231dca20897f18be16942a8866888030a9421685490a8e123c95d85fe86df01ec234842c84170f442a485450a8e150c26293bb23ea331c65a848918dd06b6216807b007e102c4e741219c0e3a246fd407b90f20f4423085a90242101c216854309824ffc03d81ad041649e48fa836f0a263a121b7c3d1098e106c2078cff1a4a208c743420b8242101c23083d1098e16a49ff81ad085a21e403d84c104160dbc8fa8401083634dc67f96791a2d10067858dcf2cf23a12105c121080e11841e884c70b524ffc0d6842d10f201ec26085450a8e4aec2bf8d270e2613ac1058ccb187e3a120d6c42d0242118443c807b07a216a420383dd002e4ffc26084c7035a100498892bb0afe349c38984eb1812082c64b84551ef1100620383d10b524ffc26084c706de47d41a1436f880e151c1058d3d1e16373c20894531dba1084778420b880e106c2078cff1a4a108474341ad80f60484203927900f611841e885a90242101c1ee801b002a13040d6871b2cde082c28f851b03c2111c200420b8a8a150c56041ad80f611841e885a90242101c1ee801b002e13042a2854309d6139c0f08ac10a3e2bec1fc86e080f711841e885a90242101c1ee801b002e130443c84c7085a15142a1807b054a06b435d820b06de553c41c8d2719422cbc46bc0bd14390dbe152842d0a8e150c50a80bf193106b615283d10b521a141ee801b098215242a3926d28221a64931836f091e56c45588c35191a32f45048bb9035a2c8a1b7c5450a8e150c6638cb7088e146a03dc4610242101c43c842d00f611841e885a90242101c34283dd0036005c2608879085a15142a186bb04160dbc46b8839aa9e078443686e11c662bea1b7c5470a8632646698619199d082e1e885a9080e1a149ff84c127624ee410581d703b213ac41c851d2776253c411837922b901ee1e885a90d0a19fc1ee801b098249b403d857b06de516c9d893b904161d34b3f81d7259620e21b7c57b06de2fe42238d5b196d0dbe2a2854311ad01ee1e885a90d0a0f7400d84c1098e15142a1932124c601ec3a6836f11af3374650861919b10dbe2a38543277634fc43695fb06de2c9c46b819d06bd21e61e884610242101c43c86010036237435e86b90cfe181467948dd8242101c230842d10f2180400d801707a216a426085470c92208c2fb851118ee115422988dd24f2124466d96652d26335c50c8b2b188a2e2466a48dd8a8e32742818aa491af381c13b8e9e90f311841e884c7085a27f413d8d951d12381a439c64907a2169420385f70d82) (ReplayFast.packedGroup 6 0x146406692bb17162af4a5995f4810b1aec3a582a5002606240d687f9039a07a477480851e06074c0a241cd8ff20a940e641d38e3a08f468e41cd89961c7406692a92b5a41ec0429671090d06b6342865b0e3a1d2c35d8327054a004c059848b092a033495482470c1210c4a2a890b098259dc0c78da92cce24ba0c7d5bf17164514450852b0262115c62341898e3a0a9402684c72aba0624243818f048e10c20c7d32d054a41ea0c4c2a503d239ca086c2a5014620349058edf188103ae2d289250b1901ee0d98b50801b16f46ad818e800300049a1400581d600340218005082e151c2a1816d0a0e20ac3f88d42800b001403d8d04800b043403d8005001a03ac1e885470a86168c0c48d3d035a345c0b7864900d21aa42ab95730a1106b60d68189801a03ac20b816d031106b6086807b049234f2086c00d021a05b403d80eb0086167c3f58d051032552c69889c505da0b6c68d8d11180609c4686410d801a03ac02185470a861054a26859e80f701ec0868005800a07340d68d2501d610541258edc839b00140d68d25001a03ac6fa818902de091c73b41ad800a0034075841702da06246fa40eb801a001403d83d101d63abc2d487f928ba101c69284c10f8103ae075807b035a347c086c10d033506b6075800d00f60f4401a81ad1d8216f46f781d30d8239c417381111b0e004c71b94db0f2e073490888731d39074e1e8864900d106b60758def01d6003420d95551d6e06b40e6c00d02da151c2a1879d105a141a0d6c271287e38dc17682db1e2e3a42075c07b035a0f42006c00500f60f4400680eb1b6636e40d6c5a9024310743fc40eb801a01ec1e880eb014639b40dd84c71c6e37bc1368e9081d703ac996807a81d703ac03d81bb128e1c3a075c00510520f42006c3d1001a131403d811101d60484244800d1b921194762412181d600146dc956b001a3aac0028db90a8e150c23e83ef1b7a116c64c40eb81d633fc20b80051b72003425485490a8e0484633847d1b7a06b462d412181d633fc20b800d0a92151463480eb19fe105c0028db9001a12a42a2847d1b7a048462e81ad88b2074a090c4b5001903ae03d8005033636e2006c00500f600346dc81cd033600346e18a1719fe048420b8dcf01d605d41248daa8243003467f8a171b861054075812102ea36aa0cdc42503170194a17412187a215142a388910fd647bc40c84af0a7204646d194bb05fa0c2c0d640698b4a01a2006c07b02220032034c5bd25b1003600983d1001a16940cd8417024201ec02680050a8a151c2a193dd0fd61fc49088819105620f428286a904863b442de842300d217dc67a8f0f0316123c63c42438a9215142a384af095a003c08c856b0c9a111403d804d07a215142a1944f25720654376853d107500360cd84170242003403d804d07a215242a285471dfe4f743d087eb2422206425784ad0a72003c08c856b1cce565ca2784451cd20dd4a9b8ef08337003400281cd048a090c76e84250335090e122800d024207342178242848b003409081cd000a34f4692842304870114002807b033634f4692806919ea090a034c01f00d1090e4018d2a80d301b403480c6841701b4010804d035e06d468c419b9f5e01ea0c4c5470a8651349ee40eb8a8e150c0758506824306246828039082e04843ad87f114ae381a075c5450a8e209c41588190fe212b42b083d4801b00340758189800a01ec0868df5084a310a075c00d00f601347498415000a01ec2a38543021a024421293dd0fe220ac12385050d6a39da006c41507a200346988d0527ba1fac40c853901d63442006c4150b2a00e41ea87eb10320034090c3d10a8a151c70084af0a7204646f18e69041652ea006c59500720f543f6885d0fe220f43f5881900f615142a38543001a12bc25681190aca565ca2785d9032a187429d82791d3d003603d963104f23a62002c3df000a00340c4819b024219a421e920f0fd6090c69888911dfd090e2cc81210336285c0c4800d07be19a421e920f0fd60f542ca8dcf090234f2090c189000a0f4409082431dfe13146e742438336384c90787eb0812001412193dd1c01090e0cd84091c26483c3f5812107a213149ee8d948243066c0c482431c1a066c121840903124f743f5920f1d9a04820cdc00d07a2001475b819b001a0624760840f281601ec3fd88071652482a0e6c11100f5062612585cd001a00141e881891d6e066e68f84c5090236ca0c4c189000a166c0e6846503360f3c3f5920f1b1e3ae20e6c189000a073450b83d50fd6483c2068d3683a737240e6c3d1098a3be20cdc07b01661c342a481cd03a61c1c2a18c5f18b2123c2488c6113da48ec3224189801a10242088d1e801b00341e885a90ff201ea006c42b07a2001426384c11b8612046984005800a01ec006881b23f23b340cd82451b66387c24081891a3e502c023810d00c63b042178090848b003440d91f900f60f442d491f30ff25174203843c8337206c8fc800507a2131c7668e1f0312502c3788ec0831310442078d1f048a3b02006c0050a9215142a3954b0a7212bc256800d0232159432683ed10021ff43fd87631056201c0cd840f057a01ec026841107a2131c7298b290312347a15ec07b1b6647cc6e7419b80f60f442a385430a0a066c6d98da30b5247cc6e7945d0d6a33fc6d594bb1b52)) (q (ReplayFast.packedGroup 6 0xa940fcc04f0195050e2039279054a004c0fc94f109ce130c0a18d2708ae013c9f04143880e49e40fc84e709824e5c15282a10a3e22dc324814307124574ab4815b09de1d1c37c93991e25115e203927909ce130ca788d27080e191c28e41f98c920a94203851f29621c4c38d81f9003e115a28ecd411c6107e638d8713054a101c28f94b10c9207e400a8457868610b20fcc40724f21c6c38982a50a3e5104a588649002600bc86b8d7303f2130c2608457047a01c40f181db0df2147440681be8a3b525c28e44578e461c4c22b451fa4f25104a5880131c6a091c02593e11ae61c4c39184c30982115a28ec4ef02b5146693c94b1255a53c2284c05f090d14165ac8e7913e513be9d185031661115e6e28b8108ad1396b48899f09f22862256c0371e811206152801307361dec6da4479808215a43ce877d0f2e20641798679220e14bc8fb4467ad9a5b3c8dc8a2688bb38d4023942f1dde0424486445980be338222bcd4b0eb9111e17387be888b11948434409863607ba18cc42904990c3e60890bf058f028c9bb42c5a60a4a0c90340ed81ae1e4a013c1110d0a0d0c0138117020e2e92013d0c10043197c10e86f50dee3bf40108685058e03b4013834304920c344b2812b07b6131ca908399057e038c08b8d5c825710c42e08104804f03b434486f70cbe0874013968b298e10246a640ed858e1a1434480210dee0db4095968b298e0e5c1a882c506460c3c1b786a501d90c3e16286890cbe087420440ed843a1c8c351831727d23104153938d2c86076c076855d23f617347f78a651e42202c0ba83ed1576188c9688296858b0b1c095968b298e0afc1cb86850d12008432f8efd0dee0874222830f0fee4b8c26282c5088e1a8c34f8319020a11344b2805301c602dc01744478256531c37b80210d121a141cb968b057e197c77e8445061e4b8c163829f054a08741b78d090c0a2a6431e927c888b058494c923304820412187d4ab028a1a747368caf091a1142095c4c1061e47d432f8efd058e009c26386850dee1114164839902562deca904445a9560db41cb835102223c847f7817511a60fb486287a514c90c3e32f8447004d0b1e0108115004e5a2ca6382bf06a21a2419182990dee1bd432f82c702aa0dbc18b808d16650b1e08a821d048e0a9c11f808d011e00443e891bd2466376c2268144820b04542188117020e1234005957703dd008637a911b0cbe0c3c16380211c5a3bf437b86f52d16009c1528ae70686041414f9680861f1a24222836f062e0c64187865f1dfa115c22c802688af111432f836f062e0c641878efd08ae11661528ae7020b04141264457888a0dbca6383510dee1bd418b8319061e0c8c22b824d281254648c28fee888b1a2422c865f043a111222cc6f708b252ac93c44598cbe1bdc37a8d690b821a941b7821d1dfa1a2490687d3153223bc08b82a688af2eec4934447858e045c0838cf6881348342044445a3ce102221fcf83230e463c3ec9086852f28fc51883371459009e01382990731009e01382bf0d0a0d0c01382bf052e1bdc37a80210c9210b421591e4885b09341509680852f0a5c1b7865f004e0afc2d486f70dea1a1400c945d07ba107421494410d4e171c5bb42978cbe16a410e92b2804f16a432f821d004e4acc013865f058e0d442d48efd0dee1bd410e836f1b82130418b93e90fee02a421c82a6804f197c163802706a216a477e8299043a46f41b784c106324fa43fb80a908a207bc247820c804f16a4013830b062e0c5414b4027843a197c2d486f50dee009c00b82a7237a35341ee842b1881009e498802686470a6406642c58dee1bd410e85c7062e1814b2942998cbe0fdc1cb82c925520fdc1cb82990cbe0b2401292231dfa25541fb83971cd2197c84c81db2b4e0b2401282991c364a0c162836f062e0a7415386f70dea199400c92230916479419185a504990c8e1ee84ca85330fdc32f839705920b1401080250dee1bd4191830f0cca358c14c842d0d1237ca216c65f043a398a14cc299085a3af2191c65f07ee0e5c16492a9064510f6148826286470fdc1cb8e690cbe42640ed82c9043a0b140ac802524464c4434482970e464fa413182a12d52132a14bc65f043a0dbc19191bd052d0fde34483f6885b18bc07942f587060bd21fbc3f70e8e10b446c8e69038910b61fb874711b210b21fbc6850cbe4d2c21e81c523be39a4262814b262a47d42228d09038a052c98a844523aa0dcc9a5821d047a091c124843f262a4c44153825d0b1a0fdc93c4445a2c63a0221fc21d25aa172c6ef858c887b4d2c988865f043a10b498a88d91c76006402682a72b5a0a3c12e858d058e3a3c1248b371e96129a216c65f2145030e26f84e507ea132c89a80c31ce510861528013237910360059598881346f41534155850205548f344019e92002449490ab06590fb6a798a8709ea14046224005800a11e2198c00506610f9e002878687cb001442b43d1800a1d821bfc005111d0dd6002885486df1bdc37a872c857b39fc84b82ed157909b63a286c4848b16cc1bf424380c24d9a0e9c9112bb64a5c61289df26da083c42281cf176907365898c5f1626073429a8c64839b2c4c58241ad990a27cc5868c1f0e6e4e4c0e78be683372e2c55e94b318ca317462f85272935062626582a503361c743a5922b096a) (q (ReplayFast.packedGroup 6 0x192415289ab092a2c142478b15146a01e406c82b116422bdc51a8737276e0c9c22c42b1892a19245828a3509f225ec58b41d193562c743a088e5162905de58f8b1b18fe2c7458f8b1b15ee1d0451a88f111ea26ac0bb8b0503a20c9c1a083c915d61f843f281530f922054158934f060e0c142da869109122c54a2292d3152a23942fd93010b22176a158cb1f163607441a08aeb15c20aac57882b10dbe446a158c2b11639074658f8b1d135605dc1658b0482ef28d4158817709f254ac58b4177856228d403c8af703fa1d043a688f3064e0f2445c93b70fc22c540e880d70f022b6427c81770c762c5c09b931d0d0a1a640ec84d30d861cb435085a701a111661978dcb15d5103696395ca88034a4444f43fd87b237f21bdc2b111e60b7e34289792a450b2e2fa890105610a56150848b15b22c541d0820b85be51620cdc6ad00820bcc2b488250f36159443393f483130dbc1ac8ada8197062424880ca831f0444860418984920444718847f090618cc2dc8715054a0624a5786010b4e006c47c4189822a124431985b90e2a1c8c0c485b7296244848148beb23b1062610d88591fde53240ba88d081970a7c15294a5022e4ec47184085854a0214065864903121d2c0098647047a24b40c786850d760e6c343941a831f021415292a91d62109c324874b0d8657b434a929d2a72242c269410d9dea018422c40cb810a109c324874b054a50449368699101a10b40238d34810b0a8432482a5010a20342f8824d054a1924042842728221a5c08686c900263aa40cd4085848e082c24a80cb064e109c32481890e960a9400980b30862013c33182951c76203406692a92aba49fc6a580852bda1c04290818e810b2b6c2d48084852b0a94009862a8417032c45e8e308197109c150864903121d2c152862f1a82482c06580cd2552013c02681951a9624dc2a1419b9a524c820c5c067052a5962079c73d1441030e15280cd0c96030c152880d09163dd405292490a3a15ec20284df12a9030e150841d054a066c323880d0316122c0c4820b01e6030c67081cb07fa10142b8837a81871094211841d0916062c325820b05960a940ca80130a864fb467580c312050fce985883285970a944068195080a15ecad485428417066c20e8647031612540c482cb0ae217141f98401013e33841054401ab5a0dee0c8836186de2bba165c41d054a108c406818b0916109420283fd0146027cacd819519c210020cdc48b083a10940c48c41254a0b2c04f80a3014a55a415083b109c233840cd42cb854a0334245841d084a31049528423254e062415286470c960a841d880f309be1384670851d0e5a25d40cdccc1217d062e2458425054a01340c58c4101960a9406692a5036a028427082a10761062e24a841d0312062c0da81af0376002c0c8819b014a13141a191f504174b6c469419b854a1bea0c5c2a52ca906261528189009a3a9c0c5848b0846109420382a50e9606241058013036a06bc206851d118a5494315804d0e9606d40cd84c503d21a140dd82a50c7e38ec1b095bf047a2e2c55e80091e9248041bd890483370a94739418b8c921d2c1528189031614747d7820b009a1b0ca0886852caa06d40dd93b9211638c42428e3b06c256fc26296770335062e00986970315082e009841d23e61fe426385710d86062e165820b1de90626324854503121fe49e485712ace4eaa0c4c5450c8e19243a582a50026151c29d818b0d8609fc0c4868707360334954941b2456588c83d418b8d76134a0c4c6492b4215143a58647054a2034165872d031219243a58545054a203416586c30d0e1474066907b25764aa4ad0818b0c8e004c0cd814507f2506a2a3c5450c924ba434c823d28211516324874b09161514952823d128915162a29569032a1d2c323841d092a122c2128649054a004c6208f711ab21aec342868728360e6c2a14545aad21d2c323841d084a192415280130ae215ec34b83f30b8256d42a292a9073648ac0a24545832a0a844ba8543ab36100229ec6470e5914eea08914b188114763028f7489df3b0c88142cb8e361a646b041438596050c20382a50c9213bc22b91e5047e091c21386c92c2e22d426094bb14e6229a277c6490596050c3a58407054a0cf427786c32ace1a5c2018015003e1472277c64905960a9419e840702861d2c29d85a9002646f415084272846093456d8685098e13bc6d78f1329fa0d6437481c52a2a14e229dc9250cba18bc5fb4457a3a240ec2088f32859719240a1840711924c348a582472821050e20392790c92050c16588c9047e091c9198b81201a105480b42cb828619242039279054a55a4406942f0cd238c424282cb037633841fec4e109950b2e32482a5080e2034a1786691c6211f496d912082871924152814307fa115c06680a50146027c152833d080e49e489093c9059614ec7a442cb9d620b2c670453b88363de222bc2a1080e19241528143067a3c4c1fe927908ae47d4aef8b7688af005c152833d0542192427084c312ee08340e284570a3f15cc1ee4457a6ba2ae42c3824c87fb0a84152814308ae0cf43248f1329260ff428d82a1080e1924152814308ae0cf478983fd0a3e005493c87130d4a137cb55842c8a733c7413c8f268a3f101c1528143067a115c28ec3dd0c9215ccad48f1289df3cc420d904888af) (ReplayFast.packedGroup 6 0x1516756857b0afe0ae422a81e3131d150e17984470331040e02e841111664d0a064c72d06aa24ba04fc103013e032229dc2ed05de1ed228ec0af1f523842248c213263111fe016824c88f31874080445985d239ba21cc4c11e7d10060ed83f7854e090421c43b1a54a137c1d843c99e061ea4599436184e23d9a1a5c1e3159504361a583611f920d84125842b00964f2436486b120120454086940286c310ac1b083c9279213321e4c36100b60d2c80a901308f2511c0cc436180b60d2c26081990ad20bcc08a824b00960d8480b8e3b22790d863cd88670d5a19d437790151c7644ea1a5c27b06960d8421584c1033202cc12590e91a421bbc0bb86c90d6232cc988912086c311ac874434ba88e1332198d0e508c63f2218ac6ad1ef106660cc8f87009643b408a834b1c760c520ccd0ed00b605b40cc919306620bc48bd8a5b033e106c516919523e60712198c331232a47cc1a5c27b20310cc602d816d1c2e043c2668c03062b09c489f419980b6101c214841d232a462c02c816d21da385c9a18199021e1d94178920f0c4e02648c88c030a1a0f6c8b695c6855f104424f422b9cd65a0202dc05b1f6609ec829405b80b608ac217823f066108ae1e4908300b6101c843846520a60444115834b04e241bc20083608457016c06190850792420c84384650c9242242d8863f0b36101ca02405b80b642241e4905304f2420418a824b1e79016e84383c9210610541fb86a90d661aac22c85cf0c8218fc30990530792420c84384650b360f3c08887eb23de0ef46d3821104f209c442f884f210241bc0ac90750caa0abc1bf87b908024194add822b00b60a2222cc465082a04440668c6120f61116247912087ef0f24843908307ee0214232859b082a0f3c3f6885d0222414c4ac906504e241bc200c28f054d0fde1e49083210e119420a8c628793013c82981111c7653e2052c0a506f7013c90e4361a0a637443f591ef21123cf4832951712a637821a5cf3d079a0c5413c9080860f1af41834331884a42142159083080e41948449053088a055a18ac331062a105c8414315a10609ec7d9844506290cc632494f90b4a420c01c824120ca105c6a1827b0fd63ecc90791ef01462604b16881f00d20d8484286592a0a488218ad0532106354c138906f05e21d740acc351117e028ca2f8583087a0b2477e8d0f003205644b2880483270e848368e9b019a40940c980730542091c11f900b1fc23f2c35a89590b2e218c3cf855706be0d2c1bd83150e6e2d5419889ec86f72ea46458329084e2fb21a5d02520161ad46118b8d084e1b2416791df20010c5639b831513522b5c198c0d7143d0c5629b8b431bb1064e066906d07423a6c79390250c7e064c8138cd10d5a406c2ee88631f961e7c01b819b286e0d7c0f590008327033483683a11d363c9c812863f032640742d883150b22176218ac05910b62184907876b01320c548104193819a41b41d08e9b1e4e18fc15083310b220d2c17e8f0d1fc208f4974900b24ce1ad40c9434b97d60d0c80543319e4e18fc35484270bba508c4308fe10ed61fcc02b934306be131c448901a862b4d0c1af84c50986409c668901a860f1ae430280ea807f00fc01c80451e3908de0d08176846b02fc70a4219867230ea082cbe506562a42071c7430e6a5772062cee32235022e04586850e8a0c9c94e86c681172e04193931101161984062836d072e299445194cb017e038c1508a4326561dcc3f1937f06960fb2071c0c506da4c44193808b14ca2e041cb88a301c6578c153929d1d1e0c7c0ec81e91a1e160c97996c7250622fcb54902a81c70a9c74a95e326220a6418f831d0e4607a49c6928326460cc2062c08b17020c9c07182a706e64d2c68480c481c7004c3a386ff0e024d2c36d83f72ca608dc18f40c59d1e5b1c0ec81e923ba244cad6408b8116081c5c0832726222994451829f14860c541b6839701c6482411a837b0432089411f823704820c1c93f80c5037e041426183c9091a0f6420088db10a60cc2200d2090e6210cc978880a87934614aef94b50ce10416988810524f10dee1938b8124124c445328207063e0c7438981e102224c440df8dd506630fb43499312846b08d43954315860a4d2c68440e3843a081c1cb802124464a746849615018a06fc0c18e0f01c613242ba81ef07ba0c5408a8318818b2dec0ac95aa81172e041939311002a03140a583051ca2022c198802124461332198d20900a60f6c93c4307840e086418d927f16f607bc0c180e2860b081c9a689472b5631540e242ad9782543c890417982f2094415642cba48a23ea0e8c49511a505de51a817703a213ec58b41d182ee28d40e88503160907460bb81d11636140451a42959c7a09f485841d1892a2bdc14a8bc902ee1cf451a833b07761f9440a89ab09122c5406c84d511e223d458e81d10c464baca228a95144217ec2e785d107be4f9c04b8d690ff647e4575880710a21b541984295892e2c6c51a850102ef2c7c0bb8a3509fe2c1414a837b16390ac6a0f926c852b0a5458a817709160ac214acb1f0e9605dc3248295064e251458b84f514690ac658284ff14690a5615289ab01b205dc57b8743257a239451087e50166205414a8b050822100214acaf702ee4af43ee87af0c922c7c0bb8a3509ea2c5c34c827f052905de58f8b1b02ee)))) (q (q (ReplayFast.packedGroup 6 0x40221d5d59d12590e9e05d82cd849640948058fcb0b2e0e9c26384c106be0b34810816f1a010e9e812900b0d6a409c3648d8a832f065c6cf438d86be454c17382d121a50daea80836184f24e42164c0650a11069e0228a56832f1fd43b68282831b4cec448418b838a3d0c0bb4139ad8a493208fc025130e0b2205ac9a502ed02c6b0b8430815b030c21840a9836206dc0f74001a762062c20e8425000202a405684c5212e04e2056d1f50686122405b8495092e06348fa855d0e5e0274054800103161074335846109aa45fc056811f02ee065c24e80b51856223461940ad831602a42448495092e47d40d3855d0e2613ac0f4809d03c20fd47878425002634cc0568ec9016102b6b188913217d02a605b846109123024227409d88f2225a000c18b08c2122409b8001015a02a40f784e1034d00060c58425083a0e9c000809d02da05bc7c0409d80020e9c0c5841d07ea1224787959b08c2154c26a84070a0e20bc3cf838d0aae39fa000c36b074e062c212841d04b206341fa84891e1e566c24b8013016e154c26a840706861a948fa8db1157a39fc00082db075605b44838e7b07aa4ef46ae8c030fd60d14b2c83611ec61eac140809c8757141c417882b0efe1db43f883d5120e0e849a181951df50006111885f0f3a241c3be876b02da00021d3c18b084a04dc09c437995062aac4ca8e0915450dae0c58425026e1074815813886cf05b40cb425f808a5a6a12cc04300823b1a0c6c18d06da02dc8fa84c504b207040c38b8a84b302dc1ca418d8316109424b8013083a0fd405b825f25761c440c68185226a09620c6c36d03860704026870f014606345c5425f86da02dc12f84c523be1574389871109d607841b3837884bf062c212841d04b3118424483fd027102d605a8cb1192a3b64503418b9e7e4f1424b8d69260e510424a80b708c2122426084c509c615749d8871125720ff40a7945500e60f5c0bb8d272b5a011c71d9538827302dc24481392b6208249dc92bb074e125c38987111b62069c260865d257210c41ef84e104b2062c4518733047a359c98180d31dd242641b680b3218e2884502959f14421f9450189fb102a233a0c5d209246642640c58e5484b3228c1a18431049a508c8ad9539217d069ea338f3e8273125405b8733123e05dc3358461091204e424b93b10d32076427684eb07be0fd478784a928b60c9c0cb95af0756069c3f290d9186630ac71f8b8e834f188c0bb8789102a11ec54a81cf2ca24dbc4e44139816e247c0bb866b08c2228c0cb813907420d7a0cbca83155e1b5c55341398e66135409d849d171e02d45db40b7a622125c066931d03b24a6412c8139092a1a1412f84390912125c0d38197262205dc1eb80730862132c25c80132ca6076c1b58241016e00bc07493f887af228c1eb813b15062ab44ca84ab154510e612c825f09964c740ec92990272125c009868901a2379c010965303ae1d2498884df0e5a181c47e419784b2097c98e81d9253204e424b80130d1203446f380210d0a1184244819707fb2e041a1838da21a492c8bf425fa63a076494c82590272107421c4259a63a076494c8497002612549888461091239b444e845104b2097c34484c52ca6034479f84eb084a3c3c391860f0d0a0d0c764425fa63a076494c849700261d242448dfd253a0f642768f0f0b550966988889d263a076494c849700261d242448d6923ea5ab478784c50b5637f20d3d31d03b24a6424b801302721a1434480d11bce00840a78197a4121a94b57414f97020d0c02d4139892e004c3a483fd09a502d619d82590fbe21dc3f287db0f1207cc26a86ed071a02d40bd852f0a2a1bcc0d392e71c5212a4335866d026e04e421980b3099e12c440e88071b5a053c24b850312e1053e23787dd0faa1f9400984a1083a0f641ed84e918ee56246b9814f049e098412f819725122d1205ac38d067609643f1886b0fca20543ba873d03e6118426a8ca30a0631742448c8f0c46125c32289ff0b9e382491392d3152a02d49f29205088512760ca8c311966579c6ec87e50fbe1e243ed8877194a1b4c29781a70a2a1bcc36881390c9e484c6bf42c58af615cc756426d8c920b14136874d0852169c12483dd0036179447c85830a92090424e45498852169c1ee801b01965a0a24ec429058a09b43a685e5093a59fc162826d0e9a10a42d383dd049248a4159801b11f2160c00c93b1099a075c96584be893b10a416285e504da1d344a094ab0aa259fa183cabf09e22b32136c429094e0a7c16285e50852129c0658e310492169c1ee801b002a47cc24e84032ba20c1c1ee801b04da0f7400a84032ba2236c91485610abd12761628429094e09242d3922923e6127425385e5019615841d0855f128215222b0cced03891546b2193f88a8b1cf439b8ce88a233eac60b42c58a8a10a42d38ead0b7a50e428883dd002e48a48f985511b1a10a42d391f30a220b141ee801724520a7c08382670f3243022a8c4a72ba60a7c22a88db2c0e15442afc3a1218115463808399277612d493c45458852169c75685bd0b7615b41ee801709821a2c27392790a223ab4a569665263a128422a81db131d0b169fc85a723e610a491483dd002e129c250854504923ab42de85bb28721444162920708aa48ac9dd874909820e842a4c2f11cad151e51b891b1465) (q (ReplayFast.packedGroup 6 0x21e08988d50e96021c17cc68512f21be2043c8d5022600a45548a83257a1f9442480870c562a943a588150fc21f2432483fd272a11c425d82f90d9257b4b04884103224ff49768a7107b60f642199295275a122c1128aa316664cfc52442f991aa044c315874b00522aa454192bd0fca1dd43f087c90f8a0a944ca868709162a8c04293af0cd6235417c871b0d76498c976860d1fdd0be65578a8314ba0e1c9158a7d073652448ee81c504f629c409b82f887fb1f944248a8300522aa43a182a5132a08042ac408782262a0c0148aa90e861924152899504022354ad283e1010e15621f0c6992b4a1d2c4bc89850d0646f4396408791aa11c434384b52a3e021a089c0291552192454182a5132a23541f083fd257a22543f28113102a559c34c868704fe021c9ca8471096a4e5cb3b8e3307be10cc6838aa287fb0f840148aa90c920c9c7c2811287c34484014c3fd054a265406c8a8300522ab439e93932b6205da014c2a5132a123c55180d9010a125454980290c922a0c1008a5d07c210341508aaf279e1f943ee88150f5e597c18d8413049e3fea206c2a5132a08049888177070a23ac3f2877515e50f8606c8201244e57343b98aaf0fc64c441d9838502ed00a624a8649091e2a4c193945b154a2a0c1508aa307c22924b2f840d102e01cc3dc8029188110361528995091e20d42068aa2810f11c4043939487fb123c551436781b2186c9c98aaf262205da156c995155a0d9c06c8aa309120ab21b3c9950c7e2ab439e8a210176186c0bb8aaf26220ab425143098c4a2a0c556836705fa0c244768a5c86cf035c5418aad0e7a225c9be827514410c2631280d70e7a1ad42e7849b276e28843ee80330f5e222402b8d9b26e508ee0b6805a83bb186c555419d81620a940ce864905420774469965d224235a424583db112e08ec6558aa9140232445b18bf30e7a2394314868f02a601cc38f830884774af43ee87af04763fbc127831b0a022814649883316c90c6e4ca8a4910662a8a11dd2bd0fca1dd43a180b31c7608ec85f850106da265470a8a48847728146f88b6483bb0a943a7903f03b908ce7fd840f1a2507760ee80b111450776119874f0c920a841528fef27321254323872d06ce099c00b801f1c6a0f7412685710b5208ec18d81dd041212c21b3cfef04661924150863f12561254a5a835727321d3c323872d11b6154c0ce857b0ae6160ca2e83dd2452214c1268f25002a006402d82b9047605dc35284bf1a42361413d833d8fb2403a119c0b1114630420cec19d01621074222953e833b1924152833d049902c61368367085602c4364867f009e02140888e3b00261b242d4959d075e0a9c96682331a521632058c26d06ce02c46e584970912125421586c9098e10742608553277205dc271805b034210fc1b6819d24b20de2058c0b1054a09b43648901098e15840bb891f07420ff472b40b184da0d9c20e842b0162240436484c724da004c2b484790ad654d43a18737195915a613683670d92131c21589010ad258e22b5c1ff049a0894271953507761f843e48569154a4eb45384569928609ec92c455f9e423fbc0b58dc686cf09b436485a9098e13049e493ff07ba005c00d855f0d921a14335926d0ad21c4c1b384e323ea589a1b3c05b2c4e553c436897f04ae05dc48f83671f0515a636586992c4d157e36484c727924ee46e5817709c63b4c0d04557982a36d229cc53904f618522a8c02501462cca2a4c0d71be24bf42a3c76f0e0a4b92297d46f15a60cdc535432d85ce0b841964509808e1f3c74983f488831654220428b81ae08043a094771b761f742e687af0f8609320c0c6250ede1dd43d7886f0516191411281808a0f442ca378a67066e2b3a272d1e125ba2e1a271cd390b7e18c2255ca3f066a2c0211cc5710af608e4b1f444b85a63f1a092d165028900fe34b85e10c59003620f800c807b00fc4418f5100663f32018c03d09120454255803127724ce201ec115048e12ac225812502524794215842f24da052448096d10079112e08a8247095600c4271801326aa05346b78091005e109421786c927e617a424384c50cfe112cac696bf15bd138e018811500264d5412384ab029a092c11f926d0d92567426286870cfe34fc2718425011e121c1d5844b259d138e364867f0d0e5674048806505920eac267d295218100f6267902f007a4402267c045208512ae224849d239e10ac2558449093a00c4267824b239d133ea7286c8897324f43198637264112c62be83a08957091c8e7449dabde3f3401d905682f31ebc3ea817888f318ac48e443984f23d7c7bd84790222242c21c447982b23db416d963100b510e621c81df1ef910e67be84651f051066396926d12821b1a1d3c69b24b5042600f80150212042c777890c859b106401c859b0f4e47bc3f9885b07a6187415d40878dc23512031c56d2571012e123804a80c311ac0bb404b8496012c02fd4470d91012e2158439009611e426384c304961abc4a3801f00c20194031805f010e35cc1d38faf05990e9e15191d324f24aec1048713122e3a32166c947009611e42618065003e35cc043824b08f2131c35782cd0a8e329c1d384e488f3092c025842b07ba16a41eb4439822a43fa1fec35f2aa20b9c8bb43f5928e4a4c05181af036a3a040178365052201da1ebc6af0d92) (ReplayFast.packedGroup 6 0x2b9c37b9311092e179c2ae83990b6a004c371430386062aca1fbc65d25710a2e954880d02c639ca11dd25128d5086e0ba85388343169c537418b98ea30242c04155838a00ac0c5817702ea0682065c6490d7a032c00982490d7217942db81550bea4fe41fb930503b6491a075c2490475032e075824b04920554065818f2c62072679081751fdd05562f286b90d7a092410d8cfd0b6d032e07585e5049617d41248111019625042af40eb81d605542e6829f05161a140e4861b152107263428205039210041c18a6a85172a343428ad103930e2c98985310055055607585f50aa612949fc85e50d721af412493050c761062075c5f501d616e456488e306da179412586b9049216945458155053e032c528881f0d9e0ac40e48a7e82ab2b2454588e3133a0a2c52881550b7d16e69dc8ed288032b446dd8a5481d716e42e58cfd01d603d420093b08b97251c12485e50d721af42db40eb8b9609244a385e5048217d435c86bd0b4a173c7b980eb01961c922e7c5cb048217d435e85cf29561c922e7ccfd049216946d095c103c24cbc3c145cb8492179435c86bd217e3044b1784188b7f186c56645b995921ae4124861b01ca2b3211dc23b087116d600993f907320a4c12e80ea8b4f1a3c11341558cfa05544844227a5be089c9e844bda45e12f4aec459f84f23d42181ca3b14fe2b341818a508b335794afe961f288a1656244961c8b0f42ac1af4581ac7e2e022b5c6230ad5096612c9056846f443411b4575a572302497a456da696222a2b5c7390c8910e67a684391e49153e0548700873b1cd42988968860f0dbc1ce41e78a9e0c1c0f38d2c8ad34b8c9768398883f039c996435b8b662dd20bec3a1041205f20e9c16d1e8507362d3841f1db506fe342835b0d0a004c2f585e51c0502be34286492bda486a053c0a7015e121a0d6ce9b039a06b40e9889515e905f60be81be8a37129c845851a858f042c163428380b63cdc141904c8acf11940154551838e488c91995e08a8b1044308849e8a6b039c949452b8c6a508431c9320822714d408944bf83ee14a442543638c160d8a164d0cf04f63ff2048c0910592129225bcfc51ed112b6054889c893b0a949ef409d854a0272156d2b12d6d077629b923e83471a649358d44816b02d40d181dc84d31d7413482e9055911c6b1b8ace86cb028c6b1421d9af238420e8c93508e1039e11e81110376251c0d781b5009a039c9dc855d2b621c54153843b0939039e08881bb035e06d407382a7095a4a1a073c1bb035e06d4150864b0c8e4d3407381d1014656a41b2857b0ae60872073c04d010a0444aae848b01ce121c739927909c25aaa0e8c11103a2130c2628f7083a301340428343022255740dd80b3064e59dcb5591f503a222941f68bbd25b648041c184c7250a14aa24ec343225a127210ecc15043912b6026955d01460fd4148962d00163ad224ed29f03dd126e721834288f3128ca8784a688e33e64798444388be110a225c0c30be5112667d827104f63fe21c8c36d271e0e42222cae700c50e4e1c986d2887f00e446043bf84260efa0afc1d902bd10f64a3867285d71604175443b802e1542206c449093908e62c0823887fb1d042a241838412060a1dbc0a708790dfe0108c7486f3011425641f383e61c621b3c1fd076d0b4e0eb8ac683c7078c169435dad12129a1a6c1b9127d087610e84b686371654a024309aa2645020d2c52d0349057e0f4815e85f3523481142eb8ae25a12169c1d706b90b4610d8d58855b0b4c175905084d31ed408782d10eb9083e3d1845908963f620eec0bb1391068e06080b48227083c9b681cf0ace2112067c29304d21b6c39640b18e6a535a043c0b1224100ae0158aaf00520772015c02b26221d24067857c80572aa40158a93019e13f455696270e8a0acc1249526805700ac24b8a83005200ac98881770712265405d848906f100ae04380cf00522aac5418741155207fc015899505f205dc1c48de5272602ec3f281cf1196234c3c48aa7034612d421d402b9552021c067802915562a0c3a0811302ee37943f2884911a653740158aa6819f19ac0148aab15061d0452e8383019e4c440bb92e10fc21f8c43f886b0d0a2ab445182ad1526174ca9486b6855b2a0c0148aab0e82125c4ca848906ce2a8a067c68514ba228c067834315522a0c55684f3154a1a940b08029155613f4549838326fe1f9440a8d69246a0f7cb2f829f0559033e5548aad005213f45498a8314ba13cc552838326fe1f743ea80cf02260a9c14c8e950f2a29c453e92d726c22a9a067caa9155a13f45418a5d11460e0c0148aab0612437c85f8c110c2e028c066810b0872033c07a888522e50c260bb8a8314ba2ab42798aa507064dfc3f2884900522aac3a0839929ba466c55342f9950600a4988808b132a2aac0438aad0e72101c97b87dd11a60c243ea92d714922a9c380836d072e297453e9361069a1c9c538411395064c44554808b00522aac0438aad0e720e9410292bd09e61f943f38aa51092205496b8aa7091a2a8c311897324ba1aac14f837f1492143c99f40878e8a235417c40298052228c21384e2805319240148aa90226021c4698a83257a1f743d787e5102a1dd43a182a5132a23542458aa3275e239405980730542292418d965f267e093c1ef843308624c1c1ed83d90ffd))) (q (ReplayFast.packedGroup 6 0xd7c04382572776040c0b1c16d0a71040e9ca8302810f46a48d08f8f0206449a00ec4c70389006e08884c70ac100661368087066e0e149e484c10b52131c34283dd002a006400d8561058638c425c86bf15b61a1435d81e703c2058cac68e33003a11f416885230dce095c183920082c70d040b141e7864e553c1619627116a079c19c95c4870b190c043433985860a9430c8915158a320219bc087022a00b419b84c123ea0b0c93c43378686021e19b82c3010d0cde136833712020b0c30e849c866f09b408a829f29d209341618337098e014426192290d9215c4aef9279296221ea19bc26d022a044414f94e9049a0b0c718846f01ea473c19c83371632574439184b90c6e146219cc2a504da0454088829f049a0b0c71884830b42577c97484df098212d436487510dd6157c92743378ce2344c7908dd31ff50c16088910c85c74764162c75f1fdd0b0e63f96ca852f3f6c8a6410b82161422145c12728c60d440db83b7174a0b0a141cbc314d508ee010943c844f016c015816d1e49086619b8ab48343304435a836a833f086452f418b95fe04ec5cb4173990e140454e4155aa361384af44141852622aa065c33506562ba2038d49f052e0ce4255406982360f2a031c0cb0c9201c42008069260e4ae4031934b09cd018e031840100e2032c2148249048248cc5c0824b0872131425a814f02da00ac8bf8e11217d01c6065858100c605040758429080216940658649048209242e6807102aa5ae40b996552d4a2e048864173acaa29b4298415598ea4d1c734407180e2062c2ad80630852132c32e8489028203ac200824b019609246058173028a2f4c781902b02a905ce065840112ce0fda038c0cb0c9201a4125818b03b6169412081d900e2018c21484cb028210044a382491cba5ae42bd942b02e6014c25e418b80c610a42d280cb263a522a0b9c0eb0199050603184290802050410481731dd2563c5e741738b4a032c324824100d2092c20081410412418403193110852251c12485cd035e15d40c5917f0949050607580630802251c065864900d2128c1539305240e183470884bb096503ae07580630802092c065864900d209042e6829f022e044424b8141157605cc182801517b105ce526862507da52a46dd88e905c22ef20a0c1110802032c12082492466027460840eb828213142d280cb0c9203ac200894700d231dc273934b181103ae0658063028203ac2e682490c92092c2148173265a067c46984a5092e12240ba961d2c3e579496195fc833f397c0ba910c81d705cc0a08063080e100412580cb0c9201a42d28241049217340cf81a1044e03ac0a5811717b1089e0d080630852101c065864900d2090412484d5044e438485790e3119a3f22113c249019609049198b80834317342d2824901961924120806904961004031814102e6067c203811101d613549198b8100c610a4203824b019619240348241049210e487090af21c643a401c92212432295a075c661114a0fb455d946f215e438c474944501d5067e9888497083231d40cf96b90515067e104814b17b105ce2008063085205040b9819f03420134aae8e7f0055068620089470196169412082491822022c0c5419f822e0444246802b2c66393a0b9c0630bce10a420089470b4a05cc0cf8111270a00ac2c184cf1c9d067e20089470b4a018c2f3817301a2379c0d0417380c610a420384010496032c3248069219605cc0cf41a1a7f205040318429080e10044a3824b01961924034824104924e1407492ff098a4d2c27390c507da2ef41c281731821067e0a080cb00c610a4125864900d2090412484c50872438485790e321ce00e42a241418492092c0a0843900b600d40b680630852101c065864900d2090487090b30b364de41ea414180c610a420384010496032c3248069048209240b981411ea2415c85982e30ef2067c88041419286050479b82e30b36152c0cf8f548283097c0a087f51a85050612f89430efe1db4a07828305c6582c0a04173a1de43c47a780390b3608ec1ea40eb8c4a3bca031c0cb01d62e040d080cb0c921694120824900c503ae0d08173019619242d28241049203ac031cda103b24c74031417381961924988806281d703ac124824b0872032c324840100d219ac2e691df098e3dfc2228173044e321c61188e90c4618946368b5b240e1ecc98242278492092c21c81730196192403484c71efe0b1420089470b4a19ac2e684fb044e306c2628c76844f089c2d3870b11d22fa2075c249049610e4065864900d219ac2e680eb088a3dfc20891f317ad11165408a9f14de53dc2d341a18196169475685bb058a10044a3824b0c9201a4124866b0b9a22dca58927929e231dc26284c12b5a52a422280eb1efe068454f4445a9622e02200c4450492032c1208599246616d404e85b70b6a12342008649019617342dc802b2cba430c2808bd08b7309242da8111085244322dbc5b50222092406582410b3248cc21484010cd61734289910d0a2607fcb2e8cab0b4e2fca2dac6490802128c2d280cb0b3201a498382a7240e4c142f392948b33100406585818c921d62200c0cb0b4a0dfc3248069048209242e68401098a58c4b5c8f3f170211142148531a21a1292222c64901961112252c4970b3110661048000880309b406585a52916032c2d2837f0c92) (q (ReplayFast.packedGroup 6 0x2d46e241e180be02d40728dc480bf1924018c05f016a0214718823f006207840ff8fee83c302d404282a1084e3e14b1388db14ea476205ac495091e0a9405a826d28ba15cc90b85a90d92480c71a95a91fde08cc8c240b58e9e4aec13082270c920a8411f8207054a125490181e1091e38d4ad482630af615cc712930d21fa09dc14f835108b202d214fc1e1054a1254901930d053e09de13b90a0853f0a949868a2f06fe5ae2130c2270c920a8410382a5092a480c247874f084e1b2c7c286c92296098498690fd04ee3b4c8504227892a089c0f04261841238d46a391e528fe31f448b420783c212541038227a30a109c5bc4207892a0a949018ff3082a3fea0ffcff31ff6110414b41e1892a123c3a782a500e61924150920303c245f403288c718224e647f741e1854a0b148ec89ed18b2305c5aa8fef106a093c1f941cf82164a4c073824c838716a41bf419b8a064f720c7c01913e9062e54084fb1835059e1c5825482bf30649988df6825702f4038411781ae03645ab4115999a4d92088c5970bad041e4eb89eb065e2682075cab9254903961c6816700b60bb416b90d080ef150c02d402d967e291409d8ad4804f0c34aff401b83162a2a00cc2c301ca041c075801917620a9403b81ff11021f743d78027022a00b4015801b0e0204440bb813b00b658c47f7824f2242123414f905a8223041c07582c300322ec4152807703fe039444087dd0faa009c08a802d00360e5c0888c0d1fde093c94183772add00661528107058601dc07581ff01ca22043ee87af004e0454016802b003600642809469091a134c3808c932c623fbc1279459044d0396013801b022a4a7401680e4820f009c00d808b020e1d142be40eb804e006408a8111005a4432013c01b0d0a009c07582a5058601dc08381ff11021f8c43587dd0faa1f9440a8117091a006c00c811511a653bc1c1812b195632442b585cd08620f7c948829f16c504ae344802b0a02324c4ae89730c461734218865107be594c068929108ea11ec5b28433039e4834307824f04ba531c6078e4306920aac5fa40eb85860a948614027820e01dc152861d004e225407585331672140451e4027854a041c00d801905862b2467184fb199e0444013910c81d7041c0cd8117091a006c00c8115040e492408880eb038644349c386f702560d0a083c07700360b0c0458a651aea01c408387a4822f0b0c0f04107871201c2081c8db1fdd01de15282c300ee313430e8c2c80ef01dc0158077054a1874546407780ee0a945cc861d171d01de03b810300361d14342857c80ef006c0818107040e045c03b801902be1a1400c84c882bf1a1433b874511fe05842a784d2822f040c9df801a80ef01dc081c2a50a02314c065c61d186101de00d811500ee1a14016407780364efc03b82a501160cac0658a7717ba0e3c39f407780361a143a282b30222045c7f78d7b22d1006e08180770036493c19a8bb700ee006c1618dbf249e0e2c03b833528de057c193801b262613fc27a8d3b0bea2ebc0d18bac82bf0b0c03b801b1b7e040c161801b00ee0e54989802b066a2b8a03bc077072a0e84161815f00360a94015817702760d7c05582610586095c73683a1031e0a7c5cd4261a52e2dbc61640778222158400d82c300ee0c649e0839b2776131425a95c32bea234c32195ce80ef04442b0814b020e045c03b801b005600641618115054a32c46568c3312be140427f84f51966319464f848d0d32325498d8973003e06142e689510e1219441818161073652ec990826128e10c6616182a506322dbc05543198586006c152861b24d1089e14f8b6482bf006c161802b1762089c57180230a020a8c27a815f1759089eb228b8f07162eda00dc2a51cae006c0818335249d006e113801b0d52006408a80f5022200b4075829f047a59ac14b8ff31ff60e8c790430784b6358a0afc69926ea12d40af93bb0735006e161801a860b140452c422780320c120f0c49d0c3a44820cdc01920b1053e9718c4882070a94055409d9faa11a488040278c860d0c013823d2605006618382c30032006e152924f2dae16b200cc019083a040c00d929d09da0784b568115005a0a7c08b826d08fe24842b884e7022253a4183848d080e0f6c95184c3283a053c04e822703320cc40cd8f788207040c183c01b04da0c0e32186c883cf598c9d4867a83a72d8482d945909ea3232043c4631f4501fe3278e18803b00ac09d81768037006c08b81070222131c00c841d00fe1a14693808b003a37b41ed8087053e2eac7f74087822e041c0f782c3022a4b542c5927e803b01fc088801c80ff006c00c841d04da0b0c08a807f06da10f49a5945507da0e0c5de407f858601fc04381150032131c088817703a60c0c76988a303ce016a181c17702763b4ca7582a283a7074c1af40878036045400c84c7022201fc043816382c60d7a03fc3030032006c9a5802b083a09b41618115054a10f4a2a807e86070064015801b010f021c34281e7883a0d0c6b48102810f006c37a86f70586006420e826d022a0a9414f831929d2171c1cc890107b613049dd80871ad201fa043c1170222006420e848d1242507408183572b11006e00d83a10036131c08a8087072a12dc9274087898e006408884c10586006c20e848d022a0a7c11e808682070b0c3b34087872a) (ReplayFast.packedGroup 6 0x15a2035c0af00d6276411783c507062e12035c031230a192431f806500d642fc123823d1e9242b42c8815c80d70a943248065027e25d4035859101a656cc07740d3849e0a9401880af230a057c3ee87af0fca1dd43248065016618fc10080d301ae03e40ae828481a725d40598031015e46140698117091e2d645aa88952b661ca2069c0af00622d6c39e9185144101ae09f824f054a00c4057918502be1f743d7864900ca02cc31f805f21be09347bd8597006e089406e89b716b62d0439e8a212876236c4ba82a501a6045c035848f090e039428d831728450376142828701ae03742d78e3882bf567c1d9820113ed04fe86088db027e08bc0af817104f619240328597006218fc123823d1e4e05747f0415f845e00c48c29628827f00c48c2815f29fa56cc4ec962911b6093c4ec813f02e31924032863f02e1057e46d8031230a192431f83c513b20194b14815f02e300347278247047a00f487795932161057e4ec824f027f09ec09f415da84a3c3209fc64900ca165c057863f048e08f47938fe1006e54742a48f18827b27dc4f985011325040e1008117144203f439e877316221f8ca7640af815e040c1508b47091e30640188c23184a305c09e8c1d102256c457a413d88c2062a081c03124ea307a077c9ed0c3e27e2057c03118462a04a7382a513be2a040fd82a1091e305c15293111fda30644ef8b4702be2b9460e876f12ce2a6c3d7802129f6239c5fe40318c9203bc09e8031064e02bc1528661035a276408189df183e309460b80d7026702fc1ce4103854a0ecc09987e50eea040a099c743054a04cc443823513f104ce3a58e310c7e252c0998c64820727ccb308c5e81df02bc32480ee8063124c3248685006203be15293b9032500c633f868708421d2c3248085054238c4018824d084e49b4216942316f203bc0818486827b0a8409e82a5054226dc5a3820111f60e2c3f2877516aa02fc12a8ae516b2123c5ab413d815e2d72099c38b18be526c29395f518ba549c0d184bb1a8a1a1c11e82eb0dc10466324805f049903d6031945a81b71e541cb82990e0101fe4b18019037e01fc77b8a9c818f0064253407f98c201fc6109475018e31ec06d8585161d036e630931112b501fe9dc8a9d1842036c03f8c8881b7252c88d92c91f41031e06d8c890dba446c0638a9d08c203d463940db818e118463980db153a01fc61040f589f6321a06dd3b9190e13ec54e40c79842031c06d838b1911036e063836d19021b7437e8172818f063c64080f5018e322406d8b0f0f4a318206dd2d7037e0be2063cc8104aa318203fcb0f03fa1cdc376968f23c21f9400c89f503ba3182030c063049900360258f4f01b643d40308411083604cc87880651f96073441186a9001a43cc87b846f1b5a2024031886700fe43ea030c119018e131c2d487f900c23f2a063c26d21f643dc37780db02321c0487a864f00ca5a342c98c8b10ea1b2442e8aa1018d036e06d84c306bd036e0258f4f026e05b426090fb21ee1c0437780db038a554452040dba3e6036a099c04b1e9e106c094d1f300c90466214841d21e201942c8804b1e9e046426384c32d1a0f1c87a4119a1ee01940258f4f06be00d40b6811921f6130487a811d09ae02643ec88010ffa1dfc3ad813f0a5212ba08cc0650b22012c7a7835f006a226486f866b0602137426690b10266434a06dd0fb00ca012c7a7835f07ae0c04063c23d2161018605990f7038a55440304067a5c62e6ca7e934480cb0194059836a80cb409400c8065233a013c71d870280cb1c0c87c806519be46b2026c36b064e0134381405582da0d7a026d0f902163e4401b8019252604440da81af00aa2a5c89490f90b3a45e40328223009a1e5c8b091ef0f760bfc114817105020d149f6404d86d6006408580a3009a3a0494981b5035e2a5c126406586d6028c87c8065009a107c8bc82cf05d245848d88e8103c6477c0ae89652526031c14c92ab00ce0e9c604406586d643e41af8a8f05ce0bcc0f191792362197c0328e2f12c901961739179047a44a417991b1121646748d68465034e1fac8f7881902320a048ed91a3281a469c0328f9100ae08b4114856505fa036c0e391aa823358bc051897504ce0a9c56d95b31811044602683f480cb091c1f19178807f00fc02f84070c7e192404480650d521d2c245941124da021415084272b3210acb4082e31f3e2bb49eb85d480cb00fc02f848b022202d415280730056597415080650a021d0c5028b69276d019665580651401044602f842b09160a941718ea922fd00fe05a82a501161984150823f007e228ca658b8114ca290c05f923301ae0e740f3403f8c92192c11f82a100be10ac245842501161b240428427007e138c08c8025297604a420681ff0ebe3eec727960502de0442094c4c50bd240ac10e84812181046604682a50026022493f8195011e046409e8129270504f6acd840d03fe1d7c7dd8e4f2c0a05bc09e41e1a1b6046e13d9006822309ec020863f1cb64f8c08d8fdd200e16cc35a811080cb2d9c21b405f816a0a9471a864900be0784024824326ce3ebc032927929622f7c274871b0986131490d8b81182245f46b781ac83c30a940f0845d00be08fc05a8207021a44348904207844e2e020f0c05f054a08fc8f280b503c2081c17894bb044f48cc93c420780be))))) (q (q (q (ReplayFast.packedGroup 6 0x284077823d167a013c1bd8f07087611a438a849c82ab02840779337167a06cc073818b08d203c44c0963d19c2120423e852102aa132a240cb3d0142062c234963d018e4c4412482470cd225c2050c0a1010a02b41248247167a039cad8844b006238c4334848519c2134c958951b099502863238b3d01ce06e41bd95b109024f240504481a66e12e4390871b2c7a192c056823d0492030c31683d9090112e6b1e86470c9602b499b85570e590ab600093b90559006600c967481b7006406d41078032041a0e7c019039d12de00c87248027004c29542df80260b7a259c0190a3506fe00c81be812300640484479803211e21f0c01307c1049600981248563004c15844af8032144209cc01902710d2e009834a879300641e444ab80324fe2187c019061d0a6600c8298894f004c27b44a5803237ca251c01317dd128600c969c8137006404d449d8032142a24bc01328ad124e00c95e2869b00641a6448d80324b3223fc01323fd11ee00c914688eb0064730446980325b12233c0190cc1119600c8b3a88bb006473944458026599a21fc01908cd10f60099134885b00644504429802658fa14dc0190535108600c96a886bb00641ae4419802654f2200c01320d50fde0098a6887eb0064b3443f38026594a1f1c01910190f760098dc087af0064af243cb80262f2a1dbc01911490ebe00c89c28747004c34f438d8032269a1c2c01911d50dde009932086af004c9844165803205921a4c013253d0ce6009927e828f00640a343378026178a198c01324c50cbe00c94ca864700644ea431b80262a6218cc01324590c56009920c81a3004c0684303802644b2106c01904190c0600c89c685ff00644e642eb80322632017c013005d0b8e00c89da85af00644ee42c580261632161c01913450ace00c89c0854f00644dc42a5803226d214fc01913790a1e00c8a1084ef0064507426180322832121c019132d08d600c89e2846700644d0422f80322892116c019142908a600c89fa844f006450042238032281210ec01913a5081e00c8a1283f300644c541e7803226fa0f1c0191339077e00c899883bb00644cf41cd803228a20e3c01913a106be00c8988835b00644d841a7803226ba0d1c0191321067e00c89e6833300644f44193803226b20c7c0191365062e00c84a082e700642514171803227820afc019144d057600c89ea827f0064503413d8032288a090c0191439044600c899a820700644f240138032004a07cc395008103d608f80ce81a7297c19a819e819b03d472540afa53611acae44045898e0432020c539008a3d3c066835f05e63e4c02093c9015e52cc01880d2819b006440681111e91011607c8041003203342539311008a25c207cc63f008201fc022cf49015e457400c8f4f121650347c48f8d08b6077a020c0af00ca3d3c2cb8019080e03e431f864b0c8e02b424580c3019a3e2c2d880410bb2218c3cf8e0502063e22020cf4f00823e4c17982e906be039c7bd40419e9e01040578065124a302434592410b523e347c4845b008a388a07cc40701a700640668195015e01947a7859701a603e404582991ef63dbc073893b06bd03e600c80cd1f1e065402080af00ca16b435a8f7b01ce0d7c08b8f8908ca02bc03286b51ef608f47ad85b301f20c6a08bc0190207242c7a440f988ca1fa430d802b0fe2140429f40d3808202bc0328f930e021ab42d6404181a60064020835f0a6a3d22020cf4f01a61aa405780650032010411e8f491eb6242c2d98f892966387430e8e4681a702147a480af0193006476440af8492032421484231e9e3dec06980ae81933d3c07c80c91f1103e60318f931e9e192407c83cd00320ba406981df08b6128423e8f8c81f309247bd40ef80320a9a069cf89075a534a03fc03100fd03268f9827b1e4d02be0318f92815b02b4ad986dd0ada48e436f87010e8e0dcc15280130c920a8446180af048e08f406485a9024213da064c6490c7e00247a490ad25b610fc38140af854a02b4066856d2b661b7c15088c3011642fa056c747054a19241508085015e3ac406692a9078a00fc9f6824d015a06741d7808b01921bd42d485c70d02510a064c747253a19dc0cc80c9062a09a415140ad815e192415280cd007e093498880d3243616ac46f80ad091600c404588ba815b02b471840d3815e192404282a5019a00fc1269311101a1d1c15083230dea5a042e3920924f2122c1a68e6b0fa502be05786f50e8e192415280cd048e4c4406980ef01ca19a401840ef8c9202b42e081b3037238c44c1807b08fa2c0a072c2470895034e15082a5019a0f149f6823d015e1bd43248013009e0ebc2d4923d0d020484a21836f2a5a1a8c69a40af8c921d1c15280130cee3ac4066823d262206e405781f90142030c1ec8fce814302843fc8e31099a15c4a8d8d40815f0a94324921b019a1b6498892a91d621b7400987470b5637f47e780c31c6237ac9ad406b848e00fa018c2a101a656c401882a5027a00c40358b5b16b21404523406b854a00c4057918500d60db40af87e50eea37c405f912081bb3f9c13d90b481a701ac1b68031015e461415283a1073241b43a380d31906141444a84b10042239cb4c947a81a702bc1d083990dbe0a948368031230a0db40af87e5102a123c08189f7136e26a44f689ef0e7a161499f89f10866) (ReplayFast.packedGroup 6 0x1be1508181080e31040ce864900de1d3c247953f256a1f3413d8279264e01941f18975061608ac1b2406f8302101c7188649054206040ce8669091e00ac2038c41033a06cc03785c908061214352816105fe06a40ea845d00f625d42c390bf02d63daa0eac36b27323fea0d4c20d167a07bc1b1947283030604620819d0c920a84325864715da06a47eb90311746354c03282cf05ce3fec6db9399200e049c17f83171a9506a61508181188206743248031091618fc13d8275219a0dac9cc82ff076205ea0c0c031033a112a0bdc4310cd201fa0b8cb3d007e192431f817100fe3de4052866882e3192459e803f086202947bc412d8c9202840328431014a3de40508b3d06f60614b1e80ad0c922ffc1b4871b0e221c7411e83d90889016632480592c7a2cf405080a501ce04b202cc649207601649a1823d0c96191c7df8fe9098e130c82385df11520bf46819006825b161c0b68f79005504367f7840d03fd0426a9f9495053902be126915b0872405c20d80ef0062122c05784310c8e192c60883b127321cb2057c24d22b603bc58c80af03390116022824b08710116022843921c21e447cf913704f2011c08580a3058e45cc02d8195007e06e408480ef005e0a440968cf72302455416d939e808b10e4215810d047e0114411930f28ba130c2b9845508a6017c9dd847a808b10e41258045047e04340b890eb21da43a485790e5042616cc24c92b682e310e408690730496011411f821104f6405c7ef9019202240542d984990986404a0a9c4632b7904c623580af098e208c260805b2a66461a089c41b010f021c798845f1e59021e2358086800b044c002961e822706a40898c1703da02aa089c005185213e40154005815605c40028113182e04c40df93d9084e0d040158733169230bca2d80d7049606043c94131986204c4089c005015647d4254811302ee05c423080b718561ef4619817b0a2a20dc3c5953a822702ac9dc80ab000a0584a308209022608c474a93031caa0d241a580a11dd1044e00280ab1ad20f7cad88c2f02e200ac0fd8b49095e12246138777252100160558113262230cc0028c17092a054a002c0ab02264ee40558113080e0014ad884ae8227075461780ab092a305c08981bf0589075631f8005022602ac05b81bf095d044e13f8177185605ec3de8171000a2d2406b8bdb017a247c1f3802a800b02ac089874d18620014098c2c1182d00165ed80ab02261d34618874918661cbc1508c2f050213542038489184e0754311868f075205c4368800507ca204c3e48a9526024e8401541138542044c0b8813102ee07cc1808ebf184d0c060558489182e06a4162cc310583140c015427f88c202aa0eac461185506a60df8c330542054e30d8c2e82634aec05541138ede044c0bb802b01561184615817b03e61dc43c2876f17b60ea40b8815307a203646138489182e140c61881bf18660e4c05e4113815611846158c2f17b60ea49dc9311005630c461987330d1e140c3688375182e188c2448c26815705c408980ab0916309c06c8c2d04061924b2d8c3105422d2431495071fee0de4ad28699186604c41238d5707be5152055c0ab2cb904c634c827f022630b409884d110da12d40ea86e52a3e0dda055cc2d2a0e1a6408985f504fe02aa089c0c702e206a40df8c33185a0b040898176858305c460b82c100f200aa160c1a900d60a846168c17010a14e47909399096613c434c8c288353575c6164133847a41a205ecb8f017a18745cc40cd858a0b0421440bd817a04cc5c8848b019904ce18081a902662e720d4c0bd08de38c40d485ef069e1a14afc921a835302f4182413381b22e3c05e8b97060229640fd8132819b0eac5c640bd860229640fd8495171a01e424786470c922e445c784f9244e2e4c3b7877110621e141d781bf2aca03345ce8adb2b622b7405e8b950a6e06a43748b82875f296424a8b8d0a060a8a1d5cb9709fe2962182c2a3060a2e5a19bc0bf07e9031634287450df20cdc06241578816055a1becf3924dd04be010812e86f317bc1f041898d7606221a6c231094505e61be817886170d3459e42ff8c9614f2156cba506160a72014c2ff080e068c23082ad15122a34ad8848f005228c454280bd01b211b41e68b3d11920cae123805e85ff0ab43248a8c855b187401542ab8412245a14cc3ab06ed097eb20925684b303041fa4121853e04849c482e2838f0ebc25b83350656071a116c259043b0de40cf82ff0706119c1d987e10f920f1417182ad03c60bfc14c868504be08bc27d822d2412087415592be855b0f14171819f05fe0e0c23383b30fba1f5490d86dd02424e2c15643798e8e15f41f881210dba0de21f8c7470afa067c0d38685045e1cf42c2822686f31bfc1cc80210542239a17ac00d21dd0ab6150829e819f033c131425f864e078c17f866b033e119c1c183b30fc21f14342822f068613ec11e822d26060aa414c82f50276069a12cc25902bd019e46d806684b3187c11341b38542508a0aac373094d049612f837904b103c616a907881432cf407880db2622055405080ef047a4cdc0d980e702e611a4a66963d117e0fc41f78573024903c659e80e70902134c240815504920f8c1238b3d03720ab41248155048e120421880a101de2cf407381b902e611a407883ef14a626049768bce8903)) (q (ReplayFast.packedGroup 6 0x21c3b7880f00ba0a9405f80d900f62d3c24a8031018a2d3421a8477081611b456a861f26222d4a062c2a100ba01ec5a784950062017c325864900ce044c789407b854201741528005010e1dcc42387710f0a1dbc407801b0aa638c403d80df08be341a03dc64905420a9405f820301b20e745a980ad1cb6101c007863f1bf2216c43091ef0ed6476c03d88db018a38f406e843508b62d347f1932301f1031611e82a111b602b415280bf25360314521407b854a02fc860829706da08fc11e8f211fde29e4045935f15a90176043876f101e1ebc002801b0c520384a7d8289258a37dc948933f049e089421981031c6201740cf846500f5017600d8225020638c40028649017e050c101839d00ba02b459e8c07189601ac12680a1282d0176203800f0c9218fc72d8df910c21fcc02e8e4f27ba3fca02ec05d001e16cc203863f0c92396c6fc885b241e0fac430876b08563c8415784f5251a22b40a7d1cf09863f4a0a1c14f1809040e0078649092a017c0188c4108263c4c0508f48810f0014150800f0c9218fc0438103017e036457280fb03f6050c72d8a4502a2104c03f849515150546039800f0c9218fc94880ed102e093c3dc8f131a264b1403f928d083a00f2076c62901da4a420a1c0870206001405f8ae50c962cf495d84668207192c0cf810302274aec59e4103892a00c402f82a1054a00143248f13049e450c21a8067020503b67f88288810f001400d85531c621624233807b8346140415082a5080e003c31f85dd10b6483c0cc807b10861ebc40792c5279a4a4203dc0b105be057200dc2a1010e1924247848b0062006c03d832b01da3c4c46d8113001d03b6056808518a213f462b40878036122c018848f01da0544043808519ce140c5664087891e01ec04380bf0916050c0184151810e122c01880ad00f6123c05f8142810f03b4043801b091e057c0d3808b043903b6245803101da13fc27e8151037e07720a8c01b046504b60568085039903b603d848b0062003c19580bf083603b208bc2791f9903b63a1820501f61dcc3f191e1082a0db42cf81170a71021e0ca8b3d00f6122c01886490542003c195841b1e26236c043407b8916123c018801b005613fc65681bf2749006e2458031091e0a8430f800508ce00ac99a87e50eea13fc11380ed16c5006659e849509160db41d083990dbe0a8490d86850042239c00c844906da122c24a83a105420e6436f921b0d0a0084473801902a22cf43af812d085640aa00cc78d00f6006429985250a0228e200cca65043a00645b380f3003630e462481a515f901ee002802b11460e14280807a825b04b41d0415182ee001494b822707ea32aca5e8b6701e504b632480d3086203e6150939905fe145c07c407b8fca1dd403d40f988561d1c150939905fe0b4c127849509160db410680e518820d0c35288d3054212541f68a4d076e02fc2a440e585362a5c204968081a7122c24a82a127320b4c25082ff039608340f740b59fba0b6c7d640979e6a09ec7ac4095995a089c165905a80df0e8407c405f848e02d202cc0d314be0864542403fa8c60d44045839a805f002c017403384f613ba007c033001e00fc072806e8067003c037803f018610ac096400f807e091c037848b00be1d7c007816b080e192431f959b007a0dacb1283d30fea1fbc3cf886500663f5c8208d530bf61884376943d03c250dc16d904b1f7e41241cf84c5208d00ce037840707a61fbc43287eb24220ef4002803f047a122c02f875f0c9218fc13d8f572176443c1098fd100ae025c2fd81531b5a1d5c3a9862102fe054404a400f807e05c4324805f06d6091c150939900663f5c7998059001e024cb1695a904c60d141cb835103c206a48258adb181106a6a1682dd1b25016601f8649048e00cc799823d1fd2015c7eb8037042201bc245805f0ebe41042fd83c11cb60a841b59399080e1074325864720760164705876503c247bc1df8753056e24ca019c649007e0a8402f836b2732091c11e806f09161d7c203827b0352443c85d80330782025c1098057083a192c32391091c160784034905f0e2e130c888406982da01a20eac3e9236d05c6037848b007e0c9c324849502d605dc02f824f05420d84a54800507661f943ee87750f5e01ec0c080bb26564ebc5af416b82d619247bc416b80de122c0b8406f8c920a840b58b3d00de3de446d805e83670d3c1ca407b844e2d8c1fa8df080df01bc03d41a99eae09ec799406f82d605dc00281f7167a0a8401f806f0c7e01fc1938649091e0e247fd83b3049e1f743d7802b030202ec03c8f3283030a9ca2c822882d701bc31f807f0c9256c4718807b1ef211f433480a5042e0fa4235818080f738c401f823d0c7e01fc32491212b8602146f5956705a2017a037c247007f18fc03d803f188201bc3248f7902d634540bd416b82d601bc32480a5042d05ae037846b0c9200fc03d863f00fe02cc0b583e9030310447d3416b8c9201bc7bc807b007e310468a863f00fe19248da412b82560cba03dc06f0c9205ac03d41718ebe017a0b5c06f018605c202fc6491ff500fe0378649007e2cf402f807b89163de43af8ffa80df1924037802b007e02d459e807300f605ac1fa94bd202d05ae0bb80050a021d0c4e5822280f701bc03d80310c9200fc59e95cf1da60daa03dc40700bd) (q (ReplayFast.packedGroup 6 0xbfca328922802b006c15084a1006601ec01880150c96003c03f9399291e0bfc49188c703b2137c34c801f04ce12b460484cc80ff106c29c407b8066006c15084950186107403d88db00fe310404a902b0b8a064416880c111a5025601982a1003601ec03f8c41064e236c12780c3083a00f424a8407002a01e401486470c96003c17f939929fa48ac0698095112a095c0c891dd038a2adc06240d38c7e02fc7278e591c7a0e0c15a40c587be01e4014801b0542020c04a802b16c213d406b80ed1919020e72782791cb101fe1d880eb068e0bfa03dc0c30066107401e840700360a84007863f21823c847f98cd1059201ec1938c410762508c95280eb05fe2dfc1aa93bc80f743041b686492b3600a403c8201001e18fc7f783b3047a1f9404182970eea02fc6f88f18806710941954015815a1924019841d00623c4c20e801b0542192ca4286df118e005400f851f04cd00ce056864900f600c401988c880f70a8400d807b00fe0ec4056803d080e020c9a580c5078a034a062c2a10036471c132856f076231040df83428107003c31f8ff32b260a5a03fc0ad0dda0a84323800f11161b3413290c11fe60dbc2bc82c880f702b403c801b0542191c32586490c7e02fc03d807f083a020c9c382fe810718fc324864b0c8e0a8400d8079017e01ec03f849500520ec46208327010602fc7d080b1144203cc3a18c130ac62dc2058c0d901ae2da45b385011495020e31f807f078a00649a5407b815a101c78988c9290a1b3436f88c7253a0054a72407980360a84323864b0c9201ec03c849500be00c459e8f13010602c4a9f948518821b3436f89230d32030635283428163192403c805f092a00c403d8b3d010f003c7a9827b08ad020e03d8079167a1254018805f003619240418c412a7e021c0ce9488810f01e424a801b00be020c620953f0c9200c403d8b3d1e260a84043861f02b6019c0c7852d0279021e03d80c10c3e063a041c07b071a00a4193838500f2017c03d87e5102a0e84041407980f2037c03c801b04c20a8414f807b034e00a4058815f1bb21f943c4808728b2093c1c48b3d087e09640f18fef02de06aa058c07900360984150829f005201ec04392c5044a516412780ad218208b400c83270231021e0d3838929521ebc3ee8dd923c20ecc0af873d064e5314117407b80f200a400d82a100f60f1498882e304c20a7c1b8938129f610cc3d893230fae048203dc2a100f6021c3f287dd102a1ebc05880e1018a04fc1598df7267e53ec09e84331b3a0b5a070c0b100d601ec04387dd0f5e01e4150829f258a089462080df864e08b2062c0b100d601ec04387e5102a020c3ee87af00360a843248495041200c406280df0c3e006c15082a703020674948824f047a040a06fc7cd0c3e093c0c040c58062006c150864b0c9254fca478c4101423c4a058c0790036192c95d8260810701ec03c801b001e18fc0208083018a4a440588260818b003c03d804100f20a8414f80b1892a106c0184087803600a403c80c5054202c403586470c96192404380df02be1254018823303fa0d9c1d9812d039a041c8eb8f1281bf01ac0148737266a0ed40fe83271882089496292f10f6e20540b28495005600c421a95cb022211840ef40c5850e4cd40fe824281630acc99a81fd03f1021e31f800f0082020c01480e1252203b440b824f0f724304962822518820c9c1da959f0e6e04b2041cd231ec20bd203dc0790052006c150800f0716057c14382b3092a03840188273081e03b203cc02900360a8403c8843109a1ebc3f383b926fe4af41b68389064e01ec0358c41044a022c14392c5056501ee0c78193058602b4105407980f201ec0d78029040a1d0c2ac807b0aa6006c718843f054212fc0a380192b6501ee03c801b0486154c00d8e31080e01ac03c80290542003c31f808709e61774430876b010607e405883b900f64dfa058c7dd0f5e1f9440a8553003638c4203863f001e00a427985dd10b6484410287430ab20e9431480e125224cfca2c84db09b211cc1298442810f154c00d8e31080e01ac03c8029040a1d0c2ac83a50542191c325800f0c9218fc0fc8629010e2004907876d10b6020c2ee86ab0d6a4af421c87e50fba08f440a87af06ea4a4499f94590d9e143c6fc8433049e4bb4307858f085a0fdc1034087854201e42a9801b1c6207e42038029001e021c02e86b52579021e2a9801b1c62101c035807900520814150800f0c7e1774043886100ba1dac1dc937f010601ee096836d0a7101e601482050e86156400d82a1001e18fc28084ff09ea177442d920f00f201ac03d808700ba0ee49bf92bd025a0db410d4087854e079c05881bf056501ee1148277016206fc14340798aa610fc03c937f00f601741148533032501ee1538533058501e61b68389069e06b202ec7e50fba20543d7929124424b12014c01b0542192c324800500ba08d45a580bf01ae01ec61e80ad010e125402f931118322be478981f511b64cac3b7817918021b7c062815b1e62248c03c8028818b14b49718c36810f017400d807b187a0a845a5823501ae001405f8c391dda1dbc3d78087078a300412882890e0a3b942928c3725ae57da043c0050036017411a80bf05422d2c06b8c391c6201ec61e8af90a663b9439d8c3b00320d3a03dc61f0009017600282a1001e) (ReplayFast.packedGroup 6 0x411490791ef10c6117c7108dcd1bf240f49788309005a28ac76c81f8803b363400b8553008610e400e84c7083a130402d802902620cf48094029a6222cf200ed311167a443200bcd8d0d121a0434287492622021418d855d03ae07640ed80c101960a3c00b8343005203041478d8d0d021a143a4934b268e03d493b4017818236343408689010a0c6c3a4855d03ae076c065828f03b24c4459e80630d0a00746f3934b268e05540688e8f019e0fec1fc8b81002e39b42a08236803b1d242ae81db1b1a1a04344831b26222cf434286f500420e64b5c825d17020fcc1e585c1090e147426284c100b6443400e96a481973634344931114164e34068812f11fa379a013c1e9004d02c606580b081473b545be8bfa808b10ac26940438242010c1258aec8087048403980450086101c0518279025a092c42f806502b2580a096c1210086092c89e4121884a101c039804500864f7409087ed10ba168c11f912482431874051805b0086101c039804510be0b6c138827b04f2109411f8121025a055c89c915702b245d2096c1212232448c0ac911c808701cc02280a300b6010c203859b07aa1fac3f6920f10ba08fc12590af21d616cc940842521c6488427d856721d104867ef8157201d028e03980450b36101c044812d27ba09ec3f682710146217411f824b2c623f7c57682bb0c3a055c2128120825b01cc022859b080e109421790e321d616c48c183cf0a9a1fac358920f098a439c24f823f215d048689c810b201d028e18790bf1822028c21e4119a62203e2088cfef05ce371a052c0db2622046404181112ac60294529411981820c6406080db01160d2c0728fee81b7036c941411381163fba088d3050181032614080c080d732cc002802b027e01ac0fe833b09123254722896f07be1734218400380060322087c0032c75041e00184708123000c0484103800611e2080c00309c903fe001850681fb000c1fe40f9800616b207bc003027103ce0018e5681df000c25240ed8006124a075c00309190396001847481c3000c23440df80060be206ec00308410366001835c81af000cafe40d580062efa069c0030201031e0018970818b000c53b40c380062aea060c00301dd02fe0018ac88173000c53340b18006314a057c003179902b60018a3c8133000c5ea409580062b0a043c00315190216001818a8107000c0b940818006031a03dc003176501e60018ad080d7000c658406980062f1a033c0031c2211a4a89847480bf08249a8405d842a01a2019c303063900c616a810e805323dc1cc401b9fce116c7f1401986da06ca00ac2d90081003e1488db48007192400a8003092a017c01880872c9e000e001807b080e005401480790402006c150800f0c9218fc00c807302f60174019823d00ce430414b8d1306da015c1d987e50fba1dd43d7806b0d52177442d8861241e47bc3b5887d0132378484e94591be2371c13784c3219101ae014807904020174001806721820db41d987e50eea0a8400d8033002a080405880fd017e234c6b4834280cf0a8400d802900f201ec001801900ba00cc11e863f080e003c59e80a101ce42b42c3816d006a164494640339fde02cc04280b1227600cc2aa8a2080bb18fc00a8649003201cc0bd800300f200a400d82a1001e0c9c35a8175033a02fc02e8d131cb622641e38037029d0176056808516d24d2456940198006005403c802900360a8400786490c7e017419386b5003205ec7a48f21033a0db405980ad010a2da497e93490e86339a00cc07b000601ac59e801921810176001805d048e01ac59e8fee80bb3d2479080a10871000e03c802900360a84007800300e6017435486b5016210da02ec00300d60b1c03d8247085601cc15088db049e01e4014801b0c9201741b68389010605da02ec05d0e86272c815817680bb08045b3805d066e03fc47d85490ede1ebc05c400380f6000cb1e844a80bb2d9c3f287dd0eea1ebc07e80bf20b5000e15088db049e01ec203802900f2080400d800f0c9218fc02e8e5b00060db42a48067015e0ecc11e87e50eea03f407d80d916ce3c645af889508be0372033c2a100064e6417f824f005201e402e836d0a920b4c31f80150c9205ec00d864b001e0c9c35a8c41033a089414d80e503b20204033925901520832040c0d916ce2da412a890116d5000e324805d1cb618fc00a817b049e01ec20380790052006c150800f0a72025419393eb0d6a05d4620819d10c208943b5806701aa000c0404067849e080407e93490ede1dcc3d78847050a02e43a185590a4a019c52740b9998624045b940958c92396c03c8029001e18fc608823d1c7a3c6406b8df10a8e288202ec63f002a19240bd824f00f6101c01480790402006c150800f017e02e40ce8327047a025407b805d005609f40b4863f02c600342c883b3098e41fc3f087dd03ca3c6478687c90f5e41749b5828880bb093c03d8407005201e4100801b0542003c31f836d27320ecc17f87dd0f5e416c015850103a613d42ee869910b6324c5b2920f00b90256100853906da0ecc3f28775244e20d45af407b803638c2019c0b3015a021407994a114410056019802900f2080400d800f0c9201ec018953f18820c9c00a801f06da0ecc3f28775083644cc789401f88363d2200ac01b00f654fc150864b0c9200544ba81cf2c7a)))) (q (q (ReplayFast.packedGroup 6 0x1dcc3f186770792097c01180b10202313a04cc0c7000e007c20380bb032a026416f80fd049203e40099463041d03e6124826d01f103f602c824d1cb603dc00994632b0e03f4084889b00b63f0a084c01301820a0402c81091fd63c6430e849b11a5042602c86ad05ba016c7ee40fd81a23f5c16e81e081ef3c841648ffb0d5a021203ec05903ca14e471e807d0492396c1b580cb8d5a016a03ec0591c7a14e41268c1104da065c03e40c78e02001e00f8195000e031c00ec399048e030437a80210dee1a140318059041a0d0c24d8931003a0dbc18980cb086216a426084c711ee0f6c09a40cb81824abc07b919903dd031e003836d0d0a018c00f80bb00b20934039804301f61dcc3f1802314ca02c6280937f016102660ca8b3c812b3d240b68586800f065459e801f0176018c72d80591c7a0dac20381950182083414080cb1f96001c10f80950a72026409d8028812b43040608291048e02544a6832d1821001e060828106d6031c0038539048e068204cc0591c7a018c1b5835f0132131c03e40f980b23fbc16482971e42065c7f940f5874611fa079c74d277212c2071d4c101fa038c62740df8696030203bc44700ed02fe04c80be81a7180c00940a386660c8c06980a31bd2144a043c0292255007e00f80870a06008a06ad05104f63ec2068d105222d033e02c8539239e00a483f829481970e3c00940c7817e37848f78797287e0bd47138fca817f016483f90b081330b346f0401f803e020400b83a101024ee404c40bd860e097419840af84f63f8a048cfb704f6415a03cd00304f64352023c0590499007e00f824b008e0dac04c834f010e105404a82470d9201b42638870808f007c04c9563008e092c123959d01221f2c73e406d84fa01f200fc099003e043c9dc8b3c803f007c043807f06d6018c12481e518220b94009401f810e0104036801f2c7a01fc032824900f2304200fd0c1003e04a2036c0410132021c02c94b3075a018c12485bd2842015c06080af00da590c084406d852201b46d240b980b2018205bcf01083633c2056c0ad008102be20b8092815b106c032406d836a26ec0368912813b0304145849a813303e400b8080812b012c049c2f504f6406a043c081002e031a042c0591ff6016c14b407b85ce0d7a02dc0c1050216cc6cb405980f608fc11e805b00b101f608b901a80f70a3c060405b847a08fc02d80c1051e42fc7a4807982ea008a02dc23f047a0304147805b167901a60dc95fe80bb020c00b83a080b706ec011894304e20df202cc1c90045015e1788012804700ac30e805900f2015c05f805b0a6614940568095277e4b5c01180de80b7187402c807900ae02fc02d808b112a021a02dc61d00ae02fc0569297010d016630e8057017e059c04340578c3a005c30f80788027004c00b80f2807749b403191ea802700ec0098057017a016428082a3069e02641c5825500f5016605c8057802651f41a7861d29dd008e052932280270db401d80bd00260e8404082df05461404a7787a51459004e009823d04920db401d80bd01824c4c02e82a31f420e6c011805b04aa015c03e84ff173d015e01d8a611741008e01d80bd06da004c060823d2626017415182491f42008c03480d48047004c1a082491f42015c1cd8187047a01641ac8d45004501667d0839b1b6a51c438e80592bd9017601d86a90686194c24d922506a24c54042401386da00ec05e801300ba0e6c9898085854600ec280865300fb56149ea405d80260db401d80bd26fe1f944248dc5014a4c8c151803b0a0202e41758a630bfa53ba009c1bf06da02f4060839b00ba004c74a80698c360a0a02ec03b26fe1f94424820501320ac406a93b31a8a01a2009c03b0c36004c02dc0c709fe29aa009c36d007602f4060801307360ac498985f52b9e015c30d8db5050609741478059a2620dda02bd19f004500ee057861d176100b602184388053378402b8d9a803b1c8c1499450802f4c446c686850d12005c244931d03e2076400e832711462e04197812b00b200a437a80212d7249c4190822504621c8c521828d0ede2b92014cd8d0d0a00745c08327263a07643448de726965ad4068401d802e02dc2448d8d0d0a4c4400e8177000a58741eb8ed901ad007600b931d03ae363405b848926220074014802d098a00ec74180a12cad00ee6c68017016e4c443a48489263a075c01684c50d0a0d0c0ec8689205600ec01281450dba259c226802107e60f742e184968077005c24487491b1a40ac3af93110d0a0d0c22894992ce6259a01ac09d08d6407a016c4cb265a39b49c140299b1a1a1400b801d0e920d0c124931d03ae122434493110aa6107426087f7005202841b9834d02a900a6260841d098e0bf42038029005a3ef47dc85df047a3eb2016c46b213e429c2ef8132805313041248689083a10ac1e68407005200ec231846b005a00d40ea91c1238616444aa8bd3089e0f0c08e8093004a305418885f920ee44bc32b8490806b05b4235846300760bf4203807d1a1647348e4876517a647bc1888dcd04f642da016c2fd1f3a3e947d185df17a60c447ae402985fa085c0148f311e5e3cac22f85df1e5a3c7ca6a834c805300d4014903720720f0c22f903512aa2f4c3af8093004a30541888ff5200a3f9402e4029806a05b42c882fd1a1616c43ec87650eda) (q (ReplayFast.packedGroup 6 0xc4019801103a20c9c060801f1e4210c414983df0312027403c4033849200540168327001200440198f770182007c7fd843105260f7c0c4849b00f100ce124823d005a005401880330022220cacd83270182007c21883df00aa016c14b8293031202742628077205601e600288d301ae0f5c722859480ef294c6a8405b81820a04122805b033600a202ac0111106002403c84c500aa02bc06082811bc2016c01487a709f620849ed405584f640b2018c01300120044018959b0026002402a807d00ee078416d8db680fb002413d80b480ef03041408011110600a402d824502da066c04840558012105c20d909a805b00540168077098e015203bc0a1005b0054124802d098e004c0048011299e006c20d80c10502033c0b1816d05aa0352026c009009a0bb4346404d8012028a016c015098e004c0048011005a00c613d8f1b05b63c8a016c033002a16a4124801300120304110802d0d521a1435f8085017a0e6a016c0c1093601f4469861d01850096070808280370024008804105da0b5479d4015802a107c00980090142258200ac249002a167411e8011003e101c21880f7004a15dca068f790036032c1354025803e101c00888830b3a004c01280d1012e00b41e9824504f63faa016c27b20650096008888300120b7403c81e10d5a0d6c13d8fdc802b004c11e8249002a01dc2ce8009005a0044b188f0119e21ed405b82dd0d5a016c8314015802600c4124859d047a0024008802506d60054939841b01960792018c00905de00c2012c23d004a130c0288009018201240db804d073601ec079855d00ae0d0a03dc0c10102020c20e80e10a3a481a02bc7130e2a261c23f404d80a201240608249002e3e8494e8677068649dc0f4938d01b60372024c249029a0e840918fa1253a49da012c013001200b43da82dd01a90026004804d0092131c02a802480930024026802504da0284024404d801209b4008804d00f60934076805700120094009933d17c6160c3338755271e07aa03dc04d00120094136823d00ef107c00980110a760104032835f009602b401b82f322560324014404d80120094009804d0d3a01da026c0a1004b013400484c7002601fc03d8c11009a00242d4807f010e31d435f86bb068252ec0128b352181021e03f8009009a131c0e28017010e0834060809380da4302043cdff009901fe026823b00fe00242638111002501fe0268009038609b41a094b715b647f4060404d809a021c11e800903ca09b42ce801300220bbc020806520fe01fc0654087809a0024136823d0182021c0288127051625f45998715127a19dc258839b036e35741a14087803e101c004826d0b3a004407b8c03099901f600b817c80d30d447844055809e00440118f0701290136004826d0099012e02a80408013030400f80590012018c02582490bce17b426485510ed2488a004c0c10502012c026823d00d2007c203807d23be0d0c35f86bb0282004400490ad012a22bc7a4407d8026087c008807d083e14ec020835f00ca0bcc0b6808680fb004402e836b0a7241fc713807c80db0a445d24069809a0bf411e804b00da107c025804d047a0bf4036830d00d24cdc59e94bf1dd20aaa034c04d047a007c02582fd00da101c03480110996531c04981030a19024e52987ad167901b6008805d06d614e40c6907e80d3004cacd801100da107c034836b0a72091483f406d802214ec1ff804106be01940c682f3225501a600881e50a72367c02ec06d0125012e025805d23be54c202ec0c100ba0c34025806900ba012c145801f080e0924acd80112c620e8401080f680d30d24054405d809a018ca98804d00c60334120801f00ba01a2066cc03099101762f685e70096049c982805d0376044c0a5839b2c420332034c4ab009b0044023404b80960284269804b047a08ec124959b0022007c203804d27ba3fec7908245052d0136269823b1fe5012e26980630092134c009823b02210126008806100420e8407580ed00d100ce203801e805b0bcc6c84011848e004c00f8073005a00cc03d82e1009608fc125804d0022042c10f8009088242b2008c01f00e600b4009803300f60b84125804d047e0b3c17486b500924d040718073005a004404591df020e0464919946f07d9012600f801300e600b4170803300f608fc167804901c709ec800404984961b24ace808900923a0432f803f823e0302019c01f085603e4b18804901c6007c039802d047e092c00980c114da087c01f845900660c7c11c80e90e460fcc4c3839a807f00fc0ff40f9803e022411f8073005a004c223806301c60b9c167840701fe29b410f80f901f602ec83c90630c3a1ad41ad40fba46603040ac837f0042590c2b88115080a0d5c84a84ca81f3004c088823b01a9038e00f85f501c65674480803b047e003e044804901820e841cd8987011e3a04007891881c7007c2fa959d1202004c039802d05c208fc04680e301e302cc00980c1074210ec9dc83a708ce071c06280fb0ee61f8c96e861b0209038e00f85f51202004c039802d05ce0b3c088943d01a901ee170807a81771f1cb01401b92da006a051c0a306bd02c605882ed217902c6078835e81470b6c88f4099800e01640ca80e30146272c91983ec800f007c05d805903ea065400380c1018e0db404c8073048e023412595cf01f6) (ReplayFast.packedGroup 5 0x134c072818911a50006004800d0022101c0098327002e4ee411e80350056001403581fd279e0e1c3f087c5000204dc17d866f0dde0062000c1830412134c2bf800102890036004801107b608f400a800d038a130c5d3814923aa00740608b8b2776019c04d80d8803b082420e9060802b08f41ed8011002a06dc26180c101be01ec00b93b925760e6c1a18715055a015a00ac23d07b2004400a8cc50182007401086850cfe1afc1cd80bd01dd00866628d2707b21004052831501b9005611e83db07b2004420380130182008c00e8281004a0a441498021068201a400a8f0080430d0c041841d01ba029c3068e6501e900761ed93b904120ae495d8343083a33140c287130831006e0048065005a0bd2008c011083e002400d8011026e004c193801d0552049c60a8021002e0d3c38094a9041a19ac9de802705ee1b7c3e286ff0fc2131439783bb09d60fb200ec009003a006c0108017069e4d2c93b834302c200ca010c01d007a566c00d823d080e00241ca806f00ca00a417a401d803600440098ba70012375c006401b8022101c1d0801b03d60084a31801c80370e8411e801b0012005c16f8343260600ce01a88d2803b566c07b401b8022014426380488033002488991012d4642e2008c23d00260c9c00c801b003a02cc0088017069e08341a1803301823a0c036870106e64ef499980e48067002417e8a8f1eca4c0c1db80c307da0e040c68383216100be0048125057a0d6c7a390b1209a582c494402d808200a6858824507a9007600d8019047a004c0088017069e08341a180c10502024c0048a8f1eca4c0c29c80d3017d004600d823d080e0e5402580c1072a0a04008401b8142007400c8053086208f41d083990182005c10682df0cee4a742588343130e0d4c02b82bf005d0066004801300361304014800d00320e541a1801723ea180a014c01b003b0e8400b801c8037002400d841d0742005c1068399018208f47d08677253a0d0c4c3802905220f6c20c4029ac86020a00dd58b0019004600482f5008200e40084015801206f40b68015209a01d43da4015801206f40b6833e802300240328041005242c2004c01500260024019801123a6018c00d4011802600540198037002258c405c802c806f00241348063017500ce00a80110b9a011a018c90124da36d2016c00904f6083a00dc06505c20b548ac4015847a0924009802d002a00c4019841f003500ce00980090066107c5474033ab36106c20f803700260024058805b009900c60508015805a08f41248011002a14e400980090062019416a811a80630044441959b0836017402d907e802b00b400a823d0492))) (q (ReplayFast.packedGroup 4 0x2c00b808b018e01c2005c52f2319000e00986c91202567401d801f000a002c00180c50c360052001c043001e000c1c88dd6801703b4ae0878f00c2197c01f808d06050006124800080130044005800d1b3e1fac8f791db0846002200ac015066a4e6a00aca91065229ea004c00921c5004600490e0801f002486f400d801242ba005c00921d90016000836d001601cc02180c1047e023400289010076567400780f1001a0044a1e810c802324041cd86c9006209742128298800b002c0008043001a0044b18800480230034005800100860cbc5c08089047e0304039804500220264038808b07360454047898704b61c8c38e810d01f65142008c23f002e0e841cd82091c8203ecb5c400d8856002a002c0051145002e0008046800b002401a4001803e091c00980110002039c11e80050016003420384310106294c1f780092b36132c15e850d151e3d945e0802e801b4ee410492bb06864d34ad6805f0e2652fc192400b81420002002c41d0002013c7838011004a028407393b904120d0c0e0809f24620ce2000c009000a0034000823d080e004c0418a532b3600f4727801b070602aa002c011001a000400281b1036e0024218800b0106294cb4a83ef1c9e24e41a088d2800b003400084310022020c529969507de120c0e280091c9e) (q (ReplayFast.packedGroup 1 0x324009800304da018c1258241003e17d400280090871001619780ff0c36002c00b808b000e01c2001c0130006007c0028059049a010c19780ff0c36) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37027 : (runProg 6 (evenMask 217) (s37027,get4 s37027 0) p37027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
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
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h22 h44 h54 h76 h82 h84 h86 h88 h90 h96 h102 h104 h106 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z6960,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z4872 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,(R Z5655 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2717 49),(R Z6211 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3861,Z7107,(R Z165 u20 20)⟩,⟨Z1129,(R (R Z5002 u76 76) u96 96),Z1129,Z1129⟩,⟨(R u104 Z2007 104),Z5783,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2997 106),(R Z6480 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4334 u102 102),(R (R Z7253 u82 82) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,(R Z5146 u96 96),Z1355,Z1355⟩,⟨(R u44 Z2261 44),Z5960,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6664,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4716,Z7646,(R u15 Z634 15)⟩,⟨Z1510,(R Z5519 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6086 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,Z6821,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3704,Z6986,(R u65 Z25 65)⟩,⟨(R u22 Z882 22),Z4896,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1848,(R Z5714 u96 96),Z1848,Z1848⟩,⟨(R u54 Z2774 54),Z6256,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u65 Z225 65),Z4002,Z7144,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5020 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5807 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3061 127),(R Z6520 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4464,Z7331,(R u1 Z426 1)⟩,⟨Z1390,(R Z5164 u102 102),Z1390,Z1390⟩,⟨(R Z2345 u110 110),Z5992,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3256 127),Z6716,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z4750 u76 76),(R Z7701 u110 110),Z691⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5545 u90 90),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6118,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,Z6855,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7013,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4920 u76 76),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1894,(R Z5739 u96 96),Z1894,Z1894⟩,⟨(R u54 Z2860 54),Z6328,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4070 u76 76),(R Z7191 u82 82),(R u22 Z267 22)⟩,⟨Z1274,(R Z5047 u76 76),Z1274,Z1274⟩,⟨(R u106 Z2170 106),Z5831,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3112,Z6559,Z3112,Z3112⟩⟩,⟨⟨(R Z482 u42 42),(R Z4550 u96 96),Z7434,(R Z482 u42 42)⟩,⟨(R u84 Z1429 84),(R Z5421 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z6026,Z2401,Z2401⟩,⟨(R u63 Z3273 63),Z6738,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4812,(R Z7772 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5575 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6146,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,Z6900,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7052 u82 82),(R u65 Z116 65)⟩,⟨Z1069,(R (R Z4973 u76 76) u90 90),Z1069,Z1069⟩,⟨Z1933,(R Z5758 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z6434 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R Z7228 u82 82),(R u15 Z320 15)⟩,⟨Z1299,(R (R Z5106 u90 90) u102 102),Z1299,Z1299⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z6598,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4628,Z7585,(R u79 Z557 79)⟩,⟨Z1492,(R Z5475 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6052,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z6782,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4850 u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R Z5605 u96 96),Z1770,Z1770⟩,⟨Z2678,(R Z6182 u82 82),Z2678,Z2678⟩,⟨Z3616,Z6921,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z6970,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z4877,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1820 44),Z5670,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2743 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3874,Z7115,(R u84 Z177 84)⟩,⟨(R Z1153 u24 24),(R (R Z5007 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2061 104),Z5787,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3008 106),Z6490,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z390,Z4364,(R Z7262 u82 82),Z390⟩,⟨Z1366,Z5151,Z1366,Z1366⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5968,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3238 63),(R Z6690 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4733 u76 76),Z7657,(R u79 Z648 79)⟩,⟨(R u22 Z1514 22),(R Z5530 u90 90),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2537 113),Z6091,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z6829,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,Z6992,(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4903,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1856 104),(R (R Z5719 u96 96) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),(R Z6280 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4018,(R Z7169 u110 110),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z5025 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2083,(R Z5811 u102 102),Z2083,Z2083⟩,⟨Z3071,Z6530,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4500,Z7350,(R u65 Z441 65)⟩,⟨Z1395,Z5180,Z1395,Z1395⟩,⟨Z2352,Z5998,Z2352,Z2352⟩,⟨(R u127 Z3260 127),Z6721,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z4758,(R Z7719 u110 110),Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5550 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6122,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,Z6882,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7031 u110 110),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4957 u76 76) u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1912,(R Z5743 u96 96),Z1912,Z1912⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6346,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4076 u76 76),(R Z7196 u82 82),(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R Z5051 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5854,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R Z3121 u108 108),Z6570,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4574,Z7444,(R u106 Z492 106)⟩,⟨Z1468,(R (R Z5455 u96 96) u102 102),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6031,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6749 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4817 u90 90) u102 102),(R Z7804 u110 110),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6155 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z6905 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7064 u110 110),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z4977 u76 76) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u54 Z1943 54),Z5763,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2958 113),Z6440,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4116 u76 76),(R (R Z7234 u82 82) u110 110),(R u79 Z340 79)⟩,⟨Z1303,(R Z5116 u96 96),Z1303,Z1303⟩,⟨(R Z2237 u108 108),Z5872,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),Z6608,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4644,Z7602,(R u44 Z574 44)⟩,⟨Z1497,Z5486,Z1497,Z1497⟩,⟨(R u49 Z2517 49),Z6062,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3355,(R Z6789 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z751 79),(R Z4857 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5614,Z1788,Z1788⟩,⟨Z2687,(R Z6188 u82 82),Z2687,Z2687⟩,⟨Z3620,Z6929,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,Z6974,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4882,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z1827 44),(R Z5679 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u54 Z2755 54),(R Z6230 u82 82),(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R Z189 u76 76),Z3881,Z7120,(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),(R (R Z5011 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2065 104),(R Z5792 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3031 63),Z6495,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4400 u90 90),(R Z7280 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,Z5155,Z1376,Z1376⟩,⟨Z2304,Z5979,Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R Z6699 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4740 u76 76) u96 96),Z7677,(R u79 Z660 79)⟩,⟨(R u22 Z1518 22),(R (R Z5534 u90 90) u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6100,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3464,Z6836,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z6998,Z35⟩,⟨(R u84 Z948 84),(R (R Z4910 u76 76) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1868 u108 108),(R (R Z5723 u96 96) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2841 127),Z6298,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z4038,(R Z7177 u82 82),Z244⟩,⟨Z1242,(R Z5030 u76 76),Z1242,Z1242⟩,⟨(R Z2107 u42 42),(R Z5815 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3087 44),Z6536,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4518 u96 96) u102 102),Z7411,(R u65 Z450 65)⟩,⟨Z1401,Z5185,Z1401,Z1401⟩,⟨Z2362,Z6007,Z2362,Z2362⟩,⟨(R u63 Z3265 63),(R Z6727 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,Z4766,Z7731,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5555 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,Z6888,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R Z7040 u82 82),(R u65 Z70 65)⟩,⟨(R u22 Z1025 22),(R Z4962 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1919 u102 102),(R Z5749 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6406,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4082 u76 76),(R Z7215 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨Z1291,(R Z5055 u76 76),Z1291,Z1291⟩,⟨(R (R u106 Z2187 106) u110 110),Z5858,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3127 63),Z6579,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4590 u102 102),(R Z7483 u110 110),(R u15 Z513 15)⟩,⟨Z1478,(R Z5462 u96 96),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u96 96),(R Z6754 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4827 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1734 u42 42),(R Z5583 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,Z6160,Z2658,Z2658⟩,⟨Z3585,(R Z6909 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3832,Z7071,Z139⟩,⟨(R u54 (R u22 Z1083 22) 54),(R (R Z4982 u76 76) u102 102),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z1989,Z5775,Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z6455,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4153 u102 102),(R Z7239 u82 82),(R u79 Z346 79)⟩,⟨Z1307,(R Z5129 u102 102),Z1307,Z1307⟩,⟨(R u44 Z2247 44),Z5930,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u54 Z3197 54),Z6619,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z582,Z4686,Z7631,Z582⟩,⟨(R u22 Z1502 22),Z5504,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2525 113),Z6067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z6808,Z3393,Z3393⟩⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨Z1797,(R Z5620 u102 102),Z1797,Z1797⟩,⟨(R u84 Z2691 84),(R Z6196 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3637,Z6935,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,Z6981,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4892,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1834,(R Z5709 u96 96),Z1834,Z1834⟩,⟨(R u54 Z2767 54),Z6244,(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R Z7133 u110 110),(R u1 Z207 1)⟩,⟨(R u88 Z1165 88),(R Z5016 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2075 104),(R Z5803 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3050 127),Z6511,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4426 u96 96),Z7295,Z406⟩,⟨Z1383,(R Z5160 u102 102),Z1383,Z1383⟩,⟨Z2338,Z5986,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z6708,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z4745 u76 76),Z7689,Z682⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5539 u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6107,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3489,(R Z6844 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R Z7005 u110 110),(R u1 Z39 1)⟩,⟨Z961,(R Z4916 u76 76),Z961,Z961⟩,⟨Z1885,(R Z5728 u96 96),Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z6314,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4062 u76 76),(R (R Z7184 u82 82) u110 110),(R u22 Z259 22)⟩,⟨Z1257,(R Z5043 u76 76),Z1257,Z1257⟩,⟨(R u106 Z2113 106),Z5825,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3099,Z6548,Z3099,Z3099⟩⟩,⟨⟨Z460,(R Z4538 u96 96),Z7425,Z460⟩,⟨Z1410,Z5190,Z1410,Z1410⟩,⟨(R Z2369 u42 42),(R Z6016 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3269 63),Z6733,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z711,(R Z4804 u102 102),(R Z7744 u110 110),Z711⟩,⟨(R Z1630 u24 24),(R Z5560 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z6135,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3543,Z6892,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7044 u82 82),(R u1 Z92 1)⟩,⟨Z1049,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1049,Z1049⟩,⟨Z1929,(R Z5753 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2940 113),Z6416,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4092 u76 76),(R (R Z7223 u82 82) u110 110),(R u15 Z309 15)⟩,⟨Z1295,(R Z5093 u102 102),Z1295,Z1295⟩,⟨(R u44 Z2197 44),Z5863,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3151 127),(R Z6588 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4608 u102 102),Z7575,(R u79 Z550 79)⟩,⟨Z1482,Z5469,Z1482,Z1482⟩,⟨(R Z2478 u40 40),Z6042,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R Z6763 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4844,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1752 106),(R Z5598 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2670 u20 20),(R Z6172 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3594,(R Z6916 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3848,Z7097,Z159⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z4989 u76 76),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨(R Z2001 u40 40),Z5779,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u42 42),Z6460,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z4174,(R Z7245 u82 82),(R Z374 u24 24)⟩,⟨Z1313,(R Z5140 u96 96),Z1313,Z1313⟩,⟨(R u44 Z2251 44),Z5955,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6659 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4696,Z7640,(R u15 Z621 15)⟩,⟨Z1506,(R Z5511 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z6072,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,Z6817,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z762 15),Z4867,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5650,Z1808,Z1808⟩,⟨Z2700,(R Z6202 u82 82),Z2700,Z2700⟩,⟨Z3644,(R Z6942 u110 110),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z6961,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R Z4873 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,(R Z5657 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2719 49),(R Z6212 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3864,Z7108,(R Z166 u20 20)⟩,⟨Z1141,(R (R (R Z5003 u76 76) u96 96) u102 102),Z1141,Z1141⟩,⟨(R u104 Z2009 104),Z5784,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3002,Z6482,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z382 88),Z4346,(R Z7254 u82 82),(R u88 Z382 88)⟩,⟨Z1361,(R Z5147 u96 96),Z1361,Z1361⟩,⟨(R u44 Z2262 44),(R Z5962 u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6670,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4718,(R Z7648 u110 110),(R u79 Z645 79)⟩,⟨(R u22 Z1511 22),(R (R Z5521 u90 90) u96 96),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2534 113),(R Z6087 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z6825 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3706,(R Z6988 u110 110),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),Z4897,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1850 104),(R Z5715 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4006 u96 96),(R Z7148 u110 110),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R Z5021 u76 76) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5808 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3062 127),Z6522,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4470 u96 96),Z7332,(R u65 Z434 65)⟩,⟨Z1392,Z5166,Z1392,Z1392⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z6718,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4753,Z7702,Z692⟩,⟨Z1553,(R Z5547 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2551 49),Z6119,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z6859 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7015,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R (R Z4952 u76 76) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1896,(R Z5740 u96 96),Z1896,Z1896⟩,⟨(R u54 Z2870 54),(R Z6336 u110 110),(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨Z275,(R Z4071 u76 76),(R Z7192 u82 82),Z275⟩,⟨(R Z1282 u90 90),(R Z5048 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2171 106),Z5833,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3118 u108 108),Z6560,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4554 u102 102),Z7436,(R Z483 u42 42)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5429 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6027,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6744 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4813 u90 90),(R Z7783 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5576 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6147,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,(R Z6901 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,Z7055,(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R (R Z4974 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u54 Z1934 54),(R Z5759 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2953 113),(R Z6436 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4106 u76 76),(R Z7229 u82 82),(R u79 Z328 79)⟩,⟨Z1300,(R Z5111 u90 90),Z1300,Z1300⟩,⟨Z2231,Z5869,Z2231,Z2231⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4634,Z7587,(R Z562 u76 76)⟩,⟨Z1493,(R Z5477 u102 102),Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6054,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z6783,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),(R Z4851 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z5606 u96 96),Z1783,Z1783⟩,⟨Z2681,(R Z6183 u82 82),Z2681,Z2681⟩,⟨Z3617,Z6922,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z6971,(R u1 Z8 1)⟩,⟨(R u79 Z793 79),Z4878,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,(R Z5674 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2744 113),(R Z6222 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3875,Z7117,(R u84 Z179 84)⟩,⟨(R Z1154 u24 24),(R (R Z5008 u76 76) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2062 104),Z5788,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3013 u90 90),Z6491,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u88 Z391 88),Z4366,(R Z7264 u82 82),(R u88 Z391 88)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5970,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R u63 Z3241 63),(R Z6691 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4736 u76 76),Z7659,(R u79 Z657 79)⟩,⟨(R u22 Z1515 22),(R Z5531 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2538 113),Z6092,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z6830,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z6993,(R u65 Z31 65)⟩,⟨(R Z939 u20 20),(R Z4906 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1857 104),(R (R Z5720 u96 96) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2834 127),Z6283,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4026,Z7171,(R u65 Z237 65)⟩,⟨Z1236,(R (R Z5026 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2096,(R Z5812 u102 102),Z2096,Z2096⟩,⟨(R u44 Z3079 44),Z6531,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,Z7352,(R u65 Z446 65)⟩,⟨Z1397,Z5181,Z1397,Z1397⟩,⟨Z2356,Z5999,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z6722,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4759 u102 102),Z7720,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5551 u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6123,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3517,(R Z6884 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7035,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4958 u76 76),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1913,(R Z5746 u96 96),Z1913,Z1913⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6347,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4077 u76 76) u96 96),(R (R Z7198 u82 82) u110 110),(R (R Z296 u86 86) u102 102)⟩,⟨Z1287,(R Z5052 u76 76),Z1287,Z1287⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5855,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R Z3122 u108 108),Z6571,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4578,Z7450,(R u106 Z503 106)⟩,⟨Z1469,(R Z5456 u96 96),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6032,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6751 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4821 u90 90),(R Z7812 u110 110),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R Z6156 u110 110),Z2645,Z2645⟩,⟨Z3577,(R Z6906 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7067,(R u65 Z128 65)⟩,⟨Z1075,(R (R Z4978 u76 76) u90 90),Z1075,Z1075⟩,⟨(R u54 Z1944 54),Z5764,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),(R Z4120 u76 76),(R Z7235 u82 82),(R u79 Z341 79)⟩,⟨Z1304,(R Z5118 u102 102),Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z5882,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R Z6615 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4676,Z7604,Z579⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6063,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z6790,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z752 79),(R Z4858 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z5615,Z1789,Z1789⟩,⟨(R u84 Z2688 84),(R Z6190 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3632,Z6931,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z6976,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4889,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,Z5703,Z1828,Z1828⟩,⟨(R u54 (R u22 Z2757 22) 54),(R Z6231 u82 82),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨Z194,Z3883,Z7125,Z194⟩,⟨(R u88 Z1159 88),(R (R Z5012 u76 76) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2066 104),(R Z5794 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3037 63),Z6498,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4406 u90 90),(R (R Z7287 u82 82) u110 110),(R u104 Z397 104)⟩,⟨Z1377,Z5156,Z1377,Z1377⟩,⟨Z2317,Z5980,Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R Z6700 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R Z4741 u76 76),(R Z7684 u110 110),Z669⟩,⟨Z1519,(R (R Z5536 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R Z6102 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z6838,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7000,(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z4911 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R (R Z5724 u96 96) u102 102),Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6302,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4042,(R Z7179 u82 82),Z247⟩,⟨Z1245,(R Z5032 u76 76),Z1245,Z1245⟩,⟨(R Z2108 u42 42),(R Z5816 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u44 Z3088 44),Z6539,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4520 u96 96) u102 102),Z7422,(R u65 Z452 65)⟩,⟨Z1404,Z5186,Z1404,Z1404⟩,⟨Z2363,Z6008,Z2363,Z2363⟩,⟨(R u63 Z3266 63),Z6728,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,Z4767,Z7733,Z705⟩,⟨(R Z1627 u24 24),(R (R Z5556 u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3539,Z6889,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3769,(R Z7041 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1026 22),(R Z4964 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z1920 u102 102),(R Z5750 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z6411,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,(R (R Z4085 u76 76) u102 102),(R Z7216 u82 82),Z300⟩,⟨Z1292,(R Z5056 u76 76),Z1292,Z1292⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5859,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3128 63),Z6580,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4598 u102 102),Z7567,(R u15 Z518 15)⟩,⟨Z1479,(R Z5463 u96 96),Z1479,Z1479⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3317,(R Z6755 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),Z4834,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1735,(R Z5584 u90 90),Z1735,Z1735⟩,⟨Z2664,Z6166,Z2664,Z2664⟩,⟨Z3587,(R Z6911 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7081,Z141⟩,⟨(R u54 (R u22 Z1085 22) 54),(R Z4985 u76 76),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z1990,Z5776,Z1990,Z1990⟩,⟨Z2987,Z6456,Z2987,Z2987⟩⟩,⟨⟨Z349,(R Z4154 u102 102),(R Z7240 u82 82),Z349⟩,⟨Z1308,Z5137,Z1308,Z1308⟩,⟨(R u44 Z2248 44),(R Z5938 u110 110),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3200,Z6620,Z3200,Z3200⟩⟩,⟨⟨(R u44 Z583 44),Z4688,Z7633,(R u44 Z583 44)⟩,⟨Z1503,Z5505,Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6068,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z6809,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),Z4864,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,(R Z5621 u102 102),Z1799,Z1799⟩,⟨(R u84 Z2692 84),(R Z6198 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3639,Z6936,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,Z6982,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4893,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z1838 44),(R Z5711 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6248,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R u1 Z212 1),Z3978,Z7134,(R u1 Z212 1)⟩,⟨Z1167,(R Z5017 u76 76),Z1167,Z1167⟩,⟨(R u104 Z2076 104),(R Z5804 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3051 127),Z6512,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4434 u102 102),Z7296,(R u1 Z414 1)⟩,⟨Z1387,(R Z5161 u102 102),Z1387,Z1387⟩,⟨(R Z2342 u110 110),Z5987,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3253 127),Z6713,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4746 u76 76),(R Z7693 u110 110),Z688⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5540 u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6108,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3493,Z6845,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,Z7006,(R u1 Z40 1)⟩,⟨Z969,(R Z4917 u76 76),Z969,Z969⟩,⟨Z1886,(R Z5730 u96 96),Z1886,Z1886⟩,⟨(R u127 Z2852 127),Z6316,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4064 u76 76),(R Z7185 u82 82),(R u22 Z261 22)⟩,⟨Z1259,(R Z5044 u76 76),Z1259,Z1259⟩,⟨(R u106 Z2115 106),Z5826,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3101,(R Z6555 u110 110),Z3101,Z3101⟩⟩,⟨⟨Z471,(R Z4542 u96 96),(R Z7430 u110 110),Z471⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨(R Z2370 u42 42),Z6018,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3270 63),Z6735,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z714,Z4808,Z7745,Z714⟩,⟨(R Z1631 u24 24),(R Z5564 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z6136,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,Z6893,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7045 u82 82),(R u1 Z100 1)⟩,⟨Z1063,(R (R Z4969 u76 76) u90 90),Z1063,Z1063⟩,⟨(R u54 Z1930 54),(R Z5755 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2943 113),Z6420,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4097 u76 76),(R Z7224 u82 82),(R u15 Z315 15)⟩,⟨Z1296,(R Z5103 u90 90),Z1296,Z1296⟩,⟨(R u44 Z2198 44),Z5864,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3152 127),Z6590,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4610 u102 102),Z7577,(R u79 Z551 79)⟩,⟨Z1483,Z5471,Z1483,Z1483⟩,⟨(R u104 Z2500 104),Z6044,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3324,Z6768,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4845,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1753 106),(R (R Z5599 u96 96) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2671 u20 20),(R Z6174 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3613,Z6917,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3849,Z7098,(R Z162 u20 20)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z4990 u76 76),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R Z2002 u40 40),Z5780,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u42 42),Z6464,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4178,(R Z7247 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1314,(R Z5142 u96 96),Z1314,Z1314⟩,⟨(R u44 Z2252 44),Z5956,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3225 u118 118),(R Z6660 u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4698,Z7642,(R u15 Z622 15)⟩,⟨Z1507,(R (R Z5512 u90 90) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z6078,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z6818,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),(R Z4868 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,Z5652,Z1810,Z1810⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6203 u82 82),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3645,Z6943,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z6962,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4874 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R Z5659 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3866,Z7109,(R Z167 u20 20)⟩,⟨(R Z1150 u24 24),(R (R Z5004 u76 76) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2010 104),Z5785,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3003 106),Z6483,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 Z385 88),Z4350,(R Z7256 u82 82),(R u88 Z385 88)⟩,⟨Z1362,(R Z5148 u102 102),Z1362,Z1362⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z5963 u82 82),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u63 Z3234 63),Z6671,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4720,Z7649,(R u79 Z646 79)⟩,⟨Z1512,(R Z5522 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R Z6088 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z6826,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,Z6989,(R u65 Z28 65)⟩,⟨Z917,Z4899,Z917,Z917⟩,⟨(R u104 Z1851 104),(R Z5716 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4010,Z7151,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5023 u76 76) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2081 104),(R Z5809 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3063 127),Z6523,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4478 u102 102),Z7334,(R u65 Z437 65)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2350,Z5995,Z2350,Z2350⟩,⟨(R u127 Z3258 127),Z6719,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R Z4754 u90 90),(R Z7708 u110 110),Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5548 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6120,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3503,(R Z6870 u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7023 u110 110),(R u1 Z45 1)⟩,⟨(R u84 Z1006 84),(R (R Z4955 u76 76) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1897,(R Z5741 u96 96),Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),Z6338,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z284,(R Z4072 u76 76),(R Z7193 u82 82),Z284⟩,⟨(R Z1283 u90 90),(R Z5049 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2172 106),Z5834,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3119,Z6567,Z3119,Z3119⟩⟩,⟨⟨(R Z484 u42 42),Z4566,(R Z7440 u110 110),(R Z484 u42 42)⟩,⟨Z1447,(R Z5445 u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6028,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z6747,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4814 u90 90),(R Z7791 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6148,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,(R Z6902 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7056,(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R (R Z4975 u76 76) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u54 Z1941 54),(R Z5760 u102 102),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2955 113),Z6438,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4108 u76 76),(R Z7230 u82 82),(R u79 Z331 79)⟩,⟨Z1301,(R Z5113 u90 90),Z1301,Z1301⟩,⟨Z2235,Z5870,Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z6606,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,Z4636,Z7594,Z567⟩,⟨Z1494,(R Z5479 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6056,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z6784,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),(R Z4854 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,(R Z5607 u96 96),Z1786,Z1786⟩,⟨(R u84 Z2682 84),(R Z6184 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3618,Z6923,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,Z6972,(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4879,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1822,(R Z5676 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R Z6223 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3879,Z7118,(R u84 Z183 84)⟩,⟨Z1155,(R (R Z5009 u76 76) u96 96),Z1155,Z1155⟩,⟨(R u104 Z2063 104),(R Z5790 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3018,Z6492,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4378 u90 90) u96 96),(R (R Z7268 u82 82) u110 110),(R u104 Z392 104)⟩,⟨Z1370,Z5153,Z1370,Z1370⟩,⟨Z2300,Z5971,Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z6692 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4737 u76 76) u90 90),(R Z7663 u110 110),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5532 u90 90) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6098,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z6831,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,Z6995,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z4907 u76 76) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R (R Z5721 u96 96) u102 102),Z1860,Z1860⟩,⟨(R u127 Z2837 127),Z6284,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4030,(R Z7173 u82 82),(R u65 Z238 65)⟩,⟨Z1238,(R (R Z5027 u76 76) u102 102),Z1238,Z1238⟩,⟨(R Z2104 u42 42),(R Z5813 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u44 Z3085 44),Z6534,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4508,Z7354,(R u65 Z447 65)⟩,⟨Z1398,Z5182,Z1398,Z1398⟩,⟨Z2357,Z6000,Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z6723,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4760,(R Z7727 u110 110),Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5553 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6126,Z2594,Z2594⟩,⟨Z3528,Z6885,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z7037 u82 82),(R u65 Z66 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4960 u76 76),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1917,(R Z5747 u96 96),Z1917,Z1917⟩,⟨Z2912,Z6402,Z2912,Z2912⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4078 u76 76) u96 96),(R Z7199 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1289,(R Z5053 u76 76),Z1289,Z1289⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5856,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R Z3123 u108 108),Z6572,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4581,Z7458,(R (R Z506 u76 76) u90 90)⟩,⟨Z1470,(R Z5459 u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6752 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4822 u90 90),(R Z7837 u110 110),(R u15 Z730 15)⟩,⟨Z1712,(R Z5581 u90 90),Z1712,Z1712⟩,⟨Z2647,Z6158,Z2647,Z2647⟩,⟨Z3578,(R Z6907 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7069,(R u65 Z129 65)⟩,⟨(R u22 Z1081 22),(R (R Z4980 u76 76) u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1946 u40 40),Z5766,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2966,Z6448,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R Z7237 u82 82),(R u79 Z343 79)⟩,⟨Z1305,Z5125,Z1305,Z1305⟩,⟨(R Z2240 u108 108),(R Z5887 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z6616 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z580 44),Z4678,Z7611,(R u44 Z580 44)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u49 Z2522 49),Z6064,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3359,Z6806,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R Z4859 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5616,Z1791,Z1791⟩,⟨(R u84 Z2689 84),(R Z6194 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3633,Z6933,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z6978 u110 110),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4890,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z1832 44),Z5704,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u54 (R u22 Z2763 22) 54),Z6234,(R u54 (R u22 Z2763 22) 54),(R u54 (R u22 Z2763 22) 54)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,Z7127,(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),(R Z5013 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2073 104),(R Z5795 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3045 127),Z6500,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4408 u90 90),(R (R Z7289 u82 82) u110 110),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,(R Z5157 u102 102),Z1381,Z1381⟩,⟨Z2318,Z5982,Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6706,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R (R Z4742 u76 76) u102 102),Z7686,Z671⟩,⟨(R u22 Z1520 22),(R (R Z5537 u90 90) u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2544 49),(R Z6103 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z6839,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7001,(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R (R Z4912 u76 76) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1873,(R Z5726 u96 96),Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z6310,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z4046,(R Z7180 u82 82),Z249⟩,⟨Z1248,(R Z5034 u76 76),Z1248,Z1248⟩,⟨(R u106 Z2110 106),Z5823,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u44 Z3091 44),Z6540,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z455,(R Z4522 u96 96),Z7423,Z455⟩,⟨Z1406,Z5188,Z1406,Z1406⟩,⟨Z2364,(R Z6014 u110 110),Z2364,Z2364⟩,⟨(R u63 Z3267 63),Z6730,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R Z4802 u96 96),(R Z7737 u110 110),Z708⟩,⟨(R Z1628 u24 24),(R (R Z5557 u90 90) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),Z6132,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3540,Z6890,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R Z7042 u82 82),Z88⟩,⟨(R u22 Z1027 22),(R Z4965 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1922 u102 102),(R Z5751 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6412,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4086 u76 76) u102 102),(R Z7217 u82 82),(R u15 Z305 15)⟩,⟨Z1293,(R Z5091 u96 96),Z1293,Z1293⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u63 Z3136 63),(R Z6586 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4602 u102 102),Z7568,(R u15 Z519 15)⟩,⟨Z1480,(R Z5464 u102 102),Z1480,Z1480⟩,⟨(R u44 Z2466 44),Z6039,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3318,(R (R Z6760 u82 82) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),Z4836,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u42 42),(R Z5585 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z6168,Z2668,Z2668⟩,⟨Z3589,(R (R Z6913 u82 82) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3843,Z7095,Z152⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z4987 u76 76),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R Z1998 u40 40),Z5777,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2988 u42 42),Z6458,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z353,(R Z4155 u102 102),(R Z7242 u82 82),Z353⟩,⟨Z1311,(R Z5138 u96 96),Z1311,Z1311⟩,⟨(R u44 Z2249 44),Z5950,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3210,Z6628,Z3210,Z3210⟩⟩,⟨⟨(R u44 Z585 44),Z4692,Z7634,(R u44 Z585 44)⟩,⟨Z1504,(R Z5509 u90 90),Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z6070,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z6814 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),Z4865,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,(R Z5623 u102 102),Z1800,Z1800⟩,⟨(R u84 Z2693 84),(R Z6199 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3641,Z6937,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,Z6983,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4894,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1845 104),(R Z5712 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6252,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨(R u1 Z213 1),Z3990,Z7136,(R u1 Z213 1)⟩,⟨Z1181,(R Z5018 u76 76),Z1181,Z1181⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5805 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3056 127),(R Z6518 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4454,Z7320,(R u1 Z415 1)⟩,⟨Z1388,(R Z5162 u102 102),Z1388,Z1388⟩,⟨(R Z2343 u110 110),Z5990,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3254 127),(R Z6714 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4747 u76 76),Z7694,Z689⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5541 u90 90) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6110,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3495,(R Z6852 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,Z7010,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4918 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1892,(R Z5731 u96 96),Z1892,Z1892⟩,⟨Z2855,Z6318,Z2855,Z2855⟩⟩,⟨⟨Z262,(R (R Z4068 u76 76) u90 90),(R Z7189 u82 82),Z262⟩,⟨Z1260,(R Z5045 u76 76),Z1260,Z1260⟩,⟨(R u106 Z2116 106),Z5827,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3108,(R Z6556 u110 110),Z3108,Z3108⟩⟩,⟨⟨Z480,(R Z4544 u96 96),Z7431,Z480⟩,⟨(R Z1418 u20 20),(R Z5419 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2371 u42 42),Z6019,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3271 63),Z6736,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z718,Z4809,Z7747,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6139,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3559,Z6895,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R (R Z7049 u82 82) u110 110),(R u1 Z104 1)⟩,⟨Z1064,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1064,Z1064⟩,⟨Z1931,(R Z5756 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2946 113),Z6426,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4098 u76 76),(R Z7226 u82 82),(R u15 Z317 15)⟩,⟨Z1297,(R (R Z5104 u90 90) u96 96),Z1297,Z1297⟩,⟨Z2215,Z5865,Z2215,Z2215⟩,⟨(R u127 Z3153 127),Z6591,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4614 u102 102),Z7578,(R u79 Z555 79)⟩,⟨Z1490,Z5472,Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u110 110),Z6050,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3325,(R Z6775 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4848,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1761 u102 102),(R Z5603 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2672 u20 20),(R Z6175 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3614,Z6919,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z7104,Z163⟩,⟨(R u54 (R u22 Z1096 22) 54),(R (R Z4993 u76 76) u102 102),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R u104 Z2004 104),Z5781,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,Z6470,Z2992,Z2992⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4314 u90 90),(R Z7248 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,(R Z5143 u96 96),Z1341,Z1341⟩,⟨(R u44 Z2259 44),Z5958,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3226 u110 110),Z6662,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z630 15),Z4704,Z7643,(R u15 Z630 15)⟩,⟨(R u22 Z1508 22),(R Z5517 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2531 113),Z6079,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z6819,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z764 15),(R Z4870 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1812,(R Z5653 u96 96),Z1812,Z1812⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6204 u82 82),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3647,Z6945,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z6968,(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R Z4875 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,(R Z5662 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2739 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3868,(R Z7114 u110 110),(R u84 Z173 84)⟩,⟨(R Z1151 u24 24),(R (R Z5006 u76 76) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,Z5786,Z2029,Z2029⟩,⟨(R u106 Z3005 106),Z6484,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4354,(R (R Z7261 u82 82) u110 110),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1364,Z5149,Z1364,Z1364⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5964 u82 82),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u63 Z3235 63),Z6672,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4726,(R Z7656 u110 110),(R u79 Z647 79)⟩,⟨Z1513,(R Z5528 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z6090,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,Z6828,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,Z6991,(R u65 Z29 65)⟩,⟨Z935,Z4900,Z935,Z935⟩,⟨Z1854,(R (R Z5717 u96 96) u102 102),Z1854,Z1854⟩,⟨(R u63 Z2820 63),Z6272,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4014 u102 102),(R Z7159 u110 110),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5024 u76 76) u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5810 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3068,Z6524,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4498,(R Z7349 u110 110),(R u65 Z440 65)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z6720,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R Z4757 u96 96),Z7709,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5549 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6121,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,(R Z6878 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,Z7024,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4956 u76 76),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1911,(R Z5742 u96 96),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6340,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4075 u76 76),(R Z7194 u82 82),(R Z294 u86 86)⟩,⟨(R Z1285 u90 90),(R Z5050 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2182 106),Z5853,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3120 u108 108),Z6568,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z485 u42 42),Z4568,Z7441,(R Z485 u42 42)⟩,⟨Z1452,(R Z5454 u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6748 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4815 u90 90) u96 96),Z7795,(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6154 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,(R Z6904 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7057,(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R Z4976 u76 76) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1942,Z5762,Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z6439,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4114 u76 76),(R Z7232 u82 82),(R u79 Z335 79)⟩,⟨Z1302,(R Z5114 u90 90),Z1302,Z1302⟩,⟨(R Z2236 u108 108),Z5871,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),Z6607,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z573,Z4638,Z7596,Z573⟩,⟨Z1496,Z5484,Z1496,Z1496⟩,⟨(R u49 Z2516 49),Z6058,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,Z6785,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4855 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z5613,Z1787,Z1787⟩,⟨(R u84 Z2683 84),(R Z6186 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3619,Z6924,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z6973,(R u1 Z12 1)⟩,⟨Z811,Z4881,Z811,Z811⟩,⟨(R u44 Z1826 44),(R Z5678 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2750 u118 118),(R Z6224 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u84 Z186 84),Z3880,Z7119,(R u84 Z186 84)⟩,⟨(R u88 Z1156 88),(R (R Z5010 u76 76) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2064 104),(R Z5791 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3025 63),Z6494,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4386 u90 90) u102 102),(R Z7269 u82 82),(R u88 Z393 88)⟩,⟨Z1371,Z5154,Z1371,Z1371⟩,⟨Z2303,Z5978,Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R Z6698 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4738 u76 76),(R Z7674 u110 110),(R u79 Z659 79)⟩,⟨(R u22 Z1517 22),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2541,Z6099,Z2541,Z2541⟩,⟨Z3462,(R Z6835 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z6997 u110 110),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z4908 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1863 104),(R (R Z5722 u96 96) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2840 127),Z6292,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,(R Z7176 u82 82),(R u65 Z239 65)⟩,⟨Z1239,(R (R Z5028 u76 76) u102 102),Z1239,Z1239⟩,⟨(R Z2105 u42 42),(R Z5814 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z6535,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R Z4514 u96 96),(R Z7366 u110 110),(R u65 Z449 65)⟩,⟨Z1400,Z5183,Z1400,Z1400⟩,⟨Z2358,Z6006,Z2358,Z2358⟩,⟨Z3264,Z6725,Z3264,Z3264⟩⟩,⟨⟨Z702,Z4764,(R Z7729 u110 110),Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5554 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z6128,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,Z6886,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z7038 u82 82),(R u65 Z68 65)⟩,⟨Z1023,(R Z4961 u76 76),Z1023,Z1023⟩,⟨(R Z1918 u102 102),(R Z5748 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6404,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4081 u76 76),(R Z7201 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1290,(R Z5054 u76 76),Z1290,Z1290⟩,⟨(R (R u106 Z2186 106) u108 108),Z5857,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3124,Z6578,Z3124,Z3124⟩⟩,⟨⟨Z512,Z4582,Z7465,Z512⟩,⟨Z1471,(R Z5460 u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6753 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4824 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u42 42),(R Z5582 u90 90),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2652,Z6159,Z2652,Z2652⟩,⟨Z3579,(R Z6908 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,Z7070,(R u65 Z130 65)⟩,⟨(R u22 Z1082 22),(R Z4981 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨Z2978,Z6450,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R Z4146 u96 96),(R Z7238 u82 82),(R u79 Z344 79)⟩,⟨Z1306,(R Z5127 u96 96),Z1306,Z1306⟩,⟨Z2241,Z5890,Z2241,Z2241⟩,⟨(R u54 Z3194 54),Z6618,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u44 Z581 44),Z4680,(R Z7629 u110 110),(R u44 Z581 44)⟩,⟨Z1501,Z5497,Z1501,Z1501⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z6807,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4860,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,(R Z5619 u102 102),Z1796,Z1796⟩,⟨Z2690,(R Z6195 u82 82),Z2690,Z2690⟩,⟨Z3635,Z6934,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z6979,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4891,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z1833 44),(R (R Z5708 u96 96) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6236,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,Z7129,(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),(R Z5015 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2074 104),(R Z5802 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3049 127),Z6504,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4410 u90 90),(R Z7291 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,(R Z5159 u102 102),Z1382,Z1382⟩,⟨Z2319,Z5983,Z2319,Z2319⟩,⟨(R u127 Z3251 127),Z6707,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,(R Z4743 u76 76),Z7688,Z676⟩,⟨Z1536,(R (R Z5538 u90 90) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2545 49),(R Z6104 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z6840,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7003,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R Z4915 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1874,(R Z5727 u96 96),Z1874,Z1874⟩,⟨(R u127 Z2849 127),Z6311,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z256,(R Z4061 u76 76),(R Z7182 u82 82),Z256⟩,⟨Z1251,(R Z5042 u76 76),Z1251,Z1251⟩,⟨(R u106 Z2112 106),Z5824,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,Z6547,Z3093,Z3093⟩⟩,⟨⟨Z459,(R Z4534 u96 96),Z7424,Z459⟩,⟨Z1407,Z5189,Z1407,Z1407⟩,⟨Z2368,(R Z6015 u110 110),Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R Z6731 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,Z4803,Z7738,Z709⟩,⟨Z1629,(R (R Z5558 u90 90) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6134,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,Z6891,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7043 u82 82),(R u1 Z91 1)⟩,⟨Z1037,(R (R Z4966 u76 76) u90 90),Z1037,Z1037⟩,⟨Z1923,(R Z5752 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6414,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4088 u76 76) u102 102),(R Z7218 u82 82),(R u15 Z308 15)⟩,⟨Z1294,Z5092,Z1294,Z1294⟩,⟨(R u44 Z2191 44),Z5862,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3140 63),(R Z6587 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4606 u102 102),Z7569,(R u15 Z531 15)⟩,⟨Z1481,Z5465,Z1481,Z1481⟩,⟨(R u44 Z2467 44),Z6040,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3319,(R Z6761 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),Z4837,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u42 42),(R Z5586 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2669 u20 20),(R Z6170 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3591,(R Z6914 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z154,Z3847,Z7096,Z154⟩,⟨(R u22 Z1093 22),(R Z4988 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1999 u40 40),Z5778,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2989 u42 42),Z6459,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z354,Z4158,(R (R Z7244 u82 82) u110 110),Z354⟩,⟨Z1312,(R (R Z5139 u96 96) u102 102),Z1312,Z1312⟩,⟨(R u44 Z2250 44),Z5954,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3216,(R Z6658 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z586,Z4694,(R Z7639 u110 110),Z586⟩,⟨(R u22 Z1505 22),(R (R Z5510 u90 90) u96 96),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2528 113),Z6071,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,Z6815,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z761 15),Z4866,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1801,Z5648,Z1801,Z1801⟩,⟨Z2694,(R Z6200 u82 82),Z2694,Z2694⟩,⟨Z3642,Z6938,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z6984,(R u65 Z24 65)⟩,⟨(R u22 Z881 22),Z4895,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1847,(R Z5713 u96 96),Z1847,Z1847⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6255,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u90 90),(R Z7141 u110 110),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5019 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5806 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6519 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4456,Z7321,(R u1 Z423 1)⟩,⟨Z1389,(R Z5163 u102 102),Z1389,Z1389⟩,⟨(R Z2344 u110 110),Z5991,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3255 127),Z6715,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R Z4749 u76 76),Z7696,Z690⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5542 u90 90) u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z6112,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z6853,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R Z7012 u110 110),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4919 u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1893,(R Z5738 u96 96),Z1893,Z1893⟩,⟨Z2859,Z6320,Z2859,Z2859⟩⟩,⟨⟨(R u22 Z263 22),(R Z4069 u76 76),(R Z7190 u82 82),(R u22 Z263 22)⟩,⟨Z1273,(R Z5046 u76 76),Z1273,Z1273⟩,⟨Z2135,Z5828,Z2135,Z2135⟩,⟨Z3110,Z6558,Z3110,Z3110⟩⟩,⟨⟨(R Z481 u42 42),(R Z4546 u96 96),Z7433,(R Z481 u42 42)⟩,⟨(R Z1419 u20 20),(R (R Z5420 u90 90) u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2374 u42 42),Z6020,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3272 63),Z6737,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4811,(R Z7763 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5574 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6140,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3560,Z6898,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,(R Z7050 u82 82),(R u65 Z115 65)⟩,⟨Z1065,(R (R Z4971 u76 76) u90 90),Z1065,Z1065⟩,⟨(R u54 Z1932 54),(R Z5757 u102 102),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2947 113),Z6428,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4100 u76 76),(R Z7227 u82 82),(R u15 Z318 15)⟩,⟨Z1298,(R Z5105 u90 90),Z1298,Z1298⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6592,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4618 u102 102),(R Z7584 u110 110),(R u79 Z556 79)⟩,⟨Z1491,(R Z5473 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6051,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z6781,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R Z4849 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5604 u96 96),Z1765,Z1765⟩,⟨(R Z2673 u20 20),(R Z6176 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3615,Z6920,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,Z7106,(R Z164 u20 20)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4998 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 Z2006 104),Z5782,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z2994 106),Z6472,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4326 u96 96),(R Z7249 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,(R Z5144 u96 96),Z1343,Z1343⟩,⟨(R u44 Z2260 44),Z5959,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3227 u110 110) u118 118),Z6663,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z631 15),Z4714,Z7644,(R u15 Z631 15)⟩,⟨(R u22 Z1509 22),(R Z5518 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z6820,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),(R Z4871 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1813,(R (R Z5654 u96 96) u102 102),Z1813,Z1813⟩,⟨(R u49 Z2712 49),(R Z6210 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3649,Z6959,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37027 ok37027)
