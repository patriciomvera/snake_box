import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326251) (lf 828753594659684388) (lf 90117)) (node (lf 88255274378863047984037892) (lf 819749693805658136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772377291) (lf 9298122896727891165262) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 945830694041518088) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368641532038) (lf 3277149) (lf 1098993765584617508) (lf 92368641532038)) (node (lf 129754989961386) (lf 10469900316) (lf 129754989961386) (lf 129754989961386)) (node (lf 133604958691475) (lf 108858027065356) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 9002839845076273135624) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013756563) (lf 13087014936) (lf 7305757431078695960632) (lf 12013756563)) (node (lf 66524816023593) (lf 102266124582956) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564376788) (lf 882796792805621798) (lf 14564376788) (lf 14564376788)) (node (lf 68727732084829) (lf 936839987327189004) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127537679366701088780) (lf 864770297587499024) (lf 9002902928456405270596) (lf 85837127537679366701088780)) (node (lf 4362575905) (lf 12885688384) (lf 4362575905) (lf 4362575905)) (node (lf 876647) (lf 1062972120760156228) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 846758097832935444) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3506491) (lf 828760191729549348) (lf 1597575)) (node (lf 22542605918217) (lf 786456) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137731786) (lf 1135024762163822678) (lf 129757137731786) (lf 129757137731786)) (node (lf 16980484325) (lf 972858892499451912) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3178861) (lf 7674728331454972461094) (lf 24740957921293)) (node (lf 7583670289) (lf 954848890426392604) (lf 7583670289) (lf 7583670289)) (node (lf 64327135158293) (lf 81370236092436) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 9002893888271801679880) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 927836092177694764) (lf 972886383511781432) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 9150404810258172526636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 122610043404330) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 909828284765110284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 990895282651873428) (lf 756683909751963664) (lf 8117477228414757322822) (lf 990895282651873428)) (node (lf 680003) (lf 14362083414) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 945866978798223434) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 891816085010481188) (lf 10000343173)) (node (lf 12550774955) (lf 981897974504865816) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297862) (lf 1004400582565707784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323242064) (lf 1098953083654012936) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1171591) (lf 3375481) (lf 1062968270456193062) (lf 1171591)) (node (lf 837769598262853778) (lf 7895981175048344272936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007239381) (lf 118757188689940) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693423836756607032) (lf 8117513223126915891208) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 31337759285257) (lf 14227767363) (lf 8117513249515194957880) (lf 31337759285257)) (node (lf 1548349) (lf 963864884700430380) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 1004410481391730744) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 1062957271447273484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 119856431841296) (lf 972892981789605962) (lf 1826977)) (node (lf 5302181895) (lf 927841585239539766) (lf 5302181895) (lf 5302181895)) (node (lf 6912794663) (lf 1062963868517261392) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 7674692292762348781588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1062958370958917668) (lf 11208417415)) (node (lf 59926403964965) (lf 7822176177757792567324) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716473473078771728) (lf 1062924286098661384) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 9002776794681489833992) (lf 16309182643) (lf 16309182643))) (node (node (lf 114358941237384) (lf 3539327) (lf 8707755008982864412714) (lf 114358941237384)) (node (lf 135802102669479) (lf 8043645199630836695080) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 108858027065380) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 91262015537164) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 102265521045562) (lf 7674755365147364638780) (lf 14698111123)) (node (lf 139100906021021) (lf 12214599734) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 990895278490615868) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 990906273405468684) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 954842293356625936) (lf 9003074071839315427408) (lf 4362346513)) (node (lf 4765294601) (lf 927847083871420480) (lf 4765294601) (lf 4765294601)) (node (lf 16644882600) (lf 134155385634932) (lf 16644882600) (lf 16644882600)) (node (lf 3178789) (lf 8117477200926966628372) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3195187) (lf 118758396182564) (lf 155655)) (node (lf 10846928731713944436742) (lf 963864884028997656) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14832771275) (lf 1117005965339394126) (lf 14832771275) (lf 14832771275)) (node (lf 1941613) (lf 1098953083653816328) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3375457) (lf 1062970465587003428) (lf 2885787659)) (node (lf 16040419471) (lf 7084387479601361141788) (lf 16040419471) (lf 16040419471)) (node (lf 133605361344659) (lf 122609505796108) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 7674692286165279014920) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 878296496611885096) (lf 9002857885863061717048) (lf 1220629)) (node (lf 106115288719529) (lf 117659287601196) (lf 106115288719529) (lf 106115288719529)) (node (lf 16644776148) (lf 1004417077253636134) (lf 16644776148) (lf 16644776148)) (node (lf 70926889492573) (lf 1062940778772611084) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736230924) (lf 1116971880478343184) (lf 8117504248913009967172) (lf 85837127663781805736230924)) (node (lf 106115557171361) (lf 116562057658446) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 936857580520210502) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 945837291111481364) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 118759201587236) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 927841584031383576) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 1135026961187209306) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930598572) (lf 747672307484622856) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652997286160605194) (lf 3342701) (lf 9002893904764476096550) (lf 9887652997286160605194)) (node (lf 7583834129) (lf 981870488190664732) (lf 7583834129) (lf 7583834129)) (node (lf 64327135043605) (lf 1004400583371014164) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 9002902895471056437256) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 981891932693938220) (lf 7674755362948341383224) (lf 1677910023)) (node (lf 138001394393267) (lf 7600923344060025405484) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 1099000916034355242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 990893079265738764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 7084324422609508073488) (lf 8707800060372300988486) (lf 270351)) (node (lf 1728707) (lf 14630518874) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 990902975072010314) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 7231952420594004721684) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3424585) (lf 990895278289027108) (lf 1105927)) (node (lf 129205167038635) (lf 981901273039798296) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 7674593206973476683784) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 3506553) (lf 972878685990748202) (lf 1140973581)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771093) (lf 1062930883168165908) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130777) (lf 1098997065461956616) (lf 16712130777) (lf 16712130777))) (node (node (lf 10330428896601853558792) (lf 14631329882) (lf 1062968271664152632) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 9298140892434703007788) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406669852) (lf 936849883938816056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056891) (lf 118760543928332) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 138548129792016) (lf 1062968272872112202) (lf 1237135)) (node (lf 47834057990151) (lf 981884780768084022) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892519) (lf 122610043732050) (lf 1892519) (lf 1892519)) (node (lf 3473689) (lf 8707709960891962720276) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3227987) (lf 118760812396580) (lf 1122313)) (node (lf 7315234853) (lf 8043555121041219354652) (lf 7315234853) (lf 7315234853)) (node (lf 50033618231379) (lf 81370235961356) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867109) (lf 972875385174114312) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 13087408144) (lf 1098997067743658026) (lf 1204243)) (node (lf 1107986675685277862) (lf 7822347321140702724136) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804250415315) (lf 114355585286180) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 107756703219724) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 113262784675918) (lf 8117504244514963456060) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 105565599039546) (lf 139100905906333) (lf 139100905906333)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 990907372917112844) (lf 2056415) (lf 2056415))) (node (node (lf 12953329821) (lf 1134986279256850448) (lf 1062970472834891868) (lf 12953329821)) (node (lf 1477224662940811272) (lf 963875879816708160) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 8255283307) (lf 1099000919389798492) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 972891878654083092) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 828755793682972708) (lf 1106053)) (node (lf 11342766215) (lf 1116987273641295896) (lf 11342766215) (lf 11342766215)) (node (lf 15906611403) (lf 981901273442500692) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314408036) (lf 6567707497755597504520) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3490145) (lf 7674674288259443916838) (lf 11476787339)) (node (lf 15973302414) (lf 864776896805077020) (lf 15973302414) (lf 15973302414)) (node (lf 8929206032956583854226) (lf 14496292876) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 8707709954294892953608) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10182981044251920580612) (lf 13087604776) (lf 7748515317645549535288) (lf 10182981044251920580612)) (node (lf 105565532897448) (lf 136350985551916) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961242) (lf 1062972118746890278) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 936842186350477324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638229) (lf 702640713149677584) (lf 8117513256112264724548) (lf 103914654638229)) (node (lf 140750441906360) (lf 13825343566) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 990900776048754758) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1098959680723779604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 909828284765110308) (lf 2483101701)) (node (lf 101716168335497) (lf 927843783054671896) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 122610311200831) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 882780298319003656) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3457393) (lf 7748569350945473429542) (lf 1140973575)) (node (lf 11216124835160998084624) (lf 1116978477548699676) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 119311307530389) (lf 1004410478975811604) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 8117477194329896861704) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1135014320024813612) (lf 8707773031077955321912) (lf 12282159251)) (node (lf 138001260109995) (lf 864785693971841068) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 936846585403932722) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 891816085010481164) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778267) (lf 774698307187736592) (lf 9002956972751445442630) (lf 778267)) (node (lf 11953940565910645915652) (lf 917600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 1098989367538212938) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 7748461254658811691028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 909834881834975268) (lf 4764917767)) (node (lf 8633913990596238000266) (lf 119853210615832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465169) (lf 1004417075240370184) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 6567806576947399835656) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214731789) (lf 3391869) (lf 7305793452179133595690) (lf 2214731789)) (node (lf 65424767508531) (lf 119858042454056) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 122606686879780) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 828743699054886924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 1597552) (lf 9003074058645175894072) (lf 3959660571)) (node (lf 68723839311917) (lf 1116987273641852972) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766869) (lf 990893079467360312) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007727) (lf 936859778536783884) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 7822284257551779889168) (lf 8117513262709334491216) (lf 1318945)) (node (lf 118211393151111) (lf 864793389479493690) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1062972121699680338) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 8117450179329202356244) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751668233) (lf 3359063) (lf 945870276460675108) (lf 2751668233)) (node (lf 33538124849165) (lf 100066027552796) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 93464864047116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 7231952413996934955016) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570453523) (lf 89619862257680) (lf 7231970451485188653106) (lf 5570453523)) (node (lf 1515577) (lf 927833889731887144) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 14496292900) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 115454224138252) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069845) (lf 117660831187030) (lf 990910677894529084) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 12483035194) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976450695248) (lf 1004417079266902084) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153058960071049438) (lf 129756868476940) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 319523) (lf 981870486713761816) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 105560633245760) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255266891) (lf 74769206706184) (lf 8255266891) (lf 8255266891)) (node (lf 3227943) (lf 8117513229723985657876) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 936842186350477348) (lf 1597573)) (node (lf 8486322021408760414342) (lf 13825064984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906611397) (lf 1135023662652325972) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314358828) (lf 7305577260705321746440) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624500363) (lf 3228003) (lf 7231970444888118886438) (lf 13624500363)) (node (lf 3020234769) (lf 927827291588378652) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045651) (lf 129749620613132) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 7748515291257270468616) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 878301994438541356) (lf 9002893914660080746552) (lf 85771907383428)) (node (lf 1531963) (lf 7822239236948668891180) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 882798991828877354) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 1098976173398310924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413228692) (lf 7084306408210998558736) (lf 1098997069488488516) (lf 846764701413228692)) (node (lf 1597507) (lf 119860995244116) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1098987168514957382) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 7674593213570546450452) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 990893079265738788) (lf 4630618117)) (node (lf 101166412513416) (lf 105559559241752) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967751) (lf 74773166325768) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958095) (lf 945830694041714696) (lf 1958095) (lf 1958095))) (node (node (lf 1187983) (lf 3277173) (lf 972892979373686822) (lf 1187983)) (node (lf 11289920813158002606098) (lf 94569274638376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319301) (lf 936830092729516052) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693423836756623476) (lf 8117504215927661133832) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429905047) (lf 13087752250) (lf 8117504242315940200504) (lf 14429905047)) (node (lf 1126003273486450858) (lf 954857685445673004) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605909) (lf 1004423675128807474) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 891820483057057804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 9003002008747719229510) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 16912449648) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 118761215221840) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 9002839851673342902292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 1098986069003108388) (lf 11208302727)) (node (lf 3020251149) (lf 138546787385368) (lf 3020251149) (lf 3020251149)) (node (lf 7584096337) (lf 122610043125768) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 7748398197666958622728) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 3359103) (lf 9002893906963499352106) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 138549740404776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 103358321360932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018073) (lf 118757188075532) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537361547) (lf 864791194952532022) (lf 8117450201319434911804) (lf 10537361547)) (node (lf 106115557187741) (lf 105565330604086) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980353237) (lf 909830485197799484) (lf 16980353237) (lf 16980353237)) (node (lf 909407) (lf 1062960569982205964) (lf 909407) (lf 909407))) (node (node (lf 6509830173) (lf 8043708236831480463376) (lf 1062968273274765392) (lf 6509830173)) (node (lf 1035941177349128326) (lf 981886979791339578) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644882660) (lf 122610312216668) (lf 16644882660) (lf 16644882660)) (node (lf 3408159) (lf 8117459186528457113620) (lf 3408159) (lf 3408159)))) (node (node (node (lf 756683911430455428) (lf 3391835) (lf 1098992666072973348) (lf 756683911430455428)) (node (lf 130304812884139) (lf 116558702215196) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605092925651) (lf 122607894986764) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 7748461248061741924360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 548888) (lf 972886383109128242) (lf 12013707411)) (node (lf 31339772715033) (lf 92366493712424) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061472918) (lf 129757338239012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 134148203511820) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 756683904919994384) (lf 7674737355146901635140) (lf 51129237020685)) (node (lf 516155) (lf 113262583201856) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 122610043617348) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 1099008059235991564) (lf 8658067553) (lf 8658067553))) (node (node (lf 1400995) (lf 11274616856) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 1135012667536048192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 882780298318807048) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 1098997066267262996) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 846767993437601828) (lf 155653)) (node (lf 10773348921001831055364) (lf 864785690750451736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 981897974907617358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 118756382703624) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368641532036) (lf 3293533) (lf 120960775323684) (lf 92368641532036)) (node (lf 15839232173) (lf 136349911810076) (lf 15839232173) (lf 15839232173)) (node (lf 133605361377491) (lf 111057050353676) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 7231970428395444469768) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161240211) (lf 10939662360) (lf 972880885953560632) (lf 14161240211)) (node (lf 66524816023577) (lf 105564659515436) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006221012) (lf 1004410480183771174) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732019293) (lf 945847186716147724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280084) (lf 954842291477086224) (lf 972888583340376132) (lf 85837127663781805736280084)) (node (lf 4362543137) (lf 12885819456) (lf 4362543137) (lf 4362543137)) (node (lf 942183) (lf 1098986069003329604) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 891794094777729044) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3522875) (lf 909824986230177828) (lf 1204363)) (node (lf 3825541159) (lf 917528) (lf 3825541159) (lf 3825541159)) (node (lf 129757137682628) (lf 119854284406874) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104127590573) (lf 8117233999950018412552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 80999653353768227677749252) (lf 3244397) (lf 7748515307749944885286) (lf 80999653353768227677749252)) (node (lf 4362412049) (lf 9298113862040845713436) (lf 4362412049) (lf 4362412049)) (node (lf 64327672045637) (lf 122605478903828) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 7674737322161552801800) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 927848737165393964) (lf 8117459206319666413624) (lf 116558702747780)) (node (lf 94905178124558541550600218) (lf 9297978762848117375020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 990885382885965866) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180253) (lf 936849882931986444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282853224596) (lf 9297915697060171284496) (lf 7748569368537659473990) (lf 990895282853224596)) (node (lf 1614019) (lf 14362214486) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1004418179181199434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 6789167512429386874900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 909830483788398628) (lf 13221568645)) (node (lf 11611234443) (lf 113256140750872) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 1004403881100640264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 6789149491433807593480) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3424633) (lf 1098997067475222566) (lf 13892706439)) (node (lf 1089973376620322978) (lf 774711501327269928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510599237781) (lf 122610043224084) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130805) (lf 9002956938666584981512) (lf 16712130805) (lf 16712130805))) (node (node (lf 84626873552489231146975240) (lf 14228676692) (lf 8707809059874974351416) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 9298122878036193493036) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 1004411580903374904) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 1098986069003108364) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 9664462864) (lf 8117513259410799607882) (lf 1269911)) (node (lf 6912925767) (lf 927841586313281590) (lf 6912925767) (lf 6912925767)) (node (lf 1958119) (lf 1098992666073096272) (lf 1958119) (lf 1958119)) (node (lf 3375385) (lf 7748479269057321205780) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 1098987168514752548) (lf 13355901063)) (node (lf 59926403964941) (lf 94568469331996) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448465) (lf 1062972116733624328) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 6789203534629336137736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114359947894926) (lf 9663963152) (lf 8117504234619358806058) (lf 114359947894926)) (node (lf 100617327796375) (lf 864783493874843688) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 122608834625572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 93461307228172) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 105564055797824) (lf 972888582803505212) (lf 12550627467)) (node (lf 106115557073053) (lf 12214730806) (lf 106115557073053) (lf 106115557073053)) (node (lf 794719) (lf 1004423675799896124) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 1062963868517138444) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 963849491537641488) (lf 990910679370924114) (lf 6509830161)) (node (lf 5436399625) (lf 8043735284817523802176) (lf 5436399625) (lf 5436399625)) (node (lf 16644866216) (lf 1062970465587028060) (lf 16644866216) (lf 16644866216)) (node (lf 3195173) (lf 8707773011286746021908) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3277107) (lf 990883183660941348) (lf 155659)) (node (lf 10847144904496058220550) (lf 981879282806915096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906513099) (lf 1135020364117311566) (lf 15906513099) (lf 15906513099)) (node (lf 68727060930667) (lf 666607514057605128) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3408225) (lf 1098999263142838308) (lf 5033271307)) (node (lf 16040386703) (lf 837755299040804892) (lf 16040386703) (lf 16040386703)) (node (lf 8929206034056162730178) (lf 115455096930316) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 7748479262460251439112) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 15944596496403) (lf 11274616867) (lf 7305793459875714990136) (lf 15944596496403)) (node (lf 136902151184567) (lf 119858310889516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 1098969576328445964) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386186389) (lf 6198808649475800924176) (lf 8707800059272789360708) (lf 103914386186389)) (node (lf 141300197728441) (lf 117661569302606) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 118757188206612) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3440961) (lf 846777889042399268) (lf 1089541)) (node (lf 2751766537) (lf 100062001020952) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 9298276025712291807322) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 801715503818375176) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 972886382303821862) (lf 9887652997285959254020)) (node (lf 1369129474045837328) (lf 9150566931048665137180) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 121510599237843) (lf 1004403881905946644) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880247) (lf 7674755336560062316552) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 94568939520044) (lf 7748542339243313807416) (lf 3691192343)) (node (lf 103916399583387) (lf 7822284272944942678060) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 882803389875388466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 1062950674377408524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 7600833256674315042832) (lf 9002947965552190685254) (lf 778273)) (node (lf 1613893) (lf 14630649946) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1004423676739420234) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 7305739396888977145876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1062952873400696868) (lf 2617319431)) (node (lf 12550758539) (lf 116555749425176) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 909801897895477256) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 972868788104249352) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973577) (lf 3187075) (lf 8707691958588081111082) (lf 1140973577)) (node (lf 1499191) (lf 102265856147496) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1062930883168428052) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130745) (lf 9003001974662858768392) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345598984) (lf 1335392) (lf 1098997068683182136) (lf 10330428900450345598984)) (node (lf 68723570860077) (lf 94565516967980) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861148) (lf 1004417078461595704) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 990900775847247884) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 7084369458605781860368) (lf 1098997069891141706) (lf 1826967)) (node (lf 56630687883271) (lf 1116992771199860790) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 990902974870536228) (lf 22541666230281)) (node (lf 4094009357) (lf 774704904257503260) (lf 4094009357) (lf 4094009357)) (node (lf 63228026183699) (lf 122605478772748) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 8117369107938839773192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 927831143100301328) (lf 7231952437086679138354) (lf 1812111379)) (node (lf 1107986675685277846) (lf 7896134297435675148328) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 119311441748119) (lf 122609505796132) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 108856349065228) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 113260637323342) (lf 8707800054874742849596) (lf 1286173)) (node (lf 864795044787617948) (lf 116560715481146) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827035) (lf 909834883244310596) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1062964968028782604) (lf 2023663) (lf 2023663))) (node (node (lf 12953329809) (lf 774704900767711256) (lf 1098999269853921372) (lf 12953329809)) (node (lf 180325276237832) (lf 963875880890449984) (lf 180325276237832) (lf 180325276237832)) (node (lf 7315742795) (lf 1099008059235991647) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 8117504222524730900500) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 846770192460890148) (lf 1138821)) (node (lf 15503532199) (lf 12214255640) (lf 15503532199) (lf 15503532199)) (node (lf 14832771269) (lf 9298140914424935563348) (lf 14832771269) (lf 14832771269)) (node (lf 13429734148749317144620) (lf 6789068426640514777096) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624270987) (lf 3514795) (lf 972878685722312742) (lf 13624270987)) (node (lf 15973269646) (lf 864776897878818844) (lf 15973269646) (lf 15973269646)) (node (lf 8929206034056095482002) (lf 14967046156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 9002857859474782650376) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 11543085091) (lf 972885284000137272) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 138550008840236) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 1098969576328912934) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 118758664650764) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 6346436645261274316816) (lf 9002956971651933814852) (lf 121506840682645)) (node (lf 1153027620096901280) (lf 136353267253326) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1925351) (lf 1004423676470984774) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 6789149498030877360148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 936849882931986468) (lf 4630585349)) (node (lf 12416524455) (lf 927847081589604376) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644899552838074382) (lf 74773166129160) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958123) (lf 891787497707962376) (lf 1958123) (lf 1958123))) (node (node (lf 5301739535) (lf 3482023) (lf 972891879862042662) (lf 5301739535)) (node (lf 1466419) (lf 1134992876326617116) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1004411578487455764) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 9002920909869565952008) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 12214255651) (lf 9002920936257845018680) (lf 14429642899)) (node (lf 138001260109979) (lf 9150449846254446313516) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1004418177570586674) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 936852081955274764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 188431) (lf 774698308261478416) (lf 990910678565617734) (lf 188431)) (node (lf 15369674949) (lf 16643981408) (lf 15369674949) (lf 15369674949)) (node (lf 1941733) (lf 1099000918181838922) (lf 1941733) (lf 1941733)) (node (lf 3457297) (lf 972878684514353172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 936856480001851428) (lf 4765048839)) (node (lf 1417261) (lf 1135026961187029016) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 945830694914506760) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 7231889363602151653384) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957261) (lf 3416479) (lf 7674728333653995716650) (lf 5435957261)) (node (lf 31339772698647) (lf 11275075624) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 122606955348004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114393) (lf 846758097832804364) (lf 16712114393) (lf 16712114393))) (node (node (lf 6107144219) (lf 16644333688) (lf 7305793462074738245692) (lf 6107144219)) (node (lf 68723839311901) (lf 1135001672419770412) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353243) (lf 1062972119954849848) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 945866977925742604) (lf 1007711) (lf 1007711))) (node (node (lf 2214830105) (lf 864770299735310352) (lf 8707809073069113884752) (lf 2214830105)) (node (lf 127008023044231) (lf 9298023806540972556346) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1098993765584724050) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 9002893894868871446548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 118761215098916) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 102265050841116) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 122606955347980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 7305739390291907379208) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82814444134824463330082835) (lf 94568939094040) (lf 7305757427780161077298) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 954855486422417448) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 14967046180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 14495809548) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069837) (lf 119857706958938) (lf 1062968271932588092) (lf 51129237069837)) (node (lf 1135011022429847708) (lf 12483166266) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12986944728738600452128) (lf 945863680263340100) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105473) (lf 134154915053580) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 85768349646872) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 1116998268757999680) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 801715503818178568) (lf 7181262891) (lf 7181262891)) (node (lf 3260711) (lf 9002956945263654748180) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 118758664650788) (lf 1138823)) (node (lf 1384489) (lf 14227767320) (lf 1384489) (lf 1384489)) (node (lf 1062970472298791108) (lf 981902372954128470) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484331) (lf 7453151213295266594824) (lf 16980484331) (lf 16980484331))) (node (node (lf 909820593553129611) (lf 3260771) (lf 7305757421183091310630) (lf 909820593553129611)) (node (lf 7583670313) (lf 9298086840443081441308) (lf 7583670313) (lf 7583670313)) (node (lf 51132995624981) (lf 129757338238988) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 972885280778911752) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 878304193461829676) (lf 7453376419664914595896) (lf 954848892909928580)) (node (lf 33539064487979) (lf 7896026213243641315372) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 1004410480452206634) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 846777889042399244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 7600815242275805528080) (lf 9003002007648207601732) (lf 990879889489084564)) (node (lf 565315) (lf 14227865684) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 7748380189865518874644) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 1062950674377408548) (lf 2483200005)) (node (lf 1400875) (lf 105560632983576) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 122604673597448) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211053) (lf 118756382900232) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892722831) (lf 3309941) (lf 8117513239619590307878) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 7084324435803647606824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 117112149942421) (lf 1004417076045676564) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 8707800026287440527368) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 963870385950048390) (lf 12886237248) (lf 8707800052675719594040) (lf 963870385950048390)) (node (lf 1126003273486450842) (lf 954857686519414828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51133398294557) (lf 1062972119552196658) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 936856480001851404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319067) (lf 105562780467216) (lf 972891882277961802) (lf 1319067)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 122610043715664) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 7231970434992514236436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 936857579513495588) (lf 13355786375)) (node (lf 7315234859) (lf 136347495825432) (lf 7315234859) (lf 7315234859)) (node (lf 6510223377) (lf 990866690986729480) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 972870987127537672) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817673) (lf 3383707) (lf 7674737340853250474026) (lf 114909770817673)) (node (lf 93696104730988573316399126) (lf 7600923341861002149928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 103360468844580) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018041) (lf 990873288056143884) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 107214598307894) (lf 9002893916859104002108) (lf 12550643867)) (node (lf 139101174472891) (lf 113261912113206) (lf 139101174472891) (lf 139101174472891)) (node (lf 14832803997) (lf 936852082962071612) (lf 14832803997) (lf 14832803997)) (node (lf 115457138689183988937637950) (lf 1098989367538040844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214797329) (lf 927820694518611984) (lf 1098997070293794896) (lf 2214797329)) (node (lf 1035945575395639430) (lf 102262098362426) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136354878750888) (lf 129756868477023) (lf 136354878750888) (lf 136354878750888)) (node (lf 3440927) (lf 8707754996888236507156) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79174032212100) (lf 3490139) (lf 118761349333028) (lf 79174032212100)) (node (lf 12617883818) (lf 117658213859356) (lf 12617883818) (lf 12617883818)) (node (lf 118211795902611) (lf 103360468844556) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 972878683709046792) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161191059) (lf 1597464) (lf 7748569357542543196210) (lf 14161191059)) (node (lf 66524279136297) (lf 1116985074618466344) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 134148203995172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 828753594659684364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 774698303697911824) (lf 972886384317087812) (lf 51131384569877)) (node (lf 516151) (lf 116561118134336) (lf 516151) (lf 516151)) (node (lf 843877) (lf 990899676537126980) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 747678904554389524) (lf 8658067521) (lf 8658067521))) (node (node (lf 1466531) (lf 954855485616750616) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 954876377143345230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 891787497707765768) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 8707854076080038838292) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 936839987327189028) (lf 286725)) (node (lf 10773348923200854310916) (lf 927836086473162776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 990866690986311688) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3342685) (lf 129756868476964) (lf 1138699)) (node (lf 11476983951) (lf 138548935098396) (lf 11476983951) (lf 11476983951)) (node (lf 120410953375891) (lf 122609103093772) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 7305757404690416893960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 8117414170323392626744) (lf 14161436819)) (node (lf 66524279021593) (lf 113261241024556) (lf 66524279021593) (lf 66524279021593)) (node (lf 136354006221012) (lf 1004411579695415334) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889558125) (lf 118758396182540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280076) (lf 79171279847440) (lf 7748569367438147846212) (lf 85837127663781805736280076)) (node (lf 8657575993) (lf 136352327729216) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 1099000917779185732) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 909808493555646484) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3350935) (lf 936846584397053988) (lf 1597579)) (node (lf 2751782921) (lf 16643981336) (lf 2751782921) (lf 2751782921)) (node (lf 129757137731780) (lf 1117012562409160794) (lf 129757137731780) (lf 129757137731780)) (node (lf 15906676909) (lf 8707529810309797806088) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 972885282792177702) (lf 9887580933094851559428)) (node (lf 7583834153) (lf 9298122869240100470812) (lf 7583834153) (lf 7583834153)) (node (lf 51132995510293) (lf 1004393986301149204) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 972886380290555912) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 954870334929666092) (lf 8707755016679445807160) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 7084387488397454164012) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138003407790235) (lf 1004423674591936554) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180221) (lf 945857082320945164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 94567664025616) (lf 972891882009526342) (lf 270363)) (node (lf 1630403) (lf 136353804124246) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 118760812568650) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 6936741465019331723284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 936852081955274788) (lf 13221666949)) (node (lf 15772000427) (lf 113257214492696) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 882780300131205128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986913395) (lf 6936723444023752441864) (lf 7986913395) (lf 7986913395))) (node (node (lf 1695887) (lf 3449251) (lf 9003001991155533185062) (lf 1695887)) (node (lf 1089971177395601554) (lf 774711502401011752) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771141) (lf 990873288258060308) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 990910674404868104) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330320810210796666888) (lf 14362001475) (lf 9002956965054864048184) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 981879283209945132) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 909828286174543928) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 936857579513495564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269903) (lf 9664593936) (lf 8707809069770579001418) (lf 1269903)) (node (lf 5839052807) (lf 7896161326730020814902) (lf 5839052807) (lf 5839052807)) (node (lf 2023655) (lf 1099000918584492112) (lf 2023655) (lf 2023655)) (node (lf 3408153) (lf 972880883537641492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 936859778536783908) (lf 13356032135)) (node (lf 4094009381) (lf 6715389547731715719196) (lf 4094009381) (lf 4094009381)) (node (lf 14027440272) (lf 1098953083654496264) (lf 14027440272) (lf 14027440272)) (node (lf 2007157) (lf 6936777487219280986120) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 10939924496) (lf 8707800044979138199594) (lf 936836693155233928)) (node (lf 135801968320663) (lf 864783494948585512) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 111057050353700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 101158828146700) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 105564055928896) (lf 7748569363040101335100) (lf 14698111115)) (node (lf 139101174472877) (lf 136351656640566) (lf 139101174472877) (lf 139101174472877)) (node (lf 778331) (lf 1062952873400983612) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1098992666072973324) (lf 2056439) (lf 2056439))) (node (node (lf 6510092321) (lf 981863890047156240) (lf 1098997070428012626) (lf 6510092321)) (node (lf 5436383241) (lf 954868680561950784) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 1062972122370768988) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 9002920916466635718676) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3309875) (lf 1062940778772611108) (lf 286739)) (node (lf 88859811120682653817520134) (lf 94564442800152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 8043744303011894837332) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930661) (lf 6124985639985762959368) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033287691) (lf 3440993) (lf 1099008059235991588) (lf 5033287691)) (node (lf 11409866894) (lf 9297996768450533867548) (lf 11409866894) (lf 11409866894)) (node (lf 8043744303020015894674) (lf 122609640030220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 972880882732335112) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15944596496389) (lf 11275624488) (lf 7453367412465659838520) (lf 15944596496389)) (node (lf 136901614297257) (lf 11543511084) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 122610043371558) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 828755793682972684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 9002947964452679057476) (lf 121506572230805)) (node (lf 141300197728417) (lf 119860592590926) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990885) (lf 1004418178912763974) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 990873288056274964) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3506497) (lf 882806686598234148) (lf 872488965)) (node (lf 31338833158153) (lf 100063074762776) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 138546787516512) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 828737101985251336) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997286160605188) (lf 3408241) (lf 972888581327110182) (lf 9887652997286160605188)) (node (lf 1369155863667114024) (lf 9298140883638609985564) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 119311307530437) (lf 846758100181942292) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 7748542312855034740744) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 107213927219244) (lf 972888582535069752) (lf 5838675991)) (node (lf 138001394393259) (lf 7896071249239915102252) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 1098979471933243404) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 7822194185559232315408) (lf 972892981521170502) (lf 221207)) (node (lf 6778691653) (lf 136354072559706) (lf 6778691653) (lf 6778691653)) (node (lf 7852564549) (lf 1062960569982378058) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 7453313349478921994260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3490121) (lf 1098981670956531748) (lf 4764803079)) (node (lf 15772115115) (lf 117655261069336) (lf 15772115115) (lf 15772115115)) (node (lf 6510223439) (lf 1004413776705437704) (lf 6510223439) (lf 6510223439)) (node (lf 8255332435) (lf 8117315064743311228936) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957193) (lf 3219847) (lf 9002839863767970807850) (lf 1140957193)) (node (lf 31339772796967) (lf 105564391079976) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1062972117538930708) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018101) (lf 9003074032256896827400) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345582600) (lf 1597536) (lf 8707854095871248138296) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 1116987273641721900) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788973043740) (lf 1004418177973239864) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056863) (lf 1062958370958917644) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 9150404794865009737744) (lf 9003002010946742485066) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 1135007169977778230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7748515297854340235284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677860873) (lf 3293523) (lf 1062960569982205988) (lf 1677860873)) (node (lf 7315365933) (lf 774704905331245084) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020456222141603906) (lf 6375637004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 9002812823478508863496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 89619862126608) (lf 7748461271151486107698) (lf 3422724115)) (node (lf 1107986675685179542) (lf 8043708250025619996712) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 115455096930340) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 111055640756236) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 113262784806990) (lf 9002947960054632546364) (lf 15944730714125)) (node (lf 1135012671898730668) (lf 117660227125306) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 1098993765584617484) (lf 2023647) (lf 2023647))) (node (node (lf 105563922071696) (lf 10469212184) (lf 1099008065946943596) (lf 105563922071696)) (node (lf 180325276221448) (lf 981890278326222912) (lf 180325276221448) (lf 180325276221448)) (node (lf 7315742763) (lf 1099008066416705644) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 9002947938064399990804) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 882798990016725028) (lf 1204357)) (node (lf 12282290311) (lf 12482723864) (lf 12282290311) (lf 12282290311)) (node (lf 15906513093) (lf 116555749523540) (lf 15906513093) (lf 15906513093)) (node (lf 13429788193594314407980) (lf 6936642379230459625480) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476885643) (lf 3539297) (lf 8117396146029278461990) (lf 11476885643)) (node (lf 130853293572238) (lf 9298023790048298139676) (lf 130853293572238) (lf 130853293572238)) (node (lf 1744981) (lf 120952655151116) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 7305793433487435923464) (lf 8121147507) (lf 8121147507))) (node (node (lf 117108525670547) (lf 11543273516) (lf 8117450199120411656248) (lf 117108525670547)) (node (lf 136351858475176) (lf 7084369473998944649260) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733439179) (lf 1099000915765919782) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 1062942977795899404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719763613) (lf 92368640737296) (lf 990910678431400004) (lf 121508719763613)) (node (lf 140750441906336) (lf 138552290541646) (lf 140750441906336) (lf 140750441906336)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 6936723450620822208532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 945857082320945188) (lf 1409392645)) (node (lf 11342766217) (lf 963875879145439256) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 122604673400840) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 909801896485879816) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3506545) (lf 8117504232420335550502) (lf 9731956875)) (node (lf 32439284424723) (lf 1134992876326748188) (lf 32439284424723) (lf 32439284424723)) (node (lf 134705007206611) (lf 909808494965243924) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393785) (lf 7748569334452799012872) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159239) (lf 12214362166) (lf 7748569360841078079544) (lf 12282159239)) (node (lf 138001260044443) (lf 9298023798844391161900) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 118759201955890) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 118759872757772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778263) (lf 9297933711458680799248) (lf 1062968272603676742) (lf 778263)) (node (lf 14295801989) (lf 16912449632) (lf 14295801989) (lf 14295801989)) (node (lf 2007269) (lf 945870277333106768) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 8117396136133673811988) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 118760409694244) (lf 9597689991)) (node (lf 3020251173) (lf 7516979224) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 1004418174752014344) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 7453250292487068925960) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957257) (lf 3506557) (lf 8117450191423830261802) (lf 5435957257)) (node (lf 65424767508503) (lf 11275206696) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 122607492284452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114361) (lf 909808493555515404) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107389979) (lf 16644595832) (lf 7674728343549600366652) (lf 6107389979)) (node (lf 68723570745373) (lf 9298276000423524368428) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853149) (lf 1099000916973879352) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 118760812396556) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 864770300809052176) (lf 9002956978249003581520) (lf 2214830097)) (node (lf 1035945575865442498) (lf 927843784262795322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16711999657) (lf 1099000918718709842) (lf 16711999657) (lf 16711999657)) (node (lf 3522845) (lf 7674737328758622568468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 990906273405468708) (lf 92918464454791)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 97862910623756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798484) (lf 7453313342881852227592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10134659219) (lf 107213926793240) (lf 7674728338052042227762) (lf 10134659219)) (node (lf 35737953558553) (lf 9298113868637915480104) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191327264458147414166) (lf 120952655151140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 120952453365772) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 138549404860528) (lf 1098997068951617596) (lf 18143888187405)) (node (lf 1135012671898615964) (lf 136351925076026) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 12987084341976450695200) (lf 1004418178778546244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1062970465587003404) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 1134992876326060056) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 1135012667535917120) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 828737101985054728) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 990910675210174484) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1062942977795899428) (lf 1204359)) (node (lf 2751782949) (lf 14362001432) (lf 2751782949) (lf 2751782949)) (node (lf 120960239354052) (lf 9298140915524447191126) (lf 120960239354052) (lf 120960239354052)) (node (lf 139104127639725) (lf 7674512142180183867400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944059559947) (lf 3309923) (lf 7305793449980110340134) (lf 15944059559947)) (node (lf 4362444817) (lf 8043735265026314502172) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158341) (lf 134148203995148) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 8117450172732132589576) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747794) (lf 864785690951942188) (lf 7674737348549831868472) (lf 116558702747794)) (node (lf 94902964506261946789871642) (lf 819749696624312364) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139035) (lf 936842187357421610) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245805) (lf 882806686598234124) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939732) (lf 7822176171160722800656) (lf 9003074065242245660740) (lf 8117414157133615939732)) (node (lf 581699) (lf 14227996756) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 936859779543466058) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8117315071340380995604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1098979471933243428) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 954876376337989656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532717255) (lf 765686709819359240) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969261) (lf 990866690986508296) (lf 8657969261) (lf 8657969261))) (node (node (lf 1171595) (lf 3342709) (lf 9002956955159259398182) (lf 1171595)) (node (lf 133603213631667) (lf 7600833269868454576168) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 945837291984273428) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693419988264583224) (lf 9002947931467330224136) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 31337759301653) (lf 13087801408) (lf 9002947957855609290808) (lf 31337759301653)) (node (lf 1126003273486385306) (lf 9150539918246993887276) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 118760409694220) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319063) (lf 116557896908816) (lf 8117504252211544850506) (lf 1319063)) (node (lf 5839118407) (lf 864791190456238134) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 990906273606893648) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 7305757411287486660628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 118760543928356) (lf 11208351879)) (node (lf 33538124898341) (lf 92369446043676) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 990866691188293640) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 8117333079141820743688) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170760) (lf 3441023) (lf 972886382572257322) (lf 87970662170760)) (node (lf 101717107957927) (lf 7822284270745919422504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 107758515421220) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 1062930883167813644) (lf 16711884985) (lf 16711884985))) (node (node (lf 14698127515) (lf 100066497790006) (lf 972886383780216892) (lf 14698127515)) (node (lf 103916399599773) (lf 116560447045686) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980353181) (lf 1004418178241675324) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 945870276460675084) (lf 2105595) (lf 2105595))) (node (node (lf 4362346521) (lf 927820695592353808) (lf 8707854109065387671632) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 1135009369001033786) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15436906664) (lf 129757339123820) (lf 15436906664) (lf 15436906664)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079)))) (node (node (node (lf 756683911430455428) (lf 3178845) (lf 990907372917112868) (lf 756683911430455428)) (node (lf 129754989961386) (lf 119857237147676) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361361107) (lf 107758515421196) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 8117396129536604045320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 105564055535640) (lf 990910677223440434) (lf 12013723795)) (node (lf 66524279136281) (lf 1116985074618597416) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043093) (lf 134155384815652) (lf 136903762043093) (lf 136903762043093)) (node (lf 2072701) (lf 846767993437601804) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 9663873040) (lf 8117459212916736180292) (lf 51131384569869)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1004423676336767044) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 801722100888141844) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773096719422698307588) (lf 92366493253656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698537163) (lf 954876378217087054) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 909801896485683208) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 9003001981259928535060) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 945847186716147748) (lf 90119)) (node (lf 1368103) (lf 954857684640038936) (lf 1368103) (lf 1368103)) (node (lf 14027415749) (lf 113257214640206) (lf 14027415749) (lf 14027415749)) (node (lf 9224444023324234301610) (lf 1062924286097981448) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3318163) (lf 134154915053604) (lf 1006739467)) (node (lf 16040419495) (lf 819740900531290140) (lf 16040419495) (lf 16040419495)) (node (lf 133605092909203) (lf 114355585286156) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 7453331357280361742344) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 8707709980683172020280) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 116559775957036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16644776150) (lf 936839988334166054) (lf 16644776150) (lf 16644776150)) (node (lf 70926889558109) (lf 990883183660941324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663780156267462668) (lf 79172353589264) (lf 972891881875308612) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 138551351017536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 936830091722522644) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3375425) (lf 945853783786012708) (lf 1597587)) (node (lf 31338833174537) (lf 16912449560) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1135026961187078234) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 9002677715489687502856) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652990688889487364) (lf 3309933) (lf 8707745999584586399782) (lf 9887652990688889487364)) (node (lf 7583637521) (lf 981870487116922908) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045589) (lf 1004396185324437524) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8117459179931387346952) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 963877534184423468) (lf 9002902921859335503928) (lf 1677910035)) (node (lf 103916399648939) (lf 9297996777246626889772) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1062972119015325738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 118759604289548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270359) (lf 6715389541134645952528) (lf 8117504250012521594950) (lf 270359)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 122610043666506) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 6936804515414115024916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 107762072748165) (lf 3375433) (lf 118759872757796) (lf 107762072748165)) (node (lf 102815948431499) (lf 1135020364117164056) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 1004410478170505224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 7231871349203642138632) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3473785) (lf 7231952432688632627242) (lf 1187857)) (node (lf 1089973376418857106) (lf 9297933724652820332584) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307415701) (lf 1004423673115541524) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554745) (lf 1062968268442927112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598996) (lf 14362894422) (lf 990910677626093624) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 981879284283686956) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 1004413779926663224) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 945864778902454284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826971) (lf 136349106503696) (lf 990910678834053194) (lf 1826971)) (node (lf 56630687948871) (lf 963870383332311094) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892551) (lf 118761349439570) (lf 1892551) (lf 1892551)) (node (lf 3424537) (lf 8117414150532183326740) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 945866977925742628) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 7084324429206577840156) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 1099000913752653832) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 7453286321284087955464) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114359947894920) (lf 9664225296) (lf 1062968270724628522) (lf 114359947894920)) (node (lf 828762948696850582) (lf 9298023796645367906344) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311441748167) (lf 122609103093796) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 103358119837708) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 113260637192270) (lf 972891881338437692) (lf 14698373275)) (node (lf 139101174472861) (lf 138550679928886) (lf 139101174472861) (lf 139101174472861)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 118761349333004) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 79172354179088) (lf 9003002015344788996178) (lf 10805813393)) (node (lf 180325276237892) (lf 954868681635692608) (lf 180325276237892) (lf 180325276237892)) (node (lf 7449976939) (lf 1098999263142862940) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 7748569341049868779540) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 1098969576328445988) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 94565516541976) (lf 12282306727) (lf 12282306727)) (node (lf 15906463941) (lf 963886874932985940) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930605) (lf 6272559592575707807752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3473761) (lf 7453313359374526644262) (lf 5033517067)) (node (lf 15973302438) (lf 7822284264148849655836) (lf 15973302438) (lf 15973302438)) (node (lf 8929188018558074372242) (lf 14496030732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 8117414143935113560072) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46731190542357) (lf 11274838056) (lf 7674728341350577111096) (lf 46731190542357)) (node (lf 136902151184553) (lf 11543642156) (lf 136902151184553) (lf 136902151184553)) (node (lf 67626072694859) (lf 1004423674323501094) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 846770192460890124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 7084252365015470014480) (lf 972892981386952772) (lf 121508719730843)) (node (lf 106115490054304) (lf 13825212494) (lf 106115490054304) (lf 106115490054304)) (node (lf 1876163) (lf 122610043633734) (lf 1876163) (lf 1876163)) (node (lf 141304157634752) (lf 1062930883167944724) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 891813885987192868) (lf 1409359877)) (node (lf 3825541129) (lf 864793387331960856) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465358) (lf 1135043453861691488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 846751500763168776) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3441009) (lf 8117477210822571278374) (lf 1171471)) (node (lf 1369155862324903952) (lf 85769423945756) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 134704738771155) (lf 882786897200971796) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781943) (lf 972888579313844232) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 94568939651116) (lf 8117477220718175928376) (lf 5838921751)) (node (lf 102816351084699) (lf 864785692898099244) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 882808885621522444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 7895981161854204739600) (lf 8117513257211776352326) (lf 221199)) (node (lf 5704818693) (lf 138553095848026) (lf 5704818693) (lf 5704818693)) (node (lf 7852564517) (lf 1062972121162809418) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 7674674278363839266836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3539273) (lf 891820483057057828) (lf 4764852231)) (node (lf 15771984011) (lf 1135024762163740696) (lf 15771984011) (lf 15771984011)) (node (lf 7583965263) (lf 936823495659749384) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 9002758780282980319240) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 3375485) (lf 7674692304856976687146) (lf 44531361882121)) (node (lf 31339772796951) (lf 116559507521576) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206549) (lf 1099000914557960212) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283609) (lf 81366276538380) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 1335408) (lf 9003002001051137835064) (lf 1269787)) (node (lf 35738221912093) (lf 1135001672419639340) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853205) (lf 122610043519032) (lf 14832853205) (lf 14832853205)) (node (lf 1007735) (lf 1098987168514752524) (lf 1007735) (lf 1007735))) (node (node (lf 999887088542466190) (lf 7600923328666862616592) (lf 972892982192259152) (lf 999887088542466190)) (node (lf 127008023109831) (lf 1116992771199991862) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1062964968028889170) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 972885281584218132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751602697) (lf 3342675) (lf 1098989367538040868) (lf 2751602697)) (node (lf 7315234829) (lf 9297933718055750565916) (lf 7315234829) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 14965571596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681444) (lf 6936804508817045258248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 107212048171024) (lf 972878686527619122) (lf 5570207763)) (node (lf 1107986125593821334) (lf 927833888658145320) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441649815) (lf 122609640030244) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 114354578292748) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 116561319559252) (lf 972892980850081852) (lf 33537051025429)) (node (lf 1135012671898730652) (lf 119859250413626) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827023) (lf 936856481008582724) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 120960775323660) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 864776894657298456) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 981890279399964736) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 666607512983797768) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 972892978165727252) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 909820588183601188) (lf 1335429)) (node (lf 15503646887) (lf 12885426200) (lf 15503646887) (lf 15503646887)) (node (lf 15906611409) (lf 1135023662652194900) (lf 15906611409) (lf 15906611409)) (node (lf 13429788191944845590572) (lf 7231790284410349322248) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624369291) (lf 3162467) (lf 9002839861568947552294) (lf 13624369291)) (node (lf 4362444841) (lf 8043708243428550230044) (lf 4362444841) (lf 4362444841)) (node (lf 51132995625029) (lf 122610311200780) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 7674728314962298044424) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 13087637548) (lf 8707746009480191049784) (lf 117108525670533)) (node (lf 136352328261800) (lf 7600878308063751618604) (lf 136352328261800) (lf 136352328261800)) (node (lf 138003542139091) (lf 1004403883382341674) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 936846584397053964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 6862945479326081286160) (lf 1062968272469459012) (lf 121508719730837)) (node (lf 140750441873568) (lf 117661971955796) (lf 140750441873568) (lf 140750441873568)) (node (lf 1892547) (lf 1062972120894373958) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 118759604289572) (lf 2483134469)) (node (lf 12416524425) (lf 981890277923356696) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967755) (lf 1004384089891045384) (lf 131405666967755) (lf 131405666967755)) (node (lf 1958119) (lf 936823494652755976) (lf 1958119) (lf 1958119))) (node (node (lf 9731956871) (lf 3178869) (lf 9002947947960004640806) (lf 9731956871)) (node (lf 63225878470707) (lf 9298275991627431346204) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330785941) (lf 1004413777510744084) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122617) (lf 972891877848776712) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14429642887) (lf 13087719478) (lf 972891881070002232) (lf 14429642887)) (node (lf 846779546229620890) (lf 927836087681400876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555816989) (lf 122610043469874) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 1062952873400696844) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778255) (lf 100065222246416) (lf 1098997069622706246) (lf 778255)) (node (lf 15369543813) (lf 16643981424) (lf 15369543813) (lf 15369543813)) (node (lf 1876165) (lf 1004418179583852624) (lf 1876165) (lf 1876165)) (node (lf 3391763) (lf 8707691946493453205524) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 1062957271447273508) (lf 10134560903)) (node (lf 4094009387) (lf 136347495694360) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 118756383121416) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 7674611221371986198536) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 8707746001783609655338) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 136350717116456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 122607894986788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641107641) (lf 936830091722391564) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361555) (lf 16913031292) (lf 972885284268572732) (lf 10537361555)) (node (lf 106115557187757) (lf 102266795671606) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053766813) (lf 882808887433527356) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 990902974870536204) (lf 974943) (lf 974943))) (node (node (lf 4362346525) (lf 9150449830861283524624) (lf 990910679236706384) (lf 4362346525)) (node (lf 963883583311200390) (lf 954865382027067450) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16711983273) (lf 120960775348316) (lf 16711983273) (lf 16711983273)) (node (lf 3359007) (lf 972886381095862292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3359067) (lf 1062963868517138468) (lf 92918464454789)) (node (lf 59927477723149) (lf 113260167282716) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 101161445556236) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250566740) (lf 7674674271766769500168) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10403094675) (lf 1335320) (lf 8707746006181656166450) (lf 10403094675)) (node (lf 66524816023607) (lf 8043744278822639026216) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571222) (lf 122610311200804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 129749620129804) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 702640708586242064) (lf 7453376426261984362564) (lf 33537050976269)) (node (lf 532543) (lf 138550948364346) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 118760409915460) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 1098999263142838284) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368227) (lf 774711497837576216) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 1116998268758130752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 846751500762972168) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 1062968269248233492) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1098971775351734308) (lf 1335431)) (node (lf 31338833174565) (lf 14630469656) (lf 31338833174565) (lf 31338833174565)) (node (lf 129756332376260) (lf 117655261151318) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906726061) (lf 7748299118475156291592) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944059559941) (lf 3342691) (lf 7453367402570055188518) (lf 15944059559941)) (node (lf 7583834157) (lf 954848889352650780) (lf 7583834157) (lf 7583834157)) (node (lf 46734814781461) (lf 134155384815628) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8707745983091911983112) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 878307491996762156) (lf 7748524324844804292664) (lf 116558232961156)) (node (lf 94905178124558541550665770) (lf 819749697698054188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855819) (lf 1004418177033715754) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 891813885987192844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282853224602) (lf 756683908678221840) (lf 972888583474593862) (lf 990895282853224602)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1004417079669555274) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8707610881700160389140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 882808885621522468) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 963883575726948376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 1004396184519131144) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 1062924286098178056) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892706443) (lf 3252619) (lf 990910676418134054) (lf 13892706443)) (node (lf 133603213598867) (lf 7822194198753371848744) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510599237829) (lf 1004418175557320724) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693423836756623416) (lf 972892977360420872) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 31338296188949) (lf 13826023502) (lf 972892980581646392) (lf 31338296188949)) (node (lf 1126002723126591642) (lf 9298113870836938735660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057749) (lf 882806688410271800) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 990899676335603724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319055) (lf 117657408552976) (lf 9002947967751213940810) (lf 1319055)) (node (lf 6912860231) (lf 864791191529979958) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 1004423677142073424) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7453331363877431509012) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 990900775847247908) (lf 13355835527)) (node (lf 24741897609229) (lf 7084306414808068325404) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 1004423672310235144) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 8707628889501600137224) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233928) (lf 3506559) (lf 8117459198623085019178) (lf 936836693155233928)) (node (lf 101717107859607) (lf 7896071247040891846696) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 122608700391460) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 1098959680723648524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627475) (lf 107214866743354) (lf 9002902924058358759484) (lf 12550627475)) (node (lf 139100906021037) (lf 117659958689846) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135028616763703452) (lf 122610043551804) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 118761215098892) (lf 2105591) (lf 2105591))) (node (node (lf 6509830169) (lf 954842292282884112) (lf 9003002014245277368400) (lf 6509830169)) (node (lf 5436399685) (lf 927847082797678656) (lf 5436399685) (lf 5436399685)) (node (lf 136354878750888) (lf 134154915053663) (lf 136354878750888) (lf 136354878750888)) (node (lf 3522847) (lf 972888580119150612) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368171745412) (lf 3244381) (lf 1062964968028782628) (lf 92368171745412)) (node (lf 15839109290) (lf 10469769244) (lf 15839109290) (lf 15839109290)) (node (lf 120410819158163) (lf 122608700391436) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 8707691939896383438856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 10939531288) (lf 7231970454783723536440) (lf 14161207443)) (node (lf 35737953443865) (lf 100067101294636) (lf 35737953443865) (lf 35737953443865)) (node (lf 136354006221012) (lf 1004400584578973734) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084845) (lf 882796790993436684) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85835946946058649289785356) (lf 819734300642705424) (lf 8707755023276515573828) (lf 85835946946058649289785356)) (node (lf 4362575929) (lf 119859653066816) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 1062957271447494724) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 828743699055018004) (lf 8658034785) (lf 8658034785))) (node (node (lf 10773348923201055662114) (lf 11543085080) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893197963) (lf 963883576398102606) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 936823494652559368) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 9003074038853966594068) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p36589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e1d4848a843307dc10c425183f20942160c1fb05810b160fd82c489270ea4249448d875212321edc3a507b513ee2b684fa89f315b427c44f78ada13da901c0bd24050b260fd82c8858707ec16142c783f60b1a1eec3a507b90f661d283d887ab0e941ea43d7874a0f5a248c3a9092113ce2b684f289eb15b427a452f8ad614ba295c56b0a5514a62b585288a5b15ac296530f874a4c3a974c3a925d14b6e0fc92daa55707a495552498ada492293ac1fb24e918660fb8618a63f234c4688718a63b16d4344531b828e4c6644687c7918a1f1a2e6c2190b9a0a4298bc0fb02411f663ec81b8a62b16543444813918a204a854c673107222ea7cbcf9721514c4e3df88baa6231dc414581cea61f01942e983dca61b030405e8028a147158c3c3857493ab0a6414d89d49f373e6c250849d1f9d3e6e7f784a9231d123e1d4848e9f2f3e5c7cd84a921453e5e250849d1f2d4c2e0eb8345261305440c1519189424642983c5b30bbd4c160ec9303912a060c3eac8310fa94c060aa86e708d214422bcc5630af10ee602183b8a5ff158c3bf85750d724bf644688c3918a230a97dc56303b215042ba52f7a5ee4bec0bd817d1bdd4bee71181771c094be62e485daa5ef38546fb81791d1d479e7fe919b093e479a97ac75f0eca1cf2247c661091d42f60ac8198a1533e8485e849f21514bce6678dd5093e3612247c105091d4bc61d386050b4520062f680890b0e08f444f882510014bbe07d849080f300640108078a5db174497545038ada140a975c05904314ba62b5856d091517462e885cd0ee10ce61208338857307d415c52e7875203ec24752e58dde0cea971c3a9091d1e9644387a4a5c3010403f52df874a171c1ec52dd8dde0cf296dc6050132094296cc1e701c54b5e0f4838ea5ab0a3c969c6370c66168a968c1f3011208fa967c7f90f4d4b3606980d51be94b2e96592cd16b20c0c5b252cd85ea0bf45c252cb944a284c17b8a16a5931ddc38c52c78ca6195c19f52c580724b02961c1f3011e08fa960c5a9076120e64438838a57f03bc01d84a12496491408847bf910e1efa95ec3050ce54aee2dc87370d111f0641287c0a5733b04765849d1d394ade95b84a709363b0a95bcec109423b2a95ac5930b2a1bea959c58b0b1a1bea905c5d324154ac62d985c925094abe3c58742a55b02e407152ab86ce4aa63c58394a54f1dec1c352a58ac61e0c22f8576a54707ac1ca52a1811249a2435c5a710d54a7e3fc87e0a53b16cc82b529b8c7e3a5a94cc63f20a54a5e94287890ee14a5636586db0ee14a4e047823c900f232c4035291a52216bc2d5919ca523415c2d39058a51f4a3c8c585ad23c14a3e2d385a923194a36082849285af0dec16b528b8ada48340148157039d4a262b1857703024a1e44587cf91a61f3a942c6eb0dd2168a905c1f724154a0e3c6830b072d039e0f580e6a503054c28944458ade0314222527f8de211f429540e18172038293ec82d1123224c448527b86ca1cfa93cc56b0df21dc293bc6810e8149d63308105058949ce05c81a383d603720d0c1a10376068a932c58724ca185a938c4a901da044a937c27304091e4e2db91130b6a16cc8a487931e4d49b63d087e48f8721c446d87c2a4d71c3430b5269805a033c05352678b1e16241ec52659142232c44b52638e1a129c33a5261847609fa92fc1ef006e497a451c5eb0c25214619581ce8f4322fc451479d8f3a22e433a4793a06e09d401b914b03de1694102839b0b4a163c2c687e10fd21e4c3d0885110720ec49288495094612747d99147227e03ec248850b0a2a44b404585eb07f1497e13a8204a4bb1ac409c82eaa4b721444658832a4b3033473d525782f202aa92ac01b002601ea929c85111961f82928c5ad007a12a41d8524f8cbe1be4163524d894203bc089524b8b5e0812924c6b1027213da923c113248b1f9c3dec8ab0f79490e2099136a483214446587a6a47f1b0c3668770a47b05e4056523b825a1a640a592398d7e48de3e58893119148d60df81bd05261dac176523386f604ac34d82d90d7e204446d88c082471bb4295411d8246005408e4083810609a41338e06810737c41378e3e8103020c0088080a4631764917c6c90db21dc230cc5c904660b7c03082188c2b18642be8614a45b48a408c522b8bd6185a914c0f701ea073a222c63908891d1e2b7863908911d163a2875d0e8d47e60fd91f88fef15bc22247a38f461fda421c8871085489e45b92259196214241ec79310791fe646587f8800b001400085ed047921ae3878616907f1e74435480b8f3a202a3cbc797107d488e42a88bf10d1488642c87fea43f185c90ec851119622823f7c8cd0fdd486e2da85b720b121663d088588ff71fbc46687faa433131c90a52178b6e3ba23f6c8cb0fd948561d183b8a42703ec2588120a423223c3d9c8b30f65483e0f3819aa41b04cc09b8028826b04d40988028a417019410c520983d20e52903c0f90589481603a80770051480e3b0869184860a42345c6910b1a1a2a78ac26904ce095478a5201a10a09bc77951ffa11a09bc77c51fda226125c89f51fb9e52033473e51f981f2195c16251f7837a070c0cf51f5837e07140cf51f38946125c8a2420183de08028f8d1f123e600b40188ecea3e747c470580371bdd47c60178035007637c28f7c1e5070d) (ReplayFast.packedGroup 6 0x13925d6c52d17591d465db8bb308b21d4499c8367170a0da414f8b10a6af05749ab533997762ecc5db9383271a2e140f2878326fa2e1499c834112aa254c466829f26fe2c429c6c7830ea20d8c588860f271a0d645ba86e503ce0d0405c927300d228940ef8579111a222c3e388ab0e3614d45d6856b02ba073c0cd8125021205129c6c75106b22dd437283410a621c6c46a938b912215c29c1cbb7138e4e0c1548b84a7071d441b19382a70f2894178830916ca04ac9c2c1e300da4de62bc931902954afe3c192bf25491d465d98bb708b22edc99c937916220a7c5c28751270a07ac1cb830916ca0bc45128783270e2a0a9c4c28d052618cc1285387825607642bc888d0f8e052c03492728ea34de458887510f160a7c5c25385938e2edc9bc938385422c429c0c2450c0d4de69bc8bb2a6ff02e417892cb26fe083c03b8238a66b0e1c99a814aa6ff0bc4965820f051a0a4c121876b26f704d41765379976e11649bc8a830ea20d941af8b75176e2e143c2815103ae4ce41a080b90af2222444a881b105e4dec418537d905a22442bc537b85e24b2c107828d052608ec3b5831d05660ba29bccbb70ea20d945c282a9138d4cb622f85788ea32eec5418bb3265a2c443a88bb6a6ef1be4297475188b20d042a1860f0ef207643a88576a65b4cb45db5375877a4dce34f812f09c94da637281510a861de40ec88891116206c3e788ab0646061438d9233011217b430988a1268f1fe411e532d95062eec5d9854303b24cb41b7845906822e1415489c70ef24ce42bb8895105e233412080b9051a083c965532d8a861de40ec932d138e07ac9b49346a65b150c3bc932d25494dc634e82b8a6df1bcc0af82bf067d4db605c936b84820a4246bc7cf0fb11f563ea88d6a6d3112c07180bb089e2e4a9b3c1550dce0c8a789cf1304ea439a9b2c1550a254b6605c92d8a6c74afc2bb53618b8e11029afc1d314494d7699b8144a6b7057429653598c1210929a4c1530a7a1b8c289533995ae2edc99c9348a6af0ff429653558b5609d492f9353a4da185a9a4cbb715ae4d245dd5343a68610ba9a8c45917654d3e1fe934d82ce1be4296534b821e060a9a4c777054e0a6c15289c716222e140f580b906c6038c541844b1766150c0ec9347a65a15da3a8c88b111e22ac458871b0ea219029a2c0b905214d0e1f78422a6831884342873ca67f4a1c0c2533da4fa15da99dc62708494ce6152829b170a0d9458853378f9e1f1299ac7cb10594cce1de83eaa66318e4148532f8b924baa996c88b1156222440d834106ae2dd40a886e506461c6c995c23b0c1209fa994c83f106d4c063718510a5db045c0cd52c1a64a4afe38d92b19156222a953c15d17594a86261811ca52707a41cb528980aa015c0e75281801e1f6a93bc1b9113949c63bc926b8a864c92931c8231129492e0828661058d48f6008801d024148ce38c85a70e3520060f988008b9b07dc2e651ef83ee4bb24eac1d9251115d63bf857491c300d491e48df8b4e498a46ec5a724d5236e17e923291b30a5c4ea48d38aca4c02468c1f7256123361bb92a6919707bc95f48c587364b0245fc5f3252522e613192a09167159494048938076492a443c03d24e121ee3c4927683fb07bc0fe423f83e608fa11ec1f304790fee1cf83fa8aef158c2bb42d986f60b62106c1f10419082e0f8820a841307c410443f7873e0fda16dc37b05b50c7e1bc831e840707bc10141ff83de07fa102c1ef04090aee0fa82ba90630ddc8f7438786ee0e1a1d8c39b076111c61d08470879b0e741e6446d874211b223ac3a108e911be1d0846e8a271594289442f8ad210ba3ebc8310fad20be418882e904720c441148179062205a0dcc89303711f4e44987d290c7224c431484d912621ea3dac8930f692096449884c8f97224c3e547eb904a1faa3d8c8250f61203e412880e801f221c0074883910e220a432c88710c91ebe44387ae90db221c43648b1916622c2430c8b310c1212e459884a90eb231443a4849918a2122079c8d301e522ae46988d090f3234c43c481d91a6207244cc8db11311e7e46d879e90ef236c43b487191b621c242ec8db10b9206e46d881a9023236c408489f915622e2440c8ab11012066455881890ff22fc43f4855917e2152402c8bf10091eae45f87aa9007233440147df91961f7a3c8c8cb0f21219e46588668eb723843ad489d91be1d6a44dc8dd0eb5226646c875a8b0f226c2c348979132161a3efc8970b0d1f7644f85868fb722742c341b98fba06e23ebc7df03711ede3ed81b88f3f1f5c0dc40f38f6e03ca007c79f001d1e6e3cd800e8f331e6400747958f2a003a3c8c791001d4c9e2028435084949be0f785a724dd0c961bc8324863b0de418e432186f20c82191c379064514462b2851089c7159c27144e58ace1392219c569086510c62b4843087eb0e7c1fa43f9873e0fe21f9c39f07e511ce1d08472a64b158c2ba45718ac615c22b9c5630ae5428e0f290a287730e8c1dc41238ad6048a975c1f725d54bc60fc92f0a5df0ea4977529d8b6e4a72952c1e325494b0e2f992c2a64707ac956528d8cc24a32928c39b24a1497e2d5925ea4cf016c933524f83f6493a93fc56b24fd4c862db9218889315bc22445278ad6149a202c3a70809481e0fd9206888715bc22144418ade1102223c56f088d)) (q (ReplayFast.packedGroup 6 0x51862db9214a8bf16d4346545d80825122a2dc7350d15516632a87350d1d515e53a8a73068e2a12a2ac03b02224914101545389ce4b9aa28c4e7289f171c1ed544d8c9e512e0788470a89303ec08f5447943e14d451354458b7a13141dc5443840a5106339943f913e1f9aa1ec4d12877011490a54398b7a0ee2a1bc6490ce550d62db83b8a5df19549775433a8660bcc17c8a16a86727e417a8acca8630de43728898904f2044413542f905e1d6aa16c59507b250a2a15c1f903ee0a3aa14c48709f5196e32f865aa84f1b9438d469180524c343485425807607f2a11c2910526091410985a2a84306fc3fb40938126107a430c1e3016621842bc541f83ce067aa0ec1670df214aaa0dc7890d021b7a9e1c77927854ed60ef806d08b64ed2a0cc0b5016e00a2a0bc151282b1b9419052dd86be4b72a09c6af05dd50463bc85350aed503e0ea8889111e1e7c3d9816d01ad50361b18394a81707aca04c30f2805501e096869909c550163f587dca8071e341cb48178af24ffc40b8894a80314f429d8c16a67f07640a98537267e4c929f7c2fd27dd4ffe17e812b0d360b629fec26f04d23b925a4cf2b04ce40ea534ca69169214dc5374a698a6a150c5345201a40209a41338f70a7f704e427d49f58a6a27d29fcc6e326c54fde0ef814aa7df04ac9f753f5820603fc0e753f3808601fa9f8c013003601fa9f7c77f26f3077c9bc53ed8466177a9f5c15b039d4fa60ae84010a594f9e2ad83b508494eee03693baa5db156c97693c900514f9631c80c5088d0b5e09782d6a7c7064491453658dce4d929f0c369275d4f7e0ad92e48bc7195c34645e18bc216242f153dd8182085414953db88ee13da9e8d3d102c20b029ecc5b90d114ece31c93b2a7af0a340e482eea7ab01b40a553d1a4ea4f4416153d38c0609429bfd37f03054f4632f852aa56314fc95853cf808201ea9e6c13105cd21862178861111d4f2e2ad93c982ae04540cd53c781f20b029e2c13909f14ac696492b125494f0e99292b10e314f0624984d88eab2174438875508614d8e3bc9362a77f0a4c108821506294ef69868292a767031414942d78d3e0b5a9d5c44525b62eda9cfc04100f64e7600e8118a733030403d47b78f6e052a99cd33910bd4e4e18483970ebe1d84998537f8fa620823dbc7c70f6d4d7e1918513109a20829a8c12b028d4bee107828f051a1dac97d528b8a9e1d843ae80c507fa0a4c2248527042608449455331841e0a4c97dc1c905d94a9e2e9806507b54a2e23b83daa17b083c1744b7586ae2dd25ddc241176f03149984bb38f6220ea5d6c00f0ffd2e1631c8464815f02bc5db4b11808225562da895495af01049448028950745d47e284a922ad1dce9589324815f4d44057475183b2043c9d992fa815f02bc3a892d90ee52556268921492a703e408f47518ee61d444a993b9170a2554588829f176d25563a893af12a72eec54180af26be1d444a98b1106aa3ccc133904492a71dcc5db8bad170a254c1a988cd176620b444893a092a72e144aa8953054a4dfc56b4bad8ee602bc9914181821e06025d2c87911152e4e3e9882c96eb4e741208395037606fc9cc4b658ece4daa0acc871111215e2094c15702b24812093c129024e0ae43cdc80b0f35289611d874f82a22eb20a7c15702b200a2057cbb3015e077c51240af8ee62edc5d987830ea225544a980af1506079c0a78b85054a0a7c56b8b1101720374034807500ee28949bf8579111a1f1c0a5814d025a04245d290bd2515053e3b980af1506079c5d987830ea24b5c955839517761d849538577111e22c40a78b1105362b5c05c927304620a4a0a7c7510ee6118c5c9862f17661e0c9d58640815f1dcc5d987830ea225544a980af170a0a9414f8ad716224dfc2bc8895105e20c41a2835316ea4e7c5dd40af8ee62ecc3c1875103d64ee41ca8bbb0ec2150c9d0888d1112222c409881b11561d3c588814f015e06bc9c9414f8ee62ecc3c1875127722eec2a193a1111a204c44588ab0e9e2c44444885d08c62e4c317842f07de053a3a7c75103d60e543b093b917760e3c14d83550c1e2b5c38d80b90e9e2d94149414f90361d449dc8bbb03d60e543b0875d277a053c05c9393a73a0a445ba823b175b0d349c9414f829e054c5d653bd8ea2105c14153bb8256052a9dcc1eb25514ede0ae819e8eab1d5427253b58af24ece98c814ca70f185c4e3c7b111511dce5d989c70ee61d445db82a90f060a9c5c28ad7270e4b5a9d8c6a90ee1196e32d877096cb0bc4103820f16ca289409582d8a75f189c14153ad8ec20a4a9cdc15b27354eae3048282a75300e405553a780b601ea953c7510a6214d4953819ea74b1e443f08204a74719443465369869a4da29d0c5430ef215da3b9cbb7138e2a0c3b982a715ad4e76120875d0ec20cf40e2936a8ee72ecc4e38773170a4e744e3539f8c4e4e529cec2a9176d4e56120827c8ee71d44512877317761e2c1c882f106122edc5b2812b0f064e123b9c773037e06ec0ea85430ef215dc5db888910361d449ca8355069a4e7458853958ea20a845889395273b2dd49cdc24127334dac9cbc76706794e562a186e5257e18243a882a116220a0411d824116ea05449c9c6e506451dce3a88395071e1dcc9c353918b7a48529c7c2671e214e36425888ea70708d46ff533990ea) (q (ReplayFast.packedGroup 6 0x54009880f0afe190c3278e6d114e3a4c7308e111d66103c20684071d9a3b2c75e85d30f4e1fe41638319064e315a730c25304ea097c7668e610bf6549a708c08b076e010c01583c71c82203c2bf85851cce05e4765841308323af47088ecc9ccf022c1f783b7008600ac407858501561e9c91283f90a1a399c7654c57a5a23982453c2712a3d203e02183b7101e3acc72083c701de00ac62b82751d9a106476581790a1a229c0894c5780860edc4078eb301160f1c077802b1cce3b2c0bc850d18ae02aa733c0431d66022c720802b0826106475e8ecd0b5617ac708d48f24bd315e23988670f4d203e02183b71c820f1c077802b081e10347668ecb02f214122e9c0d311c11416923925e876f0f1c07780430056004c32384a1076e105420784190ba607bc282817918ae49343dc87bd100e1f9c449825304e2097c7438e550bf6094418c83270576399a282c5af0942191c077880f10de22f423886730d6613742828ec4901f07bc32380ef0f82203c3f5952311263a3c129825f1cba17ec1288319064e0aec7354c578942191c07781790a1a4934453c47310ce1ee22e9c0ef1c6e38d471e808b02f21434239886f10d21ec442a887f014a0fd422a8548876f0f1c250864701de010c1d083b70b7e315c71f85a7114e11c4434883f10ce215445b88df1c7a104c2068e371c6a17aca888587085207c471985d31c51229e2508647008600ac00884dd114e22dc45d92250f7e49340bc8e3d0826103470848a78b4e010c4534e119c6e38d4a88842708520f5c71948a789ba19cc35988a698af16fc250864701de010c01583a103de16bc708950324be1f843f487e710ce1f7c3df889f08e211cc2f385eb0bd2493446f86750ce6159c45987050d32213462b889c9c2316bc0f780431c210ede1e38043076e38fc0f785af1c2338443f3951c9c23128432380ef113e20fc33984710d6613742828ec6914f141471d43b78b4e0f1c021802b00220edc453826f294a38f4209840d1c6e38d40458e112a22216c91287b11142029c22e8612a94b2374452889f1c4b191c46f4e11884e10a41ec8e32914f00ac1e38043076e17ac71a840d080e38f471b826f0e1a229c31f8614914f05e4a8688a6876f169c2508647076e497c3f3889f294a19ca1e3c3b70086011401580110742382c71381ef0b5e191c1e384130832103470e8e251c3609d4708952d2a22109c21483d91c3154b6a96885a9c2317ac2df85c7112e386442a84292a210f1e02280431c4e388c24c8e111c4a0f1c70e80e101a618fc4f0552d8fd60804a92c21b0bb9384602180451c4612643238e0b0b5e07bc015801300220e842078e1b01161434a928e1107f2215c42c883f0fb611b42df84dd07b60f0c70c4e118c8e17942f98e0f04f2094418c83271c2203c415d94e5101b21b440655259c2a4bdca92552b8fd6497a1e3c043008a382c13a86470b5e07bc00883a1080e104c70d8e23011617ac38688dd0a1a499445085bf0742489443387df07f611b421383c709ba0f7470c552984e20812a93c32704a154962d7827129020812a91c177249954863768526aa3f05dc9238204aa3b099c449551b819e02b2a8cc4272a21545e04580a6aa2b14243528500aa270c9c16355118116543e2f583f6aa1b1efc92652d18bda098c968550b85ba0862a84c6ef0e7d1e5610687ef0f29541e16e82c4aa0b1f0408855038c8e03bc0f7827511261f843f38867113e5406238867309ba1acc28254ff8d624fea90fc08b0bd6487c1fb54fd806e00c46fc54fba6520ec2a7cc21d040153de101820d29eb1fbc3f154f38fd220e4a78c03f0b620ec2a77c7870aed221e15d8887069a19d2a76c5af0c92080c15c94eb900e1f82a74c5b50caa1b4c34654e581e25392a73c5b1007e0812a61c5b1007e530aa72c64f08e5538e2dc868ea9c3002c15d54c3a9860812a6fc5ed0c2d51662dc9458a9bb1b742ec54db913e2292593c353164d536608987bd106e0ec2a41d4831175535e2c5859b0d0d53562868472a9a7171ca4554d18f221ee2a67c7ed0415533633993130225531601f94c4a997530c10054c98b661762a63c04b028201caa62c2032987520c3f454c184ea0802a5fc5ed11b952f6045850d07f152ee9368612a9732fdc10054b78f4e48941fb54b58caa4b8aa59c5b5098a4852a58c0ef022152be2248464a95b1c3491554ab8e1a524aa54c6d30a11529e2d994a58d661762a51c6d30bb1528617e8303162948de91b8146a93f16e439a8686a93b227c3395433a8662b22a4dc65501f612f497154998022007408f54978112029aa4ad43f11bd26062f983f692ff25fc17b8980a92716ac1029491a4da48aaa47c7e10fd21f9491287af0f420fdc05384570c2552360459480a917139ca44c05b07b5521e04785f307f1521604580aaa90720e41d854818fd21ebc055547f8fce227c337547d8caa1a1aa3dc77511b551e6082866105914c860229320a8ef07f45fbd463014d2efe5fb82fd177d51d659982f5164151ce32480ed28e60ae440688070f7e22dc08883030ce551ce17b82f528dd51c632480ed28e20ae440688070f7e22dc95ed2bd022151c617c82fb28df04449898672a8db195c161546b868a2ddaa34c8dd138e02aaa33c08901555196011811ea8c71eac3f24955808a2552a20d4410405) (ReplayFast.packedGroup 6 0x410a536c0cd1dcd22ce3b088b316a626d656389b5054a4a8c59a48b38b6e0bc43b087050e1a1bfcb098ac511662cc41ca81eb141e26cc03580811c5d22ce15189b3017222cc2258b4b1062079499e48b3a092038420f80e300d20fbc0e881e7070e283c5368b4b105a1d444268b3b1166153c5a356138ec2583c1ca81eb1dce0204b088e2eac1f2c0c1528ab8ac170a9c1548aba8f531ea440182aa936b2b1c15389b4a097412c2da960b2bf240ec1bf876107222c0ab05d5f92c15226e44d86beac172c3c82587670ec21cfcb0582371c7e584c58182a92c1e2c4ab0bc46520ed585605c828cac271d841ca81eb1dee584606689a4ac1f581c4d2560d911e22c4320560b8bc21b7484256098606288aa68d4d10225581e93980b9160603741a981e714c558160dd81c501b9580e0f38198ac0304b49bc55ff80b60f6215dc64901da0aeaafec6392b7d57ee21c95beabf357e4136826b1ded57e6773826f2095499e21c9266abef044c00580aaabeb079c06e55f381da501a529c4a114a5141601b85048d2350ac3485423a5a6508a9dfc0c1277d200613188008cdb169c33654c7844e531a453c037114d15d63ba8574aa3700b4a8d53f98a6a4fe2430c45510c14eee0ed93baa70b116c9c255c58b865712acdc5372b35530601b94c0abe300ec10155ef89365352708c1ef1c2157b601c83b0abd716a491554018a6e50029cdc35d27354d062ac9340abd31dfc46d55e184c65782a2cc4b528b1577611a95dca7f71ac49fd4e6b8b7a39aaa7ec03f29f950a63549428a82f0d34a0b54538962514a9f4c55527d14e860ec93a0a6af15549ab52c587364b1245fc1f3117d224e0f7889290631e1c41852ef897a4bbaaf3c1bb038a038a867c26504aa433aaf2c0d301aa37c2af1c36d06ea056c19f559589425652af0c0890bda08f2aefc041023d4f1635893c4abbb16d436992f8abb7170c2e28770abb307bc3c887e103f94afe2a192bea81b07a4a0655d782ba14aaaead1b3235a14348cf49d993b2116c2288c0293b3279422689d8aba7010c03d55d180e20be49fb55cf8b2e163c2ec542d8de250b2ae6c06307ad572eae583e507c645eaae5cea507be3a6aae4c1c3037a066aa16c15d090615542954c07803a04cca1649dd93ba279c228845d180d279e4ee89db089e279aae3c5fd080957162fa85b30b45277622d8459089a2772ae1c237010157062ad8555092156fe2e583d8ab7b1dac2b6813709f256ee02f81ceab7356e406a80d31c0556e675b80cd1ebd56de0f380b7039d56d60769246ab67196c16355b18ade02ec0e755af83ba051a9fdd3fb027212bc27c55ad83ae07840ee8976ab5721fc43455a994ea2dec0878a16ab4f0d949dc55a58c62168aad1c0b308ae18bc21855a1aa22109c232559f8ec21d9c39e559d83d20e4aacdc1532b2d56660ec8182a823078c22a9410ab2f07640c24a5785ee0bd452b55958076294a694cdb32a6234a2a03c649057105663bf81df02b2501aa6ac0ef29a9564e32b8688a48f00ec9238202953b2a7454f5591898a54baac7cc6f02f233daac6c8711181562e3bf933e878f14341e394bca53f07bc449929f117d4b7612092dc9087210c3f4558989363722ac3c0230809561636b9560a48b4914abd5583889a2ec2ac0c4a10ce555fe57c844d15e155f6a1f8202aaf700ec08846118f421842abcc4950a0155de02c93f2995332fc9468ca89b5f065c08e4c7398e654c46424c299b5e14346e84ab598522ad2abac17d015555ce25a94a48cdb1c34336412180460482ab8c6470ce530a661485371859349e13a825f1a4d55be07c8118aadb130ca97556b8c8e1f7aab4c1970ad6133c26f55678bf60942a9dc4b72a0511ae3c8846b0fbd21662b6856b095a54ea3edc01524290036286839f297a215c42c883f0fb6003423955658ada15bc686930f1b1d558e02082312a19542e2b6856b2a1555862b68506aabf0114aaec5bb2429556e687930f1b25556624b952f1af1555e2fd8628aaab00dc10255538a1a5392aa8c6572a9f03e416355138cae544a44dc8c31135294e3238a53249955362b5856f0852143454b554ba5fa1afaaa4c04f0f21551e2589502aa8b192433a5543860a48eaaa0c56d25a219caa9fd25b118954f62f5850d07e554ee24692e9002a163490a553989725292a9bc56d0ade4ada3cec79d106d54d625d9502aa6712b41dc54bf84c652fa551c56b1546304c29b8c16aa6315ac2b784e18132181420244df8e72157a216c657058d10ae27084df085a10ac93b5505aa0a20eaa97c56d0a0154b62b6856b2519532e2b6856b0ade0f541eb859300361012989c32706d5296601f94ca94a74c4c33a49f593ea2964528854314a5296629b853d14b1549e94684d8aa470e5c5f4551f918a2ecca8b47998f561e62a8ec1a70af1543602c807eaa1703ec24955038ada15aca4754a58caa4ba2a47c0fb09194a361d4928ca5a31acc28352b780b60f5a766c82b1cdb230c35f4a9d954614d454e45758ac614fc335857525fa1aea4fac9f113ea27ca735c4b907710ede1da83b69ccf014c1054e618b92542a708c2751125174e12f8e5e878f161423943b7808600ac23383c7076e39042e992b7082610642068ebd1d9a3acc13a85ab18af497c407c08b0bd6523a2e9c043076e39041e380ef0056)))) (q (q (ReplayFast.packedGroup 6 0x590a570c7812669266e80e87f5015a591c4cd4a5f815e25f417e89b69337297c3b089b50c72020c573822f133626842329298933708bc150899f1336114c232962e94bf1624b248a5f047216dc041903f1dc20f8490b961294bf0d04b2486ff0dae07440f3808304b60a1c46c822515aa0a7c5708a5e95cf4ff481d4ae1853e2b8c3c185b508961d9c3b0862b0af2223c458864104de2b9c99f873d0aa62b82b21d64315a9592607086ff2c8f08e4143825aac8b02bc5b182fd1445590e14f829b159958ee0308218ac3f08bc1118e2895cf0a7c14d860f15cd40763fa961f046e58ea12dc25b2039485e1379216ac8329341de8a44a66b077499a500da01a415a830c05709f540361378ee89dc33bac4ccc26f20c12366806826f1dc11bfe37f88d9053e0a844cc561fac6a49cc05687f52c6a587cb1d563f8aa61cf2b1ece3b20e60f9482a563b8bc21b74900563982ce0cfab1ad6350fe958de71d8225201148e634d9239277558d65c29634a03b407412c8ef6ac6b58bcb19c63913b9096e137825b1dc5209e3c081dd104d58c683b825b2031586671b961920a558be83b826f1ddd58b68078c14a6fb07149be828cac57059c0ae8372ac53018c27783daac4f2e0c14e89c48dff1bfc46c89a0ac2f26d404055e583ca5792b03c1dd2bcb1134591554b80b2015c1775299abca486e77780cd1c6d2af63bf885183be15e23facb0f0ec21dac4288abd0fea0e5c4da81bd0102175c11a82ed1cda40ec31f8b8520651fd6b0785d720061fd255ec8510b6e1d84aa589b5157a08e431c84650c7208444ee96172b7e4a6255ec761136a486c31c89dd08ca2af471b554b90a2583c2eb90032c0d3366816954b1c5926a615389ac90a326a40568851046e178436e8cd9210956f6095937899b318f431f82370bc2570c3b387610ede0c2c8f7806907120bc405c9625002633640e7812513fe4de45864851815a26a41c495bd04661b5cb138b850c7e16dc94c876f0c724b7c00d80c100c64e24428828cac4f4a7471f83e507c241dc830843908c956f61c485e106161b7436b85b70b12486cb0d9085157a482c31f8e37087256fc1ea801b018256f49c4832b05191fee3fd820aac4b01fcb10c76f00363364944501f97664b1266cccd92c292af6036901e935302b44d48abd2c3f08cc2eb82370ed60e0255ec9a90bc218e436e961f1166588455e905cac47567c1ba5621a78a0c42b0fc5b70b12421431f90732c3e586cb0a80b90c721dac96f801b00c64e2419382ef0621587e81f961aac3b213c417838703ae000281fc43900ca0f6266cc32b271126a631c82f10682585c8208cd90c7e26a40ee903eac2f2774b0b4ae595ca3902b0dce3b20aa0f8482e52999c6e4a64b0cc3e120b5584eb0990568feb16dc10d903b205a18fc8199607046a499c800902f0b82014c81b820b0fea20e477292c5092a1422b03c5b7205a08e4b038e2c90e30ef499984e510e2211ab09c2391c7e0f841f2906120ee10e4b05c06525bd209e9ff8827070d581e31c821125be552e1f0902eaa3f2ccc17a820f16412b0617b8a00957b2af41528b29077a2cb255ecac1157950be999938ba71a15e29bec32b012a4e22560c3bd15814c4e3bf8abaa4fb0774591521b92f60a9c4fb50a393ee0a94501506383b22aea81fc2a9207d41360f38a6aa0974c6c2bc5043877a1392820ca03055225ea81fcb231361407e0388992a01f07945915003815e2c0c18189fe9cdb02bc4ff82fd15fd336e4d28cd985522c0a5a8c1c901b92d0e851927d10612c8e3c3937d106126d60f583968fe33d8c0668eba8f53118c0724381ac2a02e406e8313037a079c98982ee815b57e48258b0f0ec202b41c887670ed618fc31e87f10b6a1cfc3d48b35136a0dfc1c085d716aa29b45a78abbaa9615e2536c6990d362d0c5918139041e0bb23d4c5b50c7e1c4c387908b207a41e490d837f08123be4837803914da086c55d87a92a2d2aee0638b8494db582c55d951704461e9c80787f9050e578480f47f18ec202b43b385b50e7e2c4c2db903f0b6a41343b083910fe2175c581870d209218fc82282a91dce00e420490432a2e1ec441d92c5092a142482347f18ec20e44b0740ad8b6a02b2385c7af2a2d1b5e05c80dc8d3b1eac3f8426d8dae1422056c2f10ece1d8439f869d04da29b40568b530e161c4c387921b046e175c7208b5107ca1b04464938b169502b63b387610e7e1a74536826d05e218fc31e80ad061e0e5418481d103d633645aa8b4f164602a42bc4cd98e1e41e490d82371c82119421c8ae587c2418a056c7670ec21cfc34e8ae50e1e02b25a3c69b0d7d02b61368b128153223434d8e6c800302b400080a895cb18f431f8a6d04da0bc42eb8ae5166a2d541c086c1119222442bc8b4e95cb29b411b863f20f209b431c960708c92b1e077879094db09b4587876104da26d438785e10dba421a34ec7670ec21cfc82695f90d3922ce02d92de8dff0a7414c8ae48d3b16dc81f82f11166086c11b85d70466400c5878e2f0ec218fc822869d072a07ac232843907c2410234ec63f0c7a1a7459a8b4f106207949be469d8c7e411431e8e2f009600cc66d8cd90c561c3437f904914da2b1c5c284091dce410ca8b80b90f4e03743f681d10412082c1c3869d285d2b1e3869049166610243358ee72a3e) (ReplayFast.packedGroup 6 0xfa65878e532a3e16443f8814d015a213c36b81e70bae49cc31c82f10896031c10d85a50b1216d42db823329fa08043f087e90fca1fb43d78839100a1e84155878514be0eec1ec8011009200747268df91d3e391c75083e9041658742c0886a9c9b08043f488390762125408d82010fd220e472783b10f5e393420495171d6612a470d4e4f9bde49447044e4d84021fa441c83b10fc21fb49a18e4c94bf297c1d88e9494bf12542848e4f1d49213e729951f0b22053405687f10dae175c0f381d10b4a086c01882010fca201406382ab0f0a49ccb0286390fd21e94178844b0b121d9c3b08a5f07760f640088049003a16d40398e5707ce213c425882f111e0e1c2bc8341209a1cfc1a98b4e9caf00c410087e910721ebc1d884950a12046c72b9643014e043c7fc84a31fea022c2048fde9caf3dcc9288ed894bf18e42d2821b006208043f287a10fd220e43d787e10fda395c2da85b71cb6297c77f80a7010a001ca8b8f3922ee399c84f4f398ece1024ae3852b1e72399c852909d8a1211dc2834f39a13a46048be820b0b02237277fceff1cce3ce272dc3e107621254284960f24123d242049517233d394e2c880ad029a08e42eb85b70fe2031c10d85a529fa08043f487af107243441438e5b076237e4a4b8e529cb712542848e03292e396a868c591015a16940a6821b0b6e53f410087e50f4220143f488390f4a1f843fc87f10dae06f42c4951f047240fc2eb85b50ec226d4063876b050e0aac86e95c121a21024b139621009a01cca259112a1a3086c868804d00e6512c88c90c71e3a52fc88a50d1a3023ce486894bf22f943761f083b1092a1424b0790dd2bc23d228bbd1772a2e3ce2b10d177117e4342904c3e124122312a8fc59101c21fc2a25c3032a3d4a6e2e083cc9c9f399c7254e4d9c9e128c726415f82ce057c2485209a36e128c8d950a38fda399a56dc03f006e3d023f8c639015a1fc4134826715b539b67a68e6729ea080a56dc5890b6e3d04b1083e5010657fc1ef8f4c939f04e417647f1815a053458786390fe2099c13489dd2c411fc64e7821b0bae1fc431f8adb046e08d431c876b0ec20e5c0de82ed0b4a1624aff8465241253043f087ed1cda428a904ce6d1e452b6e31c846515b53a5674a8e671c8d2b6e2d2821b0b6e53f410087e5100a1fa441c87e10fe2273c31c8ada970b130c6d74adb8c7e16dc2da876106fa086c1558adb019a4a6c75e88c524a212542518e1d1d723adc9508daf24112b6e2db8dff1e763d7c56d823904220f84adf8f4495b716dc79d85b51eca219c3f6821b0b1a162418482331e02012c10585830b823d1496f83d5003a137427382c51eba3c5c24e944a8fe3175c4e787f1046e08d45c286390ed61d841cb81bd05da2b6c736913a8fe32e142d285b729fa086c100964b0fca20144e7837d0fe2034cb26c45913611fc63f882aaac97381c7a083e51ec6119421c83e11e9959263be88da939f336c31c829f0542273c1338269089e5882b15c03f0405533ea6787e0ac4b007403d562188ca3d8aae0d0d71e823a7c0669644a68708241658312a4cf0f94b154b1b962e2c6c1de95a2a353116422e89b09d7746a475d52118bda184c002c8a111521fe43f58005040146a68c583e1235147be0978870a1b7078c2bc90d3a422035a851d091223a399e2e08e669caf083c1894adb88ba113c4d54ac5a21e39dc1f0911c94cf434c86d83e11cad05360568ee1029a299c13382691e2a0a1c784821d03d64c8c36b92671e9a014c2e080d904161fb43f082870ec207ac1ca85a52c965892533cb0f03d64c8c36b80d90ec226d42258a6713fd224644888630ae215e429881a92685299e58680690ec20e5417887670ede1e0c9bc8125039e4df48f78803861617823f1c8030fc60802217c1d706a623320a6c0ad158a08740a680ad158a3b842178b0e905321e4414442f845608a41528639165202e459784530f061634851876f0c561dac0ef93790af206cc092812d111a2224596884910ba2b6c1f583ed085e299c1dd83ab07de079c27d842327ea570256dc75129860fb2562c0ad15b609a456250a78cce1f7a56dcee1015a2b1456a90a71e2a0a1c13380b9053e592431c8adb1e1202e42d2844f1ec6499c06d8f4d2c420f042e0820b0fda1f8403f964b8056080ab24c62b01ba03840e8844b15c6591e3c1960d0af1591601b9635292d590e01b80012c6b518c100562b8b6e435ab07d19707c246d2afed62b0a59069636e85e08313494c1fc4187830e06940c4529d80760802562d60f158905361348f1504ce0a1c7844149829a069c0a4517f835a060a853c26504d2099c79b501d8a864e8494381889dc33b8480e8b0f0532271280ec29b054e2692770cad515720a844ca4a5f9d3e429c52f917e95cf12a4a614a5f809a170410548d987b2030414647f580ca57f2056c7610ed61fd480e88d9015a0e5c4da81bd04b62b9c14382ed0bae266e52f82a12c8902b63fa80ad13362364b1a8075046a01dc77080db0ede03649be81cf0bae16dc12d858f0ece1d8490085070a1248349a0824b01320dc490bc55b08453b8690b85892c5e18e41ec83df1dc1485e90b929cac4f142428384ab09f5585eb139613853e0a844dd5335853e0a844e8529982be481246cc99b203a1fd43b0961704b62b9c14388d90446)) (q (ReplayFast.packedGroup 6 0x16cc5054e538ece1dac2cf8663090200a242fca81068a2dca218c3bd0862217c42e88751112547482142898ede0a1c1448e52accb017c1ec566389a6598607d8118acbf269c26b50e5a19e1cec87250cfa19e411412b9018acbb071419f52fd837a4bf2766c3031d99427e2a0909eacb7492c1754abb889a2aeab2cc25b025d4ff60b393fc8d7f153ca0e46998d321afa91bc699025a48dc35f565784d2099c76e5655821e2b3a9fec54f24fd2d269fe8b48a1bb0bf486e53d783f207dc0fd93d6aca7213c5975651a0e6087485953038e6e1a3a431c86310593926724822b200915ce2a0810f03b601b422d857313aa222c0d69302ac9f128489a55af83ee08e2ad2c4830cc552861158e4aa8eb112c8074ecd8d3207743c083531d9a2332870c12b0d364382493c3a9074a53fc49353c996262c0c5a18a62a6eb156c07080e32bce4f240cd804128314bf60e480e2a1bb077c86e92fd267d0c864108320a67f1dfc5a3532588f213da98cc1bb072945fe0f380bb08c6038a7ebc47d07fa149a2bac1df0ae93bfe2fa86289c9f156c0d04e2183ee07ec1744b1ba5fa1af258bc1d3264a223444587c70f9e45fc0a34a0b8b861762500c6352b4904be0978b0e93ab1504087857312574c640a2490582722414a7f491f9f9e3f5c1f08e20920b1984177412f961a27fcb258a0b2b8202e43c1892b13aa583c31986370c7202b43b581df029a22343e38875162e04ac482891f05ea4de4ad780692bea280477f8b090cf604ba500c639017257d431b876b1dfe248627e8a00923f24ac5814905825624842d1937507520e9448f892709e60bd427e93792b5e2494034810f2bea241258bc1df029a22344248aff017218e43b5820f061a281491a80dd00d20fac58483bd160929961d483a5124e53fc48c4a0b9256336a504c7a701552816107830d139d280623c813789ee13cc09b83d893d70ea41d284f2935f5284a3a49a783f60ea433085a292572c34b0793930ec218cc31b8639015a18ac22c964b28165024187846503a206f40f4839112560d044d38a05140223cc4bd89eb016626bc7278a08935f1e0c22c862b0ed613ec2418a0b0af2218499f888d07de0334b2388490c1226ae1f683ab083d269ea0481d128161e0c22c8579111a222443a885d14ca2c5c4d589a726ea26ba58bcb1b16124dd45824a65a81207443c184590af222343e38761061e0e441a081e9037a502c3b584f909fa3bfc532814500da2692532c1ad02562c5c53290d71631592e31b80ad0bb158c61608662a7270c249c9892d841e48d2495d5ff07b2084411c48f391e623d42d149219242248c2d142d7925624b42d1412f8d3e04bc3b3876b10ea204c16b56218dce0554288561d8b560802228c4510166393ab07c0ad2ba318dc2ee55c183f207dcb0a551f9dfe27fa360d20d09f10b5e27182d708ce0acc33146bd8d821d2c35e544b8e721a2a9adc5592b3d43968729630a68719ac38c533d8aa614b2831c69b0efe418a86bc44d03b2150486b53398a0e480299bc1c309f5439613490e4a63704acae8530583be04ac84f53038f9e5662727c12f1c9d1f563ea8182a1cb439412a9076a4fb19ac567431f8dca0c7a3b9c773284d499e181927c9c9f0ef434f8e4ea4131de49bc517d895a13ea78ac44d1609096e78a825a830f043c0c3517782ba155429645578aae4d6a3ccc7990155050e99b8142a1c348dc35d50dd8efe15e248ec91d015d435e9818572a1a34a1c2b9509fa63615ca826c0cd0ea140fe09c82ee9e7304bc2714f099502043c5ce4eff94c6043c5834e9fa60a15da57ec77f15f93a56538810f16b939b67368ee504aa3c32736c26704b2404272fcbb127de2d8a464c05b08851f2e095877d27ee1f2c4648b469cb70a5c5874e578ef214fc9924e4fa67210c25e7c30305ea2f3a723c26504d63bca3e1c12b15c113960f395b0829704b427287c302952d0e2a1835316852cde22981df2c8d2c8e233810909b1275622c8639089e2cda272c12d09c9205e0d689d48fe31e1c99e883082b31dfc0ac40ad8b6602b2272c3bd07031a64272415983be205a0a6c7830af102b61c08591029a02b40ac826704aa09a411b8e46870316443f892730b2202b40a6815904d20954591826704ca1fc43b58e4f0bae0e02729d37d039d393e134825504662c8a726c03f0761391e2c48639164657fc10d85a50b6e08d47848adb1cd92c8e11c85b7050e162472f926721ae43941f0903f21c10e061c08f36865f0cbc0e74b218d360bf435f4b1d83be2c5622c964695c31e1c9bc415982b22c3a1f4c101039d05661f48591029a08dc0ac4ac78f0611649bc4a6d88b22c3252fc12b0f064de248ed3ef15fd05662c8814d0bae0562427c2f515fd05663b085910fe226d40a683e900ee02b411a85b500d2086c3b387610c561dac0ac8785109e2d3450681dd060618e459b844f123a2b840a583410f921f2c39f88b111922d3c320870f0d812476092812b05da2c72427c785046a01a43b584592006213c5089379024a04ac1768b20909f079422c87850ece1d84315876b157615e4591888d111e0d0446188b10e7e1b04320870f14d905660f785910b1e169448e8a03165e2ccc0ef878308b24fbc2bc8b15111a0bb43e38849024a04e409a814507d62cb4042803b2be20f140ac8ac70fc1) (q (ReplayFast.packedGroup 6 0x1594ba357558aca158cba857538aca159c323846cab5715942b3864709325d4cad5846caea715942b1870d0932151aba6c5650ace1274323974d11895d463868546ae9f00fc636574da65211b2ba5c5690aca5d262f583f2ae8f022c1fa574582f21522ba1c5650ace03bc237574187ea5cfe912887cae7b03ec014573b8c9e11d2b9cc64f05715bae2ae96eaae6f1e2c1c843f98bd60fe2a7cc5b129f15cd604496450afa08f2b99c7830aed1fc60f287f0ae631a9c3b8572f8d261dac16c82070525550e0ed806b2a855cb64ca806d13f15cae038806f12f95ca635684f8ae4f0cb49e954438b5e510a9bfc15126fe1d3ab92c32d06e55c8e147829101820862b90c66b015d5c7e1de8c0495370ef454d46598cba19643b847e38d521dc432e84fa855b1f8c156571d8b920862328c6530ca21dc2b8dc23325f13f5e3788fd6ae331bbc19f4d4f9a9e073a351c6a30d42168ab8bd13f229612748895715aa2e4904a884381825a0e02b89c78d13694f560ed93d4a65b1e0c99657118f121cf2996c1e326595c3e0f396030e76066a278c4f100c60f6ab86c6a509f15c2e244852eae1317e420257078b9e1dc2b82d5db0bb15c0e4e885e0ae03172411c56ff8b925322b4ec4212aba1072764d1992d3a3b22b50d6a1224d5bf695382930c7259b2b7dd42b00524c3402c8292adf307dc14a56f7929e25449694cdb99b62c3a99ad6ed0881274611c89ad8b92176214ec9ad266a0aa414e8b3a935b26b44e856f596f62c1c1a18b6a935b278414f89aca66b2cac99a8be6ade71654b3256f18b12164c31456ef80fa015402d844688a318bc22856ed87b6017c3fb56eb86d2189c3a256e986c64a8aa7bc2f529ed5b9e2fb8628adcb15643a256e38b62127c0779454adc32e745bd82a913795b7e2e385dcadbb08cc0d256db84565302b40c5c329452a2e545968097f31e0c3bc8bf8adb3308c616853d155d56562d79594a98f00bca6350e18c1243824c7c1db131d4c963549324940b1a9c50249058d622412603c6a9180d53062d594c08aaf1bb42ab49cf8d62273aa14c13328514fa637a93e8a7bf0d849ef446b874211aa215c5690855049e0958126a0c3016c83056d789f6141a495c1df12555b5600a801d00fd5b4e2e196d18b6e177228cc51902d15a4e00b801f00fd2f8e5f28a8f0a6e2f8aaffc5cb087a57fa41ac5470a4321fc41a4097812e14840b4560d82f2044c00580a4a1cf00f401f8f869e273c4c873557f8f0658342bb509f8b0a19ba80dc1d9021e427a789cf132036098c77950e7a1ce3dc412f9084a503105c3a0514589460ec2828d57f089e11645774981811e26027d8d0511dd23ec4045802d2d261ffa84bc22d0442425a80ac05325013ec680a88bf20a13b0e7d48fb9093a3ec274cce990952127c8a24e99a23212848884e179d32385c70f849d1c4d3a6674c84a9093e3b0a74ccea109423a62b67c89f2d9b191c33a56cb8b865b262d985dc9c7f53fc2834e079d6e41cc11090b28ba7381c2e98e3e9e270984789568d83f65a32b63c27526a55b16323866e9dd73ba41f08eeaad471984b5156798112097ca3b566b8b56080ab17c5b12c894e1e2f6826301124e1c053517d8076524a870c5a925212f2eb1782691ec6099cb1749f393e62f2a560c9af140528464d78ac114213fc68be850697df0bf48704bcbacf259aa52bc76b0b9604dcb3648ff83ca077447f4a2b94ae2f2c1818a2a95273fc424e8fd093d72fbc51d89eb1525435e0a985372b312fbe5498be117ce2fbc5f8815321ad591612f9644ad87130c28456c1848609fa4f9d67903ba075c4f94a8bad820d1c1a98a8aad832f741a28ab288f7142423d8506ad7f09040ad835d06795af6120835f04f95aee37181530a7a1442412c82510411f563ea871aad7303ec3315263a742498c3a74bcb94ae2f2aac9c5b92b255ade74080cd1e595ad61f08f3c8aa3154439e431d85660c72b59c66b0a7e4f0ab58c36505055abe1ab8282ad5b492ca7f56ab80a608329a5c545269549ae3ba926a931f07740e9898ead5307942bc52af86ca4abab53c8ab0e295a36b468028a55f189c95756a586ca189c2ac92aea1a7434c2bb56a3820a1242b50ce8107c2446294dc0af13760c0c4be49d7a31a46ac1f08ebc939b599427d49cb80a64a6a4c4c7930bb125fe4c4897f06060bf44e5498993ae262417a89ccad3f27241a9898ca1b71dfc036845b270a06cc86d527b8ece1d8493d569d87c246dab4dc54f0926135ab4cce3b07c64172b4bc0fb09a559ce75b9673226d5a564e2845b176106660cf84c303315a4e3d780a6ac3b00dcb0e5691a26e5a3e88983df22412aee3bf81d915751dce2a18772ad1b1dbc07e83e8ad17091c04d529982c64a62b44c785070d5a1e1a08282ad0b14243c9538ba7160faab41c781070d5a065488bd1069a2fd2221c0bb088559fe42f8b82816f02dc0334bcf945a0bdc51d4bbf979e2efab3ec04d009642aab3dc47b09ed59e60f281d903be27bab3bd1951d8a0f848d9400d8b820032b3ad2cb0f25572eae58eb7230e0f848d2567382823fa2b38c5b5141559be2db8a0a962f1e0c58b566d8b960f525a8c1bd16a127ae0878be68d8327ac360566b9472074c548565f8cae597ab34c1f904fd599e3b387610aa21d0aa8ec5ff04fd40760ec901ca087) (ReplayFast.packedGroup 6 0x5f8e2a181d926c55f862e786a529115f7e28f84d8afaf17d42fb8770a7ef04ac17e93f6a9c353841ca57bfafae5efabeec5b92fb7195434757bf97065efc4e257d9959e0a9c4de57d7afae26ec1538accafaf0a941548994afab189430f85a2afa74b4c2d185fb05210cbe171832e98333c245114be79fd2034c76c4aa195422f9c60a8b4318315f463ae86628e2b1c547c557cf8a2a157a5f8c41109b52b8e2fa85fb26890a5e14b8bf105362b8a14bc297053e2be2431d04704ce3cd2219c86308655f36b93838b0ee15f2e81f810524915f262a98122af8f2d8c51182f517055f1609997baacf71a94b3d57c38cf219fc2d157c186c64b5abdfc2a315a954263c59508af7b156426d57bb8d4a13dabd8c293015b02b477f569b8b365ec2a70c1bf05250c6eb4d84da847f0c6ca70823ea9cf1faca7357b981a6099c01b97b7811651dabdac0b9052527de0ec85370aed264e50b83bb00d2077c5c183eb88b20534446884908b20faa4bdc9f7132601c44bd49f780de01b44fb503f8d6240fabd9c5152d455ec612292d4aaef12d4abb57af81b64952bc9c1cf01b60202bc3c4352c155cf62ca858d0bb15ce6020950cae6b016411a807eadf3191ca2156ad886a0f62abbc6550a2a1242abac20f052506160a8834d0309551eb56925caa53162c2cd868ea9d708dc89b521184c216ac10e863f242152ee0459574a8df128caf654638a2a4bba9d8c56d2761177e2ca858d0bbd1afe23b86bea88b196c164543d8c8e03bca37530fa452047a961c5af2a5149f611a90430525296e5df8a5aa4d716c4af64ba580825cf23ebc37b02561f5a38ad083094e421a334c6690c1a1c52289c577174a144a8bdc3652e6d44feb0593c4a02b5bc49834ec38b1216543474de98f1a5e4a62bc5ab18ad379674c8ec29bb349f456c4dcdad4653fa6dfc0f12e7136ae07894eb2e71364e2ea85d70b4535f620e970908492b062cc85910bb128465088ac0814700dc10294630145358e889913f093e3eca62bc03704ea315a69cd1db093a473a692d7af22f5176e2cb858f0bb5343e2c9858b0bb133de0fc96f887d304c41f48cc78d4e0baa64bc4351165317e2d594bb29811c2e38587e8963f2c7c17a8a0e9863008c009811897ab0d0411d827a94230df45084b1183ba07844c243c9839a07041e441f383e602243c8481d8da613fa027c04f19ed20560f890148ac315b42b797a0809f013c6be943d2f6a530a027c04f0b6e086c2ee85c9043a343a1e4c0e30ade2772027cc972a8e35f40278dab081e3794a6087e50f4254c469285ed0b565ed420386130c7e36fa027d30f18be551c6be804f0b5e37a4a228dd8809f325c045930f18be551c6be95371b2600dcbda81ef04020f242b08b11009e37a22b0c49528690f2666393211bb1013ebd997b5006e08043f3889f0fd21efc3f088670ff2022c1ce81ef186215842b797b1001e229ca2a81130cea510c0298051009e358c0e9816d0f3e1f640dc8889103a205493593ff29da34e4a0b952d258637346928471064e0f245ea4b118fd254dc6c9839d16225ec400780531a1e556e11a957696232c446635547992e00dcbda85b104021fa441c83b1287b1254a1e8de929523762a1ec4a9093a376466395471b994c3e64b930f1bd216bca1e8dab04565e1ca988d25080e59140678dbea87b4c3c6f485af192e08ac04580372f6a08043f487af268f0334053530f992e00dcbda81ef045603349878d93073a16d49a38dab01165edc6be80a72ab61e9c3c897b1287a331a9a3d5311a4a59142d885ab1afa103c6f2530f8456556c01b97b50ada15bc9878d0f2e6a36aca9893471a495cd6b9a9787af6e35f2b9ac08b073e0e94066822b2ab600dcbda81ef2a72373405387a70f5e1fe43c887e92e6a5ec407896db1a4a331c69c8de50bf613442e386572f0d556e2b6856f00960134aad57b78ada15bc1f097a11b255ed61338c96aafb16bcabe96ccaf6303bc07697b0af67192432397b19a7254b46e657afa36e12748d657ad81de1284bd5c64708e54d1e044857a8ff70584083457ba68e15f42bd87fb04794d1e10094cf0fc216049a354cfa99e0802bd4c0c52c154f0e2a181d927855e9e29c88d2af4b01b40a248798d4a13ca439c87910e55e8e341867b0b455e862e383d4af03154c601416582ca5e02bb9d77326ed5e7e6b08d57094a32b2bced7792eb614b2bcdcaaf08ba2642bccc2350bc15e5e0f5838eaf2b16d42ec579386165672201d7790b46100c29657918ca61954aeb578f8b8e5222bc6c9cf17915e2e1cb836eaf1316442d08686af0f16f490a80170b455e162da8686af07063408d575b874e16e4bad578182c200a2bbfc4830d5204dabb9d77307fa112c222577d8ec2574450582370dbd48e617e923897272e4c1c3577b8ace158c5d053778ad2158c5c7416782ce4ddabbcc6f10dea168abbbd6f129915dd605d8446aee715942b18ba8aee315942b3856318355dbe2b485670ac60ff45ff576d8fd65302bb5ca0b0bb2171c22357698ac65da42b28ba8aed315a42b183fd171d04860098120aecf171435485a2aecb010c9d35763808a12ec90a548ba8a61654a4557618946375abafc17910ae5d764408548aeb717e42d1486d90da22eabacc5690aca023c2f983faae7f5d2cb9f9754aeaf09cc43557478ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x502c49e43a7874a0e9c225844f08b2110c4b453a589821402972c5d3254753d449f51b78b8203bc40a51838ece1d022c7c58f126f009417a89368b1f573c353802505fe0bc42cf858f12224bec99882412dee0a7c48b50f98d4e0bb22bac69b0ae9412e34d82f70d7515d617e8574865f1b940f2832e90e7412c43997a6a1cb1df491c4ea59e763a947ae50ab8ed613ea825c4691e713e6e79f8f69093a3dda75fc6272d793a9624e8f649cd3077c8254de98a0e134a692c867116e5b32561c78b136929960f386d694b302e4aba4993889a4cca4b7c34d261125b6b53888a92bf114c317957e92b7071c3b84947926e53fc4a3468d892a1a324a4c4cf023d250e1148223201124fe2d8962a92631a9c1744929ad9e2292493c2370bb902360469548924b159c2b28474924707bc01b808b2749246e0f785ab0bd6501410249198b622962484d225297923d63c692a287472b0c4c9439987460e6482a8f3d07460e6474d80310b2e086c1d3918304ce0334bdb45978b1e165c2ee48f38f1a0e421ccc399074a0e8cb0d88f5121223cc48c83e11c96174c3f687e129f2099c7014919921223ccae789190472244248cc3a3074a586c48483a9235a23cc47a86d5236e191c48c49098b1e165c48482330bb924261d183a52c360e6448d822b1211246e73d83a3074a586c114839912132444107893687330e941d180210b2e0b2cb0d8909073208641198025123639ea1ccc3a50746167c1658027058a586c4848e690b6223d41cc490987520e941f091ad0b3e0b2c01382c521f2193c019822b1246242448cc5b1074a0e8c1d482032b9e1f9c35986d5113e2462491c3a507c20b2c0108597043208cc012912112370bd447d49199a4a19cc8db439987523afc07883a71d5e0e9475281ef073223cc725820300a61f843c8808b1c0524261d2890907c243e489082cd215524267348e7b059a392a480c4cf084523d6019803f1c7523ceb1b821d2941235e2d882008f6f1d943ae86de8ba71704b55459d9f3646647fc849f23c90b5e1f08f44804b009449e801903d6008416b940900fe49ca16bc0af11f6008400c9273264601a4225807f129a4e4c9f7893683031404a8a84fa804b24f4bc988e903020094483895105ae0a9c48842d791d225440f48531255650244ab80af0d360b5c150891685af1ddca44893f0c5e15a45ba8939129a50c444492a482975f04a06878d062900960c0893d11f60094955890680f307a4a0440258b1e0b5c4749489004a16741d283a9120e255c48b893f126e53fc9c9894700f22444035814b015e37a41ac862912a2094430785d2829701ac0ed830502950b5e47494890b3e009c1d283a916ea0b1c49b94ff27264c9c4ab893f128e2444057812d00d60c144a684552411060649e979311d2060416b8b7511f6235c49b859f004e0b1ca4483a5075253fc9c993270f6e01ac48847b783aa24fc49c8947122202bc2b480b306f2054409683050f6d235e47d82d716ea23a4a448957127204ac1bd81d502a20d3449f856901661f5c3cf88950f9a4d2c4a1854f129a50444a442d791d20754a44859f0b1e16742cb85db124624c42b480b311ae4e4c48c82d708aa4e8444a88f30fae23d2479c3a70752054c0a8892902ce246a46bc8e90bb624c429888d711d22424a448923016615a40ea859f0b1e16742cb80cd01a60b5c3bc93a1111a22543e3807911e624041148751124a153c49481530fae2464b00892692030e9471983bd2636299246bc9092912248c059893103aa167c2c7859d0b2e0b5c22a877921a601ac47a45db91d20a844a84181927a5e4c9d788e911ae245c0c089010616176a480c78b0b3e009c01080250b3a165c162821925ca4e2412881bf04b61cec1ca4181814214c4a44859f004e00942ce9393058a4b94128825b0ab2105c0c0896d21c9235e3c580250b3a0e441ad873b04a2096c48b418183aa25a44af890112de15a4059837902a2256c46b8180a75f24f44b8c365275d256e1d283a9025604b44ad94ff12e15e4ea4483a3074e600a4b6c45508be25b29b4c6e52fc54c669b493a0a5cb1e2c1ad931925c95ace7bb80cd1d9556c61a69426a91318e41d283a7018a1122a35d1e3232a12748f54747818a1d1a997c30b07214c9e18586a705d606f49414e5ba4164eca561c35328ad264ea359456865f0d1cb594297aa6e17842e388b32dbe5f84a4493b3018a18e42c5858d0b6616dc997813927e20a5c9b580812daa5fc414182c705d65b7494a84f7065e56c4bc981e70fee0dbc28f8727264d0cbe291816906d24aca14bc0810bc2171ca4488b327664cbcbf080c5176e18e4b6f93f10b16094409c85b32a6e01a41dd97f1065e0744561829705360a941f58b2e852f0eecb6f85b30bc2171ca4488b327664cbcbf080c5176e18e49f8858b04a254dcbf88139065e2b0c4c982971695264e72d899295872b0c56a432fab620cbc19a929505d52b0e03481d101b660141f58ac2b00b0a5c22c8bcab007119420e58018ab21362bffd3b32b7e0a4abfecb7317062ee41a387f0aff71dc428f97ecaff31cbc3918770afef09e41ba57f58b725f4abf9c4632c155fc60f592829477077c0f28a3aafdf0dbc14157ed8cb21242b45c1632d155fae8c391db09523fa2bf4c1d90a6e3a7abf3cfed093e4752bf2c347284d) (ReplayFast.packedGroup 6 0x21642b5856f2cf214ec2a0844f180559e6b35885918e6113ca81c56b0ade2a642998a9690b35a04b3c95032cf6129c42c567b999e3714252967aad03126424b8dc52cf710546c256799baa36dc25184151ae959ae639856b17362e6429b8a78acbf14e45d4565d877a2e82b2ccb9b0ad658fe29a8b9890b3216466150a98b5a42a472656378ada15ac07480ef091a375242ccccf0932128c65f8859196153366f08cf31a6e129c2d7803b01da1924a664c7398e654bc693cc9304ce33ca639d63f18e6349c1b48b0c9a4f58dc69385392c7e2ed2693cd272c7f58dc639856b0a7e14cc5d78369161558de2b58b992c6e2e7c6398369160d58de29a8b9aac571b7418b4d278ad62ea2639c5310382071c0cf4c2998e630a4a988d2719f2098c6694c29985209d4b154c73993631bc64682610a1a31cab15cce70a1a33ba655ccab0dba330ab06cda70a1a3722529c70d14a5580613786409cd304b473455cf89b6542c26955c5aa4a2ed2ae0c6470c9235d4a968d2cab7b146cbef4f398d3e3ce2addc61b0c421a8aac6d4eb1d6d55d6077849f08e155262d684a30e1a1e74462552594fe14f45d454f98dda58faa7ac6a50dbd52860fb86d5047110be29e842ea9131de42bc53038b724c0aa37c55502ba483aa11c5b50d1d50662d98628a823018cadd530195ae066a0a7c14f033520a6061802885ef0bdcb41442f82a64c04414842ea80b1114b0553ef80b623ba289c15303b2144a385c267019a00c438596daa7af03bc23953bd9d8e465c1f291d880cf16642e485c700ce00a29ddc04501f612ec08f53b78b9207dc2da86cd247e194430182588b1f17242c745cb8b965c1a00cc0192fa54ebe00c97f4a71f0064be1537b80325f529bac01927794d2e00c969a974b00645d24d938032364a99ec0192f454cbe00c979c88070064201530d80325de2976c0192ecd059600c8164a5d70064b7d414f8032053a351c0190d454b5600c937aa5a70064b46529980324a62094c0190251280600c8a00a58700649ba52bd80325712348c0190d214a5e00c9418a50b0064a11520d80324bb2902c01925a52b5e00c8ad6a3ff006496a48d180322342869c019252d426e00c9284826b006409a5019803248322d1c019240900a600c802884b300642d1425584b209549c74259a03209647774e9f9d3e47fa570c12d15c1426632e85170925404e00c923f0c065e8a7ebc70d0c293de61438f4184fe5962787c89f0f7a4af2773c6750b0a237275fc26704d23d0274fc26704d23de2729d4bf29b619b26e1c03b1b831924a21479b8f36501a6dec12306dd23f647e841e8ee707643b9493b8b1a24ea3e5c2fd0f95009e03a80268ef71decbf24949808225221d1c37d074536e62ca977e9b6b00ecb3545518dda15426cec03f29f136262da9680921b1a84486400584c2001246bc03f11ad35be27e967a9ab71e1cb544d498f1a4cba698c6ed2679347601b92c29a0f16b4a374b1183ca2c4267bc1612e152fe63c38bf899d3153c7eb4cb9aee632e2643d7731add313ebb98c4e966f5dcc6de4af5aee6341a579d7731a612986bb98d4893ab5dcc68e4975aee633a24b5d773190d25a6bb98dc092cb5dcc6ce4961aee636d24aed7731b852566bb98d8892af5dcc6dc4951803202a4986494f806a5832218c44d086125360ec8e9e9297078c86947738ef21dca4a3c5a11ca524ee2ca965e925f074c4ea412783ea049a490c0372cf1245e0e9934a921b165449049038c5e2cda002c5ab000923fe17e93ba904f0bd441348fd884a155420248f781761fda478c1fb03ee0c3449848edaee6356a472c8ff12c6077c47e4457861e23ca22ac1e9276d114e1468761037e0e5a054c94b0152570422988ed08aa23c2054c0a92b822392054c457121a240ca15876b27ae07e40fb828d037e1d9c3b787610b2202a44ac94092e0902a64a58903127650ac0fc81f7051a06fc3b0839728120bc44a788f7015e1e0c0548abc9207252c4a382a906320df40fc890306820d1c497891712e9240ea15876b27ae257480782f51205251e15481fb03ee07e4a15828d0ece59744b048ed928e25aa475d71906d5115e2c885992a49114e4a3845708a623b222bc94708be115c4b3445388a623aa497c92f12ca0d0c4b04947818a18e467b493d8b2207dc2cc85dd0dba08e2439c69f10e524e67738259202524de12a82671e1d245e313827c8287074c0a1896e8eab0ef43aa49118b9208d4975490789ce4a9a34cc4fd2e190e0634c958d070123ee36286cf0ee123be021807c902b170440a48e98a7615142a08c268d630d345c345db9e6645a40bc8fc08b2f07640eb81d513a5110e5cf835314f10ea65798a6115ba2d0c57a43a782721ac4b1393c4874b391484d83e12131009e10880b6804b006433d8683284500664a68443122e00942ed8951004e0a9410d80191279009eae78027127a502c48840278b2e23ec1d389510f06009c1d283a926f256f409689468b2f02e401383a7201e01a4afa890716860d144ab8ebf1271110e22185968bb7254415488e888872544ae7829f0886176a1d3c95108b211741d388ee87331e0c7344021861e45ea00cd5cf0f1a573c0108019136a01fc36e83988b3f0f84621458f846a1772013c8fb004a0bc42cf858f004e0b1cae7893712620bfc10789108887)) (q (ReplayFast.packedGroup 6 0x13642cf81cb01ca1db4a9682eb122235c23f7d2511066201c07688088b3f1fbc40e853124a6136472693ed0b3e0f8461b459f81ca167ca968d0301da0f846204d039a5a340c40e84950f7220cc08892511adb05046334d2d903a12546208d3d028253ca681c807103a125468188098c922024af94d0387c2319a404c5ad24a253cc41b82fd29391fbe0e580e50eda2074298925309b254b41758e4d073a12542b5856f1a8232c46c28d2d03ea03b432494a50fde311c026814102221ee43df87911176021446f8d812e1235b40458c7e8fdf03b40728d411c9a244468185c100a60b34a0388090fde088c10654a5996200ec66f53eda7da00f40198c36a7db32c40178c4684c30984a6f525395ee3c4e36995609c9b158467185611ad2207424a85b1298a039457b85611a86207429881cb0ada1db42b5821b043e08b46828c492bba244402c82eb25c2549a6eec2cd1b7d0926141827f04920dba6d3c1c7039a072c0e08d4e95ef2bdc6b8c1cd0ede0a4a57bcaf701ca20743b1876d040e17246d382350bb21b7ca0d8d712ac9369e2e48af70bb935c607281c1103a14c40e3856b19a613440cd89f5039a072c0e081c72949334e62c83e11af12bde2da8da6924f010408c40e581ca249c669956315ee33fc40e84951bba1acc6b8953518b200c46f08dc90c8e349ca214d7181ca249c67f8ddd0d6635c26d3c81d0a6216346d34ddd81ca08cc4938cff103a14c497c85df1b4f16dcae74cd399fe039440e85311b4e039440e83b32e361acc36a8cff19a5369e49384da9a43319c3868c62954b17242ee4a9b8ada15bc54d8aa495ef33fc67949278b9216d436a93ec8f3310146b640e581ca249c67940e581ca33fc40e84951a1a35e42d8821d2989039607281ef103a131426895390ac234346618dc91b1e014c01d83a101de2bdc6d39531081e34847898c93011205e43cc4af78ac2363c286821d15ee08dc62c83e31b761054649870b1bb92bde2b6856b0ade2bb41de8af693e305e44f84d97a982494ca5e4927ab0a0392131c2cb058908162fd873704f218a2072c20504c603942d9881d0a6233fcae78595124d35c6298881d2b9e190c24a8de11af242a46794927839a070449380dc9a1300dca2140e584c6207424a856f08ca2774ae180e51b8a35c46758d09044216b4a62479d96162c3429a8b1284c71e74102841504c633fc69dcc5907c636ea3cec79d0409334e40e853109aa54b46618c9302f253323cec415039a070407195c284c7158467f8d8e840b15b42b7879d040a5e846cd42058f3a081440e826319a6158465984c71b1d346e1fc8d1180165eaa669c56d0ade5e846b442638f3a15b42b782630e1a5e846cb426384c616bc40e84951c9a20dc44f83ab0f3a14c46148cd319fe134a669c56d0ade54b4bd08d2e985316bcaa2479d84c608146008cd3185233fc1ce881d0a62573c321879d0b823444681803f2a911e762d781ef103a12543ce8e4d1b0219d445b87df0bd617b46b695311a351e762d7879c985308141318c01073a07bc40e84950a6234546f68d850b824384726883319fe573c3218c2899ff15b4a854cd38ada542c102826318020e740f7881d092a14c4ae786431bba43843868d151b0a1704726883318531f7c2f585ed1a51300640e8c01199a131c6ee4c01903a0e740f787630ed214c439e856d0ad615bc2d58c01098e12b46678ca5197e1c342e0864718525c7c60e4c29997e143465b95311852329a600c7630ed214c439e8de1073a15ac2b7870d1a1a330c2e095351b92191c600971f2c1a54c46908c29985217b49324c018ada15ac2b78c1d18423004b06844d080e36ea668c3bd1815098e102881d092a33f46688cf91946169ca8281f119fe098c6739559073e1f7c45b866d0d6615b42838cf284c733f467c870d2a0a169ca988cd304c6532c671426399fe07c41314205840a33f46688cf90b4e07c43868cff19aa34ec673953119a6532c6718263873a1704932826318dd34ee67e8cd503e233e4aac8d3a99ab191c3248cd519dd55662b6856f0b7e17041ea8ce29a770e7c67f8cfd0b4e1f7c45b88de99ff17ac2f68ce72a62334a102c2050b5616bc6f64205840a37b467f8269103a1254a618d85095a378267fc109103a14c42b68cfe840b042440e85310ada08142338cffaa161352102c03b1a76342c688952d19fe192446f88bd0fd609a41024d3b82122074298856d1a76136ca85c6dd0a0d34ee10e881d0076080c3f387e5113e1e8469d870d1ba212b46ee4d3b903a125433a85850c9234ec13486169a7715b42b58d3b251a3742435c27303fe1f9c3f2889f0f4219d42c2886aaa0b190c323950b19dd3356a968cd481cb07340e0856f01ca277462855038c92237aa79d251007a5412a52cd4f18b205046614c73a9e624fa54bc6d50bc1207640e966a90b309341b5481d90b215b454b849b18e620742de943b198531ceaac8a9790b252946398a971aea129408e8cbe952f2164a5285bd152e50ec65f4a9790b25294ac8958890b31d8c3b48531152e216439e4aa3ab1e328a54bcc73152e59645514a978ad623a454b85330a722aca54bc56b11d22ab429f8aa690b331cc2b5966b10b259e454b95032cf61504611567b8ad6113455355038a6614ec5574a97aa0614ec2b5856f152e15046015679acd6) (q (ReplayFast.packedGroup 6 0x372424f80ef19e616c464988a71abe1e64178821f0ede34323cccc7307851dbe2b0876f039a072c3b68911046a0bacb6a9513052119d61e1821f25c90fc617e85d287930d4c3f843c387860fc457b83c887e30f0c1f88af71b750fc61e180df1946013a1e2d25f006e2fda1e1cd7901be013c2b68501098632c42558d7501de125428386b30ac254dc6b48c1d0cea3614ae0856b0ade33fc54d8cdf07860ef41e281ef0b5e00ec5c68673116e1f7c3c885e5010a0fc43cc4a9b8ac254dc6b48c350ade15b45c5844d0ac201a43b181c107da212c4478d5b072e2df2527c5950b1a17724ecc5c10fbd11a62b6856b0ade2bb4574846915d519d633a856d13b214046bc467581be013c5278561991a158462c80df009e15b4600856118ce30ec06f804f0ada311c33a953b0986315462484ff0c8e1acc85446758ac2311c61d8c670b5e310c06f804f0ada30dc2808507190a12ac3598c550c8e19cc45e87eb045224fa2b0cc3b1886037c027856d006208b46468a9b194e125425f84ab0a0e1acc2b086750b5e5104ae0864707c23632653d52f1535323606f804f0ada4e9454d4c3b99e630ec06f804f191a328e25f952e991b337c2b083e119c5322606f956d009d310e54d8cff1885321606f804f0952127c633957318a931fe24e84a91b9254ec6614a9b9536158457b8d3b1b1d31e60a997e898c715b42b58ca8988707340e581c1038e310c6a7856d0a02037c0278da7097e35042b083e11a8531461668d36989b1acca4186729893319c62a849d188d2a6e2b08a9a987f2df41de8b78986b15b42b7965d171d30761cd839d1ad1301606f8417009d300625f850095ef037c209804e954713346d74a9b99a6363a527c4cb287127c62dc820493b3037c02784c1099635e2436c2331cc1207616582c29013008c128476980224e7233acc671b0a0f846cd459f8986577a072cb7f170214d45c340df903a14c40e681c1038e15ac2b78af70b3e131c33a8a4f0ed2103c20a819b01be21b440480e513ba367c644850d13e120264368531038e2bdc40e859f098e07043b4819b082a103c52786750ac231246268c3510123142436caf7103a167c2638769082a103c5278cb713b232ea072c531038e2bdc40e859f098e07043b4819b082a103c527856101ca05046a18d4718f2352c404c1792a991da633a8af7103a167c26380e50ed221b44048c6290db293c0728af7103a167c26284c70cea1da45518647153615b428386b3092a21b433688bb0f5e30146008cb72a62101c6538c6b117232ea602ca4f0c8e2bdc40e856d0cea141c3598495189a54c461f8e531869300607281411a8e54c42038d1718f222e46a54aa39aaa35b46674a9b8ed219d457b881d0b3e131c26280e51a4220243868d550282333a404cccd0282354a3b4caf7103a167c26287630ed214c439e81c1098e071c2b58808949f2bdc40e859f098e039433a84ad098a158429887690ec615b42b78d8d197e353462a814115362a8c39e8a47077a293a551caf7103a167c26384ad197e03946a6867518aa05040e08531039a071c20a819b191a037c6db8179019e25da54dcaf7103a167c26384ad197e03946a6867518aa05040e08531038e15ac37e8809833627d233acaf7103a167c256867519de2a6c33ac81d15ee167c1da9735095a131c262856101ca125433a8d431b3632cc6c68d050076202410f957c8ceb20742cf83b52e6a3004602867510122a8c63f4675807603943b681cb05da2bdc40e859f095a131424a8d4d1baa342c6e885af043e1c34101886b0fc21fa43f387e51aba1fb43df889f0f42174c33a86771852098432182fd1a66347cabd832701d20b22602cc010076207457b859f076a5cd425684c7098a039429881c1038e15bc304840f082a31fc0cd8d4d1baa342c6468da31b6e16bc10f8179011610a41018a990fd2116c3d780a49803207457b859f076a5cd425684c7098a32fc6518c00954721b457b881d0b3e13143b187690a62182439e8aa31a5217b49aa8c9e954703bc40e84950ade191caca88df116e219cbd584710a6e3342436caf7103a167c26287630ed214c4304873d098e15842b6856b0ade14346028c1d077a366c65986472bde21b446f4a9b95ee20742cf84c50ec61da42988c7f0c121cf44048af7103a167c26385610a6207040e38ce303362a8c54d4c7f9012167c63f840f190a339c4048c8513b2167c20a8cea93b314342cf81c1082a07342b5856f01c62762651c809190a167c57b881d098e328a642c59f082a103c57b881d098e13142b08495190a32cc6678c6b197632dc2d784290a1a022cb66922707e9321629881c715ee20742cf84c70382066c20a840f098a158464281792b2a366c6d9954d1b89321640e8495193e321432385af1a4a57ba63fc80915ee20742cf84c7098a37b46668cf92b2a05e464d43c7a44a219c1e3480995ee20742cf8531038e131c0e0819b0ad631022cfcaf7103a12542b6859f099212c44048d751b0a191c28386b319be31fc01b826728853356018822d2af93106a9285430a6a29f2404c8090b3e310466a85ad15ee15b428386b3103a125433988bb1072341c6374c4195ee20742648cfc9013207424a85b1298a08a42cf8af7103a13240728d550962353432384950ada141c35990a919ad167e40e853124a6) (ReplayFast.packedGroup 6 0x52cc7c540f38bd607c424a870d11ba161c2d3926511423e2432186490fda3df4106810504c5034624a965701a23f847f18ed50b5653043f387e5113e1e840798fe50e1a3b9a079d4b31fbd0346b2b849501a203cc76f94b31db103ce0b985ab01e633420b9c08b006e08043f087e90fca1fb491287af0f4202ac0b985eb07f2185c29e8ce282e73ffc079d4b31fed03461cf96570b5e07fc3f087e90fce1f943f6922510ce1ebc44f87a1199a00dc0459747196202ac06480d119ce3fec7ed8f9f199205cc02985d312460b4c16687d901e6143432396cd08da0fd438387010855339e2f588dd19c73f647338f9c999b3b6ca568edc9987099c6614b7d96fa333265fccc30afa32fa66fcd1107e911ce43387af0132071c2394cd78c7e5304669d26d1fad33462d585af1ffd24a631f89288bcb1c34abe44738b0a1794239850b08093336666801f046a086c4598fd51f323e1c02985c1286a13147f685af1dae333e01b8267299d33367f48b7d96fa2772661c0d3006e58d46584cbf81a6022ca5b8cb0997709a4386949103fd2df600f821b286a031c6428f871dae099c65d8fe896bf2df450e82f516bd32ee01b8495098a12fc2568fed1fd63f9c2d7957d2c86080429e87e10fd2219c3d781c72f5532de80c84f4996718fc7eb4cb1806e545a637c27518dd0f1613a83c4826f1a9409b4caba67a0dfa0c4c5eb031132a697684fa994f40dc10e9092994b55f401b8f5e994740cc10e9090993f5b4c1494c9b844608a48024c9384a64e22646d41d09c1322678a8b0c8cb7196c1624c85990a113cac14c85972211645c7495b8c021012291c52312b531fe986852c9253169c38689291fad31ae1ce8c6a8f7303bc0bc8035078e1ee4089401fa7e6007c0218059003a5b4c9ba4c6f81160f1244bd24b269a4a322c3c5a70bd60e7c2868647112e161c42a883f1a3531ae32385a7011600d42f591b6969b2d0c5a649a1a0ea05e477740c39dca40e40bc8f7e80fb16dcae880431342101c2318449018601f2633c02d268d318e74683e122b931661548bb898ab0c3497d4af183ce1e524d0d7752ddd11362268459089e267cbba8aee889b2be44d0844d2eea2bc2628c60503f2171435185d8989b0f546dc84e098934bc42fd841e82c7092c0b193970521311e2d996de98870c9c92543af8a8a0eba61dc06100ba073a61bc1050cc2541a61ac6472ae9307627c970d27452a4e5498c1d1fe6128c7e64c1d892e12647e94a9395263ff2602c6ef06b61d0204ac095039d3006372834d278522f62d7803b286e51c445e87eb2be123462d988d12dcd2fde2d581fe809f013ca084bb3809e4eda2e5c04f0b952e4e02793009717013c80948fb809e23ea57bc04f2fad2bb602797fa95d7013cbf64ae9809e5fe256fc04f2f992b5e027930e9537013c9174953809e51121f4c04f07d11f8e02787e29293013cad948a7809e5c1232cc04f0cb1194602786508f77013cb9847ab809e56da3cdc04f2bb5196e027865a8f33013c9f14795809e4faa3b8c04f27e91dbe0278ad68edb013c9444763809e4c422e8c04f0ba119d602792948adf013c869456d809e48fa2b5c04f24611586027922c8a07013c9144469809e1dc20e7c04f039d0f0e0f392c2875f1dd49a1439383ae0d145c9930a814742fc0bc8037286a12541d78113001603bc85c84b9218616bc1c990b301a6099c05143af806e1eec3de87ab0fce497c860840f215a022c1cdc26701550e4e01b8415080e104c86090ad217e09d4a55437f8d461b7a0e3c00b0006029a0e0c70d213e185a0b6c037006a3dfa075c0eb02da044a06fc8810a8d013e1bf83c301be013c2b0856f11660f7c65940df8786013c2b0856d0ad615bc1ef92b71b1e33fc7898d431b3616b425492510fde20dc697889f251a36343239540809f037c0278ceb038233fc1148d4a81bf0e4c02784950f3233aa027c04f180a037c64d826918dd037e602804f04ce09bc67c404f86fe07042b683c301be013c0e38cbb1e2600f46e285ad09520e4c2558db70c8e31342834393aa5e07021bfcc890381073632391b6838f0f0c0e381c119123c4c60281cd2986037c027840919cd07361e1837f298631bc1e1901f03990dfe1e18c9b199a37b40e68bb324a107361e1808b007215bc0e5c0a7018e11920e3c1c10ac233fc6448f130ade15b495b83c3092a0ebc28181c71b3612a465941c7892a0f0c1d5839b0ac2072c2b6876d0ad615bc0e38d5525e6327c66796372a5a4ba42468d3d05d6166c01181f51222101468a8db30b82014c11182cd01161e520e3c49507860e6c2b081cb0ada1db42b5856f095212746558c6b197e318ca9692e9091a07d4175859b01d2008c4888405194a32dc02982cd01161e6a0e0c3c301be013c0e08de11a4e31fc1e194c319e507062b7856d0ac24adc6c780df009e07340e581c1038e1dbc6618041099e229c6a7837f046a33cc686895318a219d21bfc1c7039a072c0e0876f1986229c6a78cf304521d8c0e080df009e1dbc66195690ade15b42b092b71b1e229c1c981c7039a072c6a78d5f099e55cc6e48469077a0dfc56f48a78ac2037c02782372daa25223b7c0df009e55cc6e483c30b6a324c0e681cb0382071c24f80ef19e616c44538d5f0e721e6410d876f1a9e1b542ef86888edf0f0c06f804f2ae6)))) (q (q (ReplayFast.packedGroup 6 0x125400680d1014a101c206840f27e6006cb688593080a142c06188b30b860204063844c818740cc89c8f2322760b4c0bc870d0fd2220c2a640a583960344aad800d021222cc05281cd206240e4819841516923b94061903b006a0e6e04585eb28d1073601d82d30fd21ebc0e68473082a44e4791808b02f20e6a239c2d30fca1e843f487af007611cc8a68b491e56022c92b44738b5e17ac134861710de1c3479441cd85a61f843f6911b1cce423a052c1cb01a2556c0069435092a22cc0e680a5206244bc16987e90f7e1ebc79080d3129d0b4e2d795f0814b10a41ce810905a6400477280c303e2014c2e080350116034c05287a7107a48943c883cd07ea03bc07684dd0a1640d4946902085a716bc01d82030fc25ee443384951e523c9c2568f250c8e53520e6d11b205e5ee478f41cb81a2556c0069435116610642598413097e072c0e6911b205e3c7c62b9124839b44b48a48f270852544442d87eb1b6a40da0e5d09122523c8c88e913b18d644d2079c08b0bd6169c0e640d1aab60034a1a84950b6e0344203840d081e03cc25c801f08e60b4c0e5858704fe32222c3c1f90c0a4cf42ec41cb881e103420383ef03963c8c819913b226a05e4282c0ef0a090b4e20780432966101caad82d309c240dc849914921924844a7542d3808652cca1a84b90baa16642ca840d080e16dc169816502461a22235c1cb1e4640cc89d81790a090b4e03a89dd226d098e9f98055193d03ce81e913d229e3cb474f915101a605e42d5964281a30034a1a84951166010c06880f304c652cc25c9137082a44b481b8f2704ce022c01d82d3228645340778179078e2822169c08b007607bc2d585eb29821f843f492250f5e0fe40558179224642548a080530b8211aa131d03d227a44cc8a7803b082a2d247969151011653040bc948081e7132c209913c81a30034a1a80d10996106481e91511e5a44cc01d85ab04ea203ca6040d18086034489994b3225903460069435092a22cc02180d1296612e4079902f223e448c78f803b04ce03bc04580d3014e0f1c3d340f388523c9c380903681a3449c81e82631e5900360219435003e08dc00680d101e5098e214870081e703cc7dc94b31f6503ce26384d122950346006801f046a08dc10d9435116601a406882d30fb2098c24a8413082a2d240799001205e3dfc81c903b03e2170425d8587206903ce0798ed110de3eda079c495098e12ec8a481ef10de3bec78f8f2501e63ca2437c5eb29821f843f287ed0f4223748918e6721291f667d684c722590b4e20382639f5e131cac641cba272101c89740d1801a007c11b821b286a03440e58263099a10347d642639f6a131c8a341cb83963eb47bf840f2cae3b4466b8fb68397131c25d90370a6244b420784731e4e335c8a440d1801a007c11b943501a23dfc263903681a3007c10d85af1986003411b80d126423b42068c01f043616bc661800d046e3c9a006cc8505a6098c006943501a21344263801f046a086c45981cb23da12ec26884cd0bd61f648d891b91b2e3d3a3ecc4d1099a131c7b980370b5617ac1348bf70fca1e8430b87e90f5e1f8491287ed01160fe4055853d1cce43120e5c2d304c60034a1a80d109761334263801f046a086c45985af10de242401b826701161f6410187e90f5e072a484c5af121207fc1348f7092133dc43f287a10fc216bc1cf81ef04d217ac30b870d1e0e3da42e0956a90df21bc2d78f4d19763d2a437c5af07de00dc04582030fc24894aea83f923690b4e131800d286a034425d84d1099a131c00f8235043622cc20a82d323b646947af87d98b5e00dc10187e10f471fb473390b285a70b4c7b982671986034c380857d196210a43d391b1121246e2380c267197d0b4e24a85af19863d247b78f6708521434169885b10de337a169c1731e09098ea1a80d10976133426384951166098c38082d3233e103c23991b3235a24a48da4701801a098ca1a80d109761334263801f043612543808407081e47648e791d70e1a3292380d435092a1c048e391c923821c34abe80370e0d07060e087078b5e3d5c7ac8f530e1a09a45fb943f2d9907062d7803704ce080ca2187e70fca191c44f87a1238607048e24701882a46ea169c00d04c616bca1a80d109761334263801f046a086c1698701215a3d5402985c1199d1c062d7840f08e607fc3f087ed1cce4302239c25304b6323496d42d38c7e09a45fb87e10fca1fb43d08fd71cce42fa131d43501a212ec26884c723ca0034a1a80d109a2131c00f8235043612548e590c3080e103c74f8f7323b647b406994c1242218fc3f087e921d211cc62f400da86a034426884c7210e50d406884c7099a420ca1a80d1098e12ec83d9435092a0344263800d20d2101c2079073210a4804494420d882a103c83240f38b82161a006d43501a2131c77980d101e650d425d84cd098e007c11a821b092a22cc106908320ba0e7c006907f200e17ac13785a70e1a07c42e088dd24ca228432186490fda409c2e980f904c500363239085201217ac2d3800c841b0344a1a84bb099a131c00f8235043622cc20a908320ba41ec804808b0a1a41cc21483f510b605ce3d18e6681e750d426884c7210d034600f8235043650d4459804316fa104c20a840701a23e347c18f7b1f0a3b3c7c7839d00a6170413780f31f22) (q (ReplayFast.packedGroup 6 0x1d843b3964b240a19e43a08417190a3cca40ec2870b9217643eec6a30add1c0e3fd85fb04ce0994129881d276616cc314887b10c616cc13282671dfa08749d98703047222cc79892a31ccd1c0e1338265046e37dc1f08f310fba1c0a43dd6cb0dfe21be3c594e090c73cbc20a89dd1e6520763fd88158bf602a412982870b6623442e486290bb219d454d86a317661e2436f47fb84ca24da3eec5c729b91c26328825884af24e412b826b1dc51c1e22d8b808e07391c431438581f200a20e5c055119104fe2de84b92fb5003e4de897d021e2632006c1e702b6066a005c01f039610aca05800f0016556c0068069075632141c28a1717062e0409f83ed271a05321c2c2f107060e14381829f2f8e2ec45c889cf285e2e8a381c12f2f6911ceb0997c688572774021807b00aa003caad8473085511fe986895a88e705c42328bca885704bc14943f1a3b209a483943a1a48a50921cdc1130fd1072eb37955b2f6a072a131d01909f5072e2db85d90b3259bcaad81ca83fb059429541cb808601ec00e937482e3002c17881cb03fa53240b8878b2e6e0836392879a82e307f402185b72ab6002c17881711246003c508897f054211aa0fec1cb0c3605c40548419082a007c00582f12ab650d42db804313ba175499e86a31b26426ca0d887b095a495403d820d0cc6015412a83271925072e007955b0b6e3bfc31485fb051d05c600f800f00160bc40b8940b136a07ac1c794c90e625bc20b8d55b003e50d400681090016003c20a841902e2070682197b482e34bf4af382f121f205c430d970f01520bc42db92cb0baa4cf43518d930f12426c36f887b095a0dac33183272c2905c62db8ae30c510586b8985e081e74c3429340a380ae21ba007cc8504c6002c178955b001a0424a1a85b7008609fc1419669001e10342708c5101324b5407980a3098a12b400f816126ea1d9c331920482c305843fd927f03924a12079c32727a1028e131827f001e1384b34955b001a0424a1a85b70086028c25c85870b860a4c9ba81c90ff5028e00785b704c609fc27094350086556cb34840d001a042426a847d08fe4bc42e19374801f098c141827f04a6002caad800d286a1254459804301e6007c10d80a31cd612b46218a5b001e471c0bc81130fd222eca12902320de540c8364113806a1efc3d795f6801f00d41cf808b0226420c0fe87e90f5e32c4063800f01da43f2007c1ef07e2003a089c08b006a05e405587ad0f5e1ef43f48113284a03b481440a3a86a03cc24a8043014613140b881c1006a224c840907d20ce41fc0bc839a83831c1c7b58f6d1ed2072c7784171a86a03cc05184c5092a010c0b8870703820e843f088b7284a3bdc7128ef88743143407787ed10ce5eacaa995ef1e163d3c78c86430ba60c9c40e41c187423ddc77a8f751e963c1c323803b0b82246a0b8c0ef074250d424a8043006a05c40fe87e10fd21fb43df87af2af6044c0bc81c1011632c4aec80c707e3012403d41c1a39a468485783f1038105c601a817120d641bc8368179125105c601a80ef0742022c3dc908b2112417c80586470b4e17ac40a40a3a86a125402187dd007607f43f487bf13420e84077811302e2028c0bc91b308e6471a0b8c03b03fa1fa43df80ef2af604fc08987e110ce48943838f6f1ee23d2464794930a1a54f40b887090e0610ac23749a1807607f43f087ed11263d1c7338f02912700ec0fe87e90f5e1efc3f087ed2bee05e485d8e67235d1f7683d8ef3201241744d087dd0afa224a4d0c58511272684834908310b652f23eec5c103e21f7483485eb21091f761d089a10fb903ce24a84cb0966104c25f8f5f006a476c449906920ee401482d9071073e03ca449c035177e03bc01a88930b5e232c32387e10fce3c3c68487ed234a0fc48594bbfa3a6468c85891d50b4e014c2e08223299d2df60b481ce934300d43e087b10fd657dc0fe89a094b73dcc7aa8f6f1ee2072c7794a5389fa2822383ceed0e0e3d6ca598f54941303f409d49a182f2420a494c5a714a5248e226805700f5098e1298263190a083246ec6571b26564a3ecc5af299d083610d8419081e1054aad800d11661f644918419082a50d426284ad11ba08344d0817923be232c8e848dd9dde3d944658f5c8fb3103c20c8415286a125449184c5095a237435987d91dde3d947ae803b2df11f662078419082a1f64106c035082a50d424a89292bee02ac3de808b0fce07f410649298f5a1ebc3de87e9022607f4077907091bb50d42db85d90b8a2372491cf5f23ae46ec839803502f2022c484d48103f9237602184ad0a0e13ec830886fa5fa01ea3ecc0351342042c0bc91bd216a469c1cf84738116014caec446b977e2f3c52d444da1f211341764263a7e6010c00e801b2d964baa005d55b001608dc131432b8e261c448f041cb8e1a45f2068c9c918b22e1a061c27f06560a0a005c00b014b086c00f400b814a103c206800d01a2072ca1a840707de2d2424a8c89018640cc791846b02d600ec169800b2901030e6448b0d14c644e429b80c2889b1d7c3b288a68397072c052840d081e101c0688665001a042445994350b6e59a413f809909c21814628844d25fa168caf3847f24fe135427d8d930a0d1136a1a80a5080e125400680d1081a103c13f84e10a16277406141cda28205e479241cba86a) (ReplayFast.packedGroup 6 0xfc609187c9133608cc9d986dd08ca27741f8499b8f92175c2ea81230152095c129825b24021b244cd8079193e18e454d856f2e4928be27e81209337048c64f87c924021b24091863926622ef2412c293051e2a6c05e97268f93048c3e482331949093612683270d560bba3e4c7c90246266c5a447c98246585a38ad367145d05c63288cf28247095c129812302e216cc57186290e621c94379c79b0bb9083680a8731041905c6379812302e2094cb07825b04ae4fc4b938a9b240105c605c80e10246094cb0782930b9217742db97f302e11bce09185e0841b083480a46898e4a5b2c234452d8b66349a106c20d260d048e12981232816592c69d9272867f16b42d890e121190a7e2da8721114d0a2619f86f319dd099e2da86510d1105c613480828247095c1a082530152048c30485b304ce01a411a82370a5a175405c961527664df4bda97b1003208ec1028a5502e218ac39d8c8925b6559c1b58c7f083a008cbd7920f0896577c144810909fa04943e48715104a0a7c3c3964103ca4e2a412ca33146e28d4517882513251f2612b83410f922ad414f8bb0956b2fb45ef8be917a24ccc412c82526cd1f260ef9647028a1f243e3884b111a356c5f0933317d529562fd9557040a1a8c39886de8a5b095c12986f684cf048c2d986090152095c12980e116a25814225841701722b8c62b95f501ba18a40e887310e6e1c94231840b0f3614b445380190d461c0c31582670dba08e410782871cda5f1c14f96471701099e36f82f10466099a38aca39053e2952133c7152c36099c4f5ce032d6a3d2238ad7ff2dfa1da4992871513d51bde2d994c92de21cc439288a6824702a412b825302462ad42eb86f7046a096c9d997b50016481490086d30a0232241b592db242d1bde55a80a904ae094c05c95f504b634f436e84ed0ded34f6129825702462ad40708463017257d4041825b0baa0f5413484131a7a08cc7bc8bb30f6e5c441ba4d3d84725ed436a96229a4b02d49064ab582464ce2554cab50a8614d45544ccfaf6a2efe3b587610dbd048e05482570246079c8bf9201177e08d411b8d3d025222cc12d89cf0bae1a9436980b92f6a48140e78767285232242759630977f2994091c0a904ae094c0919201177e01dc12d8ccf01b603641b5824b1a49333e2eb84fd0772175420f86f701324bc4aff94290b452efe09192010dba02a412b82530dee096c276c2870471048e054825704a6592c69e80e116a2581490081230a12096c0418d410b6e333c13483710f1e13b45df4d418a12343c2ec92ed0b8e3fc41344d3d84a6592c69dc2352f691bde2eb86c90baa15bc54d83710d7f1bcc37b8d928247142484e86bf0a9e048c1b84d37ab3e15ba649c5c72e512036406944c93331bcc19f426999260f844cc8c9307c23bac1348f4c9a67445c73f83e1224934be82a83df20b934b69289329186934a620a82549a4f2bdc3144d25a53240640e746f98df258e2690c6210c361aaa664c65925c50ffe1ff87f69333099c4cc49878e4e3322150c6ab08d10a6e3b2832905d5017612b825305361e2c392828f052201742e8429bade202b4b91429985420a6414d898684d7006c1354d1f8f121eea4fec045243125e6273966c854325e415089fc8ba3174410c47158e2a099c7b98ed9094e3dba68dc2e108d1345e2528a929a2b2a4c25491e69a2317dc379825884d700441354d0da7621ab412c4d0b94420bf45b04d0596ce0bf45134d03937625f45f9c2f5136d2ef62398b4892732ef449c8bf299ff02bc51393ff16cd33f629f936299f3198c3b88479027533ce32c84d899df1bdc12c4ceba5b6108a673cf4f1e860f847044ce3a61a569266fc51509c1335e27085530849333e23184e1197d33363b892e299931ccc2344cbf8ab2108a5f2d7cf083d2f8e5f184a5094e44625f1d1150952453a58bc4a31f692a3e25484a72329296e2e583d893d7095c1a08a5b13d62f8cad48a1b17ca2c5c5474cbb9fb23f441f08e228d5f3ed48a784a122811aae35786ab04b1266e9c9899a994b4ecc64fc46513ba2f2a495d30d02ca14b2300c60108d12146495885099273afc806426facae3b3c1378f8e8d8f1b1c3688468991f5ed49cc8292991b17ec12c4c8980ea01dc054824b064e168c4a38c070a0131ae5db89dd08ca095262fc2671da131668169039094a3dfa62bc41501c1314605485fb050e1c0a5e7c10712a11e663cc81910316218a5dfc32d08d1296e12b8341053e58b2508c7250e6211a24d0d665052525fea64856b0bee1c0a49cc2fd147124de73790ff07c24402494cdf51e3a0f8478f491b88f65b5a468c38f072206fc9d648c9ac0a580a3fdcf3301a6033474447038fba18a231bc7890e7d09ae00e92ea84cb13f4953425784d61fec05c82652bf2095c2fd80a904a61c0c05497b105261d843b3964b0c6e4e3c940426b84d60994afc82570152094c3818893a7663212135c265208a09ac77747fb84ca57e412b80a904a61fec3818815a76611923fdc2650ff609ac77795f904ae02a4129870327662772215c42b2ab64eca3fdc7fb2766119413287fb2766277482247fb84ca095c40a95f88e0716cc2fd87fa84cb099413482670e063cda43dc49f18e5218e09d81ce8ff7207431447038e0602e43fd85fb04ce099405482530b6618a440e93b30526))) (q (ReplayFast.packedGroup 6 0x1fc3b6815d080a108cb65826a9727249cbcb8197172536de6db961494bf286c5cd8b5d14be2e7262cc52318b1392e17f8a1a82bf057c62b4ae380ba21ee58189ff05fe2ae2080c10101fa073a3d5c38906ae2df228dd5d706dd0ea600f83a8889b003c1538c1887530204991844d07520c0417882971e0a146c04086d90d924fc472192fd1c961d9c7898ae31dcd146e2268ed9052e10941d4830105e202a478280811e164fc4839851b2eea18d41fe917f1e1e2efa28dc229084a101447e8d6d0a2a04748e78fe910f6461a226cf05089a0ea602e8f05075202046d385e12bce4bf488790330da61eac77b43a99e0a44dc18b8ed90d961b6c30086d51d9e3c142128f1927e2101447e8d6d0a3653e478a8f132ca20ea278cc29727c93c5624a811d2fd51136178808125fa16cc2264b93924e07a45c992d69e2701647bc85d09e1f4cf49c7855e9e1717f430293448c0317f4300465b8cb60b045ba812e88ab0d8c22a4b9383162e4a783c99515aa117c5694f05852e4f946424f0392b6571c3dd4efd8a2a1232776d7d9173934866908eec82c302042f086dd02c111362ee85c9089a2b8ca194ef9a066443c77bd13d15ce3eba779c5c92f693bc6097826a8f575b543d580809ddb189c0978ae88f574b843d589269dcf43e4a194301860227e45668ee3860602ba2e8c7bb0ba13b76120836e9db3007c767841e9dab24441888cce9d9f020474fce9f1d7f5b2cbda4e9f8b662a925c3c0a90add0d561aa834f170d39b63c6940c9cc3352c16346c78c0617fc36342fb85f6284a72dc6a715ed1d063c487409ca745a47b081771fd5393672d93e48fdf4b8c2ce452589521fba28ec5250a39392e212841f2eea11a428d84048a3b14742114c49976e4b6c3a3458b8b26162c6244e478bc25c4c0404e438b26162c2ee4143821e15140a14e258b1a57426f6d4c3118a20dc44f9087286e40a256dcded20ae467487b8adb1b8137b6a6190849bc3016cafd4be5884a35b45f24cdf883e337c2124dd5892e479223ec47d01e537462dd83b89b9316343144dc582fa471a6ddca01088d36e690282929b6f016405c85cc91ef118c47b4689892a1a226dac8bf2442521a626c5951899144e29b8512804b02a4012408d873a023200cc0a9003136ce05493ae9b4f08dcb1540eb806a03aa130c5ab04c11e063c0904a9b4750ac9ba4d9f8b164d2a49dc59b1275367605492849b3702a48ff42ab80ba0aaa158c05d05610abe02e82ae82c70764938407d80fa002a05ec0bd02c530163c58c049b2f01746ce4d6f826635ba67bc6f119ed087e10f94f69b1f1284a1e4d8d8ed65df2156c05d055924f649e8ac08cd31df43344d85869a4dfa097c05d025d360692e8217134d35e68ca9199094e3f3a6bad055043a4292624c59b189135c68878faf095244f26b6c41f080a35a62a784249abf088c7cb4d5d98e6461a592c65716493556aa584729aa72e0451082ff15a50b9e1158eb684df09bc0fb82e681870a0c061836e9a9f126c68b91929a9b39dc11590329a9709fc193828282bf19840af924a9a8f00dca5c4d43815e29fc5d08bb514423b345c04d419c424b52259c52f096631fa69ed11522460f8473e4d3ba22639ec692c3e1224134368cd91b907c23b2a515c65909ed24e6515893899e72e04677ca2105ea2d82653d38f0dbd3296815822b1cdd328e0388e7a993f2b4c8078acc99370c3c1b746b18d622da219dca17260a2d6215fc0a9048e0cec15f85a29913406427b4c6b80ee168c80c877109f5317e8f38d1523222a4a102c20509b531663b88aea92db1de44b6857698af036c06c81ce97a734342344a9596262a545814773869a1dca5ded3c916192c9e5788e2d044a4002592c655020d2bc610e822b0452390a571cc9b1945250e4a18ca686db0dd4578836c95bf39ec1159036956b0d345924aad868a2c9a54ac35314c52a363b387429513459c74683e322b923ae4758374945f0f8c827499b845a087c725400d801a0db2431c4dd25a105960b28528904b3f148b8916f1e6a458c3dcc49b0f711f260e1809b02691bfe53a835115091a26247859c8d0f16e43434473826a00a40e7810105dd0e9e3bc92c086c31eac692434b8eda218a180c0af060a0c0450b43498a662ab21a1c3a70a0d0a767b1907704e245aa139ceef04e63cca14cc5890b2a1a1a091d69920e5020e041812315120d2c54a42579bea38b413a8e7e841b44fc81f4205a132135a091c34306a22a32041c34f06aa0d245e9405d84a6095c0918083040a1bfc1068299053a0c2cb65805c853b0a64102812304a6095c041820d0dfe1e341cb81bf2d960a4214cc2050246094c12b8083041a1bfc3c685b3015217ecaab86a30d1108160918c6b04a6095c091829901061bdc92a85d5046a4ecc21582370b6602a42fd9557040a559c12c86a30e760d6c193836105d211cc2328d7d27fa0a7408e8c5917c6317a1f8c1db13210a660918c6b010616cc09180a904ae094c2fd95570dee207411c830f2c2d09be35582ea84d3072430c829281070fc4054825704a61f244cd825b01061b2c185960f15be004c00d80232e3a4dd2041d20104a6095c1f887c91336048c14c8b490102020c0a0826f26421e341cb81e904b6583c4128a9b04d21724b938065145e0f6a4cdc3f10bc11f261f881230dfd) (q (ReplayFast.packedGroup 6 0xe4e3c283929e97403cad4833a9e934b9ca47859518fd3d1e273848e9e872dec8078b9a9e7b2edcb058d9b2de60a325e7c28d038a07245e74f37842608449bd936f0d213cc620b80e09e5f0a3c6cd828d0ed61d9c4a880f92d711ac636e8c472b950e8e1d186b128ad20a6388957c817f02fc4144e478ec2460a27bce4709ed3c960c9818d039d3c2e00994648137026c80c476f9e1645c2199c1cf06661dba790d3370a512b36566946a9e33493caeb4f15ac7e2e7a6eacb9b14f2150c3138b9e959b37542518acc9bab37548cc4f138a6614fc5d74f0ba2ea128c8ab4f05942a289c1a38a169e073c0c2a0853f0c4e2a12781ca7f0a8a189c5da4ef782ba14a229ccab30a722a9a778c40b295d025e08180969dab022c80b4e9d80723bba74dcbb514fe0d345b84e478eca1dac5e94acd8932463a4a9c0af161a2bfc86e89fe90132b2c52e834515990cc630183311012254a297d30d0a5d37666ec80ae9c4b4fa4a1682589bdb0334b8a4de98992517a6e4d09b0e7d1fee3fd80d301aa37da04ac0910129184630887e4945f37245178e309b930f7c1f28e3292031094480841e929303e44a44db7a4b23c9a6d3c4e915d935d60668e9c8e0f1c1c4dd4d5f892a4b8c6f24a0daca628326aac3df1d51268e27e81712781265e74d80cd1e79262e4cf898b13461dcc4cb4be3ad3e26ea58bcbe31f522c5c7dc47c983921f224c2c1d5130925de0f181d912ed353e29e8c248cfb19f434282589457324c12c92ed1455122e32c848a99af08ec669cad315b229749318aca98c7318c8ab4cb7845208bc71b4ca3822a1a4262fce71019a3c7262bc5b728752f962d58cd304010bce1799432978b5bb4bd0490187fa157a33bc01d0ced173eb0585ce89a313444804bbd8b8e1122593c1f9164d2e2e9f289dc964f2e2c4cd4adfae3a2bc2482cadf120a08bc56f4af1964e2bc4b0f4b938f360962571c5b725f11aae35582ec8b9f273c1ea95cd0b9e0bb256dc639018a0a5252ac4d709b6153c94645198036007428c804e8cef006c0b48c3a8ce316dc552457f83f2295217cc6770afe19c2179c2f9142e0bcc50942f985fe0be45ac4a93a12e40f252fd20b2c765c324cdc6cd0d8615bc328942290f714f44f242278bc2017455c805d13fe328c113887b05f21edc5df878d0f762bfa493c4151cfd24161148e3a844f089c482899a844f38ec1139009120b16d455247c39cfa1c3473f47958b6e5b7a3b7c101058d1b063c6959c8d07130cbc1465b940211021a4c8e90a7e0d22221c44316f5146ea0e851a8923166c6e444738ab21092217c8fd17c90fa60bc8112875304ac5e2429dad1600a2139c29d04e609d413b9044872b29fc5d48b81085e2ed20caccd7083d063e0ca818f039d0d2e37696a4866b1df4aa142fb8d4e11ca150c12f2f6909ae3b88cb6833304049e641618b124c520afc0af05f602bc56482fd13f1030e080802880ff0a5c03e807f0186010414b83a901025a4c9f896d52a1a036406d8b930ede249c08f818d0316056c1ca875f0f1a0c546aa95512a9e492c4828de880ff030c1d480a900fe10549f9808127e25b543b48ef101b60664141407f818602049f896d500fe167c135407f818601041d4950d00fe015c2f080a90102036406d93f1149e5b5449387952a9e057c87c8161023d06660c5876e82c33b543418db882bf0c443658d5481870a5c03e80c28287317c54984a71a9d030e1d48143149e5b5414b8081033214040b08da702be244428486d90da6112c03497b5025e5b2c06182050542357c6f240c389d6124462b946f29f2030a0afc15f24b90a865668ac915a627e4a1987c282bf04e40af94fe82870ea404080d902860a844888a4f0b6a5a4c6dc431b80ba2ae2150c1430bc2066435380a91c861b3452786d50b6a5b54a11858f2ba20a8417486ef0859050e2f081990752020414b844b00d20c6c52796d5066a391c3c682f114be1674971970d024a0ea406d83951c8e0bc422580691b6e09a411d812f2b4e5ba41ab834b14fe2ed4510814316e10d2e77b901b24122a1219ac31b0bc23b54040431b8bc2066404082972fe24f1452796d525c61674102cb7b159e0a945ce41998bc20ea404080d90152066410286830cf624446dc42518c4e09fa102c19912220ea42f082052daa0204b8980db01b236dc76a97b509fa1b643b3812f2d9657441a58241050616349a0836f031e05749e041998bc2020405483a901b20664341867b0b1e36e20ccc0810bc20ea410280db01b20fa40cc89312f6a04bcb6595d10b1a39820ccc3a9010217841028e43052e036406d83e927e20c6c36c84632e2601742c785b31e263de4148819926da0a0c32d86c083330944b9386ef066a06645718bbc86374f14527831a840b178436e82048d8309e41b7946f0ab63c0c211465b997e1544781420585e21784040829707523894bf8878d08c65a4c9f896d50cb6244436a86cb040a136c486970d0d82105c2ac812500565a4c1d480810bc21acc24a80d9089601a46dc85a515b62b644fc920915a52b6e02e8d751bda2b6a77bca2713da498c50a4e258bc20c4414b93c52daa081636a82050636389433a4ee78d8e4cf217dc30505f52476586891d13fd3b761b181a09db316e457b871d0c513b3e13f8edd050509ae1d484631c865b5449380db0082) (ReplayFast.packedGroup 6 0x158c2b3856917fd32de65b8d4ca0134b1c1b7409b81365c327fbc415016d3dce75e80cd1ec90b6e09582da9e93076c06b4f3d893e473a78ac5db17013c4e14c947d0a5d35d62548d74864b05441924de99d8a03347b746fb9a221bea6dcc0cd1dad367e7a48f729b03047ca248f3c9a5f18743ee4d17882e102c2944d1583c6257a3e4c7c921f128fe51f8f132cbe2ed2435c70f10d528be517961899f31b4c6f4468381ee1a0a520c0a91b7114e652085310a713236267944a98570d6ca844ab78152367a1c2c1fb07092ac60fc8c8c8b0f072467c433d8b6a161a15fc2bf067920760fb881c89674c34259429f8e5a0a7a126c1f9049923760fd88dc90d7169c4354aab8b724cba54ecd2f20e5291e6c089ce94830eac68a45398756345a1a4ca9d069214e251fcf15173528f65a78b450a7a29aa518c0650471091e123858d25cd28a66158ab1156e14d45554873948e28f45208a29147e21cc5184f4787220e3c3b094209e7f12c47a3409b8386072404d4eff9c8e3bfa0bdcf1b02fa05ec7684d759aea3cfa11ec08928ce4b3c11e4909806e24227c5ce3d1c82128c7184c2f8a6e2eba08bcb1314c6150c5864115822e04540144c2b985e150c29b8c2a9ca73e2c7294f55a3522c3a78dcfa7220a05e478d4f4981aa034c7024f3d81ea13ea79bd1f322310cc619884689def04bc147497783be25da66dc05d19b530de4ff8b0d260a2bfa603c20f139d2f3eb27913c91df1274b664215a7ba08543b58d408bb7078c4dd44819d0239c424e8e78857b48941fa414f8efa1902072d6091705019e05b80670bb6189c3fd8279081e2edc23289dd11de0ed41298ff70b762f3c24080e506ba3cf415e814f062103965db834106de3bdc17889dd01ca403c7aa4481986e12025e7c0b700ce176c1da85bb04f23f6c5e7414f815207b40a748ef84a623bc7fb49e79e92129c24c8fe691df0344b70853f1ea9176e05b8627081e1fec2ed8067082a068413d8fe10dba459c22289dc8ff7106405b465b80b223ba15ec2dd057a366a14ed20b0e8d053e3138279042608449bd814f06de3cdc9b7828b0539176e18b8c07046e019c05b84190342189c20a840f015216ec2ec827b0b2a171c32d8fe10ff6279c2ed898ca00f401c01a803b1ddd401e7c380371dad3e2e7c585da9ff73e1c83884a120f13fae7a491d109423faa7fbd1bd20ea438c8ef929f1fd53d267f691d50936477a544cff523d612848f14067816e16ec02280671fee2a2408a96cb154a368a544c0b700ce01142dd8a890d960c4408c956f01ea2a941774a8980ce0c5a123d48f02ba3d22033c0b7046601142dd806704f23cba033c0b70b7602a430f943b2776189c1198045082a4c8411b841904f62a2408a91f723ea019c365830d1b26091c160865f2d7d091e33187671b45019e2ec8ffb0b2a019c123954e951308cc11b80a9023255bc3b480f51ff61b2c6c98d6f0baa198ca278d1107462a227fdc313282617627fbd55f016d353e1088d4e9fe708443484ff1a3ae476c24c91ce816f02dc7f1c23700fd26666cd828d038a26627f0c241074538fe2588e3e9fb306440c5876c9f1f585440a4ed5802a589275fd15918e641226eac0bf088d371602994ce9abb1164554478f9ec241d449090e288bb5a5422e845913851dbe12189508d63455448c904488f7357483943ff805202fc1ff41378c9204da1d2c039076220ec3d887eb014e525c46b8ed4826f51fc0ff40b78d62038405b86b10b663f6c13c9614816f189c09b86b1016e581420b941f0d6223d42d98fdb1d7e1b5436e8fdb04a6086cb0d827b29fa09041d183a50ede3f647e74137816e1ac42e388f50d961b6c36e80a90b66112c30482f116a2581413d8af70816105c231937b18fe507cbd089f3121a28ac09b862b08ce09041ca8dd52afe5ff205bc5b31fb61ac468785d92086105c2ca85c70b8a102c5a880b70152031c1298dc50a12141c7c784fb17a611ec258878f008e4a5c0d14dc5ac3627ac6318dc50f5e1fa468e93d91d9137166588dc500013f7e0188072980f09e46034f218a0e42747904fdb84662a92603c5b320865c6c14746b19eb61ac41198fdb0dba1b5418795cb01524ecc6cf8fcd13ba4b7c6c98c07121a004408f97eb2dc13f6e7ad85b30bb2171cae585c520861ac411993b3051e09a412185072c4e13ec84e8d7c8d631ac42f04fd98b5e08043f087e90fda20e473394f122a53f462698f8509253f3e8ad915f07c23a4a7adcfcf188e3d6a7e7c46504664eca7b6cf6d034123665db88d89f9b5bf406080c507ad3cf66cd936f12a1236679e960b0b1223627dcc0cf2c893e7e2ad8edc9f3b270c4e4898d0ee626e27cdcc4113913e5e112821d1c6d3e3e28384fb213a11ec25886fb008e4a5c14e4bcf89022f3a7c6c5b302c217627c5c17b02fa3b5a7c4c71d0e52229a7c2d69709b53e0e52e8ad315b24da456544819b3612044a84f7d94e227b40ac8a7e9bab3c0c6ea495192a20a326a7c2870d2130be6a78c2e9eef2d5c50a815916e13dd692584d89ee73d840668eb88d771dfc35d4edb9c46033476d4f71892a04745414f6d823e03dc0cf4f6b83f2084c14387dc9eb7119420587469eb34ae40668f9a9eab270c7a9cb8105522ec2651c11719453d3e1548a169e9b3c9491e40c383f20a1410882430185)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x351c786416d818e01fc10d826302d90afeb228f1d1df63c7c01f85c11b89098e06d80d900fe140c05485a282db098c7729001205e40440b6820ba92e1704029869d0415098e15f833b2c8a098a19dc5af0b62446215fd0cd1f462b9c863425b80fe07e405a88b3046e08d405185d701b60364225807500ee01a4150824304b5098e78e8f2d15ce3b4212dc0290a0600a4a0581010ee2098c6f2894715c1087e0978702816b028c03f8237046a4bf487c84851166175ca05825b016a1b4c60e82bf153a32145af9187216646942d8803f077a17040298c3f043e286215fc07f2d1e53aa05ac485190a028c03f8237046a4bf487c88b32816086c05a8b81171e33bc89e911d212240cc791805d067502d62428c8500fe028ca0588c900d208dc11a80a904b64bf487c88b30bae01d403b83bf068202d45ad8b5914262d8c807890307d60a8430483bd16be02e46ce96c10d4a13ec2438028816b502c15f8a19172202d45bc43bf8146121497e8c8500fe502c4648237046a43e41e08b912f8e0efa1e0c3c1078718acbda43c1ac8e182469b43bf890a321403f805d046e08d4459821b227a447484890331e460cee1e083bf006e1f6215fd40b11924bf487c8341057e44f48878f432bca12a4251833a857f4bf4a0597c70f0618bc15f938b2c8e0ef41508609143a09fc3528cdf09f50afe3c182f50256214496c95a884b702a403f82350146121412d84952bce175ca0585d504360f0c239841d0ab22b1c55897f72aae094c49c8d11057d24e61d18938958f01fc11a961488e717e42088d9324fe1384b0a425b892a502c10d83c3083e11cc6b484e104fe096c1ba83551273321435842638d4a098a217c5af03fe1f9c44f8673286e191c87d426b80ba2c1a05ac12b05ea2b1a051c0a3016a09ac03f842f046a49f420f80992c29121603f846b846a4eca217c00b0b6e02ecbb540a39e6a028c1358d0f00fe08d49d980b90016101493e841e814701fc03b826b01462b0403a8029046a10bc24280b92f6a5ffc855442f8a0e09acb9e8d0f00fe08d411b821b276602e4bda8a41255a4c8c005927d2ce21e4c91a9023085e24e42358459230e34e423d426b80fe395c79a827f01b6036411a807500ee08dc13582430a0e2b0401481992e7a5ed452087611e9509ae03f84631166036c06c8ac1046a01d403b8f6700524064135891b0ed65ed27b3ce572d823cd27a5c9b52ce93cd603f82350541395e06c927d00fd38fe8898919206d350e25189189a3747f48a34a8d8ec22a32437c36510dd326e2d987dd299130de2e396ac8db71b6c2f04b87892e53c258dc66b1636395a398c0370401143e13c812f04f2555c0fc87311f9a1d1a1fdc5f10a1e4f5c91183fa95071b4c34544f9879e13e21dbcec1076e3812534c70d05f2536c9154393a76618e468d41c181c2067c1c986cb0db62bdc2eb85d51fee50640978b86833f0384534828308962a0c0f38393061a070408482f12c0a01740cf8531186d2a0e53483932816070408e87692dca1b7414180e106aa118c96f8f35208e45cc746870b18c6101c8b14a6994ca0e4ca0581c1023a29a4119903f2f6a4d6c64d4393872603824a3c0b92f6a251c520475f8ebe5f421c9c1c12e7a343c1c98ff7082e102c20a86f729925064b028d31283e171c9dc811d062638fc9e28fd0872707041c9973d04660a0c13f80b924e62994bda8241148204743b0876726820dba464cf67144207745c0436196a258140f383612be90e5626184c708450da61b1828283830da40e0940b0baa175c36e86cb0db603844648d43072a405c6934395889602a41788dc900ba0d547a58a83160e136c26b854f0a62119c1ca87f116053d2e2098fea9a873fdc14141c1846607041b482331a6f0a0c150436986d20e4e11982a086d349cc0708ff72cd2112c1a082f11a8617542eb830d0d9640fc64d83691a6e14c42ac90491e863d2c5c08a2116e20e4c53f503f848209fa64dca651935350e0708ff704660bc41898b5101c2112c5328d432e7a09fc1a080b92f6a36743b587610ece59bc1779341188614242ce8f429a8727cc1b78d4b207e0bbc34980af2626350a7f5c11722e12f4e2dd80b68e631cc43928bd293cf279c7f54f6783be079450b4c6f9ece41ec63791c0a09f2bfc587964913fd412e26a841309ad41265c187f1176140a653f8b35821e28821c9c10f07252ad655a8b349f2f32fc4add4f912b61cf239fc7610ece1cfa724cf971c911b462d596c729811b1e2de86d10d8e1c22813c5cb07b5408e2a9933a8c6f1bbc31b5021a1e239941f090f29b9b3ebc887849f226929be6e6925c8a8b15142a0853f14dd0cfe19f929094d707dc03280288a8b2d3c2a28a6aa03f1b4c2f05017882e02a484d8740a02b433c7298a629db3513cae54a959a665a843868d3c86ab0d5454a4dbd96062ae41528b0e95b702dc13f4295a54e0a5456d966c979b1d943ae8ed894db29b45874b11a83a36f2543cbcd150e14f45e44a6986ea0dac2ac86ef2e2128f620a827e947329a451e45db9622176a4e9cb111472076c4e9498583a62612809c51907b928e658885db14712b865cd8a1b172e2b845bd46ff841e4eca1aac3550dfd2f4e30d8bd2a01b07440cd89f2a017150c75f4d4d831604624d4c9a916752cae595900f167127bead689ee97ff) (ReplayFast.packedGroup 6 0xa8440a4afba13615aa522cf9104562912526cac7149a3f4a563cf9115f2101c7f284131ffa10547ff8edf158e33440c44af99fda01f4570c0e108b922be4c09241115d2b1e03e8e270b6e086c1108aa51f411b463858e268313022ca6081890bd609d4130853d0da12aa67f68a4d87ca291603e8e2694772a6c33a82268857086c03f407d80fe02ac7e9807d1fda11ac45983df1fb902ae03a842a80fb01d40558fd3082a002c03e84071dbe3ffc213821b1fca54447c8976d10b502ae03f821b046a3e447d08d970fc21fb40558e671fb902ae03f8f91046a3e846cb87e910721ebc3f0922500ba16c401f8c9711663f942138edf01165444af683f501563ffc29d84171ff928de2048746946b0f3c43c4a338d02268a2cfced50b3d1aa63548ce284db13241364a2da03232a2501caa92db1271e86f8e5d07c2435243dc54310f5264e5058bbd0bb1258e4b18f37229d258e4b19141093a44524b1d1f309324442290c6330a410c4e36a8312928f05549af493996a20bba495c03d29b124362dc8f888a5b16ccb78852d0bb1240e255850888a32c144d28aff161e114458448f19f9a4f92296c6d90d9214b207bc0f71a99067e0cf831691cb598cbde48af806e097ca4b4891acaa297219ccb65067121ce323958090e3282c998482da5da13ca415c5c915e10a0620b82808fb308cc33847c98b8e1ef62da94a2860f0b2c18343818c8e03bc3de889f2d9a0444339877502820e02116c5af006208b41014787820a198427384ad25c51dc60058d8d274e02a40208ed51ba912362e380fb28a6139c246858d0de25e8421c856a8eab0104909474b846a01fa03ed3ef00f91cf6118807e8e2b05e4130470398765c72260c6e5069a5f8a1e1c5b50da613041e197848d3b022caf589c7275119465b4936516fd148637593808607286c057830316f5122605487890baa175c6e443c38e561c7c3288b92852b0a543a343c18e7a0efe37586e91b250ef629083b084c300dca468730800b001413043998b5e51fc1014387a8ce271ca6f4383852e1d1a17dc49525c62b32174d275283a4f42131c82d070d096e41587c7025a4f520d4c07f044d069e03f80e0831f063c3c18afc831f2be43be8afa82db01fc07341298962512206dc459073103660b09794816b0a7c9dc40a3808249ca04dc0b706d101de71082e90cae096203ac07f00ea11ac005407580ea063c03f80a328160174581407580ea069c0c78129013605b405a844b00fe028c2eb85d504fe59a414184630352090413f823b28162da429883412f8e5ccc444881b26ce01dc2a98b7e80ef0dbc2aa8b7e80eb01fc04d8235014623c405a80d900ea01dc06d82fb2d82063c03f80a3281608d411b89cf016a112c0d3812900d243e40928263029a2234424844b00fe502c034846300ba2cb49998b28834f063c0b680b501b6036403f80a3281608d44b19615034e0174597418f831e096c15fc05d1619096e0b6818f013602d406d80d900fe028c11a827f2cd2069ea05807500ee090c17d8cf2831f026c05a80db01b201fc051823500ea01dc0c788f105f65b04150418f834e04a40b680b5089601a4231818f04b628b45228a4d0d3e47ba12dc78705ea2f0ca178bc6831f02d403f823502da04a40d384630f0e026c06d80d90896028c2eb85d500ea01dc03480c701520534446888f0f8e212445882a104fe0a0c0d484092f6a4814319824304821dac315876725a6168c3208cf70ee2198c369867b271e3c3c0c7938b07da049412d82f5028a31bc24f8b5c84b728741de8872835301d403b842301324bc427085a308fe12240fe41a7816a118c05186a500fe08d404d80b511660a8413f966901b603641218c6a825305b41c1825b016a01fc051940b08c6112c0348bdf02520afc5f44129834e06a409442bf82da01fc051940b04b608d411b89cf19e5096e05a807f0146502c23188e513e6026c22585d70baa08d40348a3b03ca077c3c183c31466096c7128a371122208402e8a0304fe0a0c1ae823b06821c5212dc1a7035228d4094c755108e4cca04dc0b5089601fc05185d72816175411a807700d2182415f88e513e604a42318417081622cc806825b147607940ef87830786190451988af1092264c51a86a51b0213f44868ab101350afe304816d016a112c03f80a3046a096c1df82bf0781121613c955688e71e24add861b194d0f0603f940b2f8d0efe12d8609016a01fc05185d72816175411a807500ee08dc03488f1139e43e409283bf0f0e0f04239860907862c72239d0f9024a112c428810921f224c44e78417081624acae487c9251a2ac432b84d91e110f06a058609139e43e409283bf0f0e112c1e084632c824e2a1e0c60908960afa1dfc44b04c60afe1e1964684c7112c5f5846317c221c41de874b2715096e05a80db01b201fc05185d70baa08d403a8077046e096c47882fb04c61b6472d840b0f92090c10f426380fe08d411b89cf014624c447880b50bae175403a8077082e102c49587c9251a2ac432b84d3159a2e6a12dc16d00fe028ca058cf284172c7c598416d816a118c03f8237046a028c02e88b302da1b4c81b86d322421b4c10d91130da6235c3f087ed1cce424a0b6c0b5116601fc11b823500ba086c063825b02da02141318ee5200240bc81690110072082a131c33b057e)) (q (ReplayFast.packedGroup 6 0x29ba520d2610e9d268e23986810dda1ba47e848b98b661b3436185d515ee4e3c693487b949e290229dd2a71ade29aa039cbe11f763b4c03980ab1c2901ce7c0887b1f925b6c3f487af10f63f244d18fc111723e947c0827524d2001c2d58037101e3efc06781c72a361f943d087e7113e1e943f0886717c23eec2db8beb00e63f141f181d31f7a171c97886430a76004490a840d296612542568fc700fa3f0c336870d1fae11c43be8cd5246d14ee5f08fbb289e514426e8fc308e211d429d840d1f8d2fae1158f8093473e041158be11f76268c5f08fbb10f63f247c08189080e3efa5f0cbeb17c21d2c70a4beb97c238547f18f9517c238547d382231f02365c3f087ed1f2a4ecc73388b31f792f867c0805d07ca08ac7e088d70fc248945f58be11f8d2fae02e822b1f8a2fac09780a91232128c24a807d07c216d45418fbd0b8e2bea5f5c87b05052fa6251807c97c32f8443d8fc9081211947df95191da52f862218be11f822fa47dd812f00ea38541f08fbd2fe65ed25f4cbe11f8221ec7e480751c2a3b4c2038fbf0e163e025f0c44b158d0af620b82bc90f70af443d84171f8121ee43d8fbb17c20af4769887b1f7610447df83df1f7a22cc5f5829690f7106415ec2bd10f60af47698c1d089603844ee8427081e3efc29c96c904362fa260eced3082a103c00f800b1f823efc5f5c21b084e2fa63808f8090f710547e04383884e1c0215ecfc700ba2fa415e8fc113ba0e0c1fe8ed30342034c5f586271aba5e6c43d89e897d759344d94383883a0af65f48fbb1f8e017420584651da606847df842701160af4531838307ea14dc29d89b116960a9c02e89191f010e0e7df808b00ba216c3d887eb18ce38541c1821b11ae3e0215ecfbf1f76109c7e380b71f4e3e04045805d0b6208a413088d712321f8429d82bc97d33eec02e80c7004e3e945f4840b1da63efc01c94970f4e1fe445f4be99f7601d47e08be187ca3852457c429115d2f1e1a08442978b191c25080ef2a010ce627e8878866f090419b81c506712f0e1d183550682090413d49ef8daa59c24c7c7e7113e21ca2cbc597131e27ba5cac237003d1aee34d86ba972702dc1414b658082130c76a811a96bf5814907489b86f61a6c44d4b5b89ba30d21c0c38108e12c9e06a8f72959b03544d948878952221a017c035005d2a3e8b8917322ea458c2d38a68805f00bc01e8df8875304b41d44a779512129c24d91e493b335e454784a523d5221e2d680ed0c92221a11fc7f9100e192411f49d3873a27624d1c4131f8d1b463688f87005e38da3a1c25921362bdc3a1499b8fc21f9c41e889f079a160c46f49478dce251a0c4c5ab0311228e0fc92048d5b16a44514295818a0a5223ec59508f91aa62d086a889f31ab427c45db8bb6274a4c2c1d9130924f64d184da924716d44cd47ab86c61eaa47bc0751245225e6d38cc8904b06ec62c457f84f215fa09bc5af026d11f62c6847c8667197c19946a98b2a1aa23f1c5c717891f562da8b2688ab155422a462187fa23da269d38f2e21054e2a1878302a61b8c63c863f0fa911ce340971088870a0c013827a86db1304995926286d7011425d931684df4b6cab380132d39093631088a70f3611ca013c07504de009c05c81a301ba06f41b6862103ce0dac2698443050e0932269c7e3004e02e40d1893d0b9e089c013826f0172068c06e81bd17260db2137c26f277209bc01380b909a61f8c49e85cf1726089a2e7c1c10621134e13793b90c42009c49e80e1082e3bfc221c7e30526085c1078c51062e089a137cb5f004f1f8c49e85fb04f2189c312807501c258145a88463082a105c2058ff7283e5e5c01385cf278a09bc44b84d3159a04742218824804f09e403a80e11fee5e5c20b9605283e102c20a84630896189431382530fc624f40fc8609004e00440158047023a125453b823925be17249bd85d90c861acc12083a31f9e510cb0d4027af2e5814a0f802714ef090453b4027af2e5814a0f8b5103f2086c11c85c92c160a1c63f80270d2209047c283a3147e3dc475f47e38fc6189c3f180b90bf604bc5b282928fc701d407085fb2832105405b80750dae1f8c91a8217041e5b223f1c0750172068c1208279082a112c02e8aa9127a182453b85b3082e118c3f14a7787463e0c1798ca48fc7090405c81a307461b5c0e88b510896086c276823913a236745ad960b0db21f8c67997c72c8e14043178495172a402c53b4bbd89ce3f325c9c93d0bf6070411c8b658b6620725afc5fb28310486261812096b7441487f91091a8640aa58fc1390a0d2c76729805d14c505ee0bd8f1b1e5205dc7da4afd80ea3cc257cd2ed0d46141a563c07501c12aa60f38a4d80ea1b5a49ec075127a1ca438e85fb03f21e6c9c7890c927b24f42dc8f8d149a2c9c27696c8949b170c779493d8b72293449e9556949b1b544864a458172290249ecff701c11fbe05c8d9c8a8b298c2a28b3f0a862ce2368c0310076387231ac4950fdd14e631a936080fb3fe457c8f910a723f9476f893d1ffe01f4368453980fa389c49e8fff158e3f4c1f08fdd0b8e5e1c21a8fa107aa088420484e71dbe14e413a8918927b2b1c7e98aa900fa389c563893d016e29147c8805d1fa63fe41f08fdd188e08e448384170a72246249eca4d1fda01f42d9812f1ff224f42968afb0b92) (q (ReplayFast.packedGroup 6 0x20d45308aa0967715942b1974495432b9459e8b3b18fa320c2d9841724a232544198837244a2204bac8aa118e21bf4aab4b3b967a15942b18b3b1ad6105c9288da916332c6441b4b3d8952129c20b8d7a96772cec2d681b6967715942b184172e8e5d7c6bd4b1982f25d72572c96b12ca321c2d684a9036d298641a842b082a16ec4b5896514c2106459b4a618aca158cba38857107e22045308cb9094e5d12530d43b09761254ba98960906b035c215840b12d620d42078c86906b17e4a0c86fd0446104459b42238aca158c68384a31069035e21580d7082a094c4b5840f12ca088c45acc4f0773022cba3924118cd088e2dd85650ac60ee420c84952e8e2cdc42b883f11025d4c2a4896102f212ec65c40d795ca02dc06b8c8714c216cc45a821b04462a9457a48b584a624644ba41b7ae8e496caf640d781ae02dc21581b71a7e094c2058d6b2e8e2cf442d41b781ae02dc5728253036e10aa3dac5ad00720ec441992252e8e36920dbc5ad0072102c1d88833244a5d1c6a280390b5a102c1d88833107648943f597471676339206bc25318fa035c2fc85fb1c86320c638821b2eb206dc42d40d795ca31f412980d7188e086c58c40d795ca02a463e80b701ad06de3f588d718d9035e6408c770c125dcc3ac81ab036e1d342b3856319222f1c5c38c1f0c820f8445a8c330f6a01d406b89e2970f16cc2b2856309fa2e1c52885d9184a172417e978c978f5dcc3ac81ab036e1d342b18c1507c2190461988b500ea1ed406b89de970f16cc976847709f6070c68b4b19923231b2572c42b15ca321c20b842b15ca31f424a8d7b094e12646578b191ae52cf63f58cdd167716bc595c2290e612c6607d8c8704a6102c6b5808b2e8e216c3d88c672bbe3112572c25309461274572848d1bae2cdc64a8dcb0072102c6d48b192e8e348c42d82790fd633d468e8d60963315a4044898110b61ec4a428c6702d61d5462e4ae595ca105c4b54ae596322cac572841712ea34743f092252e8e10444b24b2b84f2105c4ea4b1989522f54572841719722e144ab4ae5882e23b255fc7eb1109155e2b285630aae3042550c5650ac6151a4aed4f112e9123625184a9198910ae67d842b1bd625745508c65082a360c2058db1193a5d1c912883307c2366420b8de724d62e1c24a8aad1ba612346ef4aa1885637ac4ae84151b062a8467d8abf1b62105c6f38c9d2e8e4894419926b170e2ab46e9948b1bbd2afe2158deb08162572550cd99085637ac4ae85690ace102c64e8db12e8e214c3cb85b30b1e272c6894a0780ba37b2356d511243a1ab2215ccfb0856281c6c18aa107c23662550cc9d04ea10ac0188569154236c4a88971510b601bcbb64aa18856281c6c185c71bbe327413a895d086a5e1c20483d51a26379c27382211232125c6e94a4b80ba08ac1004a07993a10ac4ae84070e1636c2215cc65193a09d44ae85691496360c21584091b625444a73885a8857292c304895d0846325c6cc842b140d292e64e895d080e104c00f8db11bce086c0c44a078ad2159c3a58d1300a617041e688450fd6530464e43338eca0ccc17549c785e6331c18048bf8c062a6a39ed71302bd168e5db8245103a4eca1d2c05d1b790d6601388d903ee17543598ac700ea581410d92bd0c86009c03a80c704a616cc20b840b0c4e31fc5328359074a3ec471843a58b4616b439e8df11f160e9239ec5ad1dd60f841d284a320bd168e572905886b30d646738d0d06921254a61892121b10d66a7e85af03fe510c3f084950ff20d244e39645117e3d5a1a8d57f19e506760ad835903390d3e5bd8b6b068e2e7a128c2f12f8102f62d18251017202f403f95f5069e337c070960508c64b747258351054a292a1a8c351054a2ff442f96068b4702e405e807f2bea0d3c66f82a506fa292c17f8aa086a30a9460a434f817a2b3a128ccdf017a017459d82a5157d02f612880bd00ba0a840978b3b041e4d1458c820700ba281cb248c1316790c0e1078c34817b094466f80a9158e02f418181c10e7a0a82181c37d08960c0c02e8b2a86070df41a78c07041e0c0c2808cce869f017458c82f5140d0a260e08238817b0df4b7a8289068202f41a78b0706a22e7a1a7c1e701724f7cafa81010b450a2653c834f160d09465e38aa900ea33dc108820f042633bc05c8cdf06fa02a42eb82331b3a166c60e8b512c0a110c128836f26d6090414486392b7e2efc93a8ca90a01094640e8250983b02e42eb8d9d183a304cb029009088533de66f837d2766321461a82f11e8533be66f8cef041e081c4134cef99be0df49d98303190a3d0a61ac0b92f6a30d41464827943602bc4138b5c99c718245204ad795ae010406e4cdf96f6335603a927299a301d40e085e0994f16ac9a98200994b097c45f4a898b56169c81e4a7794ee2a2403e84991fdd31e636984af0d1531be1a4855f2ced304e1438bb286930d24a0088e91826150c6084be98a8607649d0928703092ab62528be8939b07244e6408381062ab255ac3fd0e8d2ab65318aad156931ae902934498b3074c9a84c518026008c5f0476f80261dba61fc35d272930ee1ae8336986b01d42764a419112206c5204c1d8cfe19e43f74199817202a497d820f0332090cbda85a309d92fae10792fb048635023b7c0230edd2f867f98da28793150c1e44a6f89fa) (ReplayFast.packedGroup 6 0x88c643932112ad035e03d842b000e25a406b896112ae12ac4ba8147190e06dc65c80fb0326259477e84e712b2497c3f083e1107a313c0c68ac7279e016457a41938ad2064a0a3c40d028e25920dbc0d712c2255c25585a70aca159c1d5925109522b9441988370a2a5ecc41e8807113e303457984e72be650dc4ac821f1491051e2b4951110b61fac3d880d712c200dc13a8e11290a051c65c40d781ae321c0da89652b56103459b41b58ad2064c4ba40d780725d3203dc42b048e169c03d80d700725d341d881b7106e2204baa81b51b4210246e541b580f6035c21582470b4e06dc2b285670ac606d41b58409196a12dc6d28c11181e155427387550a8d0dae01c85a7076220dc440975510761fac92f8cf4836b10ac123807b01ae00e42d383b110761fac708883711025d540da840919e906d601c85a7076220ec3f58e11036e339206bc07b048e10ac0da80d7080e104c1b5810907b50dae0da80d70826101c6d4836b196a12ec3418da487b733946d48cb52eaa2afc708436b81ae06d403d824708560dac6d0975310d221fcbaa84131b510dae20380d6843f1d340c688da81af06d46b5807b048e10ac66e821f1ae656ac06b421f881235ec3869755110a220444187eb114a22ec68e94bf1852355c68c8c431a5506d603d842b048e169c2b485eb2a22216c91287b10fd622840da8cdd04ea32c4a6082a70c2506d620985692a22215c4409755107e5d4c6e58cf50ad2544442d87eb0f6200dc13a8e11290a33140a3c16b06d501ee123842b0ad20f6c03d81472ec2087c6bd414780f6091c0a38413036a10246b541b58ad233740c9d5112a56216a0a3c5690072051c2048da52a225c54356885b054e1fac46b8cf0828f09d4678407b8856091c2d38835028e06d403d8569081235ac02e921e80f7051c0da848d092a10ac12385a70ad200e4ba684a9032610ec272840900f61ed2272c48d1b1632f4272855d0ad215942b1840908c6154c6d089e5154e028490f44e5891a15942b18c2707c215542318b6518a510ee273843b09de32f4792811c832715942b385631842154c60d418d8ad2159c4e5407b828e06d424684950a02139c275866b0eaa01040c9818d09ca1db403d466b848e102421585a70ad2017490f854798960f846c3448d8ad215942b19781181506d641a83db092a10ac1238d7b091a00e4ba68dcb01f62ce401c856907c236442a38a071b51051e41a83db092a10ac12380070cd6051c6bd848d00725d346e580fb1af6108c2b28563036a0ff421b8c250db22baa0dac5471b2215a42b2856317fe30244b38c0309060f842008c5d1b2601fa0a3c42b048e1c3c1ed84950ad215940d881ab036a158cbbd85091086290c60185551532043c0c187d10f8e05140a3806d00e20bc44ed8aef28162f7c17a8c071781210e21582470aca158c23188430aaa2ea2421c70f036206ac0da85631442270c53f891700da043c9ae483587b6091c2098569043f33d492f87e1244a544410f43db892a10ac12385a70ad21c342518499094e20d43418d73080e33b41ed8da0906b128c38685a70ad235dc2038cf107b63692341c24708561c3429885a70ad220d4421897f1942101c341497f8ad2101ca1d858d28a633841ed8d869087001c6b38547084520d638685a7106a32bc66e870d006e09d4a2e8c452db6210c2c0c5690ace013411583cd0b02329a41ac4070ad2315c3dacca10d0732d41edc275243d091e003842b048e35fc1ed84950826378c2538c571995166e04585690aca5d0459d43db800e091c6bf84071b5a16dc0458007048e35fc21585690aca0fd442b883f11025d4c6e7976319962cec2098de2848f001c6ed842b0b5a001c1238d9507b6373c27385471b5a55e40db454789ce10d45ff43db800e10ac2d6849d036e5d4c6d6883f081220dc6838de2848f00e421585ad000e091c6e7849d29f65d4a123c00707c2318403a842b0b5a091c6f184ab07b612a46658755279e010434181930ed90f6e2b28563036e304428a8dac848f001c21585650ac6341c2518837110215240b581790eaa332a10fc4071b51035e2048d7a8093102cba38d6a800f29840038c870856035c3da8b8718fa2a8465784171af65d1c42b8853107e1e5c05480491ae61264ba940498b66321c1238d67043e012412c85f512fd01262b485670b7e0f34024804d188a01d49e7421f8b1a166c2ca821f2e79091e258945309ce2cf42ca859b0b1a16841ea84390fba13fa003cb870f6a20d421585ad000e06dc24a849d0946151c2468dcb01f62f546c8945309ce16542d083db048e48f25eac3e11673577c62e45479542151c20b8cb88a8f15a42b287b5000e022c1fa885b0f6210ac2d681b7093a00e45c3841712c201741dc9485189e05ac3aa4007970e1ed455080d7085625ac63480070946105c64a40078ac6001c64a84c300ba2ce2003c5690aca159c2b18bc7106620dc41e922510ce22041fa83f32ea6151c003858119161bf41e68b3d19012e1e3da8a6108562e1c6bb85ad2ec206dc6484bc7a9e231b25c3c41712ad1ed65508a61106a035c2158c8312ca35ac65a87b5082e36a23dac5650ac6341c2518833106e219c44097530a9236840b58b871b0e0f8462587550f692e1e11184a31a0e20cc43397531b421bf46d28b3d8922514a550c42b01ae)))) (q (q (ReplayFast.packedGroup 6 0x158c21a80d707fa4bbca7f8bc881af001c06b83fd25dd035e024843501ae051c084818d032652a4003418d800e19942b281ab0e9a158c279887909ea1d940e1852b0319064e06b81090092001c332856503561d342b184bd0992051c9249377086a0ce427984f50eca070c2958bc9031b30945f78a50828f5dbcbb840d7881201260db8007028e32e406b84cf00922bcc32b945e809300240c6896901ae001c0c980e901e22584abb8048832700240c6896901ae001c0a38cb9191a23b413b803d0b5225d4aaa87e10092219c0c9946312c1064e2b285672e7506360a380d7000e32e4267895728b61b4c00340d7828e32e401e80070aca159c2b1818d12d2064c06b88ed0e6e09d44ba896129e220cc433846d08de539432180e915e6538c8fc842d09924924a0e8c1a81af064c59b803d001215942b1817d01ad09d625e86552605064e59b803d092e25844ab81471972001c32a945312b2125407d83e12bbe313a0c6c03d07564d620a3c009007a00e42b28563028e25a40c68b37094a2c64462418d800e06344b084b5001200f40a389690b52195401c85b512ae1b4ca3e86fd0e3e1cac39c879b015223b412c817704ee0e1c34e89d50c0a25920a3c007031a258432a8193096a051ca4f4193801200f42b28563166e12940bc80d781ae15220c6c009007a127cba18869107e215443f8837258a25a42b285632e8e25942089745166d05ce67a859b19c9046e6d281931bb500f6003803d023616f420381b70bb217842e385c90436256457a818d02e621120dbc007028f1b4c4ab411b807a00240a3811b12ca06dc20a8dac836f001c4aa8cb512ca104c6d4817900ba06dc62580cd00021ebc3f496db19c906de0038955196a25942098da902f250e473584951b421414672411b800e25540db8cb90826105408d8cca836f001c2b481b7082609d424a84b90b36372cba1886910aa5444bac8de313e2348a13ac00708262554a1c841502360dac63041b7800e01740db9439116906de00384950996166c59b4147800e00f44aa8009028e32e44b288ed006a05dc0dac05d03f5051e01e8413082a001c01e8955034200240a38cb51b5236b46ac817904ee0a0c5314147800e00f44aa8009028e378c6628d61006a05dc13b81fa828f001c01e895500125d1c42b8881036a332c0a38cac836b0024ba3885b0f6200d40bc805d2909046e00385690aca158ca88819310ae328467a888102f2166c2a584950dfa2a0c6784049836a259201ec1b70012012401e8d01190e102c6bf8275188a33746808225019a321c2058d7f2db616ac3f087e92c8a20f43d7811b1a3109d602e8c87192e359c0c688450fd6337410e961c807b01246808009036e00f444080070b6a35ec6438d6b2e8e0dac4298c4508461e5c1cd80a9031a359c2e38de1299215b432985f7261a1bea024c009036e00f441f80070b6a35ec0248d6b06d60ee2024c0070b6a2a940038c87081635fcbc38d6700ba08d46228cdd005a0cf46bb87e10da609d441e868b0dfa160201ec7ad0fce210442b97471ad600f468c811b077a01246bf43bd800e16d419e83b98b1e311219ed6db19b9046e302809900ba001c2da8d7b190e34040c68d67186e325c2e384350022007462292f1080a0334bc888e1067a046c657403d90ae5d1c6b587fd190e578401e4275800e13242578caf04ea35ca1cdc0070aca158c37e87370a9605f46ab436b80ba0ee213ac49b2e8501260248c86836f321c0db800906d609d466e436b8812321a13ac1931ad5091e2018a010b2613e42248ca9095e142428f88fa844720b443c94d683f75d1c9209484836f105c6bf41478aca158c0be87130a95037e02e8b2a807b102c6bf4009800e00f4634800912aa31f203dc64f01e22492004cc91000e00f463484c915061bf40048c6d0aca158c01f94f100f620dc06f8c948013002464c81b712d6001c2b285670c86195432b8c8b18ea125c0788c9508ea10244348147190506de01e8c6919f2001a004c03d18d2001c2dc8009036e1cd438e87370e52325405484971916526c32a84e90f361d0a004c009036f00f4634800709922a0a004c009036e00f463480072936139c64084c90aae1d541f08c32836f102c4b54009800e16e401e8c69099215a42b2856719162f1c419883d244a219c23694e508de16142c1864318ea00241f981fb0bc655441e68c832eb61a3c36786ef0b96320201ec96b000e15a42b281b7092a088c63e803d048e32642058c83192212bc645974310d220fc42a883707e615f41d84247844631f401e81b7092a001c462883310ce5d0c64584af1921088e0db8495000e12e4645974310d221541118c8312d65d2c20a8c988447101c4b541b7800e52a4648414790aa5d2a03dc96b0812320c20b821f1931001e03d8147036e001c2098c94800f01ec1118c69000e32640db81470856129cb9f84071905088e03d82231916001c64c81b7028e10ac20995ab1929088e9dd81b780f631f421581b700f63254251974f085616b403d8007193232541de9754843f54fcba541b7828e01ec003842b0812326463e8c830bd65d2c912883311424944634807b192231b403d8007193210acbab8b8518f5051e03d896a81af220441b895c80f7001c215807b12d2035c59b897504ea051c65c84a702f20e6c70841478e1a) (q (ReplayFast.packedGroup 6 0x36e221cc03b087111be29880a90a8614d44c689c1261a575a236c34103422f8a21dc89719922bac63f84e90a4510e616987e90f7e1f84433957d2f5a14f4926443785a61f9c44f87e90f7e1f8443385af01de191cabe8471249a3b344394435819a3da2216c0cd1de910ae02093cf1fb20462201c0af1eee342c7be92631a090d561aa8375126d0f6e8e38f6f21061c2c8f443cf9c063abc71d8ec703123b121e6cdab17ed0f0e88b8f2b00720ec424e849722a2453405483c18da63624687973d07850ef62d69144877308ac1128f7a875b090466d439b888604ba1c3c627025d0dae96f891a867b0c2403f42bd8a0e11cc2804277a06e451c8a48f27031244b2136c5b50de5095621c83d4848f02a49024007800e226a11ec00724ed088600387d6843f001ca0741fb800e50c20dcc007037106de003879e836b001c3ad41b1800e22720d5c0071131064e396872108d105769f0815c83071e241e04167a5b6108202bc057279d057655492ab19b5056e22e825482af186c2e38c9a829f009c9a240e381c602ec64241479af227645568ff4823701744ff40d78f06205c80d40a180ba319a03dc5b50e110126486871d0ad900f601882210401002625794e8800f01ec024803d0012001c2b485650ac6051c06b8c03154e046c1d6849508c627940509769029e105c26f855f0dfa055c0bb8cb5243e332a0abc5691aca487c6ac414faed2158c2b280d7028e2a9c00480490ad2300c01e811b08c627940508b4500f60eac0ae84232f3e189c13c88e91a4636d46d4411b8aca158c06b8147154e15a4601807b009200f40048c1108c6279461180a1054e246408d814f02f2328208dc03d01ae15942b18147154e002402485691806118c4f280a118460a9c48c807b023632820a7c0490aca158c2b480d7180610d401e84090aca158c2b38c1b000e4fec5e48d9107c2375c62e84fd1fc6309452882fd1aa1046e2b28563028e035c553800902ee05e402480070ea61d340a78609082e046c6b088ad0e6e22ac38d8c26829f15942b1814701ae2a9c004817702f2304401e83ab000e19943a9874d197e046c613931f1159046e2b28563028e035c553856918060124004803d00725dcc3ac874d08c6279461180a1054e190448c821f19c9035e0248009000e19943a9856903621d342b1814f0a62102420b854f0aa6046c0b380d702ae2fec60b818317ae05dc38c88cf1036056c1914157829e154c2a7807b000e055c5418cc082af035c2b18b3481af046c0a785530a9e012420b8409028e002401e80390ac62a7c55980d7155e183c0ab81fb093e36820c1c07b001200f401c8cb5043e332a08dc14f0aa6012420b8409030600240038c790235060e0038c7919e105ce4618b20829f01740a780490ad2158c2318b8e829f051c024803d0756001c2b38563029e11941fe84230b7205cc5318b41179a057429381830caa11dc39b86870c521a943c68af682e7012423280a9007a0eac1fe84230c4e02dc0038193092a33a40b9937b043601fc4154193a9c65f74329852682e701ec01e8009123205cc650418380f6012401e83ab0012356415e979f0b3635820aec07b001205dc0be8cc4829f158c0a78b4b165e0aa44d8414f8092053c1fe8464829f051c024803d0756001c33287530e9a158c211934d0c1216e431384651516053c0c18c2d02ba2f6a0c1d34d0152001c2b3856303060aa415289e3133e1d1c06283cf1b3a19540794183800e19943a9874d0ac62f445fa815d8e2e233c40d874f02b708ec5db414f8ac6264455782a91521051e03d8049000e4ddc0a385b90816105c0d0850f176d051e024816b000e15942b18147081215542ae855b1846309c5418009007a00e46ed814f1b49055e03d8009007a00e465a8ccb029f183c0fd414780924ddc231807b007a0eac2b2874d0ac65724211843507fa051c4f2814f2e1a4f146128bc9247229420a7c56500924ddc2b183fd1846051c21a843700f606841a095c902d6002401e8039000e1994bb987590eae1d4c0d8874d02ba055c0ad8bd90306309435c88c1118e206c4588323029e58042f6823c83071a9436784fd15da13ea0aec56500924ddc231856313ca308c03d819b03d20aa45f640d7800e2a0c6ed407b80f6060c06b803d0756001c32a819325ce4ddc054811d0caa15540ae84230b7209d455591f723ea0f3c123418381ae01ec0c9803d0756001c0c195210a4e108c32994e2830701ec06b8167001200f401c8553030606d400380d703262a0c6d2418380f6154c29881090092002400386650ea615a40d881ab0e9a158c0db81830f9a1f4c40d88d50e32302c5ee8463064627a411d80a1169e105c13f41b78ac62dc403d85630aa60d345da419380f6035c024803d0756001c2b38563099e12f426485270a521d943ae81bb03864f6c5ff846309a2278c60f8bcd055202dca91407b81ae012400480070ad215942b18c0300f6118c2688c23000e16e42b2856313ca4bbc2b38c1b099249245e48569180625cc528806d21ca309433d8339146a4dec1e88ab1168a4f3c61e825f187101ee2b285630ace306c00392ef01ae00240c992491b4a371c8fc807a832715942b1856918060124003826d08c62794611805d05522d145f6818daf82047203dcd352e8e488c03d40d7a6ee051c02480070aca) (ReplayFast.packedGroup 6 0x40f4209914f0b6e3cb42039133082a45440c4821b154a2a4a067c40722663cb402e871480730ac40678faf0072104c7d44039856200e47db80cf082e3eba01cced1074a384c01c83ab0562033c7d783e11f563ecc2e384090f7a3eb412a92c5106620ec91287b12a22109c23280c700ba545a1d2c07500fe08d47c98f7f1b2e1f8491282b1019e3ebc2328427081254447d642b1819e3ebc1d28fb7082a0ac427f8e12874b0ac47098f7f1da2033c7d7870b074a101c7d642b180ea02041588fab1da20ee47db8f7f0b56017410d82350e623e4c1a9d0a30fc10ac61dc8fb71efe3b447da80cf1f5e0a5c64b821b03123eb2067ced1019e384c22680ab1f51033e7bf8069089a3ea411580cf0b563edc2078fad0e02109c2148fab2c1608e43ca40cf84560174067802d089a3ea452583e319861fa43f28fad0f5e219440287a1081e3edc31f92692a36184c30a82b1010e179c0eb835316862334219846089ff0e947bf444d889a0f94709444d80ba0eac22683df04360a5c7d543b98772017403f821b089a13fa1dcc0a5077113fe7d7841708163eb47bf805d1da23ea42d8891904c2125458b817b1f661cdc541444d9f520f7c7d98fab0b8e534c3de8f7f1bca24621dcc415081e3ebc7688fad00160e0c7bf43a580ba3ea411589191f660f941f08faf1f56171c3de82558b8e12546f284e704aa13fa01ec5ab007906760f4819c85cf3b8403f927307490a7602e8b0e81af043c2a080d684db1564284422f892a050c27f8146829b0b9c83940bb88b2053200dc515276617242938bb70faa1e3414e8391252602ec10d807f00ba19c4b64822f12f6089c51d9727065a006c6248ceb28a23f340908e1709fa148a117c21b0a2a4ecc2e496c9154a19c42938bb70faa1e3414e8397037a4a4c05d807f16ea45ec1dc8a9b25660ff43a3842304da241c2a7844d045e385c776422f845608bc7bf43b9853a086c03f8904853b149c05d851504360c2c36e86d5276639345db80c504d217243ec971d14be0a7490580991de2007420483fd149e0bec7e883b90a45149e31c85148177145410d807f017607ac3d4452380ba26a2019c039006600fc6f843b98f560a0a10ec3b91c1608747064515843601fc93985150436069403f846513ba3924b0587d92b95145610d807f0f1a26d428789dd196d143e4da8464892f125c1f28d5489ff5144273801d19921b6427f4505a3ba1c3c8ef44fba1f20bca27ac71f0e5611a2277c40f2259127e24c957087f317ac1cf8201194e429c3f043c38ca61d8a1cdc22928490d8602e8cb285df28dc23242dd917e364a136c5e1149e482caa78cc6849309242e1807504da33442f094c909dd09b603a8b510ec209b436e89b505ba0bbc097835921f208e41794359850e09fa177c2ef08c609b436e82490736170c3b3876100ea031c02e836122323cb401c83592266545c3d896a11076599452d8979258a57d43b48de486c3017416e826d0dba0e6c1b08f1d06b2108c03a8a6525423b445738ee486b304bc16e96c106b10d8617785a7025e0b743b0826d0dba26d4124839b00ea031c1b08e71005a0f0c204959f222a29945e1870d21fe4e1c1b78241218d0f0e03a8e71221a1c2c816436180ba0bbc16e80750736031c01c836107de022ca8b84230f4e1ec4912883b11520fe496295eb0a16125437e8a650abd0d8601c82ef00ba118c13686dd04920e6c03a80c706c2029c3d8883b258a125424e83c308120d647858b16878739d489583e112f2446a1b0c2dd08c609b436e82490736170c03a808506b2108c73a8a6507c24a8488d8fad07aa25e474c84fd01790d6609782dd08c61d8413686dd136a01d4b02824907361d9c3b5840912b618042028a650a562f0c4bc827f025e2994120836f126d0bbe16e84630ec209b436e89b504920e6c03a911722a23cac09785ad05de021404580892262432c204895b048229941b783a3220d0bbe02e8e7f1e56319c69987b112f220ec1e1914285bb09241cd85c32d92009cb0a8359025d0a0667996472f8d09b603a8249177e070452785c32d922d441cd876b24e6173c13682811ef20bba140cbbf05ba0a04be58e61025d0a0652a8689017909b612480750b86070493985cf017257d4ae896c916a20e6c3b387610ed613dc3b493412bf62f0c7bc82ef093e318a124c4f500ea1d9c3b0826d2ce252841cd828106c227bc3b596711b1201d41cd876109ea0a04a0d86310bea17f44da8bc3084612d452b8c6304920dd2140c5f50bfa108ca9485ff0e720a0409744f580ea1d9c3b0826d2ce252842da85c3267a096432a80b909ee13d420495f52c0a13e62978f0e89ef04740f38ad689eb170c03a87670ec209b4b3894a10b6a36241cd82590caa4e3c99e87610ece58145a8920f0a5613dc12a8c6e8737170c03a966f2da616dca05960509ea27bc20994a112aa483c20a84f904b2195c276827f11d60e6a27cc5ff082a3d0227ac41500ea5b4c0e084ef89da3d02274c495199a1672272c89113f1137e3b286a5204d134651c91d68997421448c9196897b461c83997eb123112de0f68b7c895f16ac169870d0c21127e1b78d4b06e90d3e1a7882716f5126e1a389ba8703191c0778380892f46348c083e31d4112368b4916d22ca10e482244759bfa034c755443b895a1f6c21d447381aa))) (q (ReplayFast.packedGroup 6 0x177c6af80bd173a286c4de8acf172e0cd405740dd839206f40b880dd024a083c06ec0c301ba01840de971d281207fa06ec0c30266036c0e481bd01ba04e4280813b09d2083c527413b841e19c206ec171018604cc0d4861901b600e403081c9037a17240fb971d1222175c6ce86a10276198c986909b0f6e037451f962908ba1abc1778bce827706a40de80612e3a502448880c30266186406d803901fe04ec36b84eb08ba2efc3488263008e490cae44171818606a430c80db007207240de82e302020b1416089110dae197c5ba96bf04c5030e06185e100c2030c2e4821905c606f40e481258e96037499397be8187030c057820f0e96049410381710d360b6440888c1038657a4b248bb0838702bc99f8a2082e32d845b1877d142606f409286d7270a26da061c0c30bae1d2c09981a901b6018430c81c9037a17241078d9d0d42070c2c3875d0ece1edc0b8962901ba0ac20e1ca531275030e0d481bd2812175c099861901b600e403081c9041e36740e1866114120ce446c83b50185070e350874b037a07242eb80dd0436125403086190b9207dc2c3875d21361afc3db865d09fa12fc22e813b27960dd4bc583a3091904ce2e481330b6a1772099c1330b6a06a42e485d90606088a099c1a900c2070c09c813304465c720e1c5b5035201840e485c903865c746ce865305ca15b42ec42e580c2070cb8e81a90b6a07246ce85c905ca19ec2ec42e58b921ef430c81bd00c2070c3b08397027603fc06d8d6303ff02f4b7041c38b6a070c2e481f7026207fc1728619037a16d406d89ad0da6358c21d8761072e083c102443b8b6a26b436987610c3217240fb8cab035217d4a8e42e58caa52d425a849304b217f463f41ff8b6a17240ff86cd0bb107fe0fb85c905ca11a403d860303920a420d4c1a903fe186421d85c9131106a630c81a908770b9c0ff8b1f03fe10d610380af00ba413a0ffc1bd2812293466d40db837a0214b9c81c901ba01842e48219039a5efa053c5b304fd021602e8235043618640e481bd0b9202143de962926425a8406e80a71c5a39c473985af03fe1fa46fa88391a0e39f41ef82ef1ced029e30c8235010a1724b14932119b206f40e4823501ba029c30c806101ea08d42e480850f7a58a4990803101b610d4107813a886b13ac4b182b185de2e2c56240db846a18642e480852c524c84494805d04361ef4b5085af03fe1f9c44f87e91072042409282b11306278406d89de856316bc99087bd0962130c69e8d07222255f424f94a71529029e30c82350b920214b149321019a24a2042c2350c320214053914b1cf6444c1588d24814f021402e82350436199430c85c9206e444c69d84f12e2e2462042c05d046a086c07a80610c3217240fb85b712aa011462b97630bb200a424a84cd0d66021421d84351c5a3b9481c9035019a00b405386470f4e1eb4912889f093e19b42be903b297a103c818443b80ba40f474096b71e5a00c4a3b44358b5e07fc3f3889f0ce650dc321864721da0b8c903442d956a119218ec2350b9209fc2ec8d4f0b6e011a181c1c9002a009490a42b18b6a172429e85d8853b304c2ec4263801e56a41548c18844717243de85b50bb201840e481f7041e367412d813b0a7a19e432a822284b716d4609867b048e0a420eec18b0322073a07ec49713ad03969c98b8306ee301c5d1820f1446077409680fd15020c0c4e2805d161e4ecc07292fb172208ec12080b316e6217c0a882b103721d2413141e19e12047403940fd86060a7407280fc82ab05745dc40fda7262e0c51181dd180e2e8c9f0819925f62ee44e2824116e60d1c12d88cc81cb271437f8b9101664e4c5c181e125f609045b98c07174608ec107842d02ba2ee41a380e5063a02bc0aa893121f22eac92580fd0aaa3c62216c9c50dfe2e4405993931706078497d824116e6301c5d1823b041e2a0442f8151063b2e0c1bb8a2301ca04b405781b91262208418e4199925a06621dbc05d05ce2c3c4ff939321ca2bfa1bac17b06ea0eac232844b13862ed45d88a7f144201b41f6884710360aa45c08b75176e28945b843758b6e0dd42328249085a002c1db817a885b3bcc2ec43b7a4e602e4124841526da57d4bf7437581520dd42038413089616dc1d584630e8e18e406289c513920eec2e389930f060f9c36c884b0876223c237857086eb4c8420384130b6e031c05484650e8e18e406285c70f7a1e544c9856b176e1acc36c817b261a0b7421d82532766190c7e6874b09fa47c490a8a3f076e5acc76d842d086a1284a21437380da285a0bdc00d19b61b6436e92930dba23cc1b9840701521b6436e83970a1e06fc09784610f2a1122006c6dd2642104cb89800d06ea092499084132f6a0174338820f14c62c0c4ff884f02f5158e95a879a8aaf123c4e794788a971e242a8400d801a06822a4d7010bc1151eb95972c8a7b304c46c4529a92a0b4a293ceb308523aa2291c01d25c50ee605480431daa0ee228ac5df25f2291205fc4410fee1f8c6b780be89ff16dcb3793610bb1118635f8a9a889b4a9c11c443380ba18fc56643b98b6e002c05f976a874b20346df42778826101c13b4323a0964852158c1510372208419142558cee08620e6d2830bc1033e92381cd0c8e21cc4318470814b0954740841522a200e4209914f151240f405280ce84ab) (q (ReplayFast.packedGroup 6 0x2ee05a80bb0886058e1c5826681c7112c07140bb816a23d41ab8e6d0616502cad380bb1446289c4f68a1508b20db205dc1df02c602ec44687c704ea09dc1408a410c121dca140cad926362d9a13bca712636297213acacb26362d5a0b1ca8116e62ee43b98ce302c502d602e80b52816006c55c40b5ae7a334405a931c84cf334414f89ef04cd096e0d08b1c84b3263c169422785060b9a10cc30724e9072e032886c838716dc02280750ee1017e25594530b2a58a4a28805f1e9906b636981a98b6a5c0a0b8c6dd15c5055e3f087e710ce227c5e2413d9de2111a09dc98d139226e4b908c0081fb28bc1cc80fc820f02a4690873b2e6e02a43978723049a1c8c57e855d0b2e156408386090a122a6c3158133af8e33cc22c8280824b0474ad48038820f00ec13683870e462a6c01d4105aa3e047401c410396962cc45a18b52820306b409e959881ff1a2cb90807c80930b440d5403b807639ec3a5803b1cf6030c03a8049229240dc849894300ba09dc889803f1b2e1f843f49225107211942138e3f01fe451c68d83bd094a452c01c92ef0a160ff4ba4912c81ff030c2048f272a2244b2024c0cf05ce02a40618417228e086c06184152226033c02e812f1c7e1254251914b1172012434540dd8396574a067c03b1cf601d481b82530f260374061841501fe102c20b91131c7e3c9c89691471a3616c413084a5019d0376061803b1cf6040411a8253206e03748898793007639ec07f88d70fc248948a481032242325c459912d084e54447934103a126094c81b80dd22261e4c07f835311ad040601d807f1cf503fe10d8aa51285037601d8e7b018609dc10d865b1285033e251817d0072452c13a9102818744dc01d8e7b0152030c8899435003e002c021821b206e0174067840f081a452479391470b5618fc069803717ca590c8a5817912aa00e2067c0bf0a7213fc318933d177d030e01d8e7b0f26163c1d5803b1cf65a449d988b2817f02fc27f403b818640dc79380691b6e241401d90c9019e44dc20a962f2225033e03480c3019e5b2411c8905206e3c9c1f2911301ba4484207960b070644b206ec03b219240dc79383e52226030c0348db7115e13ba067cf27007643240448069120a017481b802d0b8e1724b3e857b212500ee0618069007602962a494c8807701a405285d50075029605280c304f223cc01391030bf607e40348db7206e033c2d885af2226452c4aa8419271e11b2067c06901860294b64823904f236dc02e90371e4e00b452587e90fce1ebc44f82870f262ac432186b3220640dc3ea914b0cde1c446589147082244b2061c05d206e3c9c01680690f2645242d580c30076086ca6082770fca44dc3d08fb9101e0f8c864912d224207e430285c704b21764626843d0faa452c1b0840d228d030e8a49113206e3c9c034870b07ca0f84896803b226e44845188c36814b40dc7938069044e086c11c80c3229202943858277225a444cbc38d24818701a46db82270436017481b8f27018610542079137158e44b44d9844f0e01030e0348227025e56bc6db821b206e3c9c3c991130b620f84b22912102ae555c86440a5a26e2b1c219403b9cf600ec052913707c61e5489040a5807610548a48407225a39ec793870b206d00ee73d91130f260f84b6f9120805f00bc00c85b50b9224443de85d90a7a34ea017c01900c216d400e971d0b9200540fb85d9242a1b34361867b182612e499e825b15ee180490281c50c0e041c35f946c8033006400e971d04361724061805d005e16dc2ec86b301ba00ec052913c807700e401d86b3002a16dc90a80e905a616bc6e194430fc21f9c3238867113e03fc89a83230826033a07fc105095a43ba06ed03d206610542038413207640c481c8a8914d100be00e8911007200bc81e903719b240b4953945109ba34b481a402f803a5c7410d801900ba00e419d802f12324462017c05d003a5c7410d929d0fce227c3f08867122200bc0748207074203fc06e80e9248e074c7388e63020a39e4323957d2aea21cc3ba923a81ff3704a76947b1851037602e80e907424a743f28805040e01b415782ab0f0a10dc48c9111020a43ac6e088db29d9030e2258019003a5c7410d85c91222008c00a80c30b6e176490a853b27ca03844ee40c380ba00e401780c31c5a246473840c387c60f948899119205a442ca28833b253a44443f087e710ce0e0200cc495003a5c7400c85d72d0900662e485d903ee04042e4801d240a037406184952e3a244401c801500c2485474c810301fe06fc00c8d9d05222d244d282dd1b6d03fe0e780c52cca03fa080c0dd0186125400e8039002a163490a8e99090e513c07fcb1705de11746b840dd8b6a12542e4801500c207dc06e920527221ef42ec853d1ac61b342b6970d261a122a06ec5c9092a16d400a8655242a0372061c0c30b6a1724488806103ee5814592829d18d503763de8d628187244406180b9092a00e4afa805d2a3d030e05c8495002a2aa407084430346112c1a09461092a00e458b85312b521fc48144061824a06f40d480c301ba04cc06d86190392081c030801501fe040409d93e12f8230ec0b8834e827702bc01c8c190efa04ec0b8d4611bc904ee50d88db16b9018603081252e3a06a406e80db0b92532418e4125841e04c409c80c301ba04cc06d861915c6) (ReplayFast.packedGroup 6 0x2404261963d277a18fc15640c38082009c0a982390b925324022842501fa031c13f82410476026c10380c281fb009c06396b101f9030eb6184030185054e01380410472031c022801702a62eec35f8b750482582c13f860902be11944ee85db158a5f1c67995cb2c8e18ac54d41538082054c2258ae082a7009c020809b0436031c02e804502a608ec13f8bb711b2057c23281a32436093c066818e849f37fc74b88d70fc21fe46528eab082224647818eb88347119451781a3124237fa0d1c921031f0b5c79d41538082031c022815304fe2edc46c815f08ca299a0afc0e1029f09240a74153804e010404d85d70472031c171828502a6110c0d1836e82a7031c01380410bae08e41428d9d05c6026c10d805d008a005c0a9828311e60e8c068811d092a1ac420b840b08fa310475f41538082175c00b80c7048a1a8c11c82e309da026c2e4804502120d0413c836f28121e340e8811d049e11a4261930d08460fbc073c0e702a657146208c2e82a7054c5bb8947175d054e6c28b7316e2054c5b740e7950a29cc53e8c41128d009e06380410022009c16297c115be45ec0c7828304fe0d5c11d80e72e263c1c66940e7a2f65f040af8cd308964b340738994831f04240088041018e009c1628adf0516063c304917b2f82057c9398b7515a627e49da898a851723cca018279037e0a2a162c045018e02dc008971d018e009c13f836901460114009824527660474111c4651ad9009ebdf809b002202e4111802705171734146422386220bcc02080450516482c111428b8172010402280112ffe088e69d80db818e09fc08e80412c0a110c0708045098612c4588842308c6138204dc0c70082011404d822314ca036a111c045018e026c14582c50445026e04d97c0858b005c0098011022a031c02282c5172602dc6d784250dfe1192162c04105610a2e0208a648447010453297be81b75efc00b80130022045402280db0516065c11184248517057400b8013002204540638041008a0a2a06dc15d002e004c0088115018e010402280db05170a0c13d8b930bf616cc11c84ed2e0609041428267058a364a06dc0db1029088e0638041008a02dc13c85b305165c0a06dc1910316065c06380170026004408a80450b9208cc1118279050a108c0e7978701b5088e063827f0516532206dc15d018e0d740e4842d06de06440c581cf032e005c0098011022a031c0208045002a1e6438180db04465b8451f8d031eb213ac6f442c581a200541608609008204742ed82c50d5228fc172841708223c9422280db2f8e33cc681895f05522de2172c45d05ca3bc41dd82e923f6441424d89b885d3176cbe38cf31a060fac0368f4e85cb44e46cf8d02858b010402292a70a023bc4ae5428b808208e42e488d9176e031c13d85d701fa011400b801308ca0a2c6d7841d08fe2a6cae5428b8ece0a2c1238daf008a004c0088d7d05d21be428d836f09061e6207ec0fd05890b8e1228f6a858b057408e40fd82ba010411c85c9018e011400a801301fa4b2cbca94c901b65af413f8285057a0b142a884b6858b05740f6928b16f90af6232819481fb1bf400880410472172410d80c7008a00ac00b86b30bae1a043c4909b0b464b7c14e84651db203f42618a9b0c864af415e429d89fa53d2063c103018e0b9c020829d0563083c11c429b8eca0a6c4a482ea855f1e346a493270f760ca44a440c780820b9c14e8239025e011400b801300220abc2eb878d11e650240df82912e4e2ecc063846906fe137c30284490a1e162a157c04105ce0a7421a8238853b0b9c18780a3024100ce019803f006e3cea019ce9d20a500b601994fd1c6200b477442818f1256ec234427784ce1eda13ac41d083e041c2af42678baa248a127c7d50dbd092e5a890f8819f141c067420b8f1228ca0f3c0b52e25077e00682e702c7040c1878121815e01741db89a4823715d44ff4103801a336a043c05d2082283a006c2e7025e5ed4119800d02ba0b9c09797b5268a053c5618087176612242eb88591039021e09797b505ce296421a40838d0215640c1400d825e0b9c52c800d010607ac071805d12a5020e03a800d00ba046c09782e714b226bc0b197b5040e02e402e95f514c6040cb248b55169a2cca006c11b03be0b9c09797b504264d140548075001a3b9c0e0400d949a01d40ef849505ce502c0b1812f2f6a084c108934514b2053c054805d037a079c563820b0496093c04c837101064cf42eb86a3001a021c211833f0db213f40908331289e47c4133835516063f3ca399020801b1254359800d08262a3a105cac703be01d40f381bd03760b9c0b1812f2f6a084c9a28a59029e02a4173821b025e01742eb80c7010e104c20384b314720f6c1e740c788c24f4c54d4087825e2ecc24a82e728161acc063821b00ba118cb05869900763b2426589eb2c360bd41058a0d1a1218ec31e83c516522cb432280870861077e05c84f703bd099e173823304cd077e05e82e72816058c09797b504264d1405c80a900ba01d4afa8a630a8a043c0ef82670d8e0702133c05d00720bd458141df817257d49a297b50152077cb05891f19762a6c16e86f10abd077e05c95f50152118c31093ab0abe11847fa416385ce04bc52c805d15fd02ee5018a2913ea3e6c87290db150d02d605a844302c6502c05d801b15a5))))) (q (q (q (ReplayFast.packedGroup 6 0x2742083c397037e16ccad780e30b2617e42fa8af70fee1a941ea95ca81c701dc0c8405981c6041c02c84170822057cb89878d00fe0e5c0df821b0152124495e87f701e9057e07181072eed038e03f807700fe086c20b80e3158e094c22e84bc81c7016420b815f02da07ac10d80e308f5057e0af818d016e156c267861f0c4a4e7c054970303231e341bf418d82be15640c680ada83202b42fb86751a1d06360af84cf0ab2016420b84112eee5c4c3c68bbf0f6e53d43cd9335003603d20afc15f03be063202cc49500b2057c0ef849500b2063608e819725ad057e05b818c80b3125420b841100b21cec0af861f0c4a02dc1b1855f0322500c3c681bb01520dfca2c8ec30a5d064639d84950d16167428b88a7071a5fac071845c82bf057c02c873b082e5bc424886f72e261e341cb81bf00ba3d546d997ea82bf016439d8417016a12440c592bb00ba3d54bf5405980b2077c0af418b861e0b9a0afc059020e23ccbbb4059892a105c20886270c4a02dcbcb97c111e60e3c13a8f470376277402c97ea823f10a41fa40f593ba11ea03bc1610b6a0c3406c85d50d861b343698af71a4e2374131848502be02a46c98cab00f6195407a823500ee3e3c11a8485023e062c1cb81bf0519062e11a848513320dba08fc6092f8208d4a1a862b05d6176c9d989dd2dc204cc6e640f5861a036436685d50d862bdc0af80a900f6364c32a86530da605842da8d2704c6237414a831d2f8203d40c5811e81eb16d40b0830d01b21b4c36186cd1a4e098c0af85d515ee02a4655823911ba121446c8d930caa0a54329831d06465f0403d80f50322047eb1996731446285c154897c81eb066c009811f01ea0f0a191c4192b950c760548cab090a0c8c1b7839703760c7420884f8863b0474295834906390c8e05486f91e1e0d2408e831d9b3e003c7fa4295861a036436186cd15ee057c0548d930caa1b4c13185b5090a2364279840b052a11920afc07502bd098e18680d90d861b3457b85d5015201ec131807504920382131c30d01b21b342ea86c315ee02a403d862b1b26195436981610b6a32ac693845711ba18242ed831d08ca277419b96e104c609ec276828700163b5403b83230653004c08f43238342373429883512f8d098e08e83a304c50c7618680d90d861b3405485d515ee18e403d4313af1e1132131c26300e50c364868627015222e2027c04f087e0f720ebd28703ae14dca7743078d42198a181c62f0f0621820b0c6d52f2a24340b042f58de21bd46c942ed82a21b9411e42eb9daa10aa174c2f300750b9620a8ac683bb07743b442df87aa0f5c2ca8522858b171ca6442bda59600ea0c3c5c52991035617e8c5881a7034c06680d521a2061a069c10f125e051406987c50f9e061a158cd0b015d0ab65cc8a7917362e7c37187790a250a2e27d830084df28844f68543144d093e703907322ce3adc8eb91db1fe2473c018882882cf09bc0b3422397060d1c5b94029805208446d14215853e03620e8c0b50241021e0068086839b126421c41a3802208520c7ca6f278905a60f889d282c7071441241538d02152a07ec4c52951039e02e839a81b700c452540c78c3a1482051c5a108f9016e2ac88e480b35e2478940578c9a0fea02ac6231a5d010603f80a3273e05749e780590a5a3f64a4c84c900aa016c02b8041025202a42d988f704f617ec65480c727364f1a063caf90a0e364c33187670525028e051807f016e058a051c4c71ba1026e37b96cb0a5a1b24508408583424052015c5af0b564782013c425186e108a009c0130056009c0638041008a02dc5c98adb01363b3c04293b301460c3414f81c10579028e04293b3018e026c0098045005602dc7678adb004e010400a85e1149e1a9c730893905790216063809b0026011401580b71d9e2b6c5c98085004e005c00a82e1041e3de40c9898708465e1c051858d2dba17849e282fb13460812051c217041e09143ee8316802700ac063804517260e241c580b7004e028c0428015002611941c980c527660b7c0e7851d0f550216022802b018e02dc0158027018e01141418425032e02141848802810b09fc1418241084a0dbc0ca87270e660e4a015c0850056009c0e681bd01b60abc2f040db8ed65b2c7bc82ec818713f408e408580820214070802b2f7d021601580c700260214061809b023a036c2048ecf0d021e244ad84632f7d036e0638045197e3b3a061c02b0bc1021601585e10056009c2d98aa521f2072443d402b80820ac4013c02b010a009c0638045002608cc05b809b023a2adc9d98222810b009c02081c101460c4a015c0270082011411c85c902a600ac0708aa924e64b2ca6480db2fe634ea015c153004e010411c85c9018e011400a80130212026ca64828304fe0d0411d8241050a03f406184650056108c1f783fd02d2063c04281cf03a2039a0c7c0270082030c0a982390b92532422580fd0082009c11c85c9018e054ca64827f0482026c11d8207080500ae0138041018610242328427089608e42e480c702a6532413f824101360a0c07e836f06fa08ec0229795067e081c10d802b023a5b0c24a818f210a100c8188ee5140e38b20c7c05d040224643f28805132e0aaa061c041004e08e42e480c702a6532413f824101360a0c07e836f06fa0114bca833f043600ac21280c313ba) (ReplayFast.packedGroup 6 0x38e425694610022514471980530b92532407080712dc1014e71a839f1c5207c402994d101da38acb51934d0aad04e62dd89fc826f3af429387011d6503ce2dd89fd0832381407984ad2aba38246f885af00ce37d48f882030fce227c3f092250832381407984ad1bde129c2078dfd082a37fc00894511bf610a409b86b3208611045c441378b5e22f43398df30b0a5a8c28583f2812b03e41c2809512a1001eb3485c91ef2001c2b741358b3a135c03841318ac61772037c8f306160c3c037818b063501be03788f2825b04740cb40fd88a60a3a06cc0d9053e178403b828281eb00bc11c40a78dfa09bca2382f522ed025e68786eb0ad9024e33c82470add01be0338282805f00bc030c0670506077a017c6d5042900263de8009203e1b4c2e4802f01520f042da8a0b1a1e03f403b80bb052611940e2809308361014be480d8805f00bc03a81ac805f1b4c03381df042a0a0a016ce9702823f2a013c5b500761b4cb8140198b921774003c0a7000e009c1708019050e261c00c800704660d942db85b327c217840d2802d023a004c08c8d6f134500b611981a502be136c10240278032001c11983650621001e01785b3046a16dc01680970b1a083c16182110bae086c03785a50dfa094c01d826d004e24a469996a119b234f45f28ca7040218f431d85850bd21f843f488070f5e20e468390eb18be04dc0e38007057100be00c85e10f1201bc1b280970b6e16cc2e493e1005e567cb8886ed01ea01840f6825480c3178403083410536331c58b924b09b210942258f4281eb018407a829b198e2c5c92584d9017903d6b8e801d0ed22c5c49e8204805f00642f0878900de16dc2c68727025a03d40d38249017215644c387bb153602f427b86a5005e18d2096d20b0fea1eea07ac5b305de0012037c0f5041e178407a85b304fe00641b280970b6e07dc9f087890d4e0a1c12186df130e11a4376812d023a354c4f98501031e08bc1dd8b9d017a01bc1f5412d8f121a9c23486ed130e1b7c1b2812d026204d4009820a825b271c14d8f7481eb00641b282f30bae00641b292ca812f0d7c00cc5b3050500162e480050b6e19c42ec82e304fd001604b823501c2025c107800511b2091440e85d72c16111404c8639046645ec11a81f701ea011c00c802881eb025c11980052c16111431c88d9013203148bd81f727c2004c01481ed0a0500669658018800b4f9404b823504361bf41ac8005032a0a42002d3e5145e02e414289dd1d760014533409780fe17843c493e101ea4a9c90597a900ca1fd4a0285d10dde0a0c1b280e1027217840f681cf0666025c0d297ba81eb572c14183590bc21b244c3842480e3058453c8a1b137a01b40b08a1b00e226f407a8b9b173a05945cb932d111a21d477693931d2a4dcc1dd837b061e50240df812d08be02a410f80b317124f9431c8bb701761d1c09e850105de10b41f7860504ee134c1564165973a05940bfc2a7159d059622f8a1b08ae4e4c1d4932d111a222c3e387cf028a0d0402e80cd203a05fc0a88b6b16ea0d6c59f40f59736059422b80f5159d05964de8a1b02c201c40b2835704d5059653c8b9d14360d040b28b9f06ca09aa0b2c45f0f061acc2a193a11112222c44a881b0f9e22ac0b28b6b02a21b944b7926317d2505c91992c912822d74086810b286e088445b80b103e505969d0888910360c2c92e82b3282e2daa0b0c16103d250245674161843603d2090c05d2631041e08e8c19007103d600d820481e737bc7008e09039a37c205dc2132765019e0b08066816f12b427382de80cf08c405b806719b502de118845d01ea0c3c05781070a12141c0cd8309049a08c405482f102422f4c05b87fb0c4e187c4fe84ad081e0ed457c8edd04c6367c0c680bb1e4205941e980f284c7270c4db90631319066e071823101ea495418780a90a0e14240cd8bd3016e0ed4bb295330c3e28b2126cf5b046303d40b081c104622b1c7fb82a083d701cc799916122d21ee48b241d1a1ca02ba0cdc0f5061e07420cbcdd909ca01f20c8c1cd1eb906360668eab1d6a1ee470e418b80360c4207ac0f505ce2a5c03381a501c505b644b851f2b0d03d60d38415034a03d207fc6fd01fd01c64c2897707e101be0b6807100de260a0b6c99d00da27ea03dc07b0d9a5e520afd6dd04662a5c0a340f58816057c173861f0c4a05b43a380f5276505b674f846482bf02dc17340e381c6041e0508107016e062a083c0a10036038c05a80a1061e105403f80adab722652050c0e30142189c0ef40a18bc2038c05680b7081e3fdc12980b505e2086c0b084ff13ba41cc8dd8f5f2b1a476c0458037014216bcb1a40ad815a038e02c97370f161c94054824c80b3016407140f5a4164a9c523924880b303d402c96f081eb038c2cc85950b12178447994030afe4af40df829081c75b24a6485d7281206fcb8980a90f1a016408380e30bf217d472d8af72fc21a94224805d08a1016630f862500b202a4071405980b209e4312973d020e08d46cd40598c4a041c10d80a92f2e0e3c1c881bd037e1d8476a80772e7a53241628c931de236ec1dc805905f603d2083c15f0b6656bcb8980792812038c0dd81bf0b2617e42fa861b0c3e041c20a84190fee31fc4ee805d09a1041e3c68397037e26d42d995af02be038c08385f50bf62364778415f8b66)) (q (ReplayFast.packedGroup 6 0x3daa045c07516a20d040fc803d082a022cb588095049216dc57d85c901d502562258c9f05e219c4145408b8a1600f404882490bc2022c1968a9a812301d42098b5f03f200f412480eb0112079c230836e811716dc2f086d9026100f603a803d0116005c12485b7005e070472186db01222d445154091807a02d4017807503821b6c0459461002a315c1248413199229dc1024017802e164490a408b876600f403a802f0fb207045278a44807b00ec03a80b92bea49cc04595af007a104c20a92cb049216dc0138ecf0019022e01e873d05e500f603a803d011619c4125408b8492296201ec0750b6e2b04687808916a21aaa013c5d50306025c3ee401f805e009a001c01f003a018c990808b007a000c8b3871123ad022e01e800312aa45b48ef80911eca103c0be91bf011645b483c82711211000e001803d899a315a001c955007a16ecaaf9763092a103c04a916d23be3d948ea91bf02fa14342a6887d110a0f1c3d88003297609c483c4095807a16ec207955f092a5d8c8b391d71ebe473c8dd817d0a1a153443e8883244a22eca5e857d2d9900f64aa8095007a1d140e1823915b102564aa803d18ae133425d8fe3049d02461958504807b024401e8067044d0246119803d98ae255425d84cd012202a4022805d011201bc5df87b70e8219c45638cdb01a22f841088ca301f207f4620803c803f007400f89552642315c24a84bb0122476c8e786471ebe0174684907281231acc044c5b7135900f68ef803d20e901ee2db85d8807b3fc4217401f803a018c00f4031860e364a00fd3210062007c56380ac80632b1c175823927764c841788067005e00f4ac6907323b647648e7803115463fc42f291d6807b2e54017806727764c8403d86b30f2a2b5402e9073216646948ed8eb723b2473c015803d0c8e1f843f38169113e182cb62407b808a16dc01782e7062e0d5c1b2836319ae3cba02bc5ed00ad018e00e821b003e32dc72481710299012e2e285c314225bc2016c089175a578200ed1870122030446c82431f9a012c3e484e7230a007472693b307a20b2c829918d0182012c14b8e9700ba00c411585af04021f8440380630396443c03d8fcb005a232a03dc0130709018e8c6864721ea03c415c401d81823f34273918501222364120824300960a5c74b85c700ba582c1ec90a1188e293c0d2801d034608948c582c9221e414c87a82cd0799012e06085c70122086c0738e9700f6443c033802f0466414c8c6928f21424ecc06d804b0fc21fb443382090596025426e83d911b2599400e80630482461c36e84e72e7a461416490f5289a125425084991f963d348c4409580f6443c11980c127665e8203dc0c105e20c4c04880f5176e090c1228639018a03040738e9705e203cc829809501b61f8443385c70152137403d918d023e29ac80c80e901f203ec87a9185289a12648c391891e4a4a82074c2f101e6024407a8bb70486030408f8a6b01d2414c2e380a90c72091403d918d01ce086c02e8fcb005a232c1d09185120e5faa08fc0c101ce044e009804681eb0304178960b01e70304077c23901cf11ac45940c1a0a6024479d80c100ce0a0c1a080e7043608ac03f8e9681cf019c8c5917929821f843f287ed100a399c850823305e22b1c03f8e97019a267c80782aa8183414c887822900663cec8bc8ac700ba030404a82010fc21fa43f287ed0f4a201473390a1046a083c74b804d019a3f7c5f982aa8183414c88782291e762b1c03f8e97019a265204ac5ab0b5e463403b918a81230244173800d046a3a5c02e96111e750246173821b025e0174850905327660a3c14981bf03920304048809500ce00bc11b928f1d2e012c01894cf0b824b7c8bc4095a76602a482990a10436443c11c88b322f2399c3f987ed10161f840738fcb002602545d290f51bba4612075c07501ea0a2205bc01328910236a3c97c50581015e12e823e80a7103c20a800100a3002c03a80dc80031064207841501e604e48f8805300a2015c2d782030fd2000405b8e5504be023205bd1f10b5e080c3f487af0fc2489405b80eb04be39740bc84a70f7256d472c87871ca102de7118e0f130217cc21394bd016e387a075c2611962367c0bc8160811b3ac470d84a707d1000609c91f100a603cc02b85af04061fa43d78419081e1054046825304f24bdc130847500010236033805100fa582c11c82e680fb103c20a844480af10642078ecb00fa057c759405180a603cc2078415026e014c09c80f30832103c20a805100ae3ac42538e1a80af16bc02b84a719863ae202bc5af02c1014609c91f100a616bc10187e1244a03cc20c840f082a05940c5808b00a2388c70f8e1d1c32143408f405181160e7c2d782030fd21efc3f0922503de019c07581131cfa316c7538eb91d8210a4077924d04b2015c1fb8791011a05d435a86b70bde014411e411382f20174089418b9d62386c0e68eac82cb04e48f880530b5e080c3f487af0f7e03cc20c840f082a05947588e1b08ea253a0b2c5af00ce05946618ea282cb022c23391f10b5e080c3f3889f0fd21efc3f0922502ca39f462d8e231d7203ac21483f707ea16142f785f10a2219cc42686b50d6e06c20b2c5af02be05866618e1c82bf022c0bc805d1211014e09c91f100ce03cc20c840f082a38d47058e411c7a022c0bc87b9094e) (q (ReplayFast.packedGroup 6 0x16c41d5943709463a947b0805f05ad005e7af86dd015d00565c2842480230174a61400b9ebe00247778f6500c63cec2d7800b1eba4c8476b82d3008a055a005cf3b095a3d942d781ef00c64c84a308ed7200e00540118f63001601ec2df804b094e3d842068f5117960fe2005cf3b264212b47b280631dae0b4c3f087e7113e002ca1a8dff10321acc36e8f2302820862005c4ad286a37fca30801128a23d14026839d100e005c99090071dae16bc0f78f17001603b432495f31ec61e4446f82cb1ec210347a885eb011e05a47888f0101125c7414386d90cb20b72025c0031dae3d940228f3b28c2005403182d30fc2219c2d787e7113e2f147ae804b091e4b8c78b8595286e1acc03d404b80063b5c7b280451e76518400a806305a61f8443385af0fce227c5e28f5d100e13740118f6300963c5c07695b50c920aecaf98c29286e51540e988df030a1c140b987d08097018c0018ed705a61f844338f3b008a1fa42d787e7113e2f147ae8f6310d63ccca1a8dff28c20044a288f45009a00542db88830f4a4894b51850b00963d4420684011ec2269c386852913365d442a685c905f216143228abb1e0212bc18194c68097142c33083ef290e10847888517064e0b244518a9b0685008e0058419081e5a8c3308022808b018c79d84bf095a06447b040438dca0eba018c62d1001008e9a682c68017008c000804300160b94054841508ba189c30d841900620214025812f193500c620c8c050152189c30d84150b7620740b384ad008a1bdc04d8725006101163c58e4729c1008e00082e50c4e336a005c415158e000403380430152002c3db8bbf0501002e05484150002019c821818714222ba40d0845d001659cc72989ec8003106420a801900ce16ec1d580010342008c22e8e5300c62974022845713a101164c68a81055229d2011c0190152103c00580dd13b9002e03480430b760eac03180531b1a002a000c019081e014422e83ab00c6011400c85bb090a02a4129840f0086008c35980010baa236402c805326f6190c02d89c90f1e01f44de853f138501f6051808a80b7401c5938d9f243611cc253944280b302a40338609177e59cc2208a271446288450c897d014e3452000c3ab00c6019c2a389f9000259ca022c019082a10642dd95572dce103c03e804508ba02141a095fd00b2067402d85bb2aae34a2045c9c9138614d44e0405b8c122c4c3ce8b0b134a2c3458086e703c60e9a02cc419081e16ecb7384152aae117404295fd068218240ad8b0f16262c2c4d28b0d14c61b8c95f4045abc6277404240438032010c262804500ce01dc02c97be808b010c340890c8087010c03b8a4f2605010e20784150032106403381a10086189c09f868b11e609ec22e8fe103d5010e20a80190832117412d400b882a103ca1a800b008602fa01ec57711161f3c44687c700da040401e81450192087a01ec94b035e565a013c0072b41006603a80188047019c0524019800e0382006c36f074601ca003c07514ca001c0068cd5029e3b3a003c019005e001a00cc00d00323354011830127c2001c01386850a29009e66a811d020e049401c82a509c9008e003867f0cf2091c003801919aa008c35386c505d1008e0068007029e064c13e8bb32f69006600380752b5e006434080448033003406c800780ea003400382f100462d4400c815d029e009c2ac96e500b64bd426c835f2cb5008e00c800702ba335401192ca80330064221800c8033001c66a8019001a4b2c17881990601006600c8727000e003466a82491a3e261c17986a10bae1fba00cc789000e0bc40068cd5029e01d497a86df0a02006417995af0305006697a8e21139e060c00c400788c6003404596eb000e008c2f0400781220d0400696eb011600f466a844b023a0254a3a95a9012e001c56e409799aa00f400696eb029e01d42258091068202540cf85cf0d4e047401380970492261a04bc7892b3e108cb888143028e18040b64095a01e0492048c00d2dd6022c01e8cd5029e112c3a296e50e7e14c40488107024a0a943f8936d101102460068075029e1d142a985310e7e5b94b75808b007a3354225819f0f12024404a87f110120a94b3f4095829e01d466a819f0b9e04740138b7b012a5a8c24586dd0419025636e859c8117022c006807503824f8401e8cd5029e009c2258cbf08460474092853100721fc405e83411d3200ec24489028117003403a81c1029e022c27086ed08125c4406796050a5611dcb4289d08117053c9a284092b3d00f6006814f004e057401e808b08c6008c2ac8cbf019e567c02d980108ee13849a2405b80ea2d440a7855925ea009c01184630ed2004c08c836b00b500f666a815d029e01d40cf81c1004600f408e8ad3000f003466a80750b9e053c0cf86a7000e0872011c14f02a61e2401384630ab23e5cacf8023186224f2048c35f0c6d022e08e803d007101161248266807b40a45cd4027807a009c022812900ea2d4401e8415080e009c1ca85012a2a27f42c48463030227341ec95f52479009e04581df007a104c20a807505ce56bc12485b72e06009c0bd408b888628f401e80750116086c33881a515e1022e03a841316be08ec203844b011602540488cd3269a2b4204ac0752c0a0d04203841508c65ac46988a1f16fe2e345d48ad12c0e3b8c2db80eb018e) (ReplayFast.packedGroup 6 0x214031802b003a0b9c736802f0d9601bc1c480230b8618e400d8019002630c407b8561012a013c07a401b804618e42e1801d00de0e2401782e716ea39b4031802b0232006c055811f00e2051c28c92de823f11dc80984da80370b9c736801d06162dd401186390c66170c03783890056019c12a876f080a006c20f411980265982055c0230c7203d2011c01d00de0e24365802f06161e341738b751cda018c015867504d202ac08c93b3018a1d1c2e480230e06095400c95bd02c5046600e830b015603d6031802b00fe01a4ae540aba416171c9d989a080c71b7400e402b803a16dc7ed801d00ce0eac3ca81a5005e02ac07a93e500ba3214091806300061b4401582010fc21e8c8d240f58fb202f200dc2e7003a39b400d8b7500ce112c13f96b119ad024e203874700d10076173801d27660214be0917b16ea006c07e905119ad0076042801d0476006c1738b7522f65f0404b8cd280470abc0ee971c803b0b9c2e496c904fd00565658ad914ba2fa4569400980fe00440049073043602ac00e80f50022005401185d50d8608d42da80930436007449f87e5100a31cc24a8009004601dc2da80dd284654a40978655003a4ecc3b788fd02320dbc1be82ab1e7a2f9a08cc241133103d6055801d0022086c017802300ee23cc1418102804716d400497952e7a171c54e868d18e50056008821b015600542da8009003a5e5450585c70b8a2a746398495053213d407a40158cae01dc05586c301021b34300841e80233f8c055801d002201fc10d8235004631cc49f80150fc2534c3f681191cce46ac2548fd4823342dc2548f988047004403f823504360464055801d21ce41e47c390050b5a49442928833107620dc81287ed0f82227c08f905b0ba60b2c93a907100460bf4439411f81560074928883310ce534cbc78b5b20e10046055801d2fd6004483941198156017477c411584460554b3f41079cbe288a07ccbb9176a289c3e58b6681eb3fa425291d681530cbc02d40938152024a00cc019026903ce00c813c80e3006403840eb81520efa074c01905d5038605482f48083006402040df81520a02041c0a901050376054826681b702a41bf40d98032151a068c0190275033e05484608193006417740c7803210b2060c019075902fe0548182817b006440a40b98152045205ac0191e2901560548054815b006422e40a780323e72052c0a907fd028e00c8976813700643834099815219f204bc0191e0d02560548c8881230064681408f80324e7a045c01901a1003e00c800e811302a49bd408580325efa040c0a91b2501f6054930c80f7006494d40758032239a039c01911c501a600c846480c300644de405b803226e202cc0191391015e00c89ba80a700644db4051803226fa026c0191385012e00c897c808b00644ca403f80322692019c019138900a600c898c802f00644e040079c5e00a40038e83002e105410d8226800f38bc2d883ab005237dc0038283172639bc06f87e910723a340048e931a0e105c7474007806601bc014800719b500ce01980611cdd00ce71780290bc2086c00b8e830b6200fc17881a91d2624fc3f48839008a49441d883bd006601ca022ce2f0052178410d80171d060bc40d48e93127e1f943d087e910721f8491287ed008a16c401f8e850ba639142e494c91d22017402585850762199c30b404585e206a474982cb1c5e00a42f0821b002e3a0c01f973d015e24fc17e87e1244a0114732864900960b3474896ff1c89012e01480072a923a3c2328df7084e1024a888e86808b481c93a80732dc63a2a019c49d1d1a3a3c02f8e8a80533a24563845c802f105420984071bee3a4400b8e8e80473feca589070802f06247434015afce12742548fe680173d7c00b86dd002e1acc00a8023052e37fc0058eef0b623c8c0048f65045a1f9c44f8bbd0089008e00a800b1e8a069c1f080811bfd005600a8f450436002c77785b1075600cc02e8022802b005c00583ab002a3f3427e84e714360024752401780163bbc2d883ab0066017400b8f450bc2086c011c2010fc21fb47338f011e8a002c1f09382802f17847e684e704360174777800b075600247528918802b00a400580170756008c7918f5f002a1acc0258dff02820f8400485df1dae3d14a298ea480973d7c00a807e8053002c00b8eef00463c8c1828c72802b00240058eef0b620eac019801700463c8c18282030fc21fb417e86b31ebe0054bcc8f010ba631cc7a294d31d49005600b80231e463d947af800b1dde16c41d58033060a080c3f087ed05fa1acc6ff81411dae012c78085c9002a53247b1401580160eac30480150051012e00583ab0ba63d14b9e94531d4a31ca011c067009600bc7b28f5f004600a67b18f330e1e002c13983ab00663bbc93787e50f4257ac7a885b10fce227c4778f5d0fd21efc3f0880701520a0c212812f09565ecc78b888700ae3b5c788801301f602640144023805e3d7c0268dff1eca019c0058eef0b620eac06d84250fd22e1441c8022809b08dc025c1a51ebd005e7af8009002e3d7c0058f6500fe01d410d8eef00ba31cc57384a31dae167c7b04023a4a23b5a00bcdff002e3c8c0a08ed71dde3c8c00585b11ebe00247b2822d0fce227c0118f17008a3cfc16b40459eca002c1d58f5d1d4a55c2011c0091eca08b43f3889f0016)))) (q (q (ReplayFast.packedGroup 6 0x7c0ec8007015a1504b99888d1186007c003878300ba2c844ff403b803e1acc0ec8007015a1504b998895105e2234461800100221e0417b82a9020600ec02ac063068a016a003c0ad00ee004402e8b0f003e001c5dc807f06ae0d8c02a407f80ba2c3c019c0010505001e03b8011003e00cc0f1805d161e45ec032815d05e202bc5118a810efe2af4446888f112a1f1c3d9800700fe4de40a481b302ee3d2203fc033019601ac56a830916c603540b78220800f0574540805d161e01dc0088a2300ca02bc1b28033003e078400380cd2b160d2c5d5400780ee004402e8b0f00ca02bc1b2917b000e0cf4083406386be018a03ec0c125f501de00f837d00660174587800105462b5403e8077201d01f61be82f101ca5f1a03bc341022a018e060827c809b010ca7c401f857e018c0408077171e007c510807f009a4e4c158404d803e0bc48bd8bb5010e29fc040804d2812115c3c681bf06ae2dc49c98b6102562edc11d874f103e20843e388750fa601f45cd8025053a01b45d08fcd11e21a7c27180c901262c8c0a2408784a2007a040c04d03b6288203bc04d01662ec4317801f05e22dd45b8807f2f8229fc8bd8bb51d361ddc04086e502a20de403b82d505a206e419040778dca0de40da807710460b3ca0b401f803e01fe5d88ad3054e013200fc01f176201340319393061e2d840e88a20803f01fc00f804d00da288203fc08700fe023c07486c100c501fe056807f001208d405e40879762013405782a900222ec40268a2100fe4394040d39316c101f618c86fd14fe3a6c0a8891680ef0754176406586ca011a017c495023a1acc017800f0dfa0194153812c80cb125408e86b3005e40a429f80a32e424bfc34d939300c9019e50a810f14e5019674a8a1280bf2ee402bc2a900b1005604b801480775c84045403780b20134014926300b5009e1a3805a803f009c73880ad1cee249c716801f1d0237d401b860904ae02b473b80271ce2104c20387c3292639d2013c027000239fa013c3ab1bea18247168257003a39c410d94c112321f843f492251072007c740848124a2341c01c8e7d0076017c73983df1cee10240138e748023015c1b98103010a2e04008809b016a15e4032888d11122de43e3881b10ee1bfc5dd8b5900ce29d450b93f7015e2edc11d808502062eec000807701c24d5a03bcb6916fe5a1c9b34067970602d45c083eb07764f943a380c707de2dfc29b865080cb2e04008809b016a15e444688490002015c2138b8300d20c0c1f789aa805b150c952888b11561f3c444881b08be1de41bc95b1282e05440c286e524c6027438c8649024e06dc058802c80231e0c5c1400580ba00640328043000202fc00280470e4e2a6a002c0010086567c056815d0dba18e403480052542004411c406582ba0004586803f08b6040c53180470682010c1ad8b0f160202fc3c181510a622534041951e809f043c98440478032010c000848880871a040218001008e2a3406e8018808f19e433f86c3048e064a021c67f0cf2091c38f856c80830d34021402f892a03fa015c00106d1008e000927a801705e453840038a820404069400180060004a0c85fb0a5a038cb7885b30bba019c02e8ef714da2edc46c823500d20104b3980868007000c03380010dee5cdc081400380060004075812f01bd000e17380018002000c03482c50055000e00186250002011c03394c90176321401789d080071784000c0190c4e011c033860900ee1b643648af70102013c00188f32f82500c1ab8279037a002c03880230a020604aa3848328f2157c1a48001014e019411a80fc80cb32ec6ba8d0c8017019c00188f304f20d5cbe0804f008e1b2436c8af70102190c31380770d66094c3048495272600ac07e8911190a01a40058065014d0156540812116e5000e02a80470a0201dc02386c90db22bdc040804f0006125432186b3005631546428069005e09ec1a0800b04a6019402680570122403a001c047092a190c31386b304a6182413c802b04823214034802f001601940018e4f014d000e9908003298628ba032cf731a12486a02ac04f008e1b2436c8af70102189c27e9429140a00ac0238069190a00bc03b832900aa044c20c800103fe49d44f34055865201a464288c904a6019c3048be12aba18ac0998ef8809f013c033805504f6039c276404f80ce013c479805584f22362027c0470baa16cc54d807d0dc2033c1dd8627015a013c13288c903fe022c51f805500c73d4c02640558c122fe49c5948919fa25b444688891e0a212443b806d07ce005c02d849d2c41013e03380ee808f015403485b3008e163c9d940478b66013c00c807700ce015430f80db0baa022420a8069177e02541078c5100562eec7e6808d0ebe121c23c8a6b016e011a02ac04f00ce00640318239015a018c02780190baa019c03b8bbf00aa16cc30f80652c160104ae59673083200044d38ff109aa286a032c0ad00c6013c00c806700ee2efc0329673088a00ac208840f17e208bc50d40658026000c1d595cb254e019405280fb2f890256027801900ce08e2031c5b30b1e224c2d9804f003201dc033858f177e00240098c8e809f028403382bd00ce16cc2f0818710e10106642806900060eacae5402f80820022015c639018a03ca011d7c10186140200ec0190bc1006e1b18a5c8033) (q (ReplayFast.packedGroup 6 0x1a7c5d38a7b06da2db2019c00516ea007c0f18007254a2224446881311161f3c4558009006202bc0108e6d08ae0d040018071061e50240df878d004a0a7401982db03ea00ec5d38a7b16da251415a80388077007c00392a5111a204c004800516ea078c444888b0f9e22ac01880af004239b422b8341000601c41879409037e1e34012829d006604ac16c82db06f621d43c180ad1e7200ec01e8a84807703c400f8007254a222c455888d1092000c3c180ad007629cca13806d10a2183449583ec8077007c0f180070f0602b401e4039a54a222c3e781e3005a04344b74033803e001c952888b11561f3c446887503c61e0c50a8a2713da2874a1381850dca25bc79c860d013e363c9e14031800a02b400f869b02b223e40158007015a1acc0028b751eee007c0008f7d00465ac467f402390361e0c0c286e5282e56c40fd834d24c619a496486490061002600280ad040e4ecc0118e6d061e08e4034808f0011008e103837b003e001c9528889015e1a6c00e800527662dd4001801f000e1e0c0008a151436286431781fb0356289c373836510de599c50f401da54a223446187831641001602e803f13fe01b402e8007007e00141538ab9003a004405693931239001600e8011000a0d0422b82e6800b001402e8b130072008c53186b313fe007c01f800700664a9444587cf1112206c0f18913122a000c01d8b0b00862c04a0b896f01da061401a802c8087000c02e8b070a9e00fc003801f269e4d3458283ef060500ee305860d254a222c45587cf111221dc42e90d72b361b8cb5d9349006a042c04e92c910e6191c45b922510ce1f7c3c8950f08e20f2cad1400580ba008c531801f007e001c01992a511161f3c4448877003a00440018b070002054c0218047000a2c2c615834121ae2c0408496210ab2119c26a403980ba007c01f800700664a9405687830046298c00e80110f1a27fc44588ab111a204c0f195b116020b9c22b940927260d040df8aff27f204bc1bd812b161649e401e972e806700cc011c01d002202b402e82e700f2008a019c01d002202b402e801f0002298c08b85370f162c2c02682e700474e4c4a9401d80ba00fc1548006801b0a9c0034003801a0b9c02e800d0006298c00f801d002201e49559393015e2c4c08d8afe803b001c02e800d055200fa006c023000230fc011815d003a02bc0068011003e00e40548058803b006401193e10072016400e801f000e02b4006801103ca5ccc44588ab1112206c1bb878300660d041ae87f100b60bc43bd86e50c7606ac01d831f0476010697d809080771a4c17882b305a242f40294039800e0034017c2a90021008e003800d0022000c020400d804602bc00c802b00062dd4539805d004602bc0068a850dca007c4f6801d000e00a4952888d10921f1c0f180ad08ae4e4c1a08a71256204acbd2806d09520fb2011c01f000600ac4f6801d000e00a4952888d118602b41538a5d272629c47be857505fa1aec1038a850cca008c437401383d20d8c0d080131ed900760018495003e14c429f8533007200ec017801d150900ee00f853f0006001c008803b00830aa4014403b800e00440ae80568073007c29f800300ba298c0ae8b12805f4abc376815d14f9007622a8a3e801b011c032836714c5000e00f81d9000e02b42a09733112a20bc0008003001a00441e488310552040c007c05500bd0036001800d00ba00fc01780af02d6125400f80070f0604144ff830f0ea201ac55c400d805e02bc006830f003100360b58495005e02bc08e8b7500ca000c00f81d9000e02b42a0973311161f3c47980390682019c1b6801c80070bc401d80030022001c24a82a902d60474178800f0122003403e808480070bc401d802f015e007c0ec8007015a1504b99888b0f9e05ac24a804116ea23cc1a0801d0006016c007896e803b2ddc0278a26800700749c9802f015e0bc402088f306822dd400f81d9000e02b42a097331112206c3c180030ae6284c50a8a1906f6054437294150c5e0122001c02f015e0bc402088f306822dd400f81d9000e02b42a0973311161f3c5db823b24c6000c50a404185e201041a0805d007e007c2b989fe808300bc47980ae807700bc057801f03b2001c05685412e66222443b805d0002011c3c4800500860134a7a803b00ca0d6c5858b0911a62c0201dc01f03b2001c05685412e66222443b800100220aa40818063002e0144469805a805f01fc03b82f10d6605ac01d807b0d661254003917b0d1600bc02c403b810201fc03b82f10076007c0ec8007015a1504b99888b11560aa4008917b27262dd45b3804116ad020603f807705e2007c35981d9000e02b42a09733111622ac0b5808522f62dd406882a715b20104565407f80ee00ec02e8aff05ce01743599393200501de01d800700ba01dc01f8aff055200449c982e680ef01dc00f81d9010201fc58d805880ff007c00380ad02d6021c35984950d1601fc003408180ee00ec00380ad003e45ec04082a7010e27e49c98a12810f1e0c82680d6810300ec00f80070f06014c025830901b21d4203bc01f03b2001c05685412e6622544178001002201dcb4182a900a901de056801f0792017a01dc01f03b2001c05685412e662234461816b0f0600ec03b8b4705e21acc24a8007015a007c8bd90dd0d1601fe0178a2680ef) (ReplayFast.packedGroup 5 0x7c0008065008e054c0088341002e075cacd400b801600360048005000601840008e6d0022012c00a805b001a0bc417f8091008a1a9c5f5801327cd00560028001187d004e004804b000a39b4008800d05fe024402286ff00d10036004801f000a39b400893e100b20d1c056900e801702bc0048005015a007c000804b00160044933834102ba09f402c8241004d002e004800300c200940024009804600140058365001214c4009800d015a007c00c8a850a6e2ebc00d9393002a2d9c05790dd144d006e011800500160d940108019804600140058009000e007c2a18019054e006a00cc005001214c401180131882007c2a1800b06ca0034056939314e2005405790dd04dd0056a0481bb037e49fc2eb8d9c801700240118001000a14c4009800d16ea001c056801f04fa08ec005917b11e6234413780af040e0a9c0ac8cd327262d9c2a18f7c801b14c40028003003e29e429b8543173200345cf400b85e20004002802304fa08ec004853100262dd400380ad001618ac546826f00de02bc1538cd32726001c056801f157a223446181e30d7a01b458a870d01f1002e011806f000a0004011827d048a08ec0048531001600c43a2886f062a085c04c400b815e0bc400280090a62008c0098b75003e001c3c180ad04de0a9c55e8cd3111a4e4c3e390db276a23fc00540139cda5034be0836300261d849df8ca30341003637692ae8013001c0178009003200cc0028b75003a002400689f9004a2b64565890b121e007c00392a511161f3c0f1801514ba027c4b7834d021600b2019c009000e000c0bf401d800a001c1548971002100260048007272600ba004c005000600040048b5d003a2d9c011806522f60c54018c365255206fcb5296e50dd21a146ce4023805e001a00ec01f000e4a940048935111622ac3e7888903c600143c180ad1426007405782a900222dd45ab86e50cd200c45388023030a56c493186970d2a2002018c00500062d74012d7c1281a1d8490193bf01723e7a00ec007001200740128a7100f200ba012c01f000e4a94004801d126a24cc44587cf03c60014154801116ea115c5ab834112de042c01c401d800e0a9c5644009800e00bc0028009003a0084032831522f5008600382a715b1007600280090296001c00e82a714b90076004800516ea007c0038003015a00741538aca803b4a9444588ab0f9e222440d81e30f061b940c295b112de498ca0b834d24664b2404f80ed2bc20adc3ff87fd0f7e227c088801d0ce500260028b75003e001c952888b11561f3c44688131112078c00180ad001200c4057878d004239b4a048071061e06fc012829d0066))) (q (ReplayFast.packedGroup 3 0x222440d8543001e01d4039878300ba016c01b8151069a13042f6894d0c1a18ec0fd8035282e192ca4b80ed0f4e201c9b887de802700ac002400b801202b400f8011002601641e4800b0051004e0088009000a02b400f800102ba018c014805b068a403a007c01300320df400f8009001600a40ec8005000e02b40008d5b112a20bc5a1800f2d11004e00c837d0026002403d40198022002400c805912e2001200cc01f0012002c0148005015a00045f496af00b5004e00f8009001600a400280ad002601645f4805b002a2dd40084015801202b400f837d0792021406082f10081004e004800b0052000c0308005015a) (q (ReplayFast.packedGroup 2 0xbc4002917b0035001e007800300120184002801f000e1e0c05680010016004c014801b00ca0d941a580af04fa005c025823b0a6e27dc44688890f8e206c43b801d00b61b9c9b383252c4205dc06a8e6907490076001800900c2001437796a48037004c00280012d5e00660048059000e02b400f80292742) (ReplayFast.packedGroup 1 0x12001c002807b0012000402c8005002200340148015003100060028085000e000c00480610002020c03d4005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36589 : (runProg 6 (evenMask 217) (s36589,get4 s36589 0) p36589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h112 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7176 u82 82),(R u1 Z4 1)⟩,⟨Z887,(R Z4939 u76 76),Z887,Z887⟩,⟨(R u102 Z1905 102),Z5827,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),(R Z6725 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3746,(R Z7282 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5112 u26 26) u90 90) u120 120),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2119,(R Z6067 u70 70),Z2119,Z2119⟩,⟨Z3003,Z6828,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4108 u76 76) u112 112),Z7634,(R u65 Z449 65)⟩,⟨Z1412,(R (R Z5328 u26 26) u90 90),Z1412,Z1412⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6255,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3183,(R Z6925 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z7740,Z693⟩,⟨(R u24 Z1620 24),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2514 49),Z6564,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z7042 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7215 u82 82),(R u65 Z27 65)⟩,⟨Z973,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z973,Z973⟩,⟨(R u102 (R Z1974 u70 70) 102),(R Z5859 u112 112),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u102 Z2796 102),(R Z6743 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3810,Z7355,Z261⟩,⟨(R u24 Z1198 24),(R Z5175 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2146,(R Z6103 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6847,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4282,(R Z7655 u44 44),(R Z510 u90 90)⟩,⟨Z1470,Z5350,Z1470,Z1470⟩,⟨Z2339,(R Z6332 u44 44),Z2339,Z2339⟩,⟨Z3210,(R Z6974 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R Z722 u70 70),(R Z4781 u120 120),Z7772,(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6607,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R Z7239 u82 82),(R u65 Z63 65)⟩,⟨(R u87 Z1051 87),(R Z5031 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2024,Z5980,Z2024,Z2024⟩,⟨(R Z2880 u52 52),(R Z6763 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3858,(R Z7390 u44 44),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1282 u90 90),Z5202,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2174,(R Z6151 u44 44),Z2174,Z2174⟩,⟨(R (R Z3097 u44 44) u52 52),Z6870,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z579,(R (R Z4395 u26 26) u90 90),Z7674,Z579⟩,⟨Z1500,(R Z5404 u112 112),Z1500,Z1500⟩,⟨Z2361,Z6456,Z2361,Z2361⟩,⟨Z3226,(R Z6999 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4821 u26 26) u90 90),(R Z7803 u44 44),(R u79 Z746 79)⟩,⟨(R u36 Z1772 36),(R Z5628 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2610 49),Z6647,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7121,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7263 u82 82),(R u65 Z128 65)⟩,⟨Z1083,Z5066,Z1083,Z1083⟩,⟨(R Z2054 u38 38),Z6023,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2958 113),Z6792,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3886,Z7459,(R (R Z402 u70 70) u88 88)⟩,⟨Z1376,Z5263,Z1376,Z1376⟩,⟨Z2204,(R Z6199 u82 82),Z2204,Z2204⟩,⟨Z3124,(R (R Z6901 u70 70) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),(R Z4502 u120 120),Z7705,(R u79 Z657 79)⟩,⟨Z1536,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1536,Z1536⟩,⟨Z2401,Z6519,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7018 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4886 u120 120),Z7832,(R u15 Z766 15)⟩,⟨(R u36 Z1822 36),(R Z5729 u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z6688 u44 44),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,⟨Z3488,Z7148,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3555,(R (R Z7183 u44 44) u82 82),(R u1 Z9 1)⟩,⟨(R Z938 u23 23),(R Z4946 u76 76),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1952 102),(R Z5833 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2753,(R Z6730 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R Z7288 u82 82),(R u1 Z200 1)⟩,⟨(R u87 Z1171 87),Z5127,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2128,(R Z6076 u70 70),Z2128,Z2128⟩,⟨(R Z3013 u90 90),Z6832,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z459,Z4192,Z7642,Z459⟩,⟨Z1425,(R (R Z5334 u26 26) u90 90),Z1425,Z1425⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6268,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3191,(R Z6930 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z697,(R Z4749 u76 76),Z7750,Z697⟩,⟨Z1644,(R (R Z5559 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2525 113),Z6575,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z7047 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R (R Z7222 u44 44) u82 82),(R u65 Z34 65)⟩,⟨(R u24 Z981 24),(R Z4983 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1978,(R Z5867 u120 120),Z1978,Z1978⟩,⟨(R Z2801 u120 120),(R Z6748 u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z271 u38 38),Z3817,Z7361,(R Z271 u38 38)⟩,⟨(R u24 Z1202 24),(R Z5184 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6855,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4296,Z7660,(R u15 Z517 15)⟩,⟨Z1480,Z5365,Z1480,Z1480⟩,⟨Z2343,Z6348,Z2343,Z2343⟩,⟨Z3214,(R Z6978 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),Z4788,Z7780,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6615,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,Z7108,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3654,(R Z7244 u82 82),Z88⟩,⟨Z1058,(R Z5037 u76 76),Z1058,Z1058⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6772,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3863,(R Z7429 u44 44),(R u24 Z356 24)⟩,⟨Z1287,(R (R Z5222 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2178,Z6161,Z2178,Z2178⟩,⟨(R u116 Z3105 116),(R Z6877 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4404 u26 26) u90 90),(R Z7680 u44 44),(R Z589 u44 44)⟩,⟨Z1508,Z5411,Z1508,Z1508⟩,⟨(R Z2370 u38 38),Z6467,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3232 63),(R (R Z7004 u44 44) u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4825 u26 26) u90 90),(R Z7810 u44 44),(R u79 Z751 79)⟩,⟨Z1783,(R Z5643 u112 112),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6656 u44 44),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3436,Z7126,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3701,(R (R Z7267 u44 44) u82 82),Z141⟩,⟨(R u24 Z1089 24),Z5083,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2084,(R Z6031 u70 70),Z2084,Z2084⟩,⟨Z2976,(R Z6813 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z406,(R (R Z3996 u26 26) u90 90),(R Z7482 u44 44),Z406⟩,⟨(R Z1389 u95 95),Z5285,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2218,(R Z6207 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,(R Z4636 u112 112),Z7714,Z669⟩,⟨Z1546,(R (R Z5521 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7023 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4900 u112 112),(R Z7844 u44 44),(R u79 Z787 79)⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z5739 u112 112),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u49 Z2705 49),Z6700,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R Z7153 u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7190 u82 82),(R u65 Z19 65)⟩,⟨(R u87 Z949 87),(R Z4950 u76 76),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u102 Z1958 102),(R Z5843 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2774 u38 38),Z6735,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7336,(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5144 u112 112),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2134,(R (R Z6083 u44 44) u70 70),Z2134,Z2134⟩,⟨(R Z3017 u90 90),Z6837,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4200 u26 26) u90 90),Z7646,(R Z483 u26 26)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5338 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2318,Z6288,Z2318,Z2318⟩,⟨Z3196,(R Z6939 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z709,(R Z4764 u112 112),Z7755,Z709⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R (R Z5563 u26 26) u90 90) u120 120),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2529 113),Z6587,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7052 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7230 u82 82),(R u1 Z38 1)⟩,⟨Z1004,(R Z4994 u76 76),Z1004,Z1004⟩,⟨Z2002,Z5938,Z2002,Z2002⟩,⟨(R u127 Z2846 127),(R Z6754 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3829,Z7377,(R u15 Z305 15)⟩,⟨(R u24 Z1208 24),(R Z5188 u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2166,Z6132,Z2166,Z2166⟩,⟨(R u127 Z3063 127),Z6859,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4312,Z7665,(R u79 Z550 79)⟩,⟨Z1491,(R Z5370 u120 120),Z1491,Z1491⟩,⟨Z2348,Z6423,Z2348,Z2348⟩,⟨Z3218,(R Z6983 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z734 15),(R Z4795 u112 112),Z7786,(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2551 49),Z6627,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,(R Z7249 u82 82),(R u1 Z103 1)⟩,⟨Z1074,(R (R Z5047 u76 76) u112 112),Z1074,Z1074⟩,⟨(R u36 Z2037 36),Z6004,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),Z6780,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3874,Z7444,(R u24 Z367 24)⟩,⟨Z1345,(R (R Z5230 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2182,(R Z6172 u82 82),Z2182,Z2182⟩,⟨Z3110,(R Z6889 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4412 u26 26) u90 90) u120 120),Z7687,(R u15 Z621 15)⟩,⟨Z1515,(R Z5415 u120 120),Z1515,Z1515⟩,⟨Z2380,Z6479,Z2380,Z2380⟩,⟨(R u63 Z3238 63),(R Z7009 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4852,Z7819,Z758⟩,⟨Z1809,(R Z5659 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6668,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z7133,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3716,(R Z7272 u82 82),(R u36 Z161 36)⟩,⟨Z1093,(R (R Z5102 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2107,(R Z6043 u70 70),Z2107,Z2107⟩,⟨(R Z2988 u26 26),Z6819,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4038 u120 120),Z7578,(R u1 Z426 1)⟩,⟨Z1394,(R Z5289 u120 120),Z1394,Z1394⟩,⟨Z2230,(R (R Z6215 u44 44) u82 82),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z678,(R Z4680 u112 112),(R Z7723 u44 44),Z678⟩,⟨Z1550,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1550,Z1550⟩,⟨(R Z2475 u44 44),Z6544,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7029 u44 44) u70 70),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,(R (R Z5747 u112 112) u120 120),Z1891,Z1891⟩,⟨(R u49 Z2717 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3501,Z7159,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7195 u82 82),(R u65 Z23 65)⟩,⟨Z967,(R (R (R Z4971 u26 26) u76 76) u90 90),Z967,Z967⟩,⟨(R u102 Z1967 102),(R Z5851 u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2779 u38 38),Z6739,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,Z7343,(R u65 Z239 65)⟩,⟨(R u24 Z1194 24),(R Z5168 u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2142,(R Z6095 u70 70),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6842,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4264,Z7651,(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,Z5345,Z1447,Z1447⟩,⟨Z2328,Z6311,Z2328,Z2328⟩,⟨Z3200,(R Z6970 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R Z718 u70 70),Z4773,(R Z7762 u44 44),(R Z718 u70 70)⟩,⟨Z1659,(R (R Z5567 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6599,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,Z7061,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7234 u82 82),(R u1 Z42 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5008 u76 76) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2009,(R Z5963 u82 82),Z2009,Z2009⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6758 u82 82),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3847,(R Z7383 u44 44),(R u87 (R u79 Z334 79) 87)⟩,⟨(R Z1259 u26 26),(R (R Z5194 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2170,Z6143,Z2170,Z2170⟩,⟨(R (R Z3092 u44 44) u52 52),Z6865,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4376 u26 26) u90 90),Z7669,(R u79 Z557 79)⟩,⟨(R Z1495 u95 95),(R Z5399 u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2354,Z6436,Z2354,Z2354⟩,⟨Z3222,(R Z6992 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4814 u26 26) u90 90),Z7793,(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2572 113),(R Z6635 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,Z7117,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z7256 u82 82),(R u65 Z117 65)⟩,⟨(R u24 Z1079 24),(R (R Z5053 u76 76) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2047 36),(R Z6012 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2952 113),Z6787,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z386,Z3880,Z7452,Z386⟩,⟨Z1366,(R (R Z5234 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2187,(R Z6189 u82 82),Z2187,Z2187⟩,⟨(R u116 Z3114 116),(R (R Z6896 u44 44) u70 70),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4426,Z7693,(R u79 Z646 79)⟩,⟨Z1529,(R (R Z5510 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u102 Z2391 102),Z6503,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3244 63),(R Z7014 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4878,(R Z7825 u44 44),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R Z5698 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R Z6676 u44 44),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,⟨Z3462,Z7141,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3735,(R Z7277 u82 82),(R Z188 u76 76)⟩,⟨Z1111,(R (R Z5108 u26 26) u90 90),Z1111,Z1111⟩,⟨Z2112,(R Z6056 u70 70),Z2112,Z2112⟩,⟨Z2992,Z6823,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4067 u26 26) u76 76) u90 90),(R Z7600 u44 44),(R u65 Z440 65)⟩,⟨Z1402,(R (R Z5307 u112 112) u120 120),Z1402,Z1402⟩,⟨Z2240,(R Z6228 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,(R Z4734 u76 76),Z7734,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5534 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u44 44),(R Z6552 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7036 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5751 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6721 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z7166 u44 44),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z7177 u82 82),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),(R Z4941 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1911,(R Z5828 u112 112),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R (R Z6726 u44 44) u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3747,(R (R Z7283 u44 44) u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5113 u26 26) u90 90),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2121,(R Z6071 u70 70),Z2121,Z2121⟩,⟨Z3005,Z6829,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4110 u76 76) u120 120),(R Z7638 u44 44),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5329 u26 26) u90 90),Z1413,Z1413⟩,⟨(R (R Z2291 u76 76) u112 112),Z6256,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3185,(R Z6926 u70 70),Z3185,Z3185⟩⟩,⟨⟨Z694,(R Z4744 u76 76),(R Z7743 u44 44),Z694⟩,⟨(R u24 Z1623 24),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2515 49),Z6567,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7044 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7219 u82 82),(R u65 Z28 65)⟩,⟨(R u24 Z975 24),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R Z5863 u112 112) u120 120),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z2797,Z6744,Z2797,Z2797⟩⟩,⟨⟨Z268,Z3813,Z7356,Z268⟩,⟨(R u24 Z1199 24),Z5177,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2153,(R Z6104 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6849,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4284,Z7656,(R (R Z511 u76 76) u90 90)⟩,⟨Z1471,Z5351,Z1471,Z1471⟩,⟨Z2340,Z6335,Z2340,Z2340⟩,⟨Z3211,(R Z6975 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u70 70),Z4783,Z7776,(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6608,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7070,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7240 u82 82),(R u65 Z65 65)⟩,⟨(R u87 Z1052 87),(R (R Z5032 u76 76) u112 112),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2025,Z5984,Z2025,Z2025⟩,⟨Z2912,Z6767,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R Z7391 u44 44),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z5204 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2175,(R Z6152 u44 44),Z2175,Z2175⟩,⟨(R u116 Z3099 116),Z6873,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z586,(R (R Z4396 u26 26) u90 90),Z7676,Z586⟩,⟨Z1502,Z5407,Z1502,Z1502⟩,⟨Z2364,Z6460,Z2364,Z2364⟩,⟨Z3227,(R Z7000 u70 70),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4822 u26 26) u90 90) u112 112),Z7804,(R u79 Z747 79)⟩,⟨(R u36 Z1773 36),(R Z5629 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6651,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3432,Z7122,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R Z7264 u82 82),(R u65 Z129 65)⟩,⟨Z1086,(R (R Z5074 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u102 Z2060 102),Z6024,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2961,Z6806,Z2961,Z2961⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z3993 u26 26) u90 90),Z7470,(R (R Z403 u70 70) u88 88)⟩,⟨Z1381,(R Z5264 u112 112),Z1381,Z1381⟩,⟨(R Z2212 u44 44),(R Z6200 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z6902 u70 70) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4538 u112 112),(R Z7707 u44 44),(R u79 Z658 79)⟩,⟨Z1540,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1540,Z1540⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6520,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7020 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4890 u112 112),(R Z7833 u44 44),(R u15 Z767 15)⟩,⟨(R u36 Z1825 36),Z5733,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6695,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,⟨Z3489,Z7150,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,(R Z7184 u82 82),(R u1 Z12 1)⟩,⟨(R Z940 u23 23),(R Z4947 u76 76),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1953 102),(R Z5834 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2755,(R Z6731 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R Z7289 u82 82),(R u1 Z201 1)⟩,⟨(R u87 Z1174 87),(R Z5134 u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2130,(R Z6079 u70 70),Z2130,Z2130⟩,⟨(R Z3014 u90 90),Z6833,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z460,(R (R Z4197 u26 26) u90 90),Z7643,Z460⟩,⟨Z1427,(R (R Z5335 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨Z3192,(R Z6931 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z703,Z4751,Z7752,Z703⟩,⟨Z1645,(R (R Z5560 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7227 u82 82),Z35⟩,⟨(R u24 Z982 24),(R (R Z4987 u76 76) u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1989,Z5868,Z1989,Z1989⟩,⟨Z2806,(R Z6751 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R Z7365 u44 44),(R Z272 u38 38)⟩,⟨(R u24 (R Z1203 u23 23) 24),Z5185,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨Z2163,Z6124,Z2163,Z2163⟩,⟨(R u127 Z3057 127),Z6856,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4298 u112 112),Z7661,(R u15 Z518 15)⟩,⟨Z1481,Z5366,Z1481,Z1481⟩,⟨Z2344,Z6411,Z2344,Z2344⟩,⟨Z3215,(R Z6980 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),Z4791,Z7781,(R u15 Z730 15)⟩,⟨Z1712,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6616,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7109,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7246 u82 82),(R u1 Z91 1)⟩,⟨(R u87 Z1063 87),(R (R Z5039 u76 76) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2030,Z5999,Z2030,Z2030⟩,⟨(R u49 Z2927 49),(R Z6774 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3866,Z7432,(R u24 Z359 24)⟩,⟨Z1341,(R (R Z5223 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2179,Z6163,Z2179,Z2179⟩,⟨(R u116 Z3106 116),Z6880,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7681 u44 44),(R Z590 u44 44)⟩,⟨Z1509,(R (R Z5412 u112 112) u120 120),Z1509,Z1509⟩,⟨(R Z2372 u38 38),Z6468,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3233 63),(R Z7005 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4827,(R Z7811 u44 44),(R u79 Z753 79)⟩,⟨Z1785,(R Z5648 u112 112),Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7130,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z158,Z3703,(R Z7268 u82 82),Z158⟩,⟨(R u24 Z1090 24),(R Z5084 u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2102,(R Z6032 u70 70),Z2102,Z2102⟩,⟨Z2977,Z6814,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z411 1),Z4018,Z7568,(R u1 Z411 1)⟩,⟨(R Z1390 u95 95),Z5286,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2219,(R Z6208 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R Z4638 u120 120),Z7716,Z671⟩,⟨(R Z1547 u90 90),(R (R Z5525 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6539,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7025 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4905 u76 76),(R Z7845 u44 44),(R u79 Z792 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5740 u120 120),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u49 Z2706 49),Z6711,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,Z7154,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7191 u82 82),(R u65 Z20 65)⟩,⟨(R u87 Z950 87),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u102 Z1961 102),Z5846,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2776 u38 38),Z6736,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7338 u44 44),(R u65 Z233 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5145 u120 120),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2135,(R (R Z6084 u44 44) u70 70),Z2135,Z2135⟩,⟨Z3018,Z6838,Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4257 u26 26) u90 90),(R Z7647 u44 44),(R Z484 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5339 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2319,Z6291,Z2319,Z2319⟩,⟨Z3197,(R (R Z6941 u44 44) u70 70),Z3197,Z3197⟩⟩,⟨⟨Z710,Z4768,Z7758,Z710⟩,⟨(R Z1655 u95 95),(R (R Z5564 u26 26) u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u113 Z2530 113),Z6588,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7231 u82 82),(R u1 Z39 1)⟩,⟨(R u116 Z1005 116),(R Z5004 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2003,(R Z5955 u70 70),Z2003,Z2003⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6755 u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7378 u44 44),(R u15 Z309 15)⟩,⟨Z1235,(R Z5189 u112 112),Z1235,Z1235⟩,⟨Z2167,Z6136,Z2167,Z2167⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4369 u26 26) u90 90),Z7666,(R u79 Z551 79)⟩,⟨Z1492,Z5371,Z1492,Z1492⟩,⟨Z2349,Z6428,Z2349,Z2349⟩,⟨Z3219,(R Z6985 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z735 15),(R Z4796 u120 120),(R Z7787 u44 44),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6628,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3395,(R Z7113 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R Z7250 u82 82),(R u1 Z104 1)⟩,⟨Z1076,(R Z5050 u76 76),Z1076,Z1076⟩,⟨Z2038,Z6007,Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z6783,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3875,Z7446,(R u24 Z369 24)⟩,⟨Z1349,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1349,Z1349⟩,⟨Z2183,(R Z6176 u82 82),Z2183,Z2183⟩,⟨(R u116 Z3111 116),(R Z6890 u70 70),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4414 u26 26) u90 90),Z7688,(R u15 Z622 15)⟩,⟨Z1516,(R Z5416 u120 120),Z1516,Z1516⟩,⟨(R u102 Z2382 102),Z6488,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3239 63),(R Z7010 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4855 u112 112),Z7821,(R u15 Z759 15)⟩,⟨Z1811,Z5662,Z1811,Z1811⟩,⟨(R u113 Z2636 113),Z6671,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7136,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3718,(R (R Z7273 u44 44) u82 82),Z162⟩,⟨Z1094,(R (R Z5103 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2108,(R Z6044 u70 70),Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z6820,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z429,(R Z4058 u76 76),Z7579,Z429⟩,⟨Z1399,(R Z5294 u112 112),Z1399,Z1399⟩,⟨Z2236,(R (R Z6216 u44 44) u82 82),Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z680,(R Z4694 u112 112),(R Z7725 u44 44),Z680⟩,⟨(R Z1551 u90 90),(R (R (R Z5529 u26 26) u90 90) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2476 u44 44),Z6547,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3264,(R (R Z7030 u44 44) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5748 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6718 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3503,Z7162,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7197 u44 44) u82 82),(R u65 Z24 65)⟩,⟨Z970,(R (R (R Z4972 u26 26) u76 76) u90 90),Z970,Z970⟩,⟨(R u102 Z1971 102),(R Z5853 u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2787 102),Z6740,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z244 u70 70),Z3771,Z7344,(R Z244 u70 70)⟩,⟨(R u24 Z1195 24),Z5171,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2143,(R Z6096 u70 70),Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z6843 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4268,Z7652,(R Z507 u76 76)⟩,⟨Z1452,Z5346,Z1452,Z1452⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨Z3201,(R Z6971 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R Z719 u70 70),Z4776,Z7765,(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7062,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7236 u82 82),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5009 u76 76) u120 120),Z1023,Z1023⟩,⟨Z2010,(R Z5964 u82 82),Z2010,Z2010⟩,⟨(R u24 Z2863 24),(R (R Z6759 u44 44) u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,Z7384,(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),Z5197,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2171,Z6144,Z2171,Z2171⟩,⟨(R Z3094 u44 44),Z6867,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4378 u26 26) u90 90),Z7671,(R Z562 u76 76)⟩,⟨(R Z1496 u95 95),(R Z5400 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2355,Z6444,Z2355,Z2355⟩,⟨Z3223,(R Z6994 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4815 u26 26) u90 90),(R Z7798 u44 44),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5586 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R Z6636 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3415,Z7118,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R Z7258 u82 82),(R u65 Z118 65)⟩,⟨(R u24 Z1080 24),(R (R Z5054 u76 76) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2048 36),Z6013,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2953 113),(R Z6788 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z397,Z3881,Z7454,Z397⟩,⟨Z1367,Z5260,Z1367,Z1367⟩,⟨Z2188,(R Z6191 u82 82),Z2188,Z2188⟩,⟨(R u116 Z3115 116),(R Z6897 u70 70),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4456 u112 112),Z7696,(R u79 Z647 79)⟩,⟨Z1530,(R (R Z5513 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u102 Z2392 102),Z6507,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3247 63),(R Z7015 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4879 u112 112),(R Z7826 u44 44),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),(R (R Z5702 u112 112) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z6683 u44 44),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3463,Z7143,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3739,(R (R Z7278 u44 44) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5109 u26 26) u90 90),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2113,(R Z6059 u70 70),Z2113,Z2113⟩,⟨Z2994,(R Z6824 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7612,(R u65 Z441 65)⟩,⟨Z1403,(R Z5308 u112 112),Z1403,Z1403⟩,⟨Z2241,(R Z6231 u82 82),Z2241,Z2241⟩,⟨Z3175,(R Z6920 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z690,(R Z4735 u76 76),(R Z7736 u44 44),Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5535 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6555,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z7037 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4930 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z5819 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2733 113),(R Z6722 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,Z7168,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R Z7181 u82 82),(R u1 Z6 1)⟩,⟨(R Z889 u26 26),(R Z4944 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6727 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3749,(R (R Z7285 u44 44) u82 82),Z194⟩,⟨(R u87 Z1167 87),(R (R Z5114 u26 26) u90 90),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2122,(R Z6072 u70 70),Z2122,Z2122⟩,⟨Z3008,Z6830,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z452 65),Z4128,Z7639,(R u65 Z452 65)⟩,⟨Z1414,(R (R Z5332 u26 26) u90 90),Z1414,Z1414⟩,⟨(R (R Z2292 u76 76) u100 100),Z6260,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3188,(R (R Z6927 u44 44) u70 70),Z3188,Z3188⟩⟩,⟨⟨Z695,(R (R Z4747 u76 76) u112 112),Z7748,Z695⟩,⟨(R u24 Z1624 24),(R (R Z5540 u26 26) u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2518 49),Z6568,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z7045 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7220 u82 82),(R u65 Z30 65)⟩,⟨(R u24 Z976 24),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z5864 u112 112),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R u102 Z2798 102),Z6746,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3814,(R Z7357 u44 44),(R Z269 u38 38)⟩,⟨(R u24 Z1200 24),Z5182,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2154,Z6108,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R Z6851 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4288,Z7658,Z512⟩,⟨Z1473,Z5352,Z1473,Z1473⟩,⟨Z2341,Z6336,Z2341,Z2341⟩,⟨Z3212,(R Z6976 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4785 u26 26) u90 90),(R Z7777 u44 44),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5575 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6611 u44 44),Z2541,Z2541⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7241 u82 82),(R u65 Z70 65)⟩,⟨(R u87 Z1053 87),(R (R Z5033 u76 76) u120 120),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2027,Z5991,Z2027,Z2027⟩,⟨(R u49 Z2914 49),Z6768,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3861,Z7394,(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1285 u90 90),(R Z5205 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2176,Z6155,Z2176,Z2176⟩,⟨Z3100,(R Z6874 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4399 u26 26) u90 90),Z7677,(R Z587 u44 44)⟩,⟨Z1503,(R Z5408 u112 112),Z1503,Z1503⟩,⟨Z2367,Z6463,Z2367,Z2367⟩,⟨Z3228,(R Z7002 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4823 u26 26) u90 90) u120 120),Z7806,(R u79 Z748 79)⟩,⟨(R u36 Z1774 36),Z5632,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6652,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3433,(R Z7123 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R Z7265 u82 82),(R u65 Z130 65)⟩,⟨(R u24 Z1087 24),Z5075,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6027,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2965,Z6807,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z3994 u26 26) u90 90),Z7472,(R Z404 u88 88)⟩,⟨Z1387,(R Z5265 u120 120),Z1387,Z1387⟩,⟨(R Z2214 u44 44),(R Z6203 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4542 u120 120),Z7712,(R u79 Z659 79)⟩,⟨Z1541,(R (R Z5519 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6527,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7021 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4894 u112 112),(R Z7836 u44 44),(R u15 Z768 15)⟩,⟨(R u36 Z1831 36),(R Z5734 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2700,Z6696,Z2700,Z2700⟩,⟨Z3491,Z7151,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3560,(R Z7186 u82 82),(R u1 Z15 1)⟩,⟨Z941,(R (R Z4948 u76 76) u112 112),Z941,Z941⟩,⟨(R u102 Z1955 102),Z5838,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,Z6732,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3760,(R Z7292 u82 82),(R u1 Z207 1)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5137,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2131,(R Z6080 u70 70),Z2131,Z2131⟩,⟨(R Z3015 u90 90),(R Z6834 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z470,(R (R Z4198 u26 26) u90 90),Z7644,Z470⟩,⟨Z1429,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1429,Z1429⟩,⟨Z2300,(R Z6276 u44 44),Z2300,Z2300⟩,⟨Z3194,(R Z6934 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z704,(R (R Z4754 u26 26) u90 90),Z7753,Z704⟩,⟨Z1648,(R (R Z5561 u26 26) u90 90),Z1648,Z1648⟩,⟨(R u113 Z2527 113),Z6580,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z7049 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7228 u82 82),(R u1 Z36 1)⟩,⟨Z984,(R (R Z4988 u76 76) u120 120),Z984,Z984⟩,⟨Z1990,(R (R Z5870 u112 112) u120 120),Z1990,Z1990⟩,⟨(R u63 Z2811 63),(R Z6752 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3827,(R Z7372 u44 44),(R Z273 u38 38)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z5186,(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2164,Z6127,Z2164,Z2164⟩,⟨(R u127 Z3061 127),Z6857,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4300 u112 112),(R Z7662 u44 44),(R u15 Z519 15)⟩,⟨Z1482,Z5367,Z1482,Z1482⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨Z3216,(R Z6981 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),Z4792,(R Z7782 u44 44),(R u15 Z731 15)⟩,⟨(R u36 Z1726 36),(R (R Z5579 u26 26) u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2549 49),Z6623,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,Z7110,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R Z7247 u82 82),(R u1 Z92 1)⟩,⟨(R u87 Z1064 87),(R (R Z5044 u76 76) u120 120),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u36 Z2035 36),Z6000,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2929 49),Z6775,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,Z7433,(R u24 Z365 24)⟩,⟨Z1343,(R (R Z5224 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2180,Z6164,Z2180,Z2180⟩,⟨(R u116 Z3108 116),Z6883,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4408 u26 26) u90 90) u112 112),Z7683,(R Z591 u44 44)⟩,⟨Z1510,(R Z5413 u112 112),Z1510,Z1510⟩,⟨(R Z2373 u38 38),Z6472,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3235 63),(R Z7007 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4836,Z7814,(R u79 Z755 79)⟩,⟨Z1791,(R Z5649 u112 112),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7131,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3704,(R Z7270 u82 82),(R u36 Z159 36)⟩,⟨(R u24 Z1091 24),(R Z5085 u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2104,(R (R Z6035 u70 70) u82 82),Z2104,Z2104⟩,⟨Z2986,Z6817,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R Z4034 u112 112),Z7572,(R u1 Z414 1)⟩,⟨(R Z1392 u95 95),Z5287,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2223,(R Z6211 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,(R Z4640 u120 120),Z7717,Z676⟩,⟨(R Z1548 u90 90),(R (R Z5526 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7026 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z7848 u44 44),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5743 u112 112),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u49 Z2707 49),Z6712,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,Z7157,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7192 u82 82),(R u65 Z21 65)⟩,⟨(R u87 Z960 87),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u102 Z1962 102),(R (R Z5847 u112 112) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2777 u38 38),Z6737,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z7339,(R u65 Z237 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5147,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2136,(R Z6087 u70 70),Z2136,Z2136⟩,⟨(R u63 Z3019 63),Z6839,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z492,(R (R Z4259 u26 26) u90 90),Z7648,Z492⟩,⟨(R (R Z1444 u76 76) u90 90),Z5341,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2326,Z6292,Z2326,Z2326⟩,⟨Z3198,(R Z6944 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z713,(R (R Z4770 u26 26) u90 90),(R Z7759 u44 44),Z713⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5565 u26 26) u90 90),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7232 u82 82),(R u1 Z40 1)⟩,⟨(R u116 Z1006 116),(R Z5006 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2004,(R Z5956 u70 70),Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R Z6756 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,Z7379,(R u79 Z328 79)⟩,⟨Z1247,(R Z5191 u120 120),Z1247,Z1247⟩,⟨Z2168,Z6139,Z2168,Z2168⟩,⟨Z3075,Z6863,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4371 u26 26) u90 90),Z7667,(R u79 Z555 79)⟩,⟨Z1493,Z5372,Z1493,Z1493⟩,⟨Z2351,(R Z6431 u44 44),Z2351,Z2351⟩,⟨Z3220,(R (R Z6987 u44 44) u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z737 15),Z4798,(R Z7789 u44 44),(R u15 Z737 15)⟩,⟨(R u102 Z1756 102),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6631,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3397,Z7114,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R (R Z7252 u44 44) u82 82),(R u65 Z115 65)⟩,⟨(R u24 Z1077 24),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,Z6008,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6785,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3878,Z7449,(R u24 Z372 24)⟩,⟨Z1351,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1351,Z1351⟩,⟨Z2185,(R Z6184 u82 82),Z2185,Z2185⟩,⟨(R u116 Z3112 116),(R Z6893 u70 70),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4416 u26 26) u90 90),Z7690,(R u15 Z634 15)⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨(R u102 Z2383 102),Z6492,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),(R (R Z7011 u44 44) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4856 u120 120),Z7822,(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z5683 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2682 116),Z6672,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3458,Z7138,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R Z7274 u82 82),Z173⟩,⟨Z1095,(R (R Z5104 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2109,(R Z6051 u70 70),Z2109,Z2109⟩,⟨(R Z2990 u26 26),Z6821,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4060 u76 76),Z7590,(R u65 Z434 65)⟩,⟨Z1400,Z5297,Z1400,Z1400⟩,⟨Z2237,(R Z6219 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3164 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R Z4726 u120 120),(R Z7726 u44 44),Z682⟩,⟨(R Z1552 u90 90),(R (R Z5530 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2477 u44 44),Z6548,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7032 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5749 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6719 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R Z7163 u44 44),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7200 u82 82),(R u65 Z25 65)⟩,⟨(R u24 Z971 24),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 (R Z1972 u70 70) 102),Z5856,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨Z2788,Z6741,Z2788,Z2788⟩⟩,⟨⟨Z249,Z3773,Z7353,Z249⟩,⟨(R u24 Z1196 24),Z5173,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2144,(R Z6099 u70 70),Z2144,Z2144⟩,⟨(R u63 Z3036 63),Z6844,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4271,Z7653,(R (R Z508 u76 76) u90 90)⟩,⟨Z1468,(R Z5348 u112 112),Z1468,Z1468⟩,⟨Z2331,Z6323,Z2331,Z2331⟩,⟨Z3208,(R Z6972 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z720,Z4777,Z7768,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6603,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7237 u82 82),(R u1 Z44 1)⟩,⟨(R Z1046 u23 23),(R Z5029 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2015,Z5971,Z2015,Z2015⟩,⟨(R u24 Z2874 24),(R Z6760 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3849,Z7387,(R u87 (R u79 Z340 79) 87)⟩,⟨Z1274,Z5200,Z1274,Z1274⟩,⟨Z2172,Z6147,Z2172,Z2172⟩,⟨(R (R Z3095 u44 44) u52 52),Z6868,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z568,(R (R Z4380 u26 26) u90 90),Z7672,Z568⟩,⟨(R Z1497 u95 95),Z5401,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨Z3224,(R (R Z6996 u44 44) u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4819 u26 26) u90 90),Z7799,(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),(R Z5604 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),Z6639,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7119,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R (R Z7260 u44 44) u82 82),(R u65 Z126 65)⟩,⟨Z1081,(R (R Z5059 u26 26) u90 90),Z1081,Z1081⟩,⟨(R u36 Z2049 36),Z6015,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2955 113),Z6789,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3883,(R Z7456 u44 44),(R (R Z400 u70 70) u88 88)⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨Z2189,(R Z6195 u82 82),Z2189,Z2189⟩,⟨(R u116 Z3117 116),(R Z6899 u70 70),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4458 u120 120),(R Z7700 u44 44),(R u79 Z648 79)⟩,⟨Z1534,(R (R Z5514 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u102 Z2394 102),Z6512,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),(R Z7016 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4880 u120 120),Z7828,(R u15 Z764 15)⟩,⟨Z1817,(R Z5704 u112 112),Z1817,Z1817⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z6684 u44 44),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3742,(R Z7279 u82 82),(R Z190 u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5110 u26 26) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2115,(R Z6063 u70 70),Z2115,Z2115⟩,⟨Z2997,Z6825,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u76 76),(R Z7623 u44 44),(R u65 Z446 65)⟩,⟨Z1404,(R Z5310 u120 120),Z1404,Z1404⟩,⟨Z2271,(R Z6232 u82 82),Z2271,Z2271⟩,⟨Z3177,(R Z6921 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z691,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7737,Z691⟩,⟨Z1606,(R (R Z5536 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6556,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z7040 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4934 u76 76) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1899 102),(R Z5820 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),(R Z6723 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,Z7169,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R Z7182 u82 82),(R u1 Z8 1)⟩,⟨Z917,(R Z4945 u76 76),Z917,Z917⟩,⟨(R u102 Z1951 102),(R (R Z5832 u112 112) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2750,(R Z6729 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R (R Z7286 u44 44) u82 82),(R u1 Z195 1)⟩,⟨(R u87 Z1168 87),(R Z5123 u112 112),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2125,(R Z6075 u70 70),Z2125,Z2125⟩,⟨Z3012,Z6831,Z3012,Z3012⟩⟩,⟨⟨Z455,(R (R Z4136 u26 26) u90 90),Z7641,Z455⟩,⟨(R Z1418 u26 26),(R (R Z5333 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6267,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3189,(R Z6928 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z696,(R (R Z4748 u76 76) u120 120),(R Z7749 u44 44),Z696⟩,⟨Z1629,(R (R Z5541 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R Z7046 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7221 u82 82),(R u65 Z32 65)⟩,⟨Z978,(R (R (R Z4978 u26 26) u76 76) u90 90),Z978,Z978⟩,⟨Z1977,(R Z5865 u112 112),Z1977,Z1977⟩,⟨(R u102 Z2799 102),Z6747,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3816,Z7360,(R Z270 u38 38)⟩,⟨(R u24 Z1201 24),(R Z5183 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2155,Z6112,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6852,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4292,Z7659,(R u15 Z513 15)⟩,⟨Z1478,Z5362,Z1478,Z1478⟩,⟨Z2342,Z6344,Z2342,Z2342⟩,⟨Z3213,(R (R Z6977 u44 44) u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z727 15),Z4786,Z7778,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5576 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6612 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3652,(R (R Z7243 u44 44) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1057,(R Z5035 u76 76),Z1057,Z1057⟩,⟨Z2028,Z5992,Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z6769,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3862,Z7424,Z353⟩,⟨(R Z1286 u90 90),Z5207,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2177,Z6156,Z2177,Z2177⟩,⟨Z3101,(R Z6876 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4400 u26 26) u90 90),(R Z7678 u44 44),(R Z588 u44 44)⟩,⟨Z1504,(R Z5409 u120 120),Z1504,Z1504⟩,⟨(R Z2369 u38 38),Z6464,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3229,(R Z7003 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4824 u26 26) u90 90),(R Z7808 u44 44),(R u79 Z750 79)⟩,⟨Z1782,(R Z5640 u120 120),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6655 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3434,Z7124,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3697,(R Z7266 u82 82),Z139⟩,⟨(R u24 Z1088 24),Z5077,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨Z2971,Z6810,Z2971,Z2971⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z3995 u26 26) u90 90),(R Z7481 u44 44),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1388 u95 95),Z5267,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2217,(R Z6204 u82 82),Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R (R Z6906 u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4634 u112 112),(R Z7713 u44 44),(R u79 Z660 79)⟩,⟨Z1542,(R (R Z5520 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7022 u44 44) u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4898 u112 112) u120 120),Z7839,(R u79 Z786 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5735 u120 120),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u49 Z2701 49),Z6699,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,Z7152,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3561,(R Z7187 u82 82),(R u1 Z18 1)⟩,⟨(R u87 Z948 87),(R (R Z4949 u76 76) u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u102 Z1956 102),(R Z5839 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2768,Z6733,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3761,Z7335,(R u1 Z213 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5141,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2133,(R (R Z6081 u44 44) u70 70),Z2133,Z2133⟩,⟨(R Z3016 u90 90),Z6835,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z472,(R (R Z4199 u26 26) u90 90),Z7645,Z472⟩,⟨Z1438,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1438,Z1438⟩,⟨Z2312,Z6280,Z2312,Z2312⟩,⟨Z3195,(R Z6935 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z707,Z4757,(R Z7754 u44 44),Z707⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R (R Z5562 u26 26) u90 90) u112 112),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2528 113),(R Z6584 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7051 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7229 u82 82),(R u1 Z37 1)⟩,⟨(R u24 Z987 24),(R Z4991 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2001,(R Z5871 u112 112),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6753 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3828,Z7373,Z300⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R Z5187 u112 112) u120 120),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2165,Z6131,Z2165,Z2165⟩,⟨(R u127 Z3062 127),(R Z6858 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4302 u120 120),Z7663,(R u15 Z531 15)⟩,⟨Z1490,(R Z5369 u112 112),Z1490,Z1490⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3217,(R Z6982 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),Z4793,Z7783,(R u15 Z732 15)⟩,⟨(R u36 Z1727 36),(R (R Z5580 u26 26) u90 90),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2550 49),Z6624,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z7111,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3660,(R Z7248 u82 82),(R u1 Z101 1)⟩,⟨(R u87 Z1065 87),(R Z5046 u76 76),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u36 Z2036 36),Z6003,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),Z6778,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,Z3873,Z7437,Z366⟩,⟨Z1344,(R (R Z5228 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2181,Z6168,Z2181,Z2181⟩,⟨Z3109,(R (R Z6884 u70 70) u82 82),Z3109,Z3109⟩⟩,⟨⟨Z618,(R (R (R Z4410 u26 26) u90 90) u120 120),Z7684,Z618⟩,⟨Z1514,(R Z5414 u112 112),Z1514,Z1514⟩,⟨(R u102 Z2379 102),(R Z6476 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3237 63),(R Z7008 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4851,(R Z7818 u44 44),(R (R u79 Z757 79) u95 95)⟩,⟨Z1808,(R Z5650 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6667,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z7132 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3706,(R Z7271 u82 82),(R u36 Z160 36)⟩,⟨(R u24 Z1092 24),Z5087,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2105,(R (R Z6036 u70 70) u82 82),Z2105,Z2105⟩,⟨(R Z2987 u26 26),Z6818,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4036 u112 112),(R Z7573 u44 44),(R u1 Z415 1)⟩,⟨(R Z1393 u95 95),(R Z5288 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2224,(R Z6212 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3154 127),(R (R Z6910 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,(R Z4660 u112 112),(R Z7718 u44 44),Z677⟩,⟨(R Z1549 u90 90),(R (R Z5527 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6543,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7027 u44 44) u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R Z5744 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2712 49),(R Z6713 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3500,(R Z7158 u44 44),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7194 u82 82),(R u65 Z22 65)⟩,⟨(R u87 Z961 87),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u102 Z1964 102),(R Z5849 u112 112),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2778 u38 38),Z6738,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,Z7342,(R u65 Z238 65)⟩,⟨(R u24 Z1193 24),Z5167,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2141,(R Z6088 u70 70),Z2141,Z2141⟩,⟨(R u63 Z3023 63),Z6841,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z503,(R (R Z4260 u26 26) u90 90),Z7650,Z503⟩,⟨(R (R Z1446 u76 76) u90 90),Z5344,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2327,Z6304,Z2327,Z2327⟩,⟨Z3199,(R Z6964 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z716,Z4772,(R Z7761 u44 44),Z716⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z5566 u26 26) u90 90),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u113 Z2532 113),Z6596,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7058,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7233 u44 44) u82 82),(R u1 Z41 1)⟩,⟨(R u116 Z1016 116),(R Z5007 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2006,Z5960,Z2006,Z2006⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6757 u82 82),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,Z7382,(R u79 Z331 79)⟩,⟨Z1248,Z5192,Z1248,Z1248⟩,⟨Z2169,Z6140,Z2169,Z2169⟩,⟨Z3084,(R Z6864 u44 44),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4372 u26 26) u90 90),(R Z7668 u44 44),(R u79 Z556 79)⟩,⟨(R Z1494 u95 95),(R Z5393 u112 112),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2352,(R Z6432 u44 44),Z2352,Z2352⟩,⟨Z3221,(R Z6990 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4813 u26 26) u90 90),(R Z7790 u44 44),(R u15 Z739 15)⟩,⟨(R u102 Z1757 102),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6632,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3403,Z7116,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7255 u82 82),(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),(R (R Z5052 u76 76) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2040,(R Z6009 u44 44),Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z6786,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z375,Z3879,Z7451,Z375⟩,⟨Z1364,(R (R Z5233 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2186,(R Z6188 u82 82),Z2186,Z2186⟩,⟨Z3113,(R Z6894 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4420 u26 26) u90 90),(R Z7692 u44 44),(R u79 Z645 79)⟩,⟨Z1528,(R (R Z5509 u26 26) u90 90),Z1528,Z1528⟩,⟨Z2384,Z6495,Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R Z7012 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4857,(R Z7823 u44 44),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R Z5689 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2688 116),(R Z6675 u44 44),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3460,(R Z7140 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3733,(R Z7276 u82 82),Z179⟩,⟨Z1096,(R (R Z5107 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2110,(R Z6055 u70 70),Z2110,Z2110⟩,⟨(R Z2991 u26 26),Z6822,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7595,(R u65 Z437 65)⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨Z2238,(R Z6220 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,(R Z4733 u76 76),Z7733,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5531 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,(R Z6551 u44 44),Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z7033 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R Z5750 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6720 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,(R Z7165 u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7201 u82 82),(R u65 Z26 65)⟩,⟨Z972,(R (R (R Z4974 u26 26) u76 76) u90 90),Z972,Z972⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z5857 u112 112) u120 120),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2789 102),Z6742,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z258,Z3774,Z7354,Z258⟩,⟨(R u24 Z1197 24),(R Z5174 u112 112),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2145,(R Z6100 u70 70),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6846,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4272,Z7654,(R (R Z509 u76 76) u90 90)⟩,⟨Z1469,(R Z5349 u120 120),Z1469,Z1469⟩,⟨Z2338,Z6328,Z2338,Z2338⟩,⟨Z3209,(R Z6973 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R Z721 u70 70),(R Z4780 u112 112),(R Z7771 u44 44),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5571 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6604,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7238 u82 82),(R u1 Z45 1)⟩,⟨Z1048,(R Z5030 u76 76),Z1048,Z1048⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨(R u24 Z2875 24),(R Z6762 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R Z7388 u44 44),(R u79 Z341 79)⟩,⟨Z1280,Z5201,Z1280,Z1280⟩,⟨Z2173,Z6148,Z2173,Z2173⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6869 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z577,(R (R Z4392 u26 26) u90 90),(R Z7673 u44 44),Z577⟩,⟨(R Z1499 u95 95),Z5402,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2360,Z6455,Z2360,Z2360⟩,⟨Z3225,(R Z6997 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4820 u26 26) u90 90),Z7802,(R u79 Z744 79)⟩,⟨(R u36 Z1771 36),(R Z5605 u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,Z6640,Z2594,Z2594⟩,⟨Z3418,Z7120,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R Z7261 u82 82),(R u65 Z127 65)⟩,⟨Z1082,Z5062,Z1082,Z1082⟩,⟨Z2050,Z6016,Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z6791,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3885,Z7457,(R Z401 u70 70)⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨Z2203,(R Z6196 u82 82),Z2203,Z2203⟩,⟨Z3120,(R Z6900 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z656 79),(R Z4500 u112 112),Z7704,(R u79 Z656 79)⟩,⟨Z1535,(R (R Z5515 u26 26) u90 90),Z1535,Z1535⟩,⟨(R Z2397 u112 112),(R Z6516 u44 44),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z7017 u44 44) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4885 u112 112),Z7829,(R u15 Z765 15)⟩,⟨(R u36 Z1819 36),(R Z5728 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6687 u44 44),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3467,(R Z7147 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3745,(R Z7281 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z5111 u26 26) u90 90) u112 112),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2116,(R Z6064 u70 70),Z2116,Z2116⟩,⟨Z3002,Z6827,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4106 u76 76) u112 112),Z7633,(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5327 u26 26) u90 90),Z1411,Z1411⟩,⟨(R (R Z2289 u100 100) u112 112),Z6244,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3182,(R Z6922 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z692,(R Z4738 u76 76),Z7739,Z692⟩,⟨(R u24 Z1617 24),(R (R Z5537 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2511 49),Z6563,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7041 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z886 u26 26),(R (R (R Z4938 u26 26) u76 76) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1901 102),(R Z5824 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R Z6724 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7172,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36589 ok36589)
