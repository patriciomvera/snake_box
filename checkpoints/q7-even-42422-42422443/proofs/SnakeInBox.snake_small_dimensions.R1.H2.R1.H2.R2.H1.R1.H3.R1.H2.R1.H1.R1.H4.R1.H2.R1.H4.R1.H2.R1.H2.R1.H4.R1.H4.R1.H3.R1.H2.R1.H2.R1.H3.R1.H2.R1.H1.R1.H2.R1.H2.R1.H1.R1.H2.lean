import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s19848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663873040) (lf 57349) (lf 57349)) (node (lf 15906349197) (lf 860290894866645042) (lf 15906349197) (lf 15906349197)) (node (lf 16711885015) (lf 7231952432688632627242) (lf 16711885015) (lf 16711885015)) (lf 8658067569)) (node (node (lf 5033517067) (lf 1080963973643681816) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 129749620686943) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547845) (lf 129749620686896) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 1946361877) (lf 8855256906177794457646) (lf 1946361877) (lf 1946361877)) (node (lf 516151) (lf 7231871351402665394188) (lf 516151) (lf 516151)) (node (lf 62129722695761) (lf 882808888037507132) (lf 62129722695761) (lf 62129722695761)) (lf 3342697)) (node (node (lf 778273) (lf 891817738707189768) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 7453313349478921994260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905775554777) (lf 1116982328255512604))) (node (node (node (lf 1335443) (lf 1080956279210246160) (lf 1335443) (lf 1335443)) (node (lf 855780147877691534) (lf 105015977574460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353243) (lf 97863514603568) (lf 16980353243) (lf 16980353243)) (lf 3219847)) (node (node (lf 1206980094371930116) (lf 1080956280015552540) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136281) (lf 666607518621007880) (lf 66524279136281) (lf 66524279136281)) (node (lf 1621357445551800420) (lf 882803390479368242) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178821)) (node (node (lf 14429642899) (lf 131953073193006) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151800) (lf 9002812825677532119052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7718199347) (lf 1062957271447371844) (lf 7718199347) (lf 7718199347)) (lf 3539321)) (node (node (lf 2214830105) (lf 909832137485139980) (lf 2214830105) (lf 2214830105)) (node (lf 129757137633420) (lf 882786897804951572) (lf 129757137633420) (lf 129757137633420)) (lf 8255135803) (lf 13087719478))) (node (node (node (lf 10000375941) (lf 8855274904083629555728) (lf 10000375941) (lf 10000375941)) (node (lf 11289920815357227327506) (lf 1098986074036666436) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 843877) (lf 972880879511109680) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 13892706443) (lf 136349911810076) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665770) (lf 9002812823478508863496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846250187) (lf 1062947375842918450) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 10537361555) (lf 9150566947541339553850) (lf 10537361555) (lf 10537361555)) (node (lf 1876165) (lf 9003074034455920082956) (lf 1876165) (lf 1876165)) (node (lf 1135043461982863588) (lf 1099008059235991632) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 734172510832263184)) (node (node (lf 1368103) (lf 860285396503117862) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 828753594659766310) (lf 62127843434513) (lf 62127843434513)) (lf 114852675792889672658288700) (lf 13087801408))) (node (node (node (lf 1122313) (lf 10469212184) (lf 1122313) (lf 1122313)) (node (lf 466965) (lf 118760074313808) (lf 466965) (lf 466965)) (node (lf 1925283) (lf 111056043720752) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 88520417976457) (lf 963875884648546368) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094124061) (lf 1062924286098735112) (lf 4094124061) (lf 4094124061)) (node (lf 1941733) (lf 7969903268128231079992) (lf 1941733) (lf 1941733)) (lf 3359067)) (node (node (lf 85837127663781805736280084) (lf 119861129461846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118760544960648) (lf 81370840170516) (lf 118760544960648) (lf 118760544960648)) (lf 16577781975) (lf 1597464)) (node (node (lf 11342758024) (lf 105015708942384) (lf 11342758024) (lf 11342758024)) (node (lf 1761367) (lf 7305793449980110340134) (lf 1761367) (lf 1761367)) (lf 1007735) (lf 16643981379)))) (node (node (node (node (lf 155659) (lf 756690508969115664) (lf 155659) (lf 155659)) (node (lf 15839232140) (lf 909832140035276850) (lf 15839232140) (lf 15839232140)) (node (lf 51133398278219) (lf 882798990822244394) (lf 51133398278219) (lf 51133398278219)) (lf 8657969217)) (node (node (lf 13624254603) (lf 12885426200) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 6567671468958578475016) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 828760193340211250) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 10470203538) (lf 102266258800686) (lf 10470203538) (lf 10470203538)) (node (lf 1564855) (lf 846753699786522636) (lf 1564855) (lf 1564855)) (node (lf 62129454063665) (lf 7969903270327254335548) (lf 62129454063665) (lf 62129454063665)) (lf 3342701)) (node (node (lf 86441664369572614215221262) (lf 972882532000006152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906611403) (lf 9002839851673342902292) (lf 15906611403) (lf 15906611403)) (lf 141303956283577) (lf 113262785265742))) (node (node (node (lf 872488965) (lf 7084333429808762830864) (lf 872488965) (lf 872488965)) (node (lf 35737416622097) (lf 909834889686761540) (lf 35737416622097) (lf 35737416622097)) (node (lf 16980353181) (lf 882806686598234160) (lf 16980353181) (lf 16980353181)) (lf 3211529)) (node (node (lf 1187981) (lf 95667980976156) (lf 1187981) (lf 1187981)) (node (lf 66524816023577) (lf 828737101985349640) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925227) (lf 8707755013380910923826) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 963870385950048390) (lf 9150666020136072118318) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 8707691942095406694412) (lf 581699) (lf 581699)) (node (lf 16443662515) (lf 1062957271447568452) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 4362346521) (lf 105012756545548) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 8707754996888236507156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980598971) (lf 1135007172595253302))) (node (node (node (lf 2617319431) (lf 8855301925681393827856) (lf 2617319431) (lf 2617319431)) (node (lf 133603213598867) (lf 108858027147334) (lf 133603213598867) (lf 133603213598867)) (node (lf 13060808272824844976194) (lf 1098981670956531760) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3440925)) (node (node (lf 7600842263877932630150) (lf 11678318638) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648923) (lf 8707691939896383438856) (lf 103916399648923) (lf 103916399648923)) (node (lf 68727060930667) (lf 846777890384609336) (lf 68727060930667) (lf 68727060930667)) (lf 3244369)) (node (node (lf 12550627475) (lf 138551351017536) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 6936741465019331723284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554908754148) (lf 9003074076237361938520) (lf 138554908754148) (lf 138554908754148)) (lf 10939924496)) (node (node (lf 100617059377319) (lf 1098983323579875366) (lf 100617059377319) (lf 100617059377319)) (node (lf 184725470322704) (lf 91266444820518) (lf 184725470322704) (lf 184725470322704)) (lf 139105067245757) (lf 1135012670153392192))) (node (node (node (lf 1188963496839159812) (lf 113260972589080) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 958525) (lf 12818645072) (lf 958525) (lf 958525)) (node (lf 1876069) (lf 1098989367538040880) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 1204243) (lf 13825802318) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 666609713886167052) (lf 8389140541) (lf 8389140541)) (node (lf 7584210991) (lf 972878680488017976) (lf 7584210991) (lf 7584210991)) (lf 3277149)) (node (node (lf 121508719730843) (lf 131956025983066) (lf 121508719730843) (lf 121508719730843)) (node (lf 14497120392) (lf 6936777493816350752788) (lf 14497120392) (lf 14497120392)) (lf 66528440393833) (lf 131952334995480)) (node (node (lf 58827831894059) (lf 108864469516336) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215052822) (lf 9002893904764476096550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105595) (lf 981902379597906006)))) (node (node (node (node (lf 1204357) (lf 8855139796094808195088) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 105015306682418) (lf 61026184060967) (lf 61026184060967)) (node (lf 1126020867820241050) (lf 9002983978956046925866) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249050817)) (node (node (lf 13624500363) (lf 16107044888) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 6567707497755597504520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 9002839868166017318962) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 1237015) (lf 105564793733166) (lf 1237015) (lf 1237015)) (node (lf 70922862534705) (lf 76972793659404) (lf 70922862534705) (lf 70922862534705)) (node (lf 140753663541484) (lf 1062952873400860732) (lf 140753663541484) (lf 140753663541484)) (lf 3482023)) (node (node (lf 1564833) (lf 1098953083654496264) (lf 1564833) (lf 1564833)) (node (lf 14832672909) (lf 846758099175309332) (lf 14832672909) (lf 14832672909)) (lf 9445854497302812229816) (lf 136352529449080))) (node (node (node (lf 1409392645) (lf 9150368766067990708240) (lf 1409392645) (lf 1409392645)) (node (lf 1369129474381430800) (lf 945863680263340100) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 778319) (lf 945857082320945200) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 5301739535) (lf 8855274910680699322396) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184553) (lf 1098953083654111240) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315742763) (lf 945853783786258482) (lf 7315742763) (lf 7315742763)) (lf 3227975)) (node (node (lf 84628054252196339615170568) (lf 9150449851752004452406) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 7453367388276404027404) (lf 1630403) (lf 1630403)) (node (lf 16846315699) (lf 9002983994349209714758) (lf 16846315699) (lf 16846315699)) (lf 3359103)) (node (node (lf 1319069) (lf 882810540257738772) (lf 1319069) (lf 1319069)) (node (lf 113813078204559) (lf 9002920916466635718676) (lf 113813078204559) (lf 113813078204559)) (lf 16846250171) (lf 12483584058))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376418857106) (lf 1098987168514957382) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876163) (lf 107759119401008) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 44533509398543) (lf 864791195288076342) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224227824150620029098) (lf 846751503716155400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1639378441600868458) (lf 7969876246530466807864) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162451)) (node (node (lf 14698373275) (lf 9298239982621621616704) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 828743699055116308) (lf 15503909063) (lf 15503909063)) (lf 7986798647) (lf 1134996725959720976)) (node (node (lf 127005875314855) (lf 882810541734133802) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 7231925408891845099558) (lf 133605361377491) (lf 133605361377491)) (lf 139104664395965) (lf 1135020368882270286))) (node (node (node (lf 11342520453) (lf 837765192095219736) (lf 11342520453) (lf 11342520453)) (node (lf 1499191) (lf 134153237332048) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 6979977264) (lf 7852630117) (lf 7852630117)) (lf 3326251)) (node (node (lf 12013707411) (lf 16107503728) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 7231790286609372577804) (lf 12685107357) (lf 12685107357)) (node (lf 16040943823) (lf 972878681561825336) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 121508719730837) (lf 138555109113976) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694914) (lf 801722102901522452) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 66528305946681) (lf 138551552344088)) (node (node (lf 11745452171) (lf 118760074313776) (lf 11745452171) (lf 11745452171)) (node (lf 1108004270019068054) (lf 801734195516145706) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2056439) (lf 1117024659922944112)))) (node (node (node (node (lf 1204359) (lf 819747500822282256) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 105015709335608) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 891810587452260400) (lf 68725718605853) (lf 68725718605853)) (lf 2105537)) (node (node (lf 15944059559941) (lf 1117024657037197336) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825655833) (lf 7305577260705321746440) (lf 3825655833) (lf 3825655833)) (node (lf 15503777959) (lf 8707709977384637136946) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 5838675991) (lf 113261375242286) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268019740704) (lf 801717704855011340) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17181843692) (lf 1062952873401057340) (lf 17181843692) (lf 17181843692)) (lf 3375481)) (node (node (lf 1237135) (lf 860285394758287372) (lf 1237135) (lf 1237135)) (node (lf 120959836651660) (lf 9002857866071852417044) (lf 120959836651660) (lf 120959836651660)) (lf 2056315) (lf 878304194132918326))) (node (node (node (lf 565253) (lf 8855256889685120040976) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 107764958167108) (lf 1466419) (lf 1466419)) (node (lf 14765719712) (lf 1062950674377408560) (lf 14765719712) (lf 14765719712)) (lf 3490065)) (node (node (lf 9731956871) (lf 9298023790048298139676) (lf 9731956871) (lf 9731956871)) (node (lf 136351858475176) (lf 7748434226463977652232) (lf 136351858475176) (lf 136351858475176)) (node (lf 15906726091) (lf 1062947375842721842) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 1946378259) (lf 105565599039546) (lf 1946378259) (lf 1946378259)) (node (lf 178127595151426) (lf 9002893890470824935436) (lf 178127595151426) (lf 178127595151426)) (node (lf 8389566579) (lf 118754235842640) (lf 8389566579) (lf 8389566579)) (lf 3506559)) (node (node (lf 1368227) (lf 972882532805312532) (lf 1368227) (lf 1368227)) (node (lf 113813011087502) (lf 9002983966861419020308) (lf 113813011087502) (lf 113813011087502)) (lf 68727732084845) (lf 1116994973108994106))) (node (node (node (lf 13355835527) (lf 9150666003643397701648) (lf 13355835527) (lf 13355835527)) (node (lf 4094058517) (lf 111063493050442) (lf 4094058517) (lf 4094058517)) (node (lf 1892547) (lf 972886377069330480) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 44533509398537) (lf 12483625018) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548349) (lf 972852292208951304) (lf 1548349) (lf 1548349)) (node (lf 1941739) (lf 891813886658396216) (lf 1941739) (lf 1941739)) (lf 3359063)) (node (node (lf 51129237020685) (lf 136353267253326) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277897) (lf 909808493555744788) (lf 13356277897) (lf 13356277897)) (lf 16712130791) (lf 102265520603160)) (node (node (lf 8486322021408760414342) (lf 972882534281707562) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1089990970954113218) (lf 828753596270444582) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9445872510601273245884) (lf 14631329882))) (node (node (node (lf 1006739467) (lf 1116988373152940056) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 1062968272133914712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 958565) (lf 118754235842608) (lf 958565) (lf 958565)) (lf 3244337)) (node (node (lf 14161436819) (lf 1117024660258488432) (lf 14161436819) (lf 14161436819)) (node (lf 16980091037) (lf 7969660049559096819724) (lf 16980091037) (lf 16980091037)) (node (lf 16040714415) (lf 9003074058645175894072) (lf 16040714415) (lf 16040714415)) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 860280996443275272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14698537163) (lf 9002812830075578630164) (lf 14698537163) (lf 14698537163)) (lf 113643749955258445950812216) (lf 927831143905607708)) (node (node (lf 8633913991695749628042) (lf 129749620613168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 93465468076074) (lf 66526426882073) (lf 66526426882073)) (lf 2023615) (lf 783705503086870544))))) (node (node (node (node (node (lf 90117) (lf 1080943082922508304) (lf 90117) (lf 90117)) (node (lf 12617859212) (lf 882810542271004722) (lf 12617859212) (lf 12617859212)) (node (lf 16711885015) (lf 7969822195638356869162) (lf 16711885015) (lf 16711885015)) (lf 8658067521)) (node (node (lf 9597722763) (lf 1116992771199516696) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 134148204068959) (lf 135802102669491) (lf 135802102669491)) (node (lf 134156258156740) (lf 134148204068912) (lf 134156258156740) (lf 134156258156740)) (lf 3424567)) (node (node (lf 10182728842672787832836) (lf 9150404811357684154414) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516143) (lf 7231889365801174908940) (lf 516143) (lf 516143)) (node (lf 62129722695729) (lf 8707746011679214305340) (lf 62129722695729) (lf 62129722695729)) (lf 3178861)) (node (node (lf 221207) (lf 909832137216704520) (lf 221207) (lf 221207)) (node (lf 14832722117) (lf 828743700665794580) (lf 14832722117) (lf 14832722117)) (lf 136905775554745) (lf 1134996726765027356))) (node (node (node (lf 1597587) (lf 1116985076229275664) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 972882535489667132) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853149) (lf 1062947375842476080) (lf 14832853149) (lf 14832853149)) (lf 3252619)) (node (node (lf 10537246859) (lf 1134999475544096796) (lf 10537246859) (lf 10537246859)) (node (lf 4362543129) (lf 8707529810309797806088) (lf 4362543129) (lf 4362543129)) (node (lf 1621361843598311524) (lf 8707746006181656166450) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195205)) (node (node (lf 12282159239) (lf 136351119769646) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151776) (lf 7231952416195958210572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577896691) (lf 1098986069003206724) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 2214830097) (lf 105012756348940) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 8707745989688981749780) (lf 1695823) (lf 1695823)) (lf 16980599027) (lf 963877534855512118))) (node (node (node (lf 13221601413) (lf 9150422809263519252496) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1098986069003329604) (lf 102816619585683) (lf 102816619585683)) (node (lf 876645) (lf 990895278289027120) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 11745222791) (lf 138548935098396) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 828737103596027912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846250155) (lf 1098976173398753330) (lf 16846250155) (lf 16846250155)) (lf 3490127)) (node (node (lf 10537361547) (lf 8855365002464456196160) (lf 10537361547) (lf 10537361547)) (node (lf 1613957) (lf 6936723450620822208532) (lf 1613957) (lf 1613957)) (node (lf 1135043461982863588) (lf 9003074072938827055186) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 837759150552727568)) (node (node (lf 56628003266567) (lf 860290894061338662) (lf 56628003266567) (lf 56628003266567)) (node (lf 184725470322766) (lf 882796790993518630) (lf 184725470322766) (lf 184725470322766)) (lf 114852675792889672121417788) (lf 981890282822516800))) (node (node (node (lf 13745036271621) (lf 1080949679992307736) (lf 13745036271621) (lf 13745036271621)) (node (lf 958521) (lf 118753631862864) (lf 958521) (lf 958521)) (node (lf 1990851) (lf 972888576092618800) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 79724123619464) (lf 1080969474960392256) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107771) (lf 1098953083654569992) (lf 8389107771) (lf 8389107771)) (node (lf 2072813) (lf 8707773031077955321912) (lf 2072813) (lf 2072813)) (lf 3391835)) (node (node (lf 85837127663781805736280076) (lf 131955757547606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13289160840) (lf 1062930883168043028) (lf 13289160840) (lf 13289160840)) (lf 16577781943) (lf 117658683621400)) (node (node (lf 101166412513416) (lf 105015977410608) (lf 101166412513416) (lf 101166412513416)) (node (lf 48934106587207) (lf 882796791798988838) (lf 48934106587207) (lf 48934106587207)) (lf 1007711) (lf 16644595832)))) (node (node (node (node (lf 9518817189505810874372) (lf 6420169578360718196752) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1433647) (lf 105015306485810) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 882798992432857130) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050873)) (node (node (lf 11476787339) (lf 1080969471201902616) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 6789032397843495747592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274535) (lf 7969822200036403380274) (lf 7047274535) (lf 7047274535)) (lf 3440955)) (node (node (lf 10000416900) (lf 8855274920576303972398) (lf 10000416900) (lf 10000416900)) (node (lf 1564847) (lf 882782497342357516) (lf 1564847) (lf 1564847)) (node (lf 111225898279995991998988336) (lf 909830485801779260) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3285391)) (node (node (lf 1319067) (lf 105012488110088) (lf 1319067) (lf 1319067)) (node (lf 14832722061) (lf 7231970434992514236436) (lf 14832722061) (lf 14832722061)) (lf 136905641107641) (lf 1376419))) (node (node (node (lf 1409359877) (lf 95667175669776) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446959) (lf 909834883244310596) (lf 62126769446959) (lf 62126769446959)) (node (lf 16980353181) (lf 891813885987192880) (lf 16980353181) (lf 16980353181)) (lf 3293449)) (node (node (lf 1286285) (lf 8855220867485170778140) (lf 1286285) (lf 1286285)) (node (lf 106115288719529) (lf 882780298319101960) (lf 106115288719529) (lf 106115288719529)) (node (lf 7449976939) (lf 9002902918560800620594) (lf 7449976939) (lf 7449976939)) (lf 3342661)) (node (node (lf 48929945329673) (lf 9298239972726016966702) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 9002839847275296391180) (lf 614467) (lf 614467)) (node (lf 16577880275) (lf 1098986069003403332) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 4362346513) (lf 1098955282677751820) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 9002902902068126203924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315739) (lf 1135014320695902262))) (node (node (node (lf 4764803079) (lf 9150449830861283524624) (lf 4764803079) (lf 4764803079)) (node (lf 837769598262853778) (lf 972886383981690950) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892581) (lf 891820483057057840) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 1187857) (lf 963865989043896366) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 7231970428395444469768) (lf 138001394393267) (lf 138001394393267)) (node (lf 68727060930661) (lf 9002857885863061717048) (lf 68727060930661) (lf 68727060930661)) (lf 3260753)) (node (node (lf 14698111123) (lf 8043744292016778559552) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 7231889370199221420052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138555110105316) (lf 1099008059235991656) (lf 138555110105316) (lf 138555110105316)) (lf 13087408144)) (node (node (lf 96218610196615) (lf 105014769352746) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 1062940778772693030) (lf 1728595) (lf 1728595)) (lf 141304224719037) (lf 13825761358))) (node (node (node (lf 9731907719) (lf 1376280) (lf 9731907719) (lf 9731907719)) (node (lf 7852236821) (lf 6980100176) (lf 7852236821) (lf 7852236821)) (node (lf 7315726437) (lf 115454224498736) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 5570453523) (lf 1080977171541786702) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311901) (lf 6567707499954620760076) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449731119) (lf 101162049732664) (lf 7449731119) (lf 7449731119)) (lf 3342685)) (node (node (lf 103914654638229) (lf 136354072559706) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 7231925398996240449556) (lf 1663051) (lf 1663051)) (lf 66528440295513) (lf 136350381572120)) (node (node (lf 1342130966160039946) (lf 111063492804656) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119311441748167) (lf 972868784883367974) (lf 119311441748167) (lf 119311441748167)) (lf 2105591) (lf 1080981569252753494)))) (node (node (node (node (lf 1335429) (lf 9150287701274697891856) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 1062954527366152242) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1126020867820175514) (lf 828760191729549360) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105593)) (node (node (lf 7453250302387237781643) (lf 16643981336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 6789068426640514777096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911047) (lf 7231970451485188653106) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 1677910035) (lf 7896071250339426730030) (lf 1677910035) (lf 1677910035)) (node (lf 96716463925156082222497824) (lf 1062926485121531916) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175186156) (lf 1098981670956695612) (lf 16175186156) (lf 16175186156)) (lf 3539313)) (node (node (lf 1269911) (lf 860278797688422412) (lf 1269911) (lf 1269911)) (node (lf 15906414733) (lf 7969840197942238478356) (lf 15906414733) (lf 15906414733)) (lf 1121531563521802424) (lf 138551552704636))) (node (node (node (lf 106501) (lf 9297942718657935556624) (lf 106501) (lf 106501)) (node (lf 1369155863667154990) (lf 972885278027612228) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 17248788697) (lf 972878680487821360) (lf 17248788697) (lf 17248788697)) (lf 3293453)) (node (node (lf 3154239499) (lf 9297996768450533867548) (lf 3154239499) (lf 3154239499)) (node (lf 105565532897448) (lf 7231925392399170682888) (lf 105565532897448) (lf 105565532897448)) (node (lf 7181262891) (lf 972875381953134642) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 84628054252200188107210760) (lf 131953610063926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 882782498147827724) (lf 1663171) (lf 1663171)) (node (lf 16309182643) (lf 1062958370959196230) (lf 16309182643) (lf 16309182643)) (lf 3383707)) (node (node (lf 12953329809) (lf 882786897200971796) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717199) (lf 81370840432660) (lf 131405532717199) (lf 131405532717199)) (lf 16846119099) (lf 13087752250))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 111063492853834) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 1062957271447273520) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 26939175837705) (lf 927841590071377974) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227824150620029082) (lf 8707709954294892953608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1639378441399517284) (lf 882806689014251576) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195219)) (node (node (lf 8043618171440365453450) (lf 117661569302606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14430036103) (lf 846758097833033748) (lf 14430036103) (lf 14430036103)) (lf 7986667575) (lf 89620666875928)) (node (node (lf 127005875364007) (lf 882798991828877354) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953375891) (lf 7305712385186817523750) (lf 120410953375891) (lf 120410953375891)) (lf 9445872513900345131228) (lf 14362632278))) (node (node (node (lf 11342585993) (lf 864786790262095896) (lf 11342585993) (lf 11342585993)) (node (lf 31339772698647) (lf 972892981051457618) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315693637) (lf 129749620490288) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 14161191059) (lf 16644374648) (lf 14161191059) (lf 14161191059)) (node (lf 16980091067) (lf 7305577262904345001996) (lf 16980091067) (lf 16980091067)) (node (lf 16040943791) (lf 8707836081472738623544) (lf 16040943791) (lf 16040943791)) (lf 3260771)) (node (node (lf 6936696433977169445004) (lf 8855419057754612645974) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 7969795161945964691476) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 70926621024345) (lf 819744752848519196)) (node (node (lf 15772016811) (lf 120959097602096) (lf 15772016811) (lf 15772016811)) (node (lf 1108004270018969750) (lf 828755793683021866) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2056431) (lf 1135039058432458864)))) (node (node (node (node (lf 1335431) (lf 837761899331797008) (lf 1335431) (lf 1335431)) (node (lf 131403384971431) (lf 1098983324787834936) (lf 131403384971431) (lf 131403384971431)) (node (lf 191323345494106) (lf 97861903990832) (lf 191323345494106) (lf 191323345494106)) (lf 3162371)) (node (node (lf 1206973497100812292) (lf 1135039055815114776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8120639543) (lf 7453151213295266594824) (lf 8120639543) (lf 8120639543)) (node (lf 1108016365720617126) (lf 9002857882564526833714) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506497)) (node (node (lf 3691175943) (lf 8855364992568851546158) (lf 3691175943) (lf 3691175943)) (node (lf 106115557171361) (lf 7969795157547918180364) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990771) (lf 891820483728162884) (lf 1990771) (lf 1990771)) (lf 3424633)) (node (node (lf 1564823) (lf 882810539720867852) (lf 1564823) (lf 1564823)) (node (lf 129755929673868) (lf 7305793440084505690132) (lf 129755929673868) (lf 129755929673868)) (lf 8389615731) (lf 864791194952532022))) (node (node (node (lf 9463472261) (lf 9150404794865009737744) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 107759119622212) (lf 3959873587) (lf 3959873587)) (node (lf 140752254075040) (lf 1098979471933243440) (lf 140752254075040) (lf 140752254075040)) (lf 3293461)) (node (node (lf 11745239183) (lf 113260167282716) (lf 11745239183) (lf 11745239183)) (node (lf 1116998273120780456) (lf 7969795155348894924808) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15906726059) (lf 1098976173398556722) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 3959660571) (lf 8855301948771138011194) (lf 3959660571) (lf 3959660571)) (node (lf 178125514752004) (lf 972854491232206860) (lf 178125514752004) (lf 178125514752004)) (node (lf 8389599349) (lf 1062968266563715152) (lf 8389599349) (lf 8389599349)) (lf 3539327)) (node (node (lf 1400995) (lf 1062954525352886292) (lf 1400995) (lf 1400995)) (node (lf 130855776895118) (lf 1062930883168501780) (lf 130855776895118) (lf 130855776895118)) (lf 68727329366109) (lf 1135009371618508858))) (node (node (node (lf 11208417415) (lf 9298239956233342550032) (lf 11208417415) (lf 11208417415)) (node (lf 417813) (lf 1098989367538212938) (lf 417813) (lf 417813)) (node (lf 1892515) (lf 108858631045168) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 44533509529617) (lf 1080966176425508922) (lf 44533509529617) (lf 44533509529617)) (node (lf 4362575931) (lf 74773770665992) (lf 4362575931) (lf 4362575931)) (node (lf 16980517101) (lf 7969885253729721565240) (lf 16980517101) (lf 16980517101)) (lf 3424599)) (node (node (lf 51131384569877) (lf 138552290541646) (lf 51131384569877) (lf 51131384569877)) (node (lf 14564253833) (lf 81369229557780) (lf 14564253833) (lf 14564253833)) (lf 16712130775) (lf 107214866432024)) (node (node (lf 8486322024707295297670) (lf 105014769811498) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981902380672499858) (lf 8707691956389057855526) (lf 981902380672499858) (lf 981902380672499858)) (lf 1056891) (lf 16107462768))) (node (node (node (lf 1812045835) (lf 1135002771930857496) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 1098997069152944216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 827461) (lf 1062968266563715120) (lf 827461) (lf 827461)) (lf 3162419)) (node (node (lf 7748434236364146507923) (lf 1135039058768003184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730652) (lf 666609717644263436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8855513644349823500462) (lf 7305793462074738245692) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 8117414157133615890572) (lf 105012487651336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15772278987) (lf 6936804515414115024916) (lf 15772278987) (lf 15772278987)) (lf 113643491687329514818043960) (lf 10940022812)) (node (node (lf 12684976269) (lf 134153237332016) (lf 12684976269) (lf 12684976269)) (node (lf 189124053770326) (lf 1098971775351783466) (lf 189124053770326) (lf 189124053770326)) (lf 1958079) (lf 819734300642705424))))) (node (node (node (node (node (lf 548869) (lf 1116971880478343184) (lf 548869) (lf 548869)) (node (lf 15839232170) (lf 882803389875388466) (lf 15839232170) (lf 15839232170)) (node (lf 2040025) (lf 9002857878166480322602) (lf 2040025) (lf 2040025)) (lf 8658034801)) (node (node (lf 10403029131) (lf 12482723864) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 1099008059235991647) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 1099008059235991600) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 85771907383428) (lf 9297978763947629002798) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581247) (lf 801717702841729036) (lf 1581247) (lf 1581247)) (node (lf 70926084186161) (lf 9002893916859104002108) (lf 70926084186161) (lf 70926084186161)) (lf 3195245)) (node (node (lf 778267) (lf 105012487913480) (lf 778267) (lf 778267)) (node (lf 15906463941) (lf 828743702276407316) (lf 15906463941) (lf 15906463941)) (lf 136905775325369) (lf 1135014318951071772))) (node (node (node (lf 7158066364012550996100) (lf 1134999474738790416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 891820491177246788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2072797) (lf 1098976173398310960) (lf 2072797) (lf 2072797)) (lf 3285391)) (node (node (lf 1155211) (lf 6715398554930970476572) (lf 1155211) (lf 1155211)) (node (lf 8120705081) (lf 9002677715489687502856) (lf 8120705081) (lf 8120705081)) (node (lf 1621361844068098150) (lf 9002893911361545863218) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3227973)) (node (node (lf 14429642887) (lf 138550143057966) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 828739302619283468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846332147) (lf 9002983993249698086980) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 4362346525) (lf 76972189941772) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 9002893894868871446548) (lf 44535523139655) (lf 44535523139655)) (lf 16980599019) (lf 1080963977066709046))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 909835989198389318) (lf 133603213631667) (lf 133603213631667)) (node (lf 876647) (lf 103361072824368) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 13892706439) (lf 9298239962830412316700) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 7969822176946659196936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15772246187) (lf 9003074055346641010738) (lf 15772246187) (lf 15772246187)) (lf 3178833)) (node (node (lf 12550643867) (lf 131954281152576) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 7231871355800711905300) (lf 1630279) (lf 1630279)) (node (lf 138555110105330) (lf 1062968266563846232) (lf 138555110105330) (lf 138555110105330)) (lf 864780748316999696)) (node (node (lf 1324114368627269638) (lf 909832139229970470) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 184723389923344) (lf 91264834207782) (lf 184723389923344) (lf 184723389923344)) (lf 114852675792886373586534460) (lf 1080969474624847936))) (node (node (node (lf 1188959098322862084) (lf 95668786282520) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7852204053) (lf 120959097602128) (lf 7852204053) (lf 7852204053)) (node (lf 1990819) (lf 111057654333488) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 87970662170764) (lf 1116998271979421760) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723570860061) (lf 9003074032256896827400) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 9002920936257845018680) (lf 1957999) (lf 1957999)) (lf 3490139)) (node (node (lf 103914386186389) (lf 136353804124246) (lf 103914386186389) (lf 103914386186389)) (node (lf 118760544960648) (lf 1098959680723877908) (lf 118760544960648) (lf 118760544960648)) (lf 16577650871) (lf 117660831105048)) (node (node (lf 12349415560) (lf 107764957872176) (lf 12349415560) (lf 12349415560)) (node (lf 65426781003799) (lf 882796793409601574) (lf 65426781003799) (lf 65426781003799)) (lf 974943) (lf 16912769148)))) (node (node (node (node (lf 1106053) (lf 7084252365015470014480) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 97862910869554) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357895706) (lf 8707746001783609655338) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050865)) (node (node (lf 11476885643) (lf 1116998268757737496) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 7231754255613330292744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 828760194950823986) (lf 7986798663) (lf 7986798663)) (lf 3506491)) (node (node (lf 85771907383428) (lf 9150422825756193669166) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 76971183046668) (lf 1581121) (lf 1581121)) (node (lf 111225898279995991730552880) (lf 9002920938456868274236) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375473)) (node (node (lf 1319063) (lf 1062954524547579912) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 7305757411287486660628) (lf 15906463885) (lf 15906463885)) (lf 141303956054201) (lf 117660831776854))) (node (node (node (lf 73733) (lf 7895990169053459496976) (lf 73733) (lf 73733)) (node (lf 62125695688721) (lf 107764957970500) (lf 62125695688721) (lf 62125695688721)) (node (lf 778331) (lf 909828284765110320) (lf 778331) (lf 778331)) (lf 3178765)) (node (node (lf 1171471) (lf 9150368772665060474908) (lf 1171471) (lf 1171471)) (node (lf 136902151184567) (lf 74773770403848) (lf 136902151184567) (lf 136902151184567)) (node (lf 8255283307) (lf 909824988243640370) (lf 8255283307) (lf 8255283307)) (lf 3162439)) (node (node (lf 84626873552489231146975240) (lf 9298276001523035996206) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 846753701128798220) (lf 680003) (lf 680003)) (node (lf 16577880243) (lf 9003074065242245660740) (lf 16577880243) (lf 16577880243)) (lf 3506557)) (node (node (lf 10805813393) (lf 860278798225293332) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644899552838074382) (lf 909808493958610964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846315707) (lf 864793393975787578))) (node (node (node (lf 4765048839) (lf 9298023783451228373008) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322978) (lf 108864469794886) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925349) (lf 909834881834975280) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 26939175854093) (lf 1080959579355742254) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393259) (lf 7453331357280361742344) (lf 138001394393259) (lf 138001394393259)) (node (lf 13429788193594314408036) (lf 7453367412465659838520) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293521)) (node (node (lf 12550627467) (lf 8855401031261475225664) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 765693305882492948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121147479) (lf 981874338628845584)) (node (node (lf 127005338443943) (lf 860285396771553322) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421186) (lf 1098969576328527910) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 139104664527069) (lf 13826023502))) (node (node (node (lf 11342520455) (lf 131952670539800) (lf 11342520455) (lf 11342520455)) (node (lf 958485) (lf 129755190755408) (lf 958485) (lf 958485)) (node (lf 7047258181) (lf 118753162035248) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 10134659219) (lf 1117005968560816206) (lf 10134659219) (lf 10134659219)) (node (lf 8389107741) (lf 6789068428839538032652) (lf 8389107741) (lf 8389107741)) (node (lf 16175194319) (lf 1062950674377605176) (lf 16175194319) (lf 16175194319)) (lf 3318163)) (node (node (lf 121506840682645) (lf 136355548954736) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 7305712375291212873748) (lf 58829979639883) (lf 58829979639883)) (lf 66528306077785) (lf 136352529055768)) (node (node (lf 1342130966965346314) (lf 12818448432) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1108004270019068102) (lf 9002983976757023670310) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105583) (lf 1135024766928781398)))) (node (node (node (node (lf 1597573) (lf 9297861653864642740240) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 846777891391242296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1126020317460381850) (lf 846774590507466800) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249018049)) (node (node (lf 1155085) (lf 16912449560) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 6936642379230459625480) (lf 1515577) (lf 1515577)) (node (lf 16040911015) (lf 846774591849726002) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 1677910023) (lf 9150449847353957941294) (lf 1677910023) (lf 1677910023)) (node (lf 96718788228421268288241696) (lf 1098955282677366796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140753663541484) (lf 8707836083671761879100) (lf 140753663541484) (lf 140753663541484)) (lf 3252619)) (node (node (lf 1269903) (lf 860280996711710732) (lf 1269903) (lf 1269903)) (node (lf 15906611341) (lf 846758100785922068) (lf 15906611341) (lf 15906611341)) (lf 1153058410315055288) (lf 11678277678))) (node (node (node (lf 4630618117) (lf 7084369458605781860368) (lf 4630618117) (lf 4630618117)) (node (lf 1369155862660497424) (lf 990899676537126980) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14832836769) (lf 990893079265738800) (lf 14832836769) (lf 14832836769)) (lf 3326221)) (node (node (lf 5301985295) (lf 105563585773596) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780456) (lf 7305712368694143107080) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040960235) (lf 990889780731052082) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 84628054252200188107194376) (lf 136351656640566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1728707) (lf 882782499758440460) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 9003074066341757288518) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255)) (node (node (lf 1319057) (lf 105013293219860) (lf 1319057) (lf 1319057)) (node (lf 131405532684431) (lf 1062930883168305172) (lf 131405532684431) (lf 131405532684431)) (lf 9298289549712696230074) (lf 981886984287633466))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (node (lf 466995) (lf 111057050402890) (lf 466995) (lf 466995)) (node (lf 1925351) (lf 1098986069003108400) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 44531361882121) (lf 1080963977402253366) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 882780299124572168) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1639378441600868452) (lf 8707746009480191049784) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3227987)) (node (node (lf 1286173) (lf 119860592590926) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 882786895388868628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 113038991888536552793096246) (lf 100066497314840)) (node (node (lf 6715398561535624495238) (lf 891817740988891178) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092909203) (lf 801731998506172454) (lf 133605092909203) (lf 133605092909203)) (lf 9445872513899808129212) (lf 14362894422))) (node (node (node (lf 756683911430455428) (lf 11677319192) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 65424767508519) (lf 990910678095855704) (lf 65424767508519) (lf 65424767508519)) (node (lf 893029) (lf 134148203872304) (lf 893029) (lf 893029)) (lf 3522863)) (node (node (lf 12013723795) (lf 16912810108) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 666609716033650700) (lf 12953559197) (lf 12953559197)) (node (lf 16040911055) (lf 9002983986652628320312) (lf 16040911055) (lf 16040911055)) (lf 3309923)) (node (node (lf 8117288054694580748428) (lf 9150566962934502342742) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 801722104512135188) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 66527500640313) (lf 837759151358033948)) (node (node (lf 12550758539) (lf 12818645040) (lf 12550758539) (lf 12550758539)) (node (lf 1108003719927611542) (lf 882798990016774186) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056383) (lf 702640708586242064)))) (node (node (node (node (lf 1597575) (lf 864783497096069136) (lf 1597575) (lf 1597575)) (node (lf 131403384971407) (lf 882810542942093372) (lf 131403384971407) (lf 131403384971407)) (node (lf 191321265094684) (lf 972875381952888880) (lf 191321265094684) (lf 191321265094684)) (lf 3187075)) (node (node (lf 1206980094371930122) (lf 864783497901375516) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953558553) (lf 7748299118475156291592) (lf 35737953558553) (lf 35737953558553)) (node (lf 13282196226605860044900) (lf 882803388868755506) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522881)) (node (node (lf 5838921751) (lf 117659421818926) (lf 5838921751) (lf 5838921751)) (node (lf 141300197728441) (lf 801717706465624076) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852679251) (lf 909834883848290372) (lf 7852679251) (lf 7852679251)) (lf 3449251)) (node (node (lf 1564815) (lf 882782499154460684) (lf 1564815) (lf 1564815)) (node (lf 129757137682572) (lf 882786896194338836) (lf 129757137682572) (lf 129757137682572)) (lf 8389615707) (lf 927848737836482614))) (node (node (node (lf 10000343173) (lf 7084387473004291375120) (lf 10000343173) (lf 10000343173)) (node (lf 3959840787) (lf 1062957277017636932) (lf 3959840787) (lf 3959840787)) (node (lf 17181671584) (lf 882808885621522480) (lf 17181671584) (lf 17181671584)) (lf 3375385)) (node (node (lf 13892722831) (lf 117658213859356) (lf 13892722831) (lf 13892722831)) (node (lf 136352328261800) (lf 801715507442368520) (lf 136352328261800) (lf 136352328261800)) (node (lf 16040943819) (lf 8117540267814424346674) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 6107144219) (lf 131953878499386) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 1098955282677628940) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104933028083) (lf 1098997064119550032) (lf 139104933028083) (lf 139104933028083)) (lf 113260637044803)) (node (node (lf 1466531) (lf 1098959680724262932) (lf 1466531) (lf 1466531)) (node (lf 130855776862350) (lf 1098959680724336660) (lf 130855776862350) (lf 130855776862350)) (lf 68726792364093) (lf 1135014320964337722))) (node (node (node (lf 13356032135) (lf 9298275985030361579536) (lf 13356032135) (lf 13356032135)) (node (lf 958515) (lf 115461539381328) (lf 958515) (lf 958515)) (node (lf 1990891) (lf 1062958370958917680) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 82209907429036952849072140) (lf 927847087629516864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35738222026781) (lf 1062924286098538504) (lf 35738222026781) (lf 35738222026781)) (node (lf 1974509) (lf 8707755016679445807160) (lf 1974509) (lf 1974509)) (lf 3178841)) (node (node (lf 51131384569869) (lf 8043744299713359953998) (lf 51131384569869) (lf 51131384569869)) (node (lf 14564237449) (lf 972858889278455828) (lf 14564237449) (lf 14564237449)) (lf 16712130743) (lf 105564055535640)) (node (node (lf 101716168335497) (lf 1062954526829281322) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089988771729391762) (lf 7231970444888118886438) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1056887) (lf 16107044931))) (node (node (node (lf 2885787659) (lf 864791188308672536) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 1098999263142862940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443613413) (lf 1098997064119550000) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 1220629) (lf 7084369475098456277038) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 8707529812508821061644) (lf 532543) (lf 532543)) (node (lf 1974385) (lf 882808886426894396) (lf 1974385) (lf 1974385)) (lf 3228009)) (node (node (lf 270363) (lf 860285394489851912) (lf 270363) (lf 270363)) (node (lf 13893197963) (lf 7231952420594004721684) (lf 13893197963) (lf 13893197963)) (lf 113643749955258445145505848) (lf 13087506460)) (node (node (lf 15906349227) (lf 134148203995184) (lf 15906349227) (lf 15906349227)) (node (lf 189121973370904) (lf 6936777505910978658346) (lf 189121973370904) (lf 189121973370904)) (lf 1153058960071049406) (lf 837748699420622864))))) (node (node (node (node (node (lf 90119) (lf 1134986279256260624) (lf 90119) (lf 90119)) (node (lf 15839084684) (lf 891817741525762098) (lf 15839084684) (lf 15839084684)) (node (lf 1794139) (lf 7453367404769078444074) (lf 1794139) (lf 1794139)) (lf 8658034753)) (node (node (lf 11476770955) (lf 1080966172666970136) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 5460866824533992112136) (lf 135802102669479) (lf 135802102669479)) (node (lf 7449944167) (lf 6936804531906789441586) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 85771907383428) (lf 7084387489496965791790) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564859) (lf 828739301008605196) (lf 1564859) (lf 1564859)) (node (lf 62129722499121) (lf 9002902924058358759484) (lf 62129722499121) (lf 62129722499121)) (lf 3244397)) (node (node (lf 778263) (lf 74773166686216) (lf 778263) (lf 778263)) (node (lf 13624713357) (lf 8707691946493453205524) (lf 13624713357) (lf 13624713357)) (lf 141303956283609) (lf 107214867333178))) (node (node (node (lf 1089541) (lf 6715398548333900709904) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 891820484734795844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810589) (lf 846777889042399280) (lf 1810589) (lf 1810589)) (lf 3293443)) (node (node (lf 10537279629) (lf 7084333436405832597532) (lf 10537279629) (lf 10537279629)) (node (lf 8120639513) (lf 801715503818473480) (lf 8120639513) (lf 8120639513)) (node (lf 1621361844068098148) (lf 891810588123512882) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3260741)) (node (node (lf 14429905047) (lf 8855401021365870575662) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 7969822179145682452492) (lf 565315) (lf 565315)) (node (lf 16443662547) (lf 990899677141106756) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 2214797329) (lf 972882532268441612) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 891794095449096212) (lf 43435743043599) (lf 43435743043599)) (lf 16980599003) (lf 1116999922186387510))) (node (node (node (lf 882786900221427845) (lf 7896071233846752313360) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 133602945163411) (lf 108864469598278) (lf 133602945163411) (lf 133602945163411)) (node (lf 942187) (lf 1062952873400696880) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 13892968591) (lf 864786797241565230) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648939) (lf 828737105206640648) (lf 103916399648939) (lf 103916399648939)) (node (lf 1941613) (lf 7231970454783723536440) (lf 1941613) (lf 1941613)) (lf 3211601)) (node (node (lf 14698127515) (lf 136352327729216) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 747678907372978196) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355885498596) (lf 1098997064119681112) (lf 136355885498596) (lf 136355885498596)) (lf 927831143100301328)) (node (node (lf 1324114369164140550) (lf 105014501376038) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1513271052884099088) (lf 972868784883105830) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139105067245805) (lf 1116998271643877440))) (node (node (node (lf 1188963496369373188) (lf 105564391079960) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 499733) (lf 120952655151184) (lf 499733) (lf 499733)) (node (lf 8929278100447367282850) (lf 1062960569982206000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 87970662154376) (lf 1135012670488936512) (lf 87970662154376) (lf 87970662154376)) (node (lf 4362575901) (lf 6124985642184786214924) (lf 4362575901) (lf 4362575901)) (node (lf 7584211023) (lf 945857082321141816) (lf 7584211023) (lf 7584211023)) (lf 3178845)) (node (node (lf 121506572230805) (lf 138552827412566) (lf 121506572230805) (lf 121506572230805)) (node (lf 14497136776) (lf 6789203541226405904404) (lf 14497136776) (lf 14497136776)) (lf 2039929) (lf 119857706909720)) (node (node (lf 1400875) (lf 107758515421232) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 8707745999584586399782) (lf 65426780905495) (lf 65426780905495)) (lf 115457138689183988937637950) (lf 16913031292)))) (node (node (node (node (lf 1138821) (lf 85771570872336) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 972882534818578482) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126020867820241098) (lf 972870983906623530) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105597)) (node (node (lf 13624369291) (lf 1080977167783411736) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 666607514862911496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986798631) (lf 8707691962986127622194) (lf 7986798631) (lf 7986798631)) (lf 3522875)) (node (node (lf 10470203524) (lf 9297996778346138517550) (lf 10470203524) (lf 10470203524)) (node (lf 35738222010417) (lf 990868890009862156) (lf 35738222010417) (lf 35738222010417)) (node (lf 140753663541484) (lf 103361072988220) (lf 140753663541484) (lf 140753663541484)) (lf 3457393)) (node (node (lf 1319055) (lf 1098983321566609416) (lf 1319055) (lf 1319055)) (node (lf 15906611397) (lf 7453331363877431509012) (lf 15906611397) (lf 15906611397)) (lf 1153058410315284696) (lf 131952670957680))) (node (node (node (lf 4630585349) (lf 8855220860888101011472) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446929) (lf 107758515519556) (lf 62126769446929) (lf 62126769446929)) (node (lf 778327) (lf 101160438923312) (lf 778327) (lf 778327)) (lf 3195149)) (node (node (lf 3154255887) (lf 9297942725255005323292) (lf 3154255887) (lf 3154255887)) (node (lf 136901614297257) (lf 1062924286098276360) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315742795) (lf 9002920932959310135346) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 84628054252200188107210772) (lf 8855301946572114755638) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 7305793435686459179020) (lf 1614019) (lf 1614019)) (node (lf 16846315731) (lf 1098987168514834502) (lf 16846315731) (lf 16846315731)) (lf 3539325)) (node (node (lf 12953329821) (lf 105013292957716) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 909808495569223700) (lf 131405532717255) (lf 131405532717255)) (lf 16846250203) (lf 927843788759089210))) (node (node (node (lf 9597689991) (lf 8855364976076177129488) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177395601554) (lf 1062958376529264710) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990885) (lf 107757508788272) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 26939175854089) (lf 1116988376374771758) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010609527555859234970) (lf 846751502105542664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1639371844329750628) (lf 882806687403638840) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342673)) (node (node (lf 14698111115) (lf 9150666030031676768320) (lf 14698111115) (lf 14698111115)) (node (lf 14430101703) (lf 801722100888240148) (lf 14430101703) (lf 14430101703)) (lf 8121147447) (lf 1080953530431176720)) (node (node (lf 100616656707719) (lf 860288695306485802) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512453668770955282) (lf 6936777503711955402790) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 139104664527037) (lf 981897979403911246))) (node (node (node (lf 9731907717) (lf 819750793317302296) (lf 9731907717) (lf 9731907717)) (node (lf 11363716799950966112276) (lf 129749620613200) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 860261) (lf 120952453726256) (lf 860261) (lf 860261)) (lf 3309867)) (node (node (lf 10403094675) (lf 14631108698) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 6936642381429482881036) (lf 12953559227) (lf 12953559227)) (node (lf 16175194287) (lf 1098979471933440056) (lf 16175194287) (lf 16175194287)) (lf 3514795)) (node (node (lf 103914386137229) (lf 138554572243056) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081278475) (lf 7453286327881157722132) (lf 50033081278475) (lf 50033081278475)) (lf 66528306077753) (lf 138549404860440)) (node (node (lf 12550791339) (lf 115461539381296) (lf 12550791339) (lf 12550791339)) (node (lf 972895731106496662) (lf 9003074048749571244070) (lf 972895731106496662) (lf 972895731106496662)) (lf 2105535) (lf 1135026963804553306)))) (node (node (node (node (lf 1138823) (lf 783718703803252752) (lf 1138823) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 882810542673657912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 882803388063301680) (lf 1810525) (lf 1810525)) (lf 2105585)) (node (node (lf 15944059559947) (lf 981902372551442456) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362543159) (lf 7231790284410349322248) (lf 4362543159) (lf 4362543159)) (node (lf 16577781959) (lf 846774593460338738) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 3691192343) (lf 9298023799943902789678) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288176160) (lf 7231925394598193938444) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 17181843694) (lf 9002983988851651575868) (lf 17181843694) (lf 17181843694)) (lf 3277175)) (node (node (lf 1564827) (lf 105012756086796) (lf 1564827) (lf 1564827)) (node (lf 129757137682628) (lf 8707709960891962720276) (lf 129757137682628) (lf 129757137682628)) (lf 1153058410180837560) (lf 13087653934))) (node (node (node (lf 172037) (lf 100065222246416) (lf 172037) (lf 172037)) (node (lf 1369155863667154960) (lf 107759119401023) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 17181671640) (lf 101162049536048) (lf 17181671640) (lf 17181671640)) (lf 3457297)) (node (node (lf 9731956875) (lf 8855301932278463594524) (lf 9731956875) (lf 9731956875)) (node (lf 136352328261814) (lf 801715505831755784) (lf 136352328261814) (lf 136352328261814)) (node (lf 16846266603) (lf 97863514849330) (lf 16846266603) (lf 16846266603)) (lf 3342663)) (node (node (lf 1269787) (lf 9150666024534118629430) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8707745985290935238668) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 9002983996548232970314) (lf 2007157) (lf 2007157)) (lf 3441023)) (node (node (lf 1581217) (lf 81370236452884) (lf 1581217) (lf 1581217)) (node (lf 130855776895174) (lf 1098959680724140052) (lf 130855776895174) (lf 130855776895174)) (lf 2072701) (lf 1080966176089964602))) (node (node (node (lf 11208351879) (lf 8855401004873196158992) (lf 11208351879) (lf 11208351879)) (node (lf 499763) (lf 972888583004946506) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 108857020432432) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 44533509398541) (lf 1116992774421282870) (lf 44533509398541) (lf 44533509398541)) (node (lf 9224227823600260169882) (lf 9002893888271801679880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980484331) (lf 9002893914660080746552) (lf 16980484331) (lf 16980484331)) (lf 3277139)) (node (node (lf 33537050976269) (lf 131955220676686) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564253893) (lf 891794094777827348) (lf 14564253893) (lf 14564253893)) (lf 16712130803) (lf 107214597963800)) (node (node (lf 8486285992611741450374) (lf 105014769614890) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361344659) (lf 9002812839971183280166) (lf 133605361344659) (lf 133605361344659)) (lf 9335178535360133824700) (lf 14631067738))) (node (node (node (lf 1138699) (lf 1080959575597105176) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 118760074444888) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564549) (lf 1062964968028782640) (lf 7852564549) (lf 7852564549)) (lf 3211569)) (node (node (lf 12013756563) (lf 1080981569588297814) (lf 12013756563) (lf 12013756563)) (node (lf 16980123837) (lf 7748299120674179547148) (lf 16980123837) (lf 16980123837)) (node (lf 16040911023) (lf 1062950674377801784) (lf 16040911023) (lf 16040911023)) (lf 3342691)) (node (node (lf 8117414157133615939724) (lf 9298276037806919712880) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328519691862294538) (lf 8707664924895688933396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 113643749955258445950943288) (lf 864780749122306076)) (node (node (lf 15772115115) (lf 129755190755376) (lf 15772115115) (lf 15772115115)) (node (lf 1777753) (lf 972870983906361386) (lf 1777753) (lf 1777753)) (lf 2023663) (lf 92368640606224)))) (node (node (node (node (lf 1204363) (lf 11275468816) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 882808887433527356) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810651) (lf 990889780730806320) (lf 1810651) (lf 1810651)) (lf 3195139)) (node (node (lf 1206980094170578948) (lf 11275567132) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524816023607) (lf 7969660047360073564168) (lf 66524816023607) (lf 66524816023607)) (node (lf 13282196226605860044900) (lf 7969876243231931924530) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3547567)) (node (node (lf 12282159251) (lf 119858445107246) (lf 12282159251) (lf 12282159251)) (node (lf 869299194305118368) (lf 8707664920497642422284) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986896979) (lf 107759119499332) (lf 7986896979) (lf 7986896979)) (lf 3506553)) (node (node (lf 855771900466610318) (lf 891817738975625228) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1062970471896088716) (lf 7969876226739257507860) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 8389615675) (lf 12215148598))) (node (node (node (lf 13221568645) (lf 102264245534736) (lf 13221568645) (lf 13221568645)) (node (lf 7718002739) (lf 1062957271447494724) (lf 7718002739) (lf 7718002739)) (node (lf 17181638816) (lf 103359462211632) (lf 17181638816) (lf 17181638816)) (lf 3408153)) (node (node (lf 11745222795) (lf 131951865233436) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 8707664918298619166728) (lf 1531963) (lf 1531963)) (node (lf 16040943787) (lf 9002983983354093436978) (lf 16040943787) (lf 16040943787)) (lf 3342667)) (node (node (lf 6107389979) (lf 136351925076026) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 1062926485121990668) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104933028069) (lf 134148204068944) (lf 139104933028069) (lf 139104933028069)) (lf 89619861536784)) (node (node (lf 19596607492) (lf 860280998456541222) (lf 19596607492) (lf 19596607492)) (node (lf 1071970524325265550) (lf 9003074038853966594068) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 114852675792889672658419772) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 783712100156669976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499769) (lf 115455096930384) (lf 499769) (lf 499769)) (node (lf 1925315) (lf 1098987168514752560) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 82209907429036952849072136) (lf 12886278208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 68723839311931) (lf 1098953083654373384) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980484325) (lf 9002902921859335503928) (lf 16980484325) (lf 16980484325)) (lf 3227993)) (node (node (lf 85835946946058649289785356) (lf 9150666037728258162766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14497136836) (lf 990873288056373268) (lf 14497136836) (lf 14497136836)) (lf 16577880247) (lf 113262784528408)) (node (node (lf 12349415590) (lf 105015306240048) (lf 12349415590) (lf 12349415590)) (node (lf 1089990970752647314) (lf 9002857875967457067046) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1056863) (lf 16644333688))) (node (node (node (lf 5033271307) (lf 12214255640) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 129755190755432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906676933) (lf 1062970465587003440) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 1946329107) (lf 100067235512366) (lf 1946329107) (lf 1946329107)) (node (lf 516155) (lf 9002677717688710758412) (lf 516155) (lf 516155)) (node (lf 62129856946281) (lf 7969876248729490063420) (lf 62129856946281) (lf 62129856946281)) (lf 3309929)) (node (node (lf 270359) (lf 860288693024784392) (lf 270359) (lf 270359)) (node (lf 15772377291) (lf 7305739396888977145876) (lf 15772377291) (lf 15772377291)) (lf 113643749955257345633878072) (lf 981874339434151964)) (node (node (lf 15906201741) (lf 860288695843356722) (lf 15906201741) (lf 15906201741)) (node (lf 1777879) (lf 7231925411090868355114) (lf 1777879) (lf 1777879)) (lf 8658067577) (lf 864770297587499024))))))
set_option maxRecDepth 524288 in
private def p19848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca6006801902191c9638585c488e3170423885c28e470c2c5af471d86162aa238ac02d1b091c460188d668df70c0c6dc46ef85fa366a017c327005d19ee259867a8ddb10b46c544d583221352372c3290df51a7e23781be86330bf418c42138606084a06fc1ab01bd0d1e1948346869b0ca41a6427f860209fa10ac30304290dd6195837484f70c0413d4279860209e2160c2ff0581085e1818216862b0bf418a431385fa0c4a1a4c32906910d2e194834a879b0cb41e6440d885a10321d4c43107511a7634f869c8d1f1a7c34746858d3e1a1233ac69f0ce9062637781888c971bbc32546c38dde1b0a348c6ef0dc918e637786388c871bbc32146618d22198231ac6910c69002e376800a8d9b1bb436646338dda18ca387c7110e1d1b6e38e86da8e171cac39446e38e561b8a344c72b0d111bce39986f28c4f1ccc31346e18e661b8236cc7330db11a1e39986868cff1ccc33f45558e161552374c70b0dd11b2638a86c88d7b1c5435e46798e2a19e2318c7150c611b1e39286c68cef1c9433b46f18e461bc230dc7230c351b4639186d08bcf1cec2f347178e6a179a37bc7390bcd1bd639b85e68de71cc42f345558e2e1552224c6f308911bc637884488caf1bdc22446558dea11220c4c6570311194e32a81888c9f194c0c446278c9e0622005c6270015187e30f800a8c37186c00542c385fe0b0a162c2ff0589102e216840a87d310bc1f443ad88620eb21d5c43107550dce195837286ef0cac1bb437186560dc21e7c32d079d37261838dce864b06dc1924dc38372370a6d6c3351b91365624c8d949b3b12cc6d64d89836636726c3c2ff1b1135be1948d8684470c2c111438186660e02146c30905190a46184829085270c2414943d9866a0f6216bc30705ad0b4618382d0859f0c1c16741d9837207620edc1b903b5092e0de824a849f06f412743db866a0f6a0eac1b903a90a2e184828a851f0c241474253837a094a126c1bd049909460de825083f306ec0fc435586620d521efc33507bd0c86182832081870cc40614c43861235ba320c71d0c81194632881888d071c743414b5f8bfa087c0cf40c380ba12641aa40bf818602fc012433f864e0cfa587cb5f1886055c58743dd866a0f72326c69f0c99373e2d482d08e371c7438d4dcd80a600f403a4dcb8bd617c42e943dd8a660f722b0c56106a20fca1eec0f907b90b4e18382d28ce31a443384dc981e60f7a6e3c015003a01d26e2c01900e9370e02981d89b8308b448a4dbf866a03cc1ee4dbd866a0f726ddc6ff0c571bb4315470d98be31a41d28c748ce7143438686729b7302bc10a42d5860e0b526dbc14502ed36d62ff853b0b8106b60d680a701c9089e1858226863f0c140d7831e9553088c279c4f709e6119a0f6c07d03d90c9630c832495172a2c55480d5160d2a2e06b80d9151536ce2f885e90b2936c630085c09b5f0c1c292852905a136b604081ec8d531bb4354463b8dda18ea6d5c47d0b9e150a6d4c5d10a89369e0d885e91b4b109c21e488d893222326d1c6190879368630c81b70645367e2748303045a02bc1094d9d817603926cdc60306290cf619384730679366630c8d988cf702040f540e78e4619ea071c0e7031e038a6ccc1b7087d365e23c84751a5909f6180827c805f00bc19e40598662016406383549b2b0a0444646478e6619ca2d2c72b0c8d168e2d285a308cd364e25e84fa83af06e40eb488d837222326c8c3050c2a0ab41924d8f860a0c926c6c1b301cd362e09e840c8bb3031c2ec4d898b4204fc161417b8a46119c2ac854682f305e40c5817a9b0f1244026834c88b7023422d845908aa07e40a480249b0b06fc6c1c0650c53196c39286289b0313bc28a4d7f8082165e0b781048b27165c2f585929afb35c432e47078052035404d46238c461c1c2674d7b8a06133a6bcc5011aef12bc2674d758962133a6b9c503094135c638a870699eb097467a4d6f8aca049c14746b98d721c8c3504d6d8d721c8c32c4d6b88f606fa19cc327067135a62b2812707e1359e0ac80a08e3f190c377871e9acb13b428a44d5831e063411385f70521043e2d384108213043c008810889a3135422184d08a3319b408245138a2617b428c4d5f895e134a35ac445094119b607780ed033d198e6af86628bb313e41dd4225861608922ebc5d70bd21762002c005000619b2334c6690dda1ad2386c7330e191ab639186b88c3b18743564d638002358624581c49abf1c8c37c466b8e4619aa35dc6af0d75357600186d7896207aa312c6250dad356e00280010df712241a546218c421bea357c6210d5d19b625783748ccb19940e2422186160882332c6650e4a19b2498c7230cc5235e079810c8c6f1c4431b41258242049401241238246047c0124323860a0c8a06fc0af0452037a446c05d03b1152e34387330e4d0c5e17e83168a8b152c22785449107220c152829711ad220e472829b11a121f6441888d054e0a6c43e488d910624c414c888c91070a9414b82a311053566284850719ed355e0dc801d08b2076a6aac18f032a05da6a9c281056d35366a6825f04aa3252623c25f188d354612e8c14988f09a461d4c45988e141c2808c44988f311c2848d189a9f353c61185091981353e2838501184135366448257199120c6115822f10610cee193833a950f00b401b8033150d) (ReplayFast.packedGroup 6 0x26044bd89851306142406b83a5109d3a0e35d83749d0308b411788729cff01f403f89d11cba28a273ec4bb03f139ee25986571b3928467348a109cf311bc23d8a38893f188424f4e77860e0c2407882529ceb04646c38e738e3e04ba738c22f1cdf08b44884e6b88ba150a520ce691c5a280c735825704b6290450e89b108fa173c7374dbf8a4e36fa737c3090616152422b81db1cdb003400c810a9c6b077471a4e6b84ba280a734c30706120c2c733c24d0496115c00c81da9ccb0c1c1848a411382280a731c07d0135398672683090616121424481db00a6260272fc45503b537ce0168df29cbb0c1c1858e5b898a02440fc4e599c06128272bc4b306e939561d28a65081229724daca6502b226d2729c0d301aa27b2728c1db08ae094a314c629037d1abe21880b50311187e357861e9c9f17ec2f78517033a0ef44d4899f1342265c1d28509109d3936184830b1c97126402e81da9c93196432f865d0d5a18cc6b8837501360f042674d7b80fe35ea1a3c489068d391e28084ce9c8b01fc04f4d7b8cbe18cc04f49c98a4e1502266cd710999271e318809a938b253c150892e938711ac6bd49c18a5209324dfc07d013d26b62358503094d264e4e489c104b6095c4d689c3138e11bc084816f132600cc0df89bf0c6318c432e49bf860e0c2c0aa816f1326027c03b807d00fe26fc4e284c503f1390e18483050b160ada720c5cd0a8938fe29385cd0a9138f632d86210cba35c42378503099e111424f4e3b8912012c1a64e3987d636fa71bc0f3021536b62938dac93930c1c184824d081a14a44d6826d139138d6184830b1c67014c0ea4e3185d21bba29cc18f032a14e2717c67f0d25359e30481ab045e359a716c039067237ce6f981be9c5700e401b8b4a9c5306ec0dc82228a5b14c42964e278b3e170a712cb8304da33ba709c025017e384a711c5eb07e538860c783ba9c3f0d141b145918c26164205cc0b7017200926ecc60f1bb1387609d859f0585386e2128e1a9b4706dc6d14e1b8c1e138c17985d49ba306d421f432385ea0c8a13fc553023a09fa30ac2b10c2a363a6d8c2a1022e153c13f4da5824e0fd26c3c54d0af12ac60d482e90c060a8c18a496b89f2031c1de49418182374249fc35903c124d61ac81e48c9f05ac33646378a52381a096c5290a8d033e31b80dc819b04ec17f81a3019e057c06680d30c9e190409640cf8c9219143208627019e04b23f0c47d0a851cbe02481c686db13e41b646e1844206641494655820206840b0463f8b3a170a1f2c3e502c111c612e8ab08237046c23889468aa3157c1284539815605ca247c23b058511c630c8da4881b03c4125440b824e0fca1b7c0bf044d0db6063822682372304429896d0236251a0f4c37903d10b1631f815e84ef04742a987368237046c20b8da283d317a42f68413032a0eea08dc48f04ee186421e841f058a07a4084896b0236102c5ad411b845a24fc49187e112b223cc08d816312690b162cf859d128107a60d182c503d224fa162c22d127e0b1449141638556363c2f585ed1b61046e27380b10862167c09d82ff0c02068c11d8d870d1a1a1c34486910c9606243938717081a03fc0b1811b0a7211c42a8836d06de026432a427784ee123e1778da0889319340b14277878209dc30c843d083e24fc2cf8959034607a609d82c503d20584205c101112507a649187e112d610b40f442c5858a25aa1f2c64b0d1909de397893e83d313a4057859f05fe1804322864b0c8e1a1c37086270de61cb46cf86fb0586102c13b848f0a7211c40f483e508910b1609d859b0bb2079c1b582c48e5f18040d180d70a0e04ec2cf872f02c53866320864e9c2f11b419f4e1583ae0a42709c1f104490b1616286ed0d221a32708c1c9044608842fb873a9b630724113873b83320a42329c2ef0ca5166e063873a8a7314e42cd8db09c1f18d435541398d560cfa07fc0ff027115560d885549c1b00f4705c73900e9108e0a3842302ed3826226845d0a8d37fe18b81631bfb192c34d4dfb9be60cfa371c06106c5194e6ff81ef0646062c0c78dfc828704ec32941418282050c012465385ca37ea31bc6370ca51b0637186c09c0f12042a3452d8a5a17f2109c4eb042538162518e038c42196a700c5ed044d37fe0f785e90bda0b540ca8de49bfb37942f982d49bf7167c16245558c2e10f2224c555089137e618b85c30e161a52214c60f085137de21381b11b4537d6310870487530dac1d44aa98c1e10945544dd3884a183c6e94df38cc21aaa6f8c3150c8604ca6f7c123052137b605a83aa9bd716cc20a4139827205826f4c12305152d7e2738b5e9acf0c5c6b380dc9bcf16b40a4824905ad37960f782248ca316943284de389ba144a6f0c38107351cbe2e1864d8c9a1cba6efc07301c506b605d81ac9bbb014c0eb4ddb823204ca214c1b1085210f26ecc4250879375e27383a89bab35f42694dd3836e10f26e8c37d0125373e0d88da49b730d3c1de85f707e5366e30483169b1702f40724d678c721a6a5afc0b107511436387850c8e271a743894aa9836a10f231fc5a50c7d190e321869a8e7713e411246718b3a102a192c3050649195e33886568e73013c028819e8cab002c32a473783121bda39ac01700e91cce1a783f289db13b428b44ef89de088a398c68705851cae07c853304a1)) (q (ReplayFast.packedGroup 6 0xd2a50dc17102111b5625786d50c4a1af4353837700060cf250cc091098a0e0250bc0f1142714a4128450d845e1432508c0450215282e078810a941314a42a44213816a084a286c60909ce06ac1e083190a1a1a62034c62900d1071610681c487b703cc1ed4a0788da38b2500c6030b3a37e24ffc1b903bd27de2ba84a293e701340e249ed8d120b0a4f5c25d04da2a424f1c07f095e39224eec46b12f6380c0df49db81aa02824ebc07f013527561638250939f01fc2578374939b12c40f649cb8912128a4ddc5651b4926d61aa805506d126c6019802d1519199e0e282350cf2199a4c9c307060a05c44c949a9880e0dda4d1c19b132a280c12d89b09343162c6d4499f834a37fa37bc0eb0ded266623d8039037d265623d8e2c9327174417d46f78a420f3a357c6af0ded263623e8548930b066c12b8a02867311ec19c49818962134a4bec47d1c7d213e2c585448e43181c2bc83190d3b1a7439046bb82de0422339c44d1cd518ae49881c4833708e40cd847b08f239920cdce2d033517e618383091381115600f824a861f0c1c184840c833708e41838309081a399413689b080ef01dc4c9819b0ce611bc22a830f005a06fc32c865f0cb6187431586210d750c3e2fc80770ce611bc4c9830f006e00cc4278a411cd20e4c4cc484f80ee264c184830b142626344dd80531cee115c0ed430f8ce617e4187845508de06fc32c865f0cb61ab431986a90c420cfc48d89e513ee0e4c1c28997109e398a22ac077132639344ca430f8bf219cc23789931c9a0c3c030802d037e196432f865b0c3a18ac31986a90c4200bc22a86bb149e28941c989e91d0e267a35dc4890096128403283c10695115601685f9132639345238a6d145a012c1c9806513da034c4d1430f80ee264c1838309061611544be830f1416261435d89d692fb115403b89931c9a0c1c184830b140e260435d89d488ab01dc4c9830706120c2c22a845d03b60064029825312f90c3e2fc89931c9a06742fd83bd00ee19cc2f78305134226a44be89cd1c6a39740fe851713be27fc5048a010a120e941878942935339a44c949a180ee264c18383090616284c4ee898d0d7707e4029801f1ca117e603b89930d7639742fc89a9096226824d4c67300ee264c7268df51329268673489cc8d7701dc4c98e4d0d7626567348a0692ff35f426746bb80ee19cc4c985f91bea12bc7348a088bf3264c03b819b9cd2282a03bc67308de264c726819b0bea065c2fc86bb12fe01dc1c38391082626541948489037e196432e865b1ae218844d0897b14a629942578d5f0de216dc2dd851b0a4229c452e848107b2150420183f293431aec339846f037e196c310899512fe01dc1c9833714da246c745499592fe01dc1c383930d7619cc23789931c9a293c5238a450a0212bc4c7c4cf0e1219840df40778d7619cc23789931c9a01dc0df898f0cba27a46b889c3096212bc4ea8e5d1489263e339848900ee1aec23781bf0cb618844bd8d7313d925ee24489798a02128203bc0771326393452786bb0ce611bc4fb81bf0cb61884536891b8912262a03bc97f0ce6264c72685fb033a17bc0c8830b060a0e141de80e50a2e01dc4cf89a31342393c4cb8509074a250c114891a80ef06740c8897f01ca0e141c786bb0ce611bc4c98e4d06120c2c6ab81b9032e25e403080531c6a00fc73081db037e115432c865f0cb61ab4319862100ee024c012897b00fa398c4df884f148e294c4da84b301e60ddc72a8374909f01f44c98e4d01ae27a442789ea92f717ec2f785170ce6272c4eb89cf01ae1424744407792fe0e3c35d8307061607f40fc80770136027c4c780d713e605744f149798bf617bc4bf8517033a064407283850d7619cc23789931c9a0c1c185897b1ca606fc32f86331cc6026c4bc80771cf9263e532815d144125e635d867308de264c726899513aa25e44eb804b01aa36124bfc6bb0ce611bc4c98e4d12fe289424489e5037e196c3108a2d13171424250497f8d7619cc23781bf0ce611bc6fd484f89660e941ba46bb805a00e44c98e4d04aa097435d897f131e390c1b346bb932617bc18485f90616014c71a81db142e286c225845706ba16542a34673932619cc71a8a1904aa2842339c9931c9a19cc35d8a7f07260d8a35dc98b0ce6213c35d8a391be600ba35dc3370ce602a435d484f9cf211d41c98a7e8ce7262c4d4867314fe213c2218a4c909f26a43398a7f1316264c42784a914d2276c2598a59070a2902534c02d060e0c2c0fc807713ea034c4e381be949b264c7268a4d0096110473c838514d229641d2807f1d060d2a427c67314fe26a44c5802d037e264c7268a4d0cb2197c35686a9005e28e41c28a6914b20e9403f83748ce726a44c5867314b201fc427865f0c661c1c534484f88ea1bee01681be8ce7213c4d48475131600b472e89db037e01f432c865f0cba19ac3198d7103d6026c38384cf09a613a406986010ce61bea427c4b1095e276c72e8a588d77213c4fa4005874a001435d8d5a9d1727941c989f6909f28e4427838714b1213e2fd89931c9a06741b583bf0bde131c2888a4d131629a428383a501b2213a744c309060a1294424829f10713a1e4c98e4d130227540698e5d013601fc5224e85891212826fac46b091214042508df5099d260e31686ad06e925ee0ce85fb077a) (ReplayFast.packedGroup 6 0x3cc6418884a9e5f3bac1178dfa9e5b08ec1f24f2b80662be2794c0731e3d199e02686669e4f04045c14d8b970a14245c14725856e077a13cc1010b3e09e207ac5fb01ea1c92049c1f5012534460da8d8a9a1f0a3c0ee8292802f023400b4c9584ae32ea570cc9504ba344a56ec49306a92b6e68885031a1d021604285090a062b72042cadb0a0e2b8200dc08500353c9605e83b89e3b3c7449d82e1116d3b8612e8b769d3b12246b9429f91020a7c44549c59dc227126a2ce9d0a12141c6a2405f9a4a097464f401b92a20bb445b4017897e07e2006c01b002e00340e7812300bd16960d08ed502be04642d2894d0d2a181c78a41259e020492459c2db05ce0ba44594f238232190a790c1bb040d3c7e05480e29d1b0ba47464dfd834a0b9c78a8dfd02bd3c7617382db11610216042822b05ce0ba4457408585ce0ba44624083810a020c0cf4f1b824e13541494f0d831a3c322a5c54b1c4d3c6608081a10bfe14ec787464d8b3a106409e864c9df7203c0d08117020204bc41f863d04763bea370c1bb037206f43704f178d861a6a78ac1a505ce0c5213cc11704de08ec13c867c9e27115c22e84fa9e23107c208464d82c219346da4f0f822e153c2bc4d83831a0fc22bdcd830af5386608c8e189e1b066407240cd85c20332785c4db0a253c262028dd09e0f06e40de828c87cb386c172813b07c9360e0168d831c3913c627a84f09d37373c74d4f05836e1852781c3f71b31190e0d4810105ce190a780c33506620fb226ac1bd066a14cc23341638556058c0e484d49dff06ec0dc8e90824b04941f94efd8a4e151a2bfc4051b3115ee2bf85dd0af53bee33f8e649df314ec47a4ef78e4e36d21efc3f307be0fb277ac59d027a1704779c64d02c137c608c8df09de314ec4914e1f80c2387a777c101113d39ce341827c8e3f17fc55882e90a761c7a2bcce730af10b0608088a884f319fc3438279041a0b02776c12705253bae08088be9dbf17b42fb8ede9dd307240ef42c582760b12728ce530a12394274fc8391082045c74f4ee780aa0ee255ec25d15793b5e09d8ed69dcb107c21b4ee383161042770c2a9053a24da76fc4050b1d3b761ff832287bf04841ef4edb83260a4a76cc1171cc9103e209840f029636f276bc1171dab04041624ed38d260c52768c54d07d10b160d082c5025d01960328e8480d300b40344ecf869e13ea70cce19025d3b363018df08e4b03dc0cf471f8e4a1a52099c71f026516e62dc86f29d9700b470e804b1b053b2609382908c5718ac32c4ec79d86134a266c4cd0cb93b1625884cf1d871c0c384866b0cc235740df49f3892227ca760c18d07e519de33b865b037d3afe0d282eb0ddd3af601980031d7318c40df4aa39546096c55f4d6d9982096c5dd4aa1827a112431f49eb93d62a9412d8ac0826b04d455043779ada0dda2e2c53b0c021924325871b0e5a36d42e285e11d713aee01b81be826b096c55e4131826a05fc0984b1f84ba2c7a75cc5030aed3ade06180590441234614c88d09d6b181c6f84eb39d660a9c14d87fa9d6720ec14c88049d63222c153894e90e70a9c4394eaf9ab233b42818cea9d5b21b415488e29d5721b4471829d11a937c60d48df09d5321b447c83f911ed3a9e02e81d69c5f016c71746638cc61282752c405056d36c630381a91b6125de29d896e8237046c4bb4ea39a7e140c6a04ea18a06348274dc1091d333a6c74c4e9f84763992050c5f30bda028274ecd390a0634ea74dc5090a0e2eea74ccbb50a062eca74bc5ff0a7615e274ac05300a20a4a241c545090538be14281d89b6336c471783149d2718741a64dbb8306057a050c4250ba501966dd8064813b0ac42a240038142000c04e4e9181760882747c2a505462262746c53b054a332a745c44513853a262b385449d0f122c25040098012027a73dc32b1cf539d61fc8e749c2738a47094e7d806627724bcc46b12f1276e01489da9c8f11ac7234d7388d635ca727c0f71c9d39e601981be9cef00d419f497b88d625ea6afc4731abd35e62358d789c3b00b434f49b1807226c270dc2e51c3916a62d48e1a884706c42114e6b8316065407247bb9cd639dc3dd82dd0f0539de16f82eb0ee939ae3d687c905ca1dda36bc46d005d102e03e86d686fb0df406083b88647159420541af835e0c8a732c54f04f939861c980e29cbb06c421c44bd897a0e0272ac0b509d60eb2729ce5304b609b465d4e53976e09745b84b6d96da097412d8baa96db2db41368caa9ca33944661826d16e9394612e825b1779393e0cb8e498a5a094271fc0bd033d38d60dc83310932168a3b2c7630eca119a6ffc1a5035606a43fa4dfb916a0404444426f847609ba278c4f108cd07a620f837903d210f40c5818f082617cc1dd43ab81620f0427383aa9bf306dc30c843a9be717b42f985d28c17182c2c74dc3836a03926d2c03d0215361629485428db3361c36c87189afb1c04330869e9aaf03c453f4a8d83ba370a53fc041021529c6140824c931711bc4c54a6d8df21272534c0ab021129961518643825e190c18a4a5d803e043252cc01f001e042a529ce59037d293e0aa809e949b03c40824a4780661a7a522ce05037d29061ae839a945b0e941a54907927608b448349cf874a1c0c35689ce944b00f46e2810a827318d409c4a2188121bda1a5c04d0922))) (q (q (ReplayFast.packedGroup 6 0x2ac0bc485d988a30fa42dc613087d0196025850308d60192426c15902ba2d4a424c21b03ad211e467822b11c900ae015833e85430a8476c484589d637b2421c4751cf121063098f08907b1594764483589323a9a417c6f50ae215d4641467b9e3635a20ebc05303ad187e026861e8caf12cc32b867a905321b4433822b10c91c4e6cd87130e2d209e0408e569017232446f822b11e1201e2378d4a892b11bc23a847b1a51075e24a81d6900711e423d8c548dab1b5437b47ff8a022aba35cc6b906e90b7646d82dd11411ff61d78d928ff706f449747f5806e2a5a398c60906311c5e304850a8deb30cc63c856f18f91a3e1bc83b886c30cc419783608d1302a41cd45c38b3e04ec77985c28d0b02a46e146678922199a340c47d1b0919362498ece8c930bec104427984f2399200bc5fb097e07e400b808b033d190e17f854f053608ec2f386850d1e18f6732818383060b0a314c207058e08222f1c85d045e20d200dcde30035175659280d3158517160dd82028a970bb442641e3809a071a099ce5b040d04be08c81331b0d006e2f6801b035e04bc0f1892688770ba46dd41e38bda06bc738412f80363ca42f681af1101006e00d891302370aac19240a187f23c8a00dcf2909ca006c16c80a105de0bdc097811b087621dc180854f0536152c4318887113608ec2cf85ff03c5152e14d822d10be21c4398887b0476167c1fb8e1b1bf21a1c20b8ef6887710ec499822d11fd10ee27283010542153c2a5843b118a22c42ff823b0b3e3b6434086830d121bd40c282c2887724f40808117054210ea2a5c22d115208b415081a70a96040478c83f71bf2105c2e28161027624222a5c1170542243c080843b847604ec0668ed90bc609e64f68680823718a408d8903126d046e1868279045a06dc08d4279822e0a6448688ad125a08ec0808e1b019a1a2c2f28e72825f13947598853025e200c3fd87f50ffa201c30283010a9e08ec2cf81e39c361a2c34486830e2e061c732412f906e214c759812f102220bc420827910b504be4298eb3025e0fdc6fc8855101e105c0d081010b8a058409d883e825f214c759894e8143006c16c8f2910621fe40f1884508760bcc05083f7084a08e2050c1a7022e0a8405088a7020204bc31e867f1db208ec483443b908a0adc79487f91062078c1508e71125108e62f684368287152c0a1401b80363ca46d088310ff2078c15b82391b421fe415081091e5e23f457688a701ae3c9a162c18d087508e67948da103c6045c41882a1060217cc76b886f058a222c4248811105e1a5c34982e70d0636c450a8ed91d3e083c3138239026e0b4a162cf291b4220a2050c11705423ad46d88061038202820f1c8b7104d04c617082e31171028615b81e28037378c055801b1ba6028400d8f29058a02541928da11b32368c15582ef1b520e44084813112ee057c160ceeb1121057e5de8a07174904c61fb8da105b20c9414a822d05821cc2050c01b1e520b141928d9905560fdc4218800803717b479482c5012a17cc3fc801b02be3ca42f682c50142006e79487f90bda0b1404a8845034e39c400d885d02620fdc21b841f1e5e22fc3268968826304c44a245a98a12141c6a545a58a7617fc0d582a51c621a746c3457b84ce2eda0afc4250b52138c2ea82d902be0a9c09888a7020215ec49d813b0b4a0ffc21b457b82023a6a098c2a70c0e211a050c0950be61ffc21285a909c6175405082d90a6e04c40afc3f7086d04c63fc886f1dae202c321880d107a040409d815f1daa192408a86410e3615ec098486f83520684406473190be21ec438873110dd0b061fb8da105b2069c302822d120a22bc452853b05823c3a482c3f7120a3c6447f485d906a08a449548439b420bbc1928295129d20ee0808f2c8c8737fc321481399d615b467743e599d234f42b78d38858b20c46e988310c52025416283251b420aac7818dc0858b204c42e81a102020c946d0829505560bbc41d82c510860fdc11d8df9082e0f92737cb7b04b6321a419c833109936ee171893a92a3137c2334847845e08a442388aa916f22dc1178e808c8708ac44588110d36040432182e70c9636ea497c0f5004924a60848eeb12ee15145c44903845a240a48bc2a70ff123f6117822911560b9c0808b7a9097212c7378944909708bc4944805814a00923ffc80510960a9c3ff480585460a9440248b791fa24ba453c8b7045a229a41ccec1087d20d64a8822d122d209e41a8827107123f611688fc9df7099c5ce481585d20b9c40a4dc1861a0a5416c82ef05ee0c6c6e04ed78c0e1814424474f8e9e08ac3a24e8184522402413c22b104d1cc62a78e970276167c11d87310e3124164828ed7121d3706314811b045a22b44818ed71219253e77d8836906720cc115885a929b06c421f42798a7609e2489c8451226249a494c2291241244e73888459e522202414c845045620aa405c829105e202c30488478202190c0c18dfc858b20ec4098843022e040417082c4905b244c423882c924f248411489449227244c11682291299244e489822f124d2206415884504562142423c8470456215a418c8811062253c1148928906320c46e048819e62216243bc881045a21ba314c89910f208b440240678c52019a3fcc8771d021ffc11587f89117212478a881090ef222c401822910ed) (ReplayFast.packedGroup 6 0xe01a813900050f4e4b383f911290a861d282a087a335a4446419b864620d441e41578336280c4f2815707a20f4c51e83070bf617bc184830b14721444281890b047624021f9c0d30135055e4f283f313360c2c1838e5b14520f4c51e84af082a140c51c409f8062055c04f441588ea25fc42143f383f6261450e43d3930a287451c8201133600cc523865f0c66138c4cd8e7f060e0c1452782fa87a301dc10689d082b72134574815b161101960698064879b35c46ba426f841a09ba150c6b9067109be03e826f0886110433281ea84df06fc1378659088a19ac0f5427b88de387470189ca84df18ac0df418590da0404450417d853608ec2a7859f0bfe14ec1e6867d0e321c9c13785770b7e11ac0be868b0586061432184ff090e060e01b8a5282fb14ec2cf85ff04760a6c1e687270b82105c2a787191d2e0fdc0c1817d0dde09c42b3868304f60a841e881c11bf21c921e8cdf910cd05f614d823b02f90f3633f86870c790d4e0c68d8e8303156c1f64107820e0604218842f07fe254a083c10706a60f3420f814f87a2120421c84370316184c4e4814e879b06043694353830210c42168955020e0f34228845308fa10840c5818d083e10dc0a785eb0bd2104c20a83d307e60e841b483530111108620f8438882b06042d743cd830210c421783cd12a6041c29185270a4a0fc40c98f10879b0f341e8c60f084210da1e6c1070a82184c772414f882217a421b414b829e052a044c03b01110c6622485c0830307a42b0861903021b1418c83ff07a10c662b0861903021b1439983d083031b1421785610c2e10b434e89730c32252c0c08107063211f41e643198ac2183c3628567082a15040834181820e14dc2f281810bbe140428383188d8b158434e842d085e184c4ba469d8ac20ffc399451d836a10e220ac4150a3a158408385270bda17ac1a7869c882b041c29385610bda17a41bc83b7082a0eea34ec6cb077915862b083ff087e06340c78db88ac307a428e43d1885a10bc4a582a9112d0f361e68a8086330c6434e8576820f1b1436f8ee5120a1b7c3628107086217ac2f48f011206241c21c818b031a104c208856107a21f2c47e4907883e1b7a399c5ed0bd61cca482c431085e254c481c1e90dbd052e0a5802491fb0dfc2334415832a0ec420a48e590b6156c6c146df8a3a1b14218842d0dbe0d3c4aa489b8c1e109421b46df886210b436f818d031e0fcc2fb83bd12a91b7e21f85eb0bda0fcc44d86d3886210b44aa46cf876e0ee42fb86cb83320fd2364c1511bd51b161ff851d07fe07a42d7c431085e254a2d5c5ab0b5e119a2aac00f14b91476216842f12c111a630984368837183c21b43fb8ab6163a1e6c50913f10dc630e8a6c820f0d041e68469020e0dc41c48a2a86e30dc451d4107879a11a42188a3f020e0fec362855507850fee356888f071628aa083c469020e26741fd826d13650fee22788e5006610c41e286cf0c6a398c13489d304ba287c50280f113a90f3623483cd14750fae2588dd4879b11a40838431085e0f34519856d07f61b7c364841a879b10c4216842f07d628c428e83cd0da61b1c20dc3c30a12279a1f5ca351206113c218842f08360d1c51383eb11fa0f6220dc41b147e0e344ce842d0d661ba420e81590d9626ca481ca2b06e3279c218842d0a120f0c36286cd0d5a1bfc1b8844513151b2e2278e39144e12241a3861d0df2262c4f3441b886214041e186cb0dd2106a47ec37912a50dce218842d06e511a62348e2c81c3038471f48e581ae279a20dc42d0835022604480248af3021c01245558a0e279a20dc5bb0835041e4ca8a43020e26f4218842d0af226442aa86c50d9e1ab431a88e51356035447e837314b523f61c1871114f923961c98a85111e0e1c52d488f886210b425783708af32a0c2aa86c50c3a2654521834706b229421a3c431085e0d1a2aac55515050dce03f83728a1f056420e410795062654521810714b6143c362855588620f0c28489fc8a1f10c421686ad06e20dcc257807f150a0e4c4d54107932a290c1c1810681e703cc012410791ca23f41bc8106830f187471d4107950a265452180451506140448183f71b4603f42f284310302061c2ef81070aaa373c4a1888f0c26257c1548578820f235c08380ef082217a42f9850f12ad240e21b8e5d087217a446b8ee291fb26545218045085a10bc47e84371cba10e42f588d7031a0fc44b048fd886210b421788fd07fe257247ec8e5150a2a0c280842d085e0ffc4b986171ac90d26025834891cb26541c28a42919f1b2432e48cd8c220c82463c53d0a7e13c2462c3090aba17f245cc26d04ba2daa45bc52d049922c63f3853b0fc514ae297852b0bf908ce523865d0cf208ca33bc677046522be1e486c90d4922b629285230bf915662ac855708cd229626b89508a17139c1e0850a8afb15341fc857c8e670d3c399889b83320ef2398c22f0e61222e08c83f91da1221e29e860a9103184c2028436902f205c46688210452238a425c84b110112e625c8380903b3be44794817903a08bc1158816903b231c116881c90f738a401280bf00a6089a43bc8e5104608bc47c487187020e72437c1ab0e2521960d583168c6318c44df4279884e39720bfc3c11acd05f60bf817d04f1060e34b86930d061a1c0c1827c90c717cc2f4851090bf)) (q (ReplayFast.packedGroup 6 0x7c336408784fe145c33e835906b6015419882df00f2077c008801f0a161ae431683091bde021c08f8497048603dc1aa836d01c204ca35cc2df00f200440ef85788a170b7c03c801f0022077c13f85170cfa144c1ac835b00aa0cc42858355092e19b66f7862d8a26220c3368eaf1d51142e1b683bb017a205a16fc0c305be1764316883485bf09fc28b851306b20d6c16f850b1a8a17d475688f88a17030c16f88350b360244285467f8ba20e82285c88d00aa09fc33e851306b60cc47548eaf0a16009409182611d3203c414780750bd6374216fc27f0a2618b40e4867f0d0a3abc4b682df11211a1613f851710f919fe13f851706b20d6c43e85f48c5b01cc13f85170a260d641ad88310ff220b41fc82a70be90b7e1fc896284ff19f41ad853f0d0a18b435c80c306b2164c03986650382126428b851306621b141d8884b0392166c262853d128a25bc448893312c606a46f28603053a09fc49e867f05be3b4a362c6850c5a1ae406180730a2e144c2ec884a8d730d6c2ad86130b291a76309894c8d0b18b41ad853f1b66223430988c48c5b077c316467d8372008403c462d86b21254289862d11e119b62898d451d5617d229fc5f70bda165229ec53d0a7e119a332c4950c5b38b4306c60d0a123a82306cd1f0a0e34a22fac99519a1165e00880748a1700f42858eae8af3015403a451786b63662285c2611d31136e11788de8827311456d422b91ee232c11588e0810f008400f80111bd101e603c8a07010d028e24b855b06a9021e03c8359010e2f9c690848b082630340518b3709a7262c7018a46882701e41ac808717ce122c690820d092a262c0f5c6f90e0224c43308d63037d028e0dd8055066200ec2bc4089841a12c46b0800703d5021e03c850308d6021c1e381be810f00dc198805506b201e4209803b0a0611ac0448be3173a122c26984a1004a1be4043866b181208346ae4089806e0cc402a835900f2104c01d8089168a134c01280a30209134e01d81bb0b2e0812044c3590916262c37c86fd126235c46b18d79041a02240dd8e2b1afe0812044c03b00aa0cc40448025010e301a209c46b0826291c0df8b011666009c245898b0df21bf44988d711ac635e41068b3109a62c0a209c50308d60f1e32e84130cb501e61ac8345092a136c7168d1f17ca28dc51d8d29166a035c28380790066210c75e865f0cba278c36686791ae20f1c11a823709a2395478b8ebe89b70d6402a83310076142c01281bb09b5142e04384db89b6347c11ecbe51a5208f460544db892a38b2269c1bb012200921f8c5b71d110f562b68be882430cc41a8812107e20f54233444d8412021c10244138c4235c474584a0881b035c1e443118aee222213ac5eb0bee145a139cce90a1233c2108c4db0c1a36020e3c5651dd901ee612825b16c901e6421865d0cf2197c3198659126211d401980d70a0e3af404d8235046e1054003807900f608440d28311088a12b40e3827304ea1cda205c48b13ed0f461e880c2881338145234065805201921f5c4810a910ea612e826904da2da21cfc39f04b6099c64d439f9732095c5bc426f88322a8212cc44d08ba15220e1c825045e239a0cbc811115606dc11488a6809b013453c81c31446065c4d381fb13b201dc53089f1047b11d410685071d89065e4f8804d14f200cc12c8077060e0c2c42186590cbe19ac319826f13b2396c7228a56809b065c0ab81c3144601dc10089a7006608f4026804914960d644c442598386288c183830502aa0bec12c84e314f1096618281c314460c1c0aa82fb0b6e01dc12c8475073e269c0fd89d913e20834763439f88ea0c1418381c31446055417d82590b6e0c9e26987090cc2210a137c20d08150966183830b096212bc4ec8e5b14ad070e0e1826f137209642fc8a0e838709bc0e189b884df0c1c184840d04ae283a11ec07703fa276413789f0838709ac53d4197832e29e40e1823d0402269a11ec19714f2070c0fe89d9047a173c01c8307060a0bec0aa86311ad5070e0e1839f141d08fe2938548847b0ea453d41c3860e0c242fc8a7b04da10344dc4197860e0c241d48a7b032e2704507419783860cdc4d1819713b200e42398307060a095c511816f05f616dc1f581be8387065c4ec84b108e60c9c03b89a7006a01f411e8155137e070c316423d832e27644d38257144601f401a84b108e60c9c03b8409038719ac4e6840b047e08f437881c30c35102618383050e0626042db82fa832f065c1cfc2571445065e18583071cb60ea453d84c7066e07ec0cb84130ba20e7a0cbc3a914f60c2c1838e5b03f6269c2048473006a06440cb81750ba229dc2a28567037e38f44f84413860e0c1417d440994ae0ea453d85f5032e264c2098a751b5a29cc20486d487530c1c184826d04ba26e42068a0e81bb1a6c36183c109ce02c41d480b107821a6c34c86390e1e03742858095098e0e72321c23b190d18f611783c10e2518ae05d86848bdf049c2b28c430526072415e45e58cda042a2f0c9c5113103ce01e80f28bbf180c09e8419133d05fe058817e8b5f157c15e82908587178416145778a8215fc4494561880a10fa2a0c86b064a0aac43f8da105b20bdc177889502fa2212291c44b08ae1522288c2e302f9121e1cc84b90741112645c8ca504b62e92210c47b08de334a09cc5071aed) (q (ReplayFast.packedGroup 6 0x2ee2066c32f066603320d6c02d08ea263a0bec66b1b39058e24881e282c30cc41998f2482870cbc1998427019b02ac1cc401d819a050c0b087c11b4206cc00e845902c618546c881d91d2207ec6c441638fc6005401181050efa22c423184510a86194c3d984630046194c128816302fa09cc3b8417d82022de411d87a082c704ec17f84630046194c12880c706620ccc19a89bb16da150415381a102022ec44de81630fa21fb41e983a71c31058e08081a1054e17fc73a87d482c3138c066832f06661a220a1c1ad019b08ac06684270ef904461d4839e819b1f04115874b082e031c1988335034609fc329817d019a08440a1879d0f3210c405882e302020bfc09d859f02c2191432586270e5a044408c8db50f461e9c2ad83f48287118c01182510346031c19883351376058c0a187910f121e1c3c682a707f210c405882ff0276040470c42118f56058c3c940cd82fa194c3a580c70046118c138825302aa08443e880cd0f79084610887b285bf045c18086510ca908460d18417107505f63a580c702fa02c43af417d8ca61d2c20b817d0eae058c6e3875b02761dc4172859f03460554231802308a20054128810502861db42a185ff0a7627ac18c80d300f505f606382110ca605f409d875a842310c43af417d8ca60c040d187710eb60b940be81890d1a08420bec46308a2117c22c8331066a044408e876507ea156c0be876c85bb17dc111427f884a08aa139c5110ead08ae6d187c0842308ec70d41eb962a097458240cd886208ec3c28023002a1dc4082811702020a640668b4e8387138c1cb419b9bae1b043764197880a226a0c1c2e51c4d031e27c83310666031c1df417986620cd408b811902e71e844dd87d4821f284c39580f7021d050e156855d051e06346c841338a5e0f62068ccef04be344a049c14d0125020e0da885a804f009c26e805501a2020c099836d0a2e009c1ad8143044e063c42d4169854623420a1c5f70bda12d429f8add0b1e11f407082b28267145c0688841102d034628b80d10266238c09980d111f20d6c0a1886d02f223ec01384c70e3e06d420b84388287060c0688083004e0d6c2bc803d09ba23e40a18d99102d050e0a1818b032a380421f4143898e3664471860702d222840b9818f044e08842f681e703de10dc46d82dd082e050c27188fa82e736644718439087e105c2f6860f044623ec0f381ef05d6050c46d4169929a06c40b481728307015401d80a900e903461ad8d9901a105e6271802682d307f42f6822281a3020c0bc80d102d105e64238169057a13f4414835b033608ac1fc82a704e505a61ac88830576051c284899519a5051e6678a0719d5034602a82bd01a103861a885650cf503461b6883d15ba0d5411384970e75020e013835b066206e47268499106a2234070808309be135c4528e350abe221c06880c309f2183c2fe40d181a235a2041c83501c2084402a808300ea00ec6e68027111a39340a381691ca223c20b4c6110b9e171c46682870bfa086c10141478c220a0417b832081c30384099c4dd004d038607080831b9a009c1ad83d1026612640dc833111e2394429980da826711f411f4127977209745b940e1804e20d42cd81fd0bb20e2407088810a89038641a80270bb20e244408055010601d41ad8dcd007605e46cc82bd10ee23c40e18e8d1bf622241538d8a81b7138426c846681a313542f7408380e618ac41a40798436081a013c127004e01cc28988f0804f0d64332835b0106009c02a803d00ea077403c80f11b3203b4068869d129a0adc2f58d0e81a30424013c083004e144c0ee88f0804f009c0708083052a0d6424a8345041638b40998ba11a5200dc33b81bf0cbe197436686791ae208d426784d101b6035c06884af0956180c59a8d1d0716349c2de83c3062a3c5c1d641339c5a04cc1e381bf000200dc5a2848b0cc63582099cbe7028e2e8a013c08306b2009c0ee86650265051e2458182826703841058359092a38b45f18d1f091607ac250402780aa165c09980e1010619f41ac835b00aa0cc403c84991b2a01d46e6800f004e051c0b48197044b32dc12d8bb2832f159c24a8665037e380c253416984120c6c15e4147951a0a1c717830b0412081c0f981ef043221240cf8147055a0bd417b831d02a617f424185aa828f082415e81470c160bec0b483a0828f162429e88c5115a0bec0a385b48267015401d807481c30384093c3590cc9038628980e111e103e62b382b881c30d6c6cc851300e6212a043c1c701f235a2041c67d06b21254289835b00aa0cc428b827f010e0384038807303be393409987f91062392c6218d69024e03e439582a7004a3abc22681f505e2081c5268083032e04047168b7c826703840ef81c902661a14757413381c2077c0e4827f0a2e21f4285808702660d3c1ac82250742007c10381f3083e0e02112c50b06b60e2c05582df03f610e421b818f0bda0892285c3590736082c24a80ab05be07ec7168ccd19aa333c6698c011d8635e216fc51706b21254289820503de3c747168cc682670cc402a80e100e219f401281f1014a081a070c35b010e0d3c07083d1111a310c07c88350cfa1cac02a833103de081c01d880481c3021c13f8517107a144c4418eaf11e1021e13f85170cfa0d641ad80550662021c2fb8add09f2006c41a80790022) (ReplayFast.packedGroup 6 0x29c16c830305de04dc0ec800b0e8e1d343a28431016a04f42ce841914020c5c0cd84cb0d361a4c34886c30c8e1bcc338884504261234024400b8c02054405382d90016105c20c87c30f9e0374432400b857e002c3df40498a3e39ea005c0ad015e180427480a705b221bc6b388650992025c04c869b0d26192c31c86c30c8e03fc06f8d9f042a01240f6866f00160ca41d5873c89af0bd405344a79bc61f6a0bacc1b04b62d6a09fc2c3037a0084009813e828305040ba40c5818a0092252c0451c6d110625384410949036e33489f2802b005406d436f802a0dba079c01501e5135600a85aa829700540a54491802a21ea0a0c0150281120e00a855888ef00546f74467802a231a231c0150ff5003600a800c88bf00542784459802a384a05cc0150171114600a84f2889b005438e417b802a05ea1fac0150b45048e00a8122804b005401243e7802a119a13ec6970d261a0c343827c87a3308412e8c82878f096c61043bf8822121a0a2c2eb02890eb617585de8143181c05043a988ee39da1d3c1ab0e610e7e20088e4820f041c4db4361820e28ba1a9c107130d0cce0838a6a85ff041c53342e5820e283216fc10713490b6e0838a6e85a3041c52a42cf820e297a14bc10714910a360838a62817f005410580ad017d09de17285c284df106477a4229852a20ba050c2a90141083e14d8f1883c711d4761413185b604c20bfc59b1d6d04de0568137045208b43e241378e9e02b2053c28d014d043620c8654819b0b6c14b8642814f03343c589ff0042004c05383330f060b9c082876f020204da053c5c501560a5417480a7034a180c1378353037608142e2825d1d7e1a543858603098e04342df4137815a06e40dd8b53169208345a140a785d20d4c30182950376081426385c502fe0abc3b980a704761bbc3ba869502a21c2c3bf863f082e04da0bfc0ad08ca114c0dc81bb0a860e7c3c04137837a06ec16881e3059d029e0d581a90e7e029c3a9410d812a06f40dd85990b3e0b443da80a909ba07a43a187b702fe1eba066c78b1b4206f40dd87c90b8a0bfc08687ad02a20b3c13b80cd0f8604dc3cd842d06c236843bb80ad004206e4009875d020a068408082df16a6083c5a14361883202ac3bb410d9b4206f40dc83610f360e9c157810c874f36843e480ad08ca114c0dc81bb0f8e150c1cfc53b18922f7c1068c0486c308ec1a9c0ad037a06e40dd8bfd182a08345e742ff9b420bfc6d087c9019a0bb43bb42ff86661eea13bc1bd037206ec16882cf0be23b6a129c41f1b45062604a8352830702ac790413f8216394a08ec4271aa9033e0d58252815b1e5471485ed1b9e1e5471481b9037608840c785ed087a1e5477f8e2903720db40dd84ef044202b40c781bd032a17cc16b85ed09ca105c21f8dd9083e0ffc3e58749031202543e987951c5206e40dd8221037a06542f982d70f6210c43ca8e29037206ec2778221015a17dc37084e505fe04fc3c187f30f521fbc0d1813b0782060c2a9811d0b42033c2828736827f0bfc21887951c5217dc37081bb0372088405684e509de167c3eb87db0ef61e7c09f8601034609da0c4c7d30ef61ec479084c70fb6060e3f2813b05fe068c218859f0c02060c39687270d86062437983e707550d565b1825b184509be0dd82050406131c04a826e86a7131c7904351837a06ec19ac2f31b910cce05585c4858711942298548828b10640a240cd837a06ec17880cc851b06ec271820484ff0a3414585eb06a509f6161827c82a3054413f43318b02161c2fe432f891611bc25143198bee17b42c7430198ea0b8e1368b5a858f3544624415b82b62c3a13fc1bd037616cc16b41d9834a068c3a241c385d20b9c461401d91e2136c40f401583b20054202801c82f31ab441341738c2610142ca4161880a16420a1c55d0521031e0308f1e803b070c3f38335066605843d986c90fb210b40a1877d066a0ccc0b087b30d921f6409e859d0fc617fc0b981d9065e0cc43b081790342031c3e6827f0f2e007417582a90dc63ad213fc30304fd031e0d0817906620ccc06383b90f2e02b418182e282c3050c3be81c302c21f9a0f1c18b0bd210f20b0c76102e61f8c2ff859f02760bfc0d0817903c61e5c16387cd05c60584057874a85c70cc4199833503d21b3c1db82e309ca1cda163c43104fd078e0bc81a10fc6031c00e87cd058e10c434d81890c56078a0b9c7e306620cd40b941c3865e0ccc21281c282e715342a7817285c710bc21687e8858f0aa475f427f89d61aba139ce730d15094e273863c8457265461442118412081c17781f883b30fdc0ec41e381621d2a0ecc32f06620d7a0bec13d0ca905162ce86030b8104362ae828c819b0514167402384d2099c5dc4015819a005417c846308a2152416c836100c21f9c3b0817d05ea05e414a8ecd0f8100560118015021a1df43b0832f020226545cf417d88c6008c197833303b2098c12a8cbf1a6e34941288339057e0b1c350817d182107662318023065e0ccc0f18cd104a20ce415f82c70d4219ac0ec41e399ea322a0eccce11b3a300a066c32f019a33fc19c86a51ae207641998d09065e33fc23184510a9216dc6af84e31a29076601180151a2e09b40858b92819b033412b8267132a0cbc00a8c9f149a2e7a066c0cd04d2099c231802308a2005421585490216))))) (q (q (q (ReplayFast.packedGroup 6 0x28c1c4813e8b7b155c00a45b3902e1144248c00f0022124440b422984521bd461b856d187504de3038136802300446e245b187ce13dc24d45ad906a16ae24c817e84d7310463e826b16b9168e2d1826704ae2dd22d1cc9704b62e521e3c3c716c114c6656825b175d04f609e81651c1904de154813686df38a41b7444d8b461132165c5310595168e77f800a8b4301c4036807300160092070c0e10645000e236800286570cac32b459f96a209b461d459d8bb220d22cccc690e1a209c5fd44538712114c1df42a198b22fdc6368c6301022f1a09ec13d01de383203ecb07185230ac6178bf3185a01f4150459784ce09a45c4432f865e309a064c0c9033d164601281f7829207da2c6cb4504b62f422c2cb5504b6305a2c0cb5104b6304a2bccc5504da2d52297c52f1c49150e29485428acb0a3c78381228ac3081c31481f88ab323cc46f82a910d5154e4a482ed116911de7838476854f0a9c4a342d5854a0a8c44941f7814e07dc16a416982d221aa169c48909a50926013835e83ef07dc12482d2811b02340fc4121804204822a7c20d0ccd01ee07e807a81eb03d412545438a4e03ea165c2cb0499090e6238c2704c22d4a0eac1d50486009207bc309024600940cf80f7052515061368c8289672d6c1308c2e8703315412e8c16829722bc73b408f811e052c1c04081896602041d28e83145914f6624826d16a50a8625982a08a6711b42358c528a5f09841318bb68a57107c6f0451f89ca0a4a273c2d70b5a139a28bc4830b1d0a6640c82990fed144615881e48a1714ac6de45059c96078227ec2ab03c913ce27285fc89e30acc29f44df89be2e1a277c2870bf912de25b85ad07cd13b6651825b174513ae42a8853106e144441f44e99bce0b5c273c5b107cd13962b1855f07cd137e12d8c8e89b7160c2c485fc89af097458c44d581f602fa094c64f02d6059409444cb856e16142c685fc8117022c064446388c60b4a094c129033d1326665826d16f5092612483e6875b0eb468941b3915a0f9a072c1b301c913061408e4a895303c401244a7809e3b9a11fc481047d12364008101101d11c62378475167d0fd61fa85d288a713541b5444788ba0932208c14b082106760c8819d01c9110e052839d0122081a0a9c153033d0a7e4e2829f0bc101ee136807a87e7337c59583a507e50fee28380d71086233c1e443f387f6110c1f943cf888e12a41e7840707010fee06b80331d720eea1f9c0d700fe260c1ddc03313ad0dd61ba8443037d0dde2578376875b09b45c843ab972609b468b424f8a5a093a1b5c4c1070105360a6802486a3099c1348b64824f049c136825b197d0cd619a826104aa2dc219acb8304b63222197c26716a102e60728e6b01f602e2194c621088100a601483f280b710e421b818d1c45015e02d8057033d0c5e1d283c2842b184c20083fa82f305e432c42138cb607b63108e8483b3115c2a341c78cc238720cdc0f11421060e0788da4827b00f4082411b87c635ba086c03701ff35f419740ad835202b206fc26d1dc1003e0078734809300ec705400b8016012430b84ec816b09b45b340ad82322992031c13d021901263a480490fbe046c0248183037a06e405a80df00c6071c15b40638236060c05381bd004206ec00980ad0336018c07f419b815a060c08d80b501be0a5405382d900c2066c3e287eb0c0e04da0cdc6050f7e029c16c87d3026f0fe46f840ad8306046c05a80df052a02b400580a705b20c0c0de81bb0ed21d743b184e90c0a06ac189842f0a9a1a4c37981e90ece16742d0876f066a1d6206fc215054a0a9c3ae40b5823601240c180a705ee0bd405a81bd0042004c06f411b833602b409b822d0f4a046c3c7419b8092029c0568213033608b43f882f705de1fcc28887b6833701240cd829b05321daa0cdc04904e2060c10a82b90426029c17a82130306008400981050ef6029c0cd82f705de07b40ec87588587306c12e8c74842709c40248183026e21f415b82148093002c10981370306012416182f98c26373a161c021002604140cd877a80931d740d586131b9e065c0f487530ede01243b3406380c6042c03d406380c60974136847917e22d3c082816f02aa2c1431881be81ff06f407f421384261e2a10ac1bd187609746094213856227fa0c4c995189d060e23284530a8e119422981970a9104fe30983bb031e158207fc471154d02d63f2853b0fbd002e00584a68093106405382d9075a0624500400b80161d241e087ca801704fc05382f70016029c02482f90ef101260568049015e129c116800b09d2029c16c84290eee18244378d6710ca131c04a869b0d862d7c1b584250739012600584a7014e1d0402482f90ea1012627e84d7026e1d1405684e900921a643878717098e060a024cab10e7d002e3a480a700160bdc25387bf015a02bc11684e9014e0b64024400b894e002c05a80ad045a0554010801301fe0b0c082819b0edd07b60aa84650042114c0098f05020a1dbc2a1819a81ff02b4116878b01fe07660aa84650042114c00983251e0a0aac082854303361d54288876a833706f4080815196ca09745a740ff82aa1194010845300263c1408287590a861ee4080853b16c9037e082807a816b002c0aa82fb014d012643781891acd002e00583510fc9002e253860102a20afc05684e909fa) (ReplayFast.packedGroup 6 0x1246d0413d96b6099c61f404981f2000c01d8075009e002c007812300220c240fd831b05ee0bd4177831d009204f40378de300a6013c1108055027e050e2a28995089104fe1288e4f08ae117434784fa81f30af4072c559045502ee62f8bcd17f602046344051800600ec03a805300a202ec14840cb8156000a05ec003007602ee2fb8275092102e615e82b30c2615742c740b7970a096c64640a388de291204fc20709e2082203ec26700d501be182831b05de054a035c25b1829009e4ca8c3c8007009c1ae8027000601f41c1851c8007009c1ae8d99078a000c1ae80268007009c03e838300062c340358c730a3a0d64638846f18ae122401f807506ba014c6368bc51086196432d89310c42058c20584a304e203e4617406b804e0e1403e402780d6009c07280b71b12027c037406b80d6004404f80270006378c6d289950c1a07545ce409f804e01f41c48da280df02e403e4027813e01ac00180270ab2159c037409f80d6000c0a382bd0ace009c001806f932a347c68d8b3308de1224204406b8312000e001806f017601bc0354003813e000c037807d1bc60e146ac88f0813f01bc04f80a301770c9442085588147000c1ac806f00fa0e142e1409f80060d64037807d070a170c035c325000601bc1ac803f00ea014c027805106ba378c2ac84730a7e050c1de813f07820a62001c06f064a000a01aca1b0411000e01a80031bc602ea001c0351a22028c00184050ab1000e01a80cb00de01f4614847b00720cfc35086ab0da218d404f814b1432101c04881bb0196000c01e806b004a03cc0788c310dee304a04fc15d160d000e5a88c29186e2c1c1c48c3502b2000a01ac0a300de0d6c05e83a31bc6020c4b58405002215646148b07186e30ac01a846d067e1a84355861d0c6a1b941a58007178237346ee8b51065e115c0b4809f184d05a66d5859e817b378c00e80a3080a01bc2ac8c29160e00d461b846d067e1a9c3748011001e01f4512832f16a212e41c484070a1e30d2051cd99017a344412480bd108202f4065806f00fa15646148b07006a028c61c833d0d5618d46148b07006a032c7318bf3098a1702051cb07006a0ce435586a70c6a1ba4051815d9cc62fca051ca190712101c61a841d02ba028a05ec0bd1bc606dc041801100de01f41af8055075e01d401e832f1b66216c3098191118a093c0b48580865f15642cf859d0b0102f603e806f036e0e246f1808306be015403a803d017908464ca8584836f003c037807d06be01540138075007a06dc1d0889b0a5609642d741b7871202f621b889b0c2615642a2859e8173081c26282108107009c4b5881680df020c2bf808300de02e405e80e481730cbc1ad806f12d6020c03e800f1b460dec1c4821080df0cbc1ad835d0572020c182807d1b46368430c81b71dba286c1bc8f0d00de039405b8389083e14ac1b584bd08ba11842fe83d9050602e21bccde311d2207c1e088f0865f3664041c2bd10820af420282bd056601f4007859906f20dec008855d0612216c1978613086e226c0c6818f07120e0c1af83af09b622b40414599880a184c21b841f02e9130e1238292878b378c00e417586d612f446240838b6a16741498de5106901f60ba807d01060d742028da31b4236a41e2417581060d746f1807d02ea10146d18da11b52109440e88f10a12265469543c5884a20740ce41d5830a099c4ca82f519f906764ca8d2282eb01f40ba8295064905d6041835d03aa31c45868c4f18c230bc2368035067e01fc3558635033a020c1ae8c4f161a00d4638846d067e1a84498835b18ae05d415c858b144a0c020bac27102ea058c5e241759b9a0a040ba43bb84b6306a0eac08306ba0e6c0ea807d0196020c1ae835b080a368c6d08e41143607f4401857900720cfc35086a30d5a1b1c2cc83c507760e941368b56877709b45ac41d581060d741cd807d0106368c512840501060d74720854080fb378c03e801d0177370c05d880a836b09845ad407d80fa2904041407d81060d74041840500f90676065809a80fb156415e807d019630a458383bb1859028e0fe8c2680fb020c1ad82bd144a156403e40838986020c6e180bb1b32378c40540838b66130c0418d99057a374430785eb1b8602ec05b8e6b033a06d439c82791e1a028c1ac803f0c92075414888830b8507560dc8e3303aa0a3a2d9c4c30a3a0e3c05144f183de0bea1ddc3391c1e0eea261cde30986366400e401787720edc4b5818f0332005a261c00b1bc6028c01f8075094e3664512822910b6184c0c8832f0902226c12c8549090614a44568e9509e108a66cc82bd11361514114882311f223b41e0852e8147028c1cd44bf898612fc26d459d8c52284a051c0a306bd0e7e15e85590b3d028e6cc85af0b66216c309818d086e25f42e6839f0146160c159898d08ae14a44da859d052516ce72083988b5f0cbc15e822911e50cbe76f86130b260a7446282b280fb01f40fe832e8a8326542bc41518a822d8203dc07b02a10aee03a805300a2002c15d85af0b65165601c859489e70c24279447380a2014c0a18eaa829730e45838c29185e30dc23985010295170e61c8b07185e30dc73e8c2a8b830e846e180b70a5516fe61c8c2f0a0230da2cac033006e2bc214ec5f10bd2163a09fc86911a60a7446e40a38c26015429f8595086e)) (q (ReplayFast.packedGroup 6 0x12f41eb845280eb0e640ff82010156379c07c8075075903de2f985f7012502a6024835f086a1014023800303ba021c270809100e6002c228839500e201b427180a9003e17dc101821d01ee0ada048c04709c6000c04882b105560c1402c8da1063a0bbc45b8142812302fc202804700e6002c02480bf0006077427084d9056e139424d84e30a8a0164038806d012202ac0a0409180e6002c00a84e109b21394038806d024217a42198101012207fc11181f6812302441cc410183fa05fc17d409184060404048836f0246091c687412180e6002c18484f30a5a12dc17d811080b3016407dcdf70211016605f8405008e000c03881dd09b21384039800b00b102fe024835e812700f46d28e3701e214d202cc2b709ca093a024c04706b6011c0398059096a17dc023800303ba1384024864d0242021a024c0590926011c25a805500922b740b483b5017e002c00a8047000617ec27185450562024c0ff8201015636bc0cc4093808e000c15884e30732059c34e800b002a149c294885b0316063407d85a11282024c0fe819990960daa0b3c1091b4a03b40b340bf80b2011c02a8049063236640cc408780e216840f880be80b3011c039808700b2138c2c4898d115a055e4ca815680b3011c0018071010e0abc15881dd0016138426c8483044207dc26c84e1044607bc02c81fd08ae09340cf4221810e011c00180710562077411080471b4a212c07883208443088c1b781fd01e2067a043c4e30a8a021a02cc36f02420162043cd99010e0666023800300e207740cc81f7909615020ccc2b70016093c2b18198810f138c6cc804700060774113822303fa07bc038836f06da002c26382b7010e016424b824f0a7203e414840c1932a3142053cba104b6328200bc4f9014e17cc27a820302020ee400b81f70181087e0c7843e80e701cc001420d906214ec0d0c5e31065064e56b825d1565058e0b1886082ff12dc0c9824505ad05a61d784fa8203029c72d80910b21011e0238da1040236340238df71b4207f417b82ef02d205fc15684c71b46105c0d0889f034615dc47888d911ea040413b860511e506863fb8825091a208c404881b034217fc13b417f84920ae207ace67116e087c07a416983c236641b183ff0b56017205fc0bf0441053610d8458811b2ecc5ce8b4d168e2d6c5d6848b08da0834195405d8556141202cc059044d011e271816902fe0234271828b06d2101415e836306d20ffc20281fd040207840618e4b0982126402e8287002a0c44023814d028306c42138140862307a408483db1b4e14d20bfc4e1011a07f40bf40a983fa0804213838905f6379c05f80a882ff166c1b483ff06c6030c0f0817e84eb2244400822f0621023613a808c82d30da405cc4050a89023604682bd080a02e2046c1e104ea0dec055837b036205a4046820286f70da42028d5302120442046c4bb084e02321bcc6130a2d02360bb8db7011905a61b48405057a070403b828b0392073415b861306f2162c00a88ad043605a4101437983920adc7528613039a0a2c2de858e86d703e4013432f83c20abc725427586d2162c13a4321932a0e0216ec99518950a164ca8c548193015c14280c882ff16b4226845702fd0b264ca8b0a85330af4149c1c903c1073e34086730a3e0ada0ccc55f002906561108195033213520bcc2dd02f1053627082fb056e354c0e781d1002a139c6f3814c8327064c164829285173c7c005424f94b2042c09180f1052505e622682210332130c05f40c582f206fa060c0c10189067e1458995053105b61278ae082cf05b40b3819e8577099c1348ba485670f545f24291819e0a4214ccc9304ba3412067c2990a76251c4b68853019e2562099c5a702650a664a4896f12b6033c42a4291932a3412145c25704d209fe4ca8ca482c7058c460427589c61512129cb3116022cbc58180811665093e1348c94824b04941d6424b90e62452124c40506d108a644982a50621070e0e1851483ab2ba406a8b5a8387359425e40db81b60d2a0dbc8150a9620320c8c4cd037d05a61ca846882c70fe445e4147828e32220aeca8b0baa30ba0a9c48b1cb1052e12a810b01e232ca0a4c2691991051e12e8cee827f070c2a9413195f6096c58e407581f201d41368d07180a34340408bde824b09a42bd40f9826222cc49c40cd9a5a032e12e8ca2817b2c7c5a040a981260092041cd2304ba327203acb4916862e340408b8e80df34141368b8a809313e456e4003800602a4024404f829213a2024c049080a013a028c50116c5013e001803b00ea01541af8049072211a2024c0490152000a024c04906ba3664001803b00ea013c029800f001601241ae835900de02f40928de3102e020c110838703fe032c02888831d5e3aa44758ce919b60e9467040cb800600ec03780491bc60d0415d406f800600ec03a804906ba378c0658729070e129c1144049800602a402482b9064a012415c855901f2000c01d807500a6013c0088de3102e08840f781ff03f6092c75788d511c6033446d4049800602a4024813f1b42000c01d800f002201d40298049027e0bbc037827f0aa211da037c003007601d409f82f5009e003c00581230022094c037413f857a0142024c00301520c24001803b0016003c00880750246014c07c8049051611dc2f585f706420bbc724404981f2) (q (ReplayFast.packedGroup 6 0x32ec06b89dd164200140d841fd84fe32ec0d98c2501b20d6456041f79c5a32920d9c27f184a330c6f181b31582387478f865d0cf232ec2848235046e082c186884a836706cc6f18cc3184a01cc1ae81dd197632fc64885930a1215d442c41b39bc6309466181f7158201cc0d9882083ef30946618e1d1d9619746558679106a32ec1058509046907c623782131c39076623782131d75075e3198706839f038c00a41b7800e1c520d9c509197506c61c38cae835f0e4c59041a19086105432d8445093d067e25889c2833b0bb4174889c83330d4429e417b8bfa0cc4704817a8323092c15282a310f105fe11482d5054d05e600a820880df0aec037417788ea0642006c2b7001a0af20b9c0331af639e20b2c58b025905860b0816482d306a41fc854d05521c820b3c417110105961ff834f0e66087c1de4161869e17b42fb83ff107105766ef800301c5004e00980210215056e0ee8002829b17f414188b680cf00b4033414986da13e4277414385ea08220a0c6cd079104be24987fc824711d419341218826217208ec4810b1212fc0d940df81be331412d8bbe823311ec6cb410588960762080c25704d22b0207bcadf04ba2ada079cabf04ba2b92070cd4b04ba3302068cabd15c5033e31484470ac1031627f85b88177190436d8ddb1c3e222a049c47b08de3142048c257169d01c60e4836c80d710644b0405982ca041200ac4e30176016400a80f701760164158801509ba0344035401580b2002c26e84d909c2005407040598a8a016410080bb01e6033c049893500e202441c281fd018a2c543868bfb18d2209c01986bf0cc21a7c64140c584c62c1c5f98c2b185a11e401983a5018902466368b0d18ea30bc62b8479006615c40df865b0c42272c638407180b202ec0798093126a13741c2820103fa0b64263810100e202441f98ce481230c94048410181e6024c06784dd00e2051c29780f1071e011472e81048127024c079828504c608aa049c0f309ba024c038c32500e1024e07984dd00b207f416c84c70126040404840cf817603cc04580cf04560a14080811905aa251a067c10100b202ec079808b09ba07f416c84c7012201c40494091841a166c0674071812201c208cc56f0181040619280f38a8a0462064cd3d04c633a205dc003019202ec00584e101e502ee0648059040204042ac80ba82030c94064c4dd01f20164080838f023203242a2411981f213741c78da300d5040617b85cf00d503e626e801480b3138c02c40f781160e3c23440f389b20386241817280b3038402c847d001609642a2817b02e5038626e8059002a1514068c38f0193162c234405989ba0162054c0d315e9016602c84dd0152368403540bb82ba207a054c00b09c213642418160809f0084027409d80e63c7a02dc1bd0951016602d800300b202741c98368813b027402c8d98813b02a4271805b000601ac084809c8153016413c405b8152042402c8d9900b6021a054c0a900b23972054c0a9071e005405d40a980b6016413c80a8817f17b471040bb863e02a60848086813b156405d405981520d741c9838f1b42016403584e310be02ec048809c8177057424681b716f502a62718015015202fc05d8559103a024a05fc0a9002a042452c80ab023a109c2118dcf090e17b41de835b03c902ee18f810881530054043409d9096090a049c99519ad021e0438597099102462ac8ee910f9023e047826301a102361f2808d1025023e0a480d0811b15c42ba8d3e81170d740f2408784c2097c1318b9880eb17ac1624071922e20c2011c023075501ae0358881071e0052035c2bd00b7022c00a84d909c60e3c1c2806b08fe016c0fe893f068607841ae807505420c0405d80710ada25b442983c112b208e41db407583c2018414a82b701c205e403a405b802a022c49f838f072601ac42f808702b607841ae826b00b6058a043c0150726022c1a184d908fe080c49f800b03c20adc42584e503e2021c0918d0f048e16c2045c08b056e0724425408b80d6354c03d408187f2153408c86d907d101d60d088310ff2083441685ff07f234f40978c1117da34c46a38509034e153a038cc6517922fe40408c5a80db00dc0198af480d7042417c82bd002a0114505801500d6136423f806d06ba07840e08077021205ac0b28a5900160ffc75284e503920744064831107cd01b613c810880d700541c9838f00b30114084810b01de06c40bb404983960532023c07713d2046c4f7401780d62d4a00ac0470006138c00a809d002d00560238003002a024400b82b1003601642a04015808e000c04884f7008e01cc00580150a3601240ee84e3002e0ac415586530bda06bc0848da11b4608040fe83890a8201b427580d7132a094a036c19d04da023200bc0470006011c00b809100ea022c2708073001601242718071017e162c15b81cf0fc2048c1be8f12802f011c0018017008e024403a84e100e607dc534806d0be601cc0058a590b4203cc07b80ef08be0efa045c1dd03ad005e0488edf008e01241af800300ea024400d807100da0e5427084b50be601cc271808f002e080c27d808b08b6109c21a836b03ea118a047ca1b0a8101d602484e300ea15142c5835e80eb02a4023800303ba021c00f807100da138404880730016114427c84f7096a17cc2fb804909c6024c03a838d011e) (ReplayFast.packedGroup 6 0x7c0e18149037a09340b3811f0032285c2fb84bd075e166c082801b00fa03044ca8c5313ba312a0a4c52904a2007c2e8810f029205d425e859b02d105d6294824d01220a241118169902e06220a4c1bd0a5209342e8810f04a2007c0b385cb0b9205240c4801b0122053414481de82cf172c2e488c508ce05d20a4ce11029212f40a64105857a041470a40dd81ba189a0b0c0dd0bcd02462e585c904a501f601c803716a9005e00b807d0121041e10c81f881bb058414b899501ba0d5c1b040dd851a26540b0829706c2041c06e842f06b20d4c09583fd0dba0e4c1c386ad05b6223c1684107820e29a406e416182c20d8419983470c3a059a0b0c0dd06660d1c1c983870d620b6c0b482d080eb0fb403a83ee81bb26540c282df06c2041c06e890705fe0564218842f1176058445e40dd82aa062c146842705fe0d741a9817d0dce187406e824283170fdc13c418585be06141b0835906a60ccc0c582ff021205540be81c70dd5062e1c7838305b60b4444781c70d7d061614b836106660d1c35986b10c4a1ba435e837305a20e0c17f818502aa05f20c2c045085a087c52682cf0dee0b920bec42d083905a635e888e82cf1a8419c40dd886210bc1a4404b809606ba05dc5eb1299007604e801c80ef232403b80bb018b02746f1884a8177031405d40779e0a01da062c875018a0a8c48840bb81762444062c57f00ed02ee03b809d105621d40d380bb06261a6c0b38875018a22a403b84050c9611a420f817d123d031617c807681770b9c17488a90852249203bcde310ea01dc04e818b1222248c2148925109609e41ff891d1de205a203bc8a9031a21d403b89251242062c488809d10560e9c34b81ab1246003444d83f707fe02ec48e40779242062c488809d10560e9c34a870b0d2606ac425807712461814175818f030a037448c816103d2247448f842f0a9a05a420c80c51401061604e882b05d606ac302841f030a247c216824f0289063e490818b1222027441583a70d2e1c6c49186050a1a15f448c8161123906360c8818b90ea248c30c832511920aac47f8d991ba6373c1fb8925041e22a20c2c417083e280448f40b592ee25b2006c197084a138c05a860f068210dc2a3843d031a062c21481090a86063c5548dd31e16002c2db83570686011c1ae8185001a110c01241858a8e14a4147887d06ae151c294810909be0cd405b850109a21c14310808b0a0206144bd8b7e83a32d8c1368c84816b138c2128dd30c1e175c2e981d10596074c0cb817f056e02d404a829984b6001205ac25d0169074e214810883a3109430783411552002c1fa8df31b96174c2148dd310c6065c21b810906ae126c0e981d1102e0e7a148c0d30e210a2e14082ca82f704240ab4047808e05ea143c0470bc90536023814c8293011c0a4411d808e0472142c0470a1504a602381288507011c265427f808e136a02bc04700ad09de02388ac84d7011c3274265808e1462129c0470bf9093e2b480c4849709541308b74849309541308b6a848f098c04a41b783de0812061ce4b1ad2030a0abc157172905e606a81b70e0d055e5c88179152a38740bc8157172e2a54280865b0c4225e4113c445035908061138e03108505e65c8817917160d645c68157172e140473e897b15de1bfc1c386cd062e2e3a044c66b126202220bcc0391332197c3548157067a2e5a0abc157002a01cc7304157932a2e2a03bc2fd06062442026c47508de3202023cde3008e01dc0e0830b060a01340f08073109501366f1804706160c144054047848e011c10089fa808f29a41248997006627d434f86590c3a05e44f0815700ee070418483050902390c77e82b5009a24fc0234201861e0802124c07713ea29a44cb856701fd05e6183830904aa277c4e0825513be0c3c12489ae81c7038c0bc424984ca27ea07cc0f90411091e4d782470bf209b44fd424784b6277a081c3b3073900260048102848b144c410424386ae0a5a11ccb1b02562a2211bc4891396028c37c80011d2508ae157800280bb01740f240138026093a101c32f03c903d673480f480fb0b6403e40e38412038c101421f808a235a0ffc299056d038e03980e282bb0e540ae419d833a239c17388a281c707fc071405b8aaa016a0c3c46f08f6347a0afc26d1a5502560af818715fe2ef404a8aa506b201cc5d58bb7002a2efc0e7821e83e31be430e8d5a839f14041d28d7903e21c120c3c095154a073c5d8835900e62eac00a8187177d073e1c281cf177d08a60398014839f2ef45db8095154a39f41ac8baa812b2d945de809515fe0e4c5df8bb71c3a19746b88d79043d025604a8229177e01840e7422987f62eda0f8c6c70785061e2578bbd176e273c7234067809600b403381bf0e2a09ec0f881a70cb2181473a8186844f11bc28082218d6a105210fc3871761084e12a8004841b029402d417b8bd617c42fb817a840309744ef41f99cbe07e20fec09d002903be12d8b0480b303bc02c41f78066271c42140ff806603fa0d8c56d1c7900160fb803900663294590800507263312002c1f7198611bc0028bd7091632ec28084a10dfa35c40198b21007232946618cbb1af206c20fbc00517ae330c2458cbb184a06ce6be898a835f036438a4005998611bc0fb8005198a06cc6128cbb01ae06ba002c1b3184a330c13f81fd1956)))) (q (q (ReplayFast.packedGroup 6 0x1560fd8c091a3e04f40448be28077044c06e8ccf03ca015401d826104aa2e741068c9c822704f405a88f081bb346c09e81fd0c1a347c0c38e8503b21c045ce8661148e29a459940b583fa1832058ceaf0b7d02b6130825516ed028653480e280230424008409985ee151204bc04104c901c654b825b1565014e4788053128a01c46e9896e80e3025c0298f051289014e0a6807112c60c3402988bf112202644b68117016204fc160896f1562180c34d80ad0c26192c1fb8063031d0266448807112c6014c05088be80e3051403880978b6e014c05a854502120b0404a4071828a25b40a186930c0e224417e830d013a214402988bf03461f744b7811703fa042416082b705ce01c40b082f3127a04ec6fe80dd012e026408981150c361a84381833b09a200345d1411780a6045a0a2c053028a25bc08b80b19122014c45f82af02120b0449982e70162055c179893c828b014c45f8ebf0d2a1c2c3098401042a14dc0a2818f9dca25a20a1c60700a63c5445f405391220274428842912de37dc0298944802b027400a814280a70be44b6805312c60fe42d2414d8546224208bc109058200a2058c13b054606941738117047609f418a85db0bba09cc0a64071815e02c403b807112ad056626b8b3c80232074008809482931ffc5564073829204f201cc03919f209840ac8094807301cc0058039031e2fbc0ee800e807334b401c8c8502b62fbc6a5848b036635020c7c35d06b2352469a8d4b031a35040c88095190a246c37c861d094a063a0c8cd4b06b234d42448d41006e06cc642418f8236350a0acc15903362654696418d88ea201a029c3ff04f100467778576801f0044007803f00a60092044c4b113860224381418b840a05bc103418984d235420a6c2e10299018e1768062830311d46ba417b80323612082c039020904760dd811c82cb0104505405b8e52010402d414789020592099c1b312360e940f8410f9d1e3ac2020c1fd008201141048a1b074101b60ac814680432a1c2ca802106ba05ea010c021006e00a40198595150e00042b3835915e62bec244846f09461be430e834d07c20f8c57b83dd04aa2baa010c595150e00042b38021021e04cc1ac806d02f600dc0198af715f62bcc57e847107c614042448371069905ee01b8f2a826708a4543410f8b2a0d745434021950e00841ae859480431654543817b021e0a74010855b026500862ca8a8702f6043c14e80210267184c1294021950e16540bd85eb050a00842ab83d9021e0a741a0851706fe107c207410f84fe160c11f83590b4e043c099417b8b2a0c640b9c00d047d053609d848e826f11d40d040138452004a05dc3290e09021e53482088027082453480130176021c240812d002605ca05dc35d08d20d7434e80bb02ad004e0098109026d02ee1c780ba826f004c0398157002a02ee09085130581004e009835d0d39004e1ac835d007e01cc030814d1b320adc090851302b60c8c0098157058210a42a281370221004e08480bb002504de505819904ea25b44b18137128905ce0ab82611cdd04f60b9813d02f631d40c4848102e62d6c1dd817d8a5200642a4417b85c605ce0bd8c6d18e205cc2b3856d18ea074c2a2417382e605f460d4173831205cc1c78c6f18e211bc12e8c7507260e145868c6100fe060432c865b0d5a1b443108a21094631ac22289a91b5906060c4817307262c34019869f18e105ce0b982c302fb066c0c44173831214dc6398c7108de03f40be8c6f072201e41c18b0d183631840c0807f095e05cc0fb8123082a068c300825704dd05f60c4804502fa074c0c484810a92149420b854504aa095c6178c3f04fe12042a4852508ca096411f8045142239b40848a5904d610440b7810310e106066308c73161a210c03f837682f705ec259818118ea05ec5ad858b027a096c2a28019183506162408efc83030b8c0bdc18902f6066c161417b82f62d6c0ba8c2f0312011412a817d9416306a0bdc189090203f40da825b185e059460d4175821210a44274169821200a206bc25d1845035606a816919a20e4c06b40d58bea33cc06a8ac519d233c406b838719c212bc6fa835919b5035e6198b2719d2035c678850901aa2b140fe835919e6336c4bd81410dfd05a619b85f481ab33c40fe8cf319d201841b482011c3a2c9c32e8d711af203520b3c48d1bf608bc16041619dd605ea0aec26704d202520acc2630425053600a815d0a39052659e80331a7e1a7c32d86211a82140c23a8220801318cc31d8159001103561c38ce0818f19d40b04029932a2df45a8802915262e0c5c2835900e62dfc0638015170d031e284897b039e1bfc5c086cd070e1034576402980522e145c180d900c2142406381e5048900a65c28b8301b214241c9838515da2e0403f80290c5e1b1c1e4406981b201a2003c0d508ea39e438a865f000e075a08fc4570a4a1c8c0ed4079808a14a4526842b07d5006e03c801a821f060429383de820b00b43fa40a983aa036405440e584c2091a00fc6b70d62198435e8374803302742e7801f003219fa00fc0190ba214a40de848105e60944126810f003e151c0b3839c8123046c57b401985e60034294825105ee07ec00f85d1021e09342e585c9037a0e5c0e18167003202440a682890446077c40b80e4803314a412881fb05ee17441cb85cb021e) (ReplayFast.packedGroup 6 0x4ea047cde3025d01fe6f1811e80d704240fe80ab041205ac05581fd040e07f40358171041101ae6f184290a8a148c0fe80c90902011408e8549050e040c10e8f1280a7378c09e8a6900a601ac0a84079887202fc21b407584022ba2035c1fd00b7140400f404d83fa007c6f1813d0a02014a019cde3021d001e003835d14d20d6c0fe801f132a2c2c6288c4b0066277409e400783fa29a4003403d83120b1c014c2570009001e0038537005207ac0cd82c88053001c12e801f0052066c01e8c208053001c29b801f08ea04f4421865f0c661aa401489db1cee055402d83808053210c32f86a907522aaa003c01f0052001c641803d840204f2003c1751bc60794478801f027a001c0a440299bc6007c58a81751622079447885010279007e00f808f009a2abc01e8029190a05d461c82551416308a014c04d155e023c01e80d4803f0134557899518a6007c1ac8c5c803f0134557899518a60d140148c8500d60e0c1c8813d18ce2c4c1d2803300fe098c61c815b003e024a035c99518a6023c03584a518ed01ae1a283cb00ea31ec1f18029190a32042b6888112c900a663d899518a60134557835918ba035c63b83e3005231fc13c841b08d201d40a7811700d6058a014c0d718ee0134557899518a6023c1ac8c5d07060e4403c8c671626308c019807f01d600a45e5815b04aa30e206bc99518a61294047404d81ae2c4c0268c811c3a197c31981790279035e534808e81ab282c06b408f86aa023c0e88637011e0744240819714120d52047c99518a5023608080a080530cb430f811a8017002c6148cd303fa335401d842104022c8c05581690a0600dc75d81b30cba1114311400b828a002c014800b01ee14042838c368107140405d8d7880530d7406a8ceb08d600a4020835919b2020c11b83e107c6023c6df8ce68107159c0468481025a3532014c0db005233ac23580831d75036e0148567011a120406d4083810633aa06dc33504ce05ec009400b828a07f46768cf70016338c1ac8cdd091230e426983871651002e0fe8cf719da002c2378c39126a33742448132801705140fe8ced06b233741d2800b17b6036c10581231871051656181fd15922b1c28081e5022500c66f18144801300c4004414b932a2e82028ce9900a22d82091cde300ee23c41168122813b15fc00ecde30039011e70e8e03008d0146028813c801f16a4751400b813a002c0074145813a059a0a1c00b06f104fe04e8ed6827702743fc412f813a20c2012c00b0049048e04e881e823f027442b400b813a002a08bc3d312e102b605684de822b0284076801303fa281c681410b84c2055a050cacf021607f456980e3070e2b3425780a08227378c478410b9596281c07640fd84b6055a050c0ed08de140426787090cc23aec050815681ef378c02940ed81ee004c07640f781ee07f468c40f781da131c5688121035a082425783871a1503b64ca8d0081d304ac0ab40dd932a00ea064c1fd074102d64ca80c915ea02d41368b3c816b07f405a40cf890205f205ac209166612040648af502fa02d2064cb3300822cb40cd8257163102d612d8b18814712242458be0812731741a58bca80e7028c0398c510ace024c625848909461c04330826116aa29a473c8b0a814701cc614807318a207f42998c4b0912159c01d8c530a02127437c861d06c6056c5e18e7d145a2c2c626838b110101ce6f181fd0c1a014a036c47903190196067820703ea1152023c46b0d6a05da020c03b008201cc02381fd02b6019456c8d3b1a7211ac09e8d450df606b432d84450c4235ca032c175021205bc1ab819b02b607f414a80fd00ca2b7c6978d3f031a019a032c35703fa03dc0ac825d196e32e465380650279011e01d80410146066c03681b9008a12040be8047016a161c0848a1100b22964736816b085203b42b2811f0a9102d60068544814700ec03980a3090205f4659807304aa0352051c0730191020e32d862113960d6466c4041808201ce1fb805594363974084404180760114020805500e62f64505825517a901ce02a804500e633ac5058255196d01ce039835d00aa011450580831586095455b408380e6122c02a8357005a020c051846f01fa0a6c0338cd88107122c237872f1262196437d407380aa01140a580d480ab07f402a8d3917d634ec245813d1ae602243808c0f0cc207ec4218b3a80ab042405581fd02ea01ca020c03b008a066c50d8109021609ac08480ab03fa010412e8cb880831294020825d19610106022810b01d229641ce804104ba2f52020c04104ba32d2020c53702b216ec42181230cb2097430e86d1079e0e8c1d8834b194d00ee6f1813d016a00ec59980411a3e061c478813d0416291c119865d0cb60c3433c8621046a3a1c250844101a62f8c242856715aa0724546829f199d00ee020820b1a3e04f40fe8d210c1a00ec478805503ba2f8c2458d730df21c0449886611ac61a7a02ac05503f633f402081ef1a3e04f40fe860d1a4211ac1058ad5005a1bec33b865b0c4212841868445087605da02ac13d008207f43068d21041630240f181808083015467e8efb03fa01541048cfd0156010412b8a4d193901560fe80dd00aa0e841cd8207025e396c31482cd193a09540418ccf04fe36a202ac1fd1a42044c06e803b00aa07742608c9d01060da412d81751739)) (q (ReplayFast.packedGroup 6 0x99c12b8a908027000c0008a9904b62ad2002c00304d200a2001c011000a004c00081e503c213f40fe80330046000c6ab80208047038c002800103ca13f400181e0800b0044002801303fa00dc6ab80330043004c006806d00a600040ae8023014200840348124806f07f41048005802607f40b280cf000a00dc00081e503c20a040fe8065040e18a40f98a71089e050c6a94037800207940f08281051607f4032820704360a0a019c481006500ae1f581971c0d009e05780b30135008607480a080270044010802703fa004c0008293036e2702009c01303fa008401580f114fe03e2015c119000204140ae806f037e02840ab865f0d5200aa013c027002100ce09681971411009e0fe8021004e03c453f8208804f0004082801303fa00840f08495098206fc32d89950c42009c1338b5517362e8c74e8ba0804f03b40138d031d3a33ea010c165004200041b44021801e0404009c00103ca0042007c9950af207f433280f680070c6c18e82ef01e900060008a690005000600081fd001e004c1338084801f000400780ed04ce052a007c07d03fa000402d80610066003c010850301ed00860fe89951745003e24a800100c200dc1338ebb0cbe196c3548621022a140c0898e8703ba385c5ee400383fa0824000c001000e0152000c00103fa003c0678003044a02140fe825b1a9e03da001c001001e05cc00180cf004200e41ac835d007e07f401d8051022607740fd81951b32031201cc04d078d00860008003001e033c0fe83590072012c028811303ba008457d8bbb07f60892010c1fd00a211bc02f8021148e080432d81ed174d008623781fd00a20d7405a8ae715f22bcc74389dd0df2008430e81850121017e57e8bb505a62ea2025c03903fa096c01d8b1d044a0fec660403b84b600dc237869f0cb6188401d85030226076474381dd17a500ee65c891b195100e60fe801f078e04f410080ef15d100661368298801f07f40078005800a014a007c1fd001e001600280f6801f07f406b400b80ea04f2002c00f04da3a62001c00103fa0cdc030800b04aa09841ae8003007602b45b98575066a08040418aeb070e2dba001c00100c20cdc00580cf01c900064ca800103fa000c00c804b00c601ac08c815b00be00e435d80730566001412e8b391a5639e42818152800b00142b68ca08073032c01c407380e6097459c8d2b01fe2fa2031c06b0641012e4ca800100060184019825500c607f46518c9f011207ec5ff84b1194215d4281804a8113000400180610066095403181fd0145018e4ca8c168033000c0fe801900c6022c4ca84ed014e022428187010dfa07ec3308d710d3e0604715408b83fa0064001849500c616540df865b0c422654044c49509da029c28181131d0e07742c640638006084200cc003132a0272001c183132a022c05880190a8a02dc04580630162056c0fe8567045627040fd82f10172000c06a8b4b168a02245d0400383fa000a05ccba31a5204345f340b183fa02c407b4063800207f4030803304c22e8c23a80b70116018c5d08503088207ec37e83cd169502de04580b9016e00640fe8545045618a44e040b783fa02da05cc08b000207f4030803304c22e8c57884751cf2196c3108ba100c626b2045c18300fb26540fe801f08ea01f40df808b0cb6188462881fd02b62f0c0018e868117265404540b781ee2654058c0b90a062e8c13680388147018400582551946327c58b8ca10aea140c09b409d80c20924005408b80c2002c1308b5480e7328458b80ff17a1018e5d08575173d016e12f810a8077092c05b40118022016c018819d007621ac01888f5113e044c46f81a9013a366c30984051dca23bc34d864b00c5016e17c803b90d6237c47982a9022607f401d40119bee004201dc2bd0161007603681be800f03ec003801d00020792003c01d00760abc00081fd000e100c7368109018a02ac0818129041100ee000800703fe031200ec01d000d00d612d8aba802315fc0188545002100c60fe84291136374c07b8109032e05fc0288001016200c406d4033932a002a001c003007500064ca81fd06ba00ec001800100c2002c1ae835b00e60c9401940038cca3144284805a8003000c1ae80dd03fa0d6c1ae8001003e0b74060897b0e021984045800700f900061ae835b006a07740fe866503fa12544ca8a69000207ec08b80a3017606cc37e80371ae22e8c0ab84d102ba16dc42741179742099c0764001847a028c05d81b30df200047158037126207145a240b982be2e8201ac1dd03fa0e8405c803503fa12542ca8995037e183432d8621017634a41fd8b348177028c25040b983fa007c16e80c112f61c0407c866114361654045c495037d012e05d89c2801b012c09e808b0172003442740b980960e4c19b80f71d4609b4134805100820482045c3910116368c00e408580a203da025c35d0172014c1c980f70b521424283808508f2012a05cc00d0171012e02583571a65043e06d83668207062c10c81e081b7040c0fe80db092a26540fe801f027a14040038aab16aa080470e82671616197461e81fb1ae235d45fa4103800e2d8413380ed078e0544080c019109d036e09e80db028e01ac0fe801f01ee14041e340db83fa001c02980d781ae2c541368ae881af04f400f820102a103566f182c0817f378c09f40939bc6) (q (ReplayFast.packedGroup 5 0x7f40018001066e002403580d1005a007432f86cd00160034007c0410a0e03641e4400d80060382005c00307a1002600381fd00060f1c014800d08ea002437d865d070e35c411281390a6100260fe8007001a002c004400d800635b2005c029000611d4421865f0c6605e41124009800604c2003c00703fa021c0074007801207f4006800b000e01ac534830d08de000c00089b100261a7c1b2865d00ba19e410586770462140c05e80d301e5002e005800d8012000427e81e1001a29a418d804500b2015c0fe801505de081c04b8555020d003600680090002144404c8018801300240fe80030002005c035803d000a023470e816d0242197c06c8140802f00240fe800f8036003c00b401b84ae03f200bc0031932099c5bb400f8042387432d86210006005c01681110a0611041f8804680130004007800906d1004e0018320801707f400d8001020a1a7c32d86210cbe1aa400186d70b0a00ac2764009801229a400480450002078400581fd040e0864024826b0062027a005c1fd001201ac0628003066e007c0f58201008100260078019090200040f080030012010c1c8838703f602ac052800b052607340e58025009e0bec0cb82b6801705cc00081e106ce01e40614009801e006400081e103fa081c0048293039a086c08e82b680130004543869f0cb6188432e8d710cb2039c0f3800f003205cc0f0846f03fa002412d800b00662a3c01a85031aee14840758a9b1cb60afc12082711c963a14009400b80022a1c34f865b0c42003c00c81730a6e11bc14a80670016008c00081e103fa0a5472582031ad23a640548093011e01fc05f8080804711bc14a806703fa00ac5d4400b83fa002c00f400980ee0c0c0008a870d3e19746b8865f0c6607840e08003001200cc0118aa71512270c0138e3d095612b410b85730ad6031a004c001150e1a7c32d8621000600246d48567040609ec2208c190a0632a2004c001150e1a7c32d86210cbe18cc0018009006e024c0958239052232f201bc00316ee00ae28182271ae5002660e8b05169e307c0958008803311bc0fe80030002006406f812713d601ec04a81b10df5003e0068007001e268400081050d3e19746b8865f0d5211bc0fe80c903f600ac12d833f00061614276819f169500ae000810508de0cfc001858509da067c5ff401b932a00da006c007000207840fe800d0072162c427802b0b9609dc1ab801b021d00e60008a870d3e19746b880030032037c03d80950a06097457581370a76134201bc003000201c201ac00300022a7412d8ab88067000c0008aa28053000c00081348047000c0008035153d008600180010142) (ReplayFast.packedGroup 2 0x4400081e5000e002400185a301da01ac002400983fa0024005806b001a003c009400d80060004006400f83fa0024005806b023200b40df865f0d5200bc005806b001207f40018381023200b40df865f0d9a003a009c99500060332006c9950325002e0048007000626540534009800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19848 : (runProg 6 (evenMask 217) (s19848,get4 s19848 0) p19848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1122 86),Z6406,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u112 Z2274 112),Z7424,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z213 1),(R Z4988 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R Z6703 u116 116),Z1369,Z1369⟩,⟨(R u113 Z2575 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3574⟩,⟨⟨(R u26 Z471 26),Z5440,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6922,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2871,(R Z7694 u116 116),Z2871,Z2871⟩,Z3800⟩,⟨⟨(R u15 Z730 15),Z5994,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z7110,Z1923,Z1923⟩,Z3100,Z4182⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4781 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1176 u88 88),(R Z6506 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u112 Z2377 112),(R (R Z7498 u88 88) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3320⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5070 u20 20),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1404,(R Z6745 u116 116),Z1404,Z1404⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7594 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3632⟩,⟨⟨(R u79 Z551 79),(R (R Z5491 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1654 u88 88),Z6970,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2932 49),(R Z7752 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩,⟨⟨(R u15 Z759 15),Z6070,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7134 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u63 Z3140 63),(R (R Z4444 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4846,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1261 u17 17),Z6566,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u49 Z2509 49),(R Z7517 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3434⟩,⟨⟨(R u79 Z341 79),(R (R Z5176 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1469,Z6817,Z1469,Z1469⟩,⟨(R u113 Z2743 113),(R Z7630 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨(R u79 Z645 79),Z5700,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z7036,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z3012 u106 106),(R Z7832 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3978⟩,⟨⟨Z917,Z6242,Z917,Z917⟩,⟨Z2040,(R Z7308 u88 88),Z2040,Z2040⟩,Z3200,(R (R Z4528 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4914 u42 42) u76 76) u106 106),Z141,Z141⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z6634 u104 104),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u113 Z2536 113),(R (R Z7539 u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨Z390,(R Z5262 u20 20),Z390,Z390⟩,⟨(R u26 Z1506 26),(R Z6881 u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7662,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3733⟩,⟨⟨Z694,(R (R Z5838 u42 42) u106 106),Z694,Z694⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z7092 u88 88) u116 116),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u127 Z3061 127),(R (R (R Z4096 u42 42) u76 76) u106 106)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6354 u88 88),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2189,Z7353,Z2189,Z2189⟩,(R u63 Z3237 63),(R (R Z4667 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4751 u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6418,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2300,(R Z7446 u104 104),Z2300,Z2300⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,Z6718,Z1382,Z1382⟩,⟨(R u49 Z2597 49),(R Z7571 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5447 u42 42) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6948 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2878,Z7707,Z2878,Z2878⟩,Z3817⟩,⟨⟨(R u15 Z741 15),Z6010,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1958 102),Z7117,(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3110,(R Z4224 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4802,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,Z6538,Z1190,Z1190⟩,⟨(R u112 Z2390 112),(R Z7502 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3352⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5095 u42 42) u106 106),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1413,(R Z6794 u88 88),Z1413,Z1413⟩,⟨Z2700,Z7603,Z2700,Z2700⟩,Z3639⟩,⟨⟨(R Z562 u76 76),Z5506,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7766 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨(R u15 Z764 15),(R Z6090 u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,Z7143,Z2001,Z2001⟩,(R u127 Z3154 127),Z4466⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4856,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1280,(R Z6575 u104 104),Z1280,Z1280⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7521 u88 88),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3454⟩,⟨⟨Z349,(R (R (R Z5215 u20 20) u42 42) u106 106),Z349,Z349⟩,⟨Z1479,Z6827,Z1479,Z1479⟩,⟨Z2755,(R Z7636 u104 104),Z2755,Z2755⟩,Z3691⟩,⟨⟨(R u79 Z656 79),(R (R Z5737 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),Z7071,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7848,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z4022 u42 42) u106 106)⟩,⟨⟨Z948,Z6290,Z948,Z948⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z7317 u88 88) u116 116),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,Z3210,Z4550⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4929 u20 20) u76 76),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z6642 u104 104) u116 116),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2541,(R Z7545 u88 88),Z2541,Z2541⟩,Z3505⟩,⟨⟨Z406,(R (R (R Z5285 u20 20) u42 42) u106 106),Z406,Z406⟩,⟨(R u26 Z1513 26),(R Z6887 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 Z2815 63),(R Z7668 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩,⟨⟨Z707,(R (R Z5844 u42 42) u106 106),Z707,Z707⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z7096,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,Z3073,(R Z4110 u76 76)⟩,⟨⟨Z1038,(R Z6366 u88 88),Z1038,Z1038⟩,⟨Z2214,Z7361,Z2214,Z2214⟩,(R u127 Z3248 127),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,(R Z6438 u116 116),Z1136,Z1136⟩,⟨(R Z2344 u111 111),Z7482,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,Z6735,Z1392,Z1392⟩,⟨(R u49 Z2610 49),Z7577,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨Z512,(R (R Z5457 u42 42) u106 106),Z512,Z512⟩,⟨Z1624,(R (R Z6956 u88 88) u116 116),Z1624,Z1624⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7716 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3830⟩,⟨⟨(R u79 Z745 79),Z6027,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1968 102),(R Z7121 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3120,(R Z4248 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6547,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7506 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u15 Z309 15),Z5135,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1438,(R Z6805 u88 88),Z1438,Z1438⟩,⟨(R u49 Z2707 49),(R Z7612 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3645⟩,⟨⟨Z589,Z5606,Z589,Z589⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6993,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2956 113),Z7790,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z6130,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2016,Z7151,Z2016,Z2016⟩,(R u127 Z3165 127),(R (R Z4486 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4886 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1286 u90 90),Z6599,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z7528 u88 88) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3462⟩,⟨⟨Z363,(R Z5236 u20 20),Z363,Z363⟩,⟨Z1495,(R Z6836 u116 116),Z1495,Z1495⟩,⟨(R (R Z2777 u22 22) u38 38),Z7647,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),Z5751,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),(R Z7083 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3036 63),Z4046⟩,⟨⟨Z952,Z6310,Z952,Z952⟩,⟨Z2121,Z7322,Z2121,Z2121⟩,Z3222,Z4648⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4954 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1341,(R Z6650 u104 104),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3525⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5295 u20 20) u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 Z1534 86),Z6891,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z2846 127),(R Z7679 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨Z716,(R (R Z5852 u42 42) u106 106),Z716,Z716⟩,⟨(R Z1892 u38 38),(R Z7100 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3087,(R Z4120 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R Z6382 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2238 u111 111),(R Z7398 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3253 127),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4771 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z6482 u116 116),Z1167,Z1167⟩,⟨Z2358,(R Z7492 u88 88),Z2358,Z2358⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z258,(R Z5054 u76 76),Z258,Z258⟩,⟨(R u26 Z1397 26),Z6739,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2636 113),Z7586,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3617⟩,⟨⟨(R u15 Z519 15),(R (R Z5481 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1631,(R Z6964 u104 104),Z1631,Z1631⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7730 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3858⟩,⟨⟨(R u79 Z751 79),Z6050,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7127,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3124,Z4424⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4835,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1235,(R Z6558 u116 116),Z1235,Z1235⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z7510 u88 88),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3397⟩,⟨⟨(R u79 Z331 79),Z5147,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6812,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2732 113),(R Z7616 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u15 Z619 15),(R (R Z5656 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z7000,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u26 Z2972 26),(R (R Z7824 u104 104) u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6150,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7166,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3182,Z4506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4901,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1294 26),(R Z6618 u116 116),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2532 113),(R Z7534 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3488⟩,⟨⟨Z372,(R (R (R Z5251 u20 20) u42 42) u106 106),Z372,Z372⟩,⟨Z1500,(R Z6864 u104 104),Z1500,Z1500⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7653 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3716⟩,⟨⟨Z689,(R (R Z5821 u42 42) u106 106),Z689,Z689⟩,⟨(R u100 Z1848 100),(R Z7087 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z3049 127),(R Z4074 u76 76)⟩,⟨⟨Z967,Z6330,Z967,Z967⟩,⟨(R Z2130 u106 106),(R Z7336 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3229,(R (R Z4656 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4964 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z6682,Z1362,Z1362⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7558 u88 88) u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3547⟩,⟨⟨(R u65 Z452 65),(R Z5310 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1546 86),Z6896,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2852 127),Z7687,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3793⟩,⟨⟨Z722,Z5970,Z722,Z722⟩,⟨(R u102 Z1899 102),Z7106,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3094,Z4158⟩,⟨⟨Z1075,(R Z6395 u88 88),Z1075,Z1075⟩,⟨Z2252,(R (R Z7408 u88 88) u116 116),Z2252,Z2252⟩,(R u127 Z3259 127),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4748 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6410,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u100 Z2276 100),Z7429,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z221 65),(R Z4989 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z6707 u116 116),Z1371,Z1371⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7565 u88 88) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3575⟩,⟨⟨(R Z481 u42 42),Z5441,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6936,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2872,Z7695,Z2872,Z2872⟩,Z3810⟩,⟨⟨(R u15 Z731 15),Z5998,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1955 102),(R Z7111 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3101,Z4186⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1177 u88 88),Z6514,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2378 112),(R Z7499 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3322⟩,⟨⟨(R u102 Z282 102),(R Z5072 u20 20),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1406 26),Z6746,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7595,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3633⟩,⟨⟨(R u79 Z555 79),(R (R Z5492 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1656 u88 88),Z6972,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2940 113),(R Z7753 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨(R u15 Z760 15),(R Z6074 u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z7135,Z1977,Z1977⟩,(R u127 Z3151 127),Z4448⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,Z6567,Z1273,Z1273⟩,⟨(R u49 Z2510 49),(R Z7518 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3437⟩,⟨⟨(R u79 Z343 79),(R (R Z5177 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,(R Z6822 u104 104),Z1470,Z1470⟩,⟨(R u113 Z2744 113),(R Z7631 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩,⟨⟨(R u79 Z646 79),Z5729,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7057,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z3013 u90 90),Z7842,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4002⟩,⟨⟨Z936,Z6250,Z936,Z936⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z7310 u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,Z3201,Z4534⟩⟩,⟨⟨⟨Z152,(R Z4918 u76 76),Z152,Z152⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z6635 u104 104),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u113 Z2537 113),(R Z7541 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5265 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1507 26),(R Z6882 u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7665,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3735⟩,⟨⟨Z695,(R (R Z5840 u42 42) u106 106),Z695,Z695⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z7093 u88 88),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u127 Z3062 127),(R Z4098 u76 76)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6358 u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2191,(R Z7355 u104 104),Z2191,Z2191⟩,(R u63 Z3239 63),(R (R Z4668 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4753,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1129,(R Z6422 u104 104),Z1129,Z1129⟩,⟨Z2318,(R Z7450 u116 116),Z2318,Z2318⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z232 65),(R Z5009 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z6719,Z1388,Z1388⟩,⟨(R u49 Z2598 49),Z7573,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3593⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z5451,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6949 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2883,(R Z7709 u116 116),Z2883,Z2883⟩,Z3823⟩,⟨⟨(R u79 Z742 79),(R Z6018 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1959 102),Z7118,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3113,(R (R (R Z4226 u20 20) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4806 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1191,Z6539,Z1191,Z1191⟩,⟨(R u102 Z2394 102),(R Z7503 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3357⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5099,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1425,(R Z6796 u88 88),Z1425,Z1425⟩,⟨(R u49 Z2701 49),Z7604,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3641⟩,⟨⟨Z580,Z5507,Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6981,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2952 113),(R Z7767 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨(R u15 Z766 15),Z6099,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,Z7144,Z2002,Z2002⟩,(R u127 Z3162 127),Z4468⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4857,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1282 u90 90),Z6582,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2525 113),(R Z7522 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨Z353,(R Z5216 u20 20),Z353,Z353⟩,⟨Z1480,Z6829,Z1480,Z1480⟩,⟨Z2764,Z7642,Z2764,Z2764⟩,Z3692⟩,⟨⟨(R u79 Z657 79),Z5738,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),Z7072,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7852 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4024 u42 42) u106 106)⟩,⟨⟨Z949,(R Z6294 u88 88),Z949,Z949⟩,⟨Z2083,(R Z7318 u88 88),Z2083,Z2083⟩,Z3216,(R (R Z4622 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R (R Z4930 u20 20) u42 42) u76 76) u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u26 Z1307 26),(R (R Z6643 u104 104) u116 116),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2542 49),(R (R Z7546 u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨(R u1 Z426 1),(R Z5289 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1516,Z6888,Z1516,Z1516⟩,⟨(R u63 Z2826 63),(R (R Z7670 u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3749⟩,⟨⟨Z709,(R (R Z5845 u42 42) u106 106),Z709,Z709⟩,⟨Z1871,Z7097,Z1871,Z1871⟩,Z3079,(R Z4114 u76 76)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z6370 u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2217,(R Z7378 u104 104),Z2217,Z2217⟩,(R u127 Z3249 127),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4766,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,Z6442,Z1153,Z1153⟩,⟨(R Z2345 u111 111),(R Z7489 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z244,(R (R (R Z5040 u42 42) u76 76) u106 106),Z244,Z244⟩,⟨Z1393,Z6736,Z1393,Z1393⟩,⟨(R u113 Z2632 113),Z7578,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨(R u15 Z513 15),Z5458,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1627,(R Z6957 u88 88),Z1627,Z1627⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7717 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3832⟩,⟨⟨(R u79 Z747 79),Z6038,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1969 102),Z7123,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z3121 u116 116),(R Z4252 u20 20)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4812,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1204 u20 20) u22 22),Z6551,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u112 Z2492 112),(R Z7507 u88 88),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3378⟩,⟨⟨(R u15 Z314 15),Z5137,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6808,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2719 49),(R Z7613 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨Z590,(R (R Z5635 u42 42) u106 106),Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6994 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2958 113),(R Z7794 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩,⟨⟨(R u79 Z792 79),Z6131,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2019,(R (R Z7155 u104 104) u116 116),Z2019,Z2019⟩,(R u127 Z3166 127),(R (R Z4488 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4887 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1287,(R Z6602 u104 104),Z1287,Z1287⟩,⟨(R u113 Z2529 113),(R Z7529 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩,⟨⟨Z365,(R Z5239 u20 20),Z365,Z365⟩,⟨Z1496,Z6837,Z1496,Z1496⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7649 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3699⟩,⟨⟨Z669,(R (R Z5817 u42 42) u106 106),Z669,Z669⟩,⟨(R u100 Z1800 100),(R Z7084 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z3037 63),(R Z4050 u76 76)⟩,⟨⟨Z961,Z6311,Z961,Z961⟩,⟨Z2122,Z7323,Z2122,Z2122⟩,Z3224,(R (R Z4650 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4955 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1349,Z6654,Z1349,Z1349⟩,⟨(R u49 Z2547 49),(R (R Z7550 u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5296 u20 20) u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1535 86),Z6892,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z2847 127),Z7680,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩,⟨⟨Z718,Z5854,Z718,Z718⟩,⟨(R Z1893 u38 38),Z7102,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3088,Z4138⟩,⟨⟨(R u86 Z1053 86),(R Z6386 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2240 u111 111),(R Z7399 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3254 127),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4772 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1168,Z6490,Z1168,Z1168⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R Z7494 u88 88) u104 104),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,Z3317⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5055 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1398 26),Z6740,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2645 u116 116),Z7587,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3618⟩,⟨⟨(R u15 Z529 15),Z5485,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1644,Z6966,Z1644,Z1644⟩,⟨Z2912,(R Z7734 u104 104),Z2912,Z2912⟩,Z3860⟩,⟨⟨(R u79 Z752 79),Z6062,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7128,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u63 Z3125 63),Z4426⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4836,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1236 26),(R Z6559 u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7511 u88 88),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3418⟩,⟨⟨(R u79 Z334 79),(R (R Z5165 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1445 u76 76),Z6813,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2733 113),(R Z7617 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨(R u15 Z621 15),Z5660,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7017 u104 104),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u26 Z2978 26),(R Z7825 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6162,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7170 u116 116),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3194,Z4510⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4902,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6627,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u113 Z2533 113),(R (R Z7536 u88 88) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3489⟩,⟨⟨Z373,(R Z5255 u20 20),Z373,Z373⟩,⟨(R u26 Z1501 26),(R (R Z6866 u104 104) u116 116),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2793 102),Z7655,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3719⟩,⟨⟨Z690,(R (R Z5822 u42 42) u106 106),Z690,Z690⟩,⟨(R u100 Z1853 100),(R (R Z7088 u88 88) u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u127 Z3050 127),(R Z4076 u76 76)⟩,⟨⟨Z969,(R Z6338 u116 116),Z969,Z969⟩,⟨(R Z2131 u106 106),Z7341,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3232 63),(R (R Z4662 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4965 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1363,Z6686,Z1363,Z1363⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7559 u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3553⟩,⟨⟨Z455,(R Z5311 u20 20),Z455,Z455⟩,⟨(R Z1549 u90 90),(R Z6898 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2855,Z7688,Z2855,Z2855⟩,Z3794⟩,⟨⟨Z723,(R Z5974 u88 88),Z723,Z723⟩,⟨(R u102 Z1900 102),Z7107,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3095,(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R u86 Z1110 86),(R Z6398 u88 88),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z7410 u88 88),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,(R u127 Z3261 127),(R Z4738 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4749 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6411,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z7443,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1375,Z6711,Z1375,Z1375⟩,⟨Z2594,(R Z7566 u88 88),Z2594,Z2594⟩,Z3579⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5442,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6946 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2874,Z7696,Z2874,Z2874⟩,Z3811⟩,⟨⟨(R u15 Z734 15),(R Z6002 u104 104),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1956 102),(R Z7115 u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3107,Z4188⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4783 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1179 u88 88),Z6534,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z7500 u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3324⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5089,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1407 26),Z6747,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7596,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3635⟩,⟨⟨(R u79 Z556 79),(R (R Z5493 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1657 u88 88),(R Z6975 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2943 113),Z7762,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨(R u15 Z761 15),(R Z6075 u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,Z7136,Z1978,Z1978⟩,(R u127 Z3152 127),Z4458⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4852 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,Z6570,Z1274,Z1274⟩,⟨(R u49 Z2514 49),(R (R Z7519 u88 88) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R u79 Z344 79),Z5191,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,Z6824,Z1471,Z1471⟩,⟨(R u113 Z2745 113),Z7632,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3689⟩,⟨⟨(R u79 Z647 79),(R (R Z5735 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z7058,Z1765,Z1765⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7846 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4006⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6262,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z7313 u88 88) u104 104),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,Z3203,Z4542⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4922 u20 20) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1304 26),(R Z6638 u104 104),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2538 113),(R (R Z7543 u88 88) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5266 u20 20),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1510,Z6883,Z1510,Z1510⟩,⟨Z2806,Z7666,Z2806,Z2806⟩,Z3739⟩,⟨⟨Z703,(R (R Z5841 u42 42) u106 106),Z703,Z703⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7094 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u127 Z3063 127),(R Z4100 u76 76)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6362 u88 88),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2205,(R Z7359 u116 116),Z2205,Z2205⟩,(R u63 Z3242 63),(R (R Z4670 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,(R Z6423 u104 104),Z1130,Z1130⟩,⟨Z2319,Z7451,Z2319,Z2319⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z237 65),(R Z5010 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,Z6721,Z1389,Z1389⟩,⟨(R u49 Z2608 49),(R Z7575 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3595⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5452,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1606,(R (R Z6952 u88 88) u104 104),Z1606,Z1606⟩,⟨Z2884,Z7711,Z2884,Z2884⟩,Z3826⟩,⟨⟨(R u79 Z743 79),Z6022,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),Z7119,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3116,(R Z4232 u20 20)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4807,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1192,(R Z6542 u104 104),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7504 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3372⟩,⟨⟨Z300,Z5100,Z300,Z300⟩,⟨Z1427,(R (R Z6803 u88 88) u116 116),Z1427,Z1427⟩,⟨(R u49 Z2705 49),(R Z7609 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3642⟩,⟨⟨Z586,Z5508,Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6985 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2953 113),Z7768,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3878⟩,⟨⟨(R u79 Z786 79),Z6106,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2003,(R Z7145 u104 104),Z2003,Z2003⟩,(R u127 Z3163 127),Z4470⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1283 u90 90),(R Z6590 u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2526 113),(R Z7523 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨Z356,(R Z5219 u20 20),Z356,Z356⟩,⟨Z1482,Z6831,Z1482,Z1482⟩,⟨(R Z2775 u22 22),Z7644,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3694⟩,⟨⟨(R u79 Z658 79),Z5740,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z7075 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3024 63),Z4030⟩,⟨⟨Z950,Z6298,Z950,Z950⟩,⟨(R Z2104 u42 42),(R Z7319 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3220,(R (R Z4624 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4934 u20 20) u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z6646 u104 104),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u49 Z2544 49),(R (R Z7547 u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3519⟩,⟨⟨(R u65 Z434 65),(R Z5290 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1519 26),Z6889,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 Z2840 127),(R Z7671 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩,⟨⟨Z710,(R (R Z5850 u42 42) u106 106),Z710,Z710⟩,⟨Z1885,Z7098,Z1885,Z1885⟩,Z3085,(R Z4116 u76 76)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z6374 u88 88) u104 104),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2236 u111 111),Z7391,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3250 127),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,Z6451,Z1154,Z1154⟩,⟨(R Z2347 u111 111),(R Z7490 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3297 127)⟩,⟨⟨Z247,(R (R (R Z5041 u42 42) u76 76) u106 106),Z247,Z247⟩,⟨Z1394,Z6737,Z1394,Z1394⟩,⟨(R u113 Z2633 113),(R Z7581 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩,⟨⟨(R u15 Z517 15),Z5462,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1629,(R Z6958 u88 88),Z1629,Z1629⟩,⟨(R (R Z2909 u88 88) u104 104),Z7725,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3854⟩,⟨⟨(R u79 Z748 79),Z6042,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),(R Z7125 u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z3122 u116 116),(R (R Z4342 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1205 u20 20) u22 22),Z6555,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u112 Z2493 112),(R Z7508 u88 88),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3380⟩,⟨⟨(R u15 Z320 15),(R (R Z5141 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1442 u90 90),Z6809,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2727 113),(R Z7614 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3649⟩,⟨⟨Z591,(R (R Z5636 u42 42) u106 106),Z591,Z591⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6998 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2961,Z7796,Z2961,Z2961⟩,Z3882⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z6142 u104 104),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2022,(R Z7156 u104 104),Z2022,Z2022⟩,Z3175,Z4494⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4888 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z6603 u104 104),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u113 Z2530 113),(R Z7530 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464⟩,⟨⟨Z366,(R Z5244 u20 20),Z366,Z366⟩,⟨Z1497,(R Z6841 u104 104),Z1497,Z1497⟩,⟨(R (R Z2779 u22 22) u38 38),Z7650,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3701⟩,⟨⟨Z671,(R (R Z5818 u42 42) u106 106),Z671,Z671⟩,⟨Z1817,(R Z7085 u88 88),Z1817,Z1817⟩,Z3042,(R Z4070 u76 76)⟩,⟨⟨Z964,Z6314,Z964,Z964⟩,⟨Z2125,(R Z7325 u104 104),Z2125,Z2125⟩,Z3227,(R (R Z4652 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4959 u42 42) u76 76) u106 106),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1350,Z6674,Z1350,Z1350⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7551 u88 88) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3543⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5297 u20 20) u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1540 86),(R Z6894 u104 104),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z2849 127),Z7681,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩,⟨⟨Z719,Z5855,Z719,Z719⟩,⟨(R Z1894 u38 38),(R Z7104 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3091,Z4142⟩,⟨⟨(R u86 Z1057 86),(R (R Z6390 u88 88) u116 116),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2241 u111 111),(R Z7401 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3256 127),(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4773 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1171,Z6494,Z1171,Z1171⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R Z7496 u88 88),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,Z3318⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5062 u20 20),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1400,Z6742,Z1400,Z1400⟩,⟨(R Z2668 u36 36),(R Z7590 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3619⟩,⟨⟨(R u15 Z531 15),(R (R Z5488 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1645,(R Z6968 u116 116),Z1645,Z1645⟩,⟨(R u49 Z2920 49),(R Z7745 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩,⟨⟨(R u79 Z754 79),Z6063,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7130 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u63 Z3127 63),Z4440⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4838,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1241 26),Z6562,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z7512 u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3432⟩,⟨⟨(R u79 Z335 79),(R (R Z5172 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6815 u116 116),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2738 113),Z7623,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R u15 Z622 15),(R (R Z5690 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7021 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2992,(R Z7826 u104 104),Z2992,Z2992⟩,Z3943⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6167,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7171 u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3197,Z4512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4903,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6630 u104 104),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u113 Z2534 113),(R Z7537 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨Z377,(R Z5260 u20 20),Z377,Z377⟩,⟨Z1503,(R Z6867 u104 104),Z1503,Z1503⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7658,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3725⟩,⟨⟨Z691,Z5823,Z691,Z691⟩,⟨(R u100 Z1859 100),(R Z7090 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u127 Z3051 127),(R Z4078 u76 76)⟩,⟨⟨Z1004,Z6342,Z1004,Z1004⟩,⟨(R Z2133 u106 106),Z7343,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3233 63),(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4980 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,Z6699,Z1364,Z1364⟩,⟨(R u113 Z2572 113),(R Z7560 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3563⟩,⟨⟨Z459,Z5432,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6899,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2859,(R Z7690 u104 104),Z2859,Z2859⟩,Z3795⟩,⟨⟨(R u15 Z726 15),Z5978,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1901 102),Z7108,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3096,(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R u86 Z1111 86),(R Z6399 u88 88),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z7412,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,(R u127 (R Z3263 u111 111) 127),(R Z4739 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4750 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6414,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2295,Z7445,Z2295,Z2295⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z226 65),(R Z4999 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,Z6713,Z1376,Z1376⟩,⟨(R u49 Z2595 49),Z7567,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3589⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5443,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6947 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2875,Z7704,Z2875,Z2875⟩,Z3813⟩,⟨⟨(R u15 Z737 15),(R Z6003 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1957 102),Z7116,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3109,(R Z4208 u20 20)⟩⟩,⟨⟨⟨Z35,Z4800,Z35,Z35⟩,⟨(R Z1180 u88 88),Z6535,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z7501 u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3325⟩,⟨⟨(R u86 Z287 86),Z5091,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1410 26),(R Z6793 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7598 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3637⟩,⟨⟨(R u79 Z557 79),Z5496,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6977,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7763 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩,⟨⟨(R u15 Z763 15),Z6082,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R Z7138 u104 104),Z1990,Z1990⟩,(R u127 Z3153 127),Z4464⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4853,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1277,(R Z6574 u104 104),Z1277,Z1277⟩,⟨(R u49 Z2518 49),(R Z7520 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3452⟩,⟨⟨(R u79 Z346 79),(R Z5211 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1478,(R Z6826 u116 116),Z1478,Z1478⟩,⟨Z2753,Z7633,Z2753,Z2753⟩,Z3690⟩,⟨⟨(R u79 Z648 79),(R (R Z5736 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),(R Z7061 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7847 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4018⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6282 u116 116),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7315 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3208,Z4546⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4926 u20 20) u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z6639 u104 104),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u113 Z2540 113),(R Z7544 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3501⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5267 u20 20),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1512 26),Z6885,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 Z2814 63),(R Z7667 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3742⟩,⟨⟨Z704,(R (R Z5842 u42 42) u106 106),Z704,Z704⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7095,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,Z3071,(R Z4102 u76 76)⟩,⟨⟨Z1023,(R Z6363 u88 88),Z1023,Z1023⟩,⟨Z2209,Z7360,Z2209,Z2209⟩,(R u63 Z3247 63),(R (R Z4672 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4761 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,Z6430,Z1135,Z1135⟩,⟨(R Z2342 u111 111),(R Z7469 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u65 Z238 65),(R Z5033 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,(R Z6734 u88 88),Z1390,Z1390⟩,⟨(R u49 Z2609 49),Z7576,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3596⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z5453,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1617,(R Z6955 u88 88),Z1617,Z1617⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7715 u104 104) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3829⟩,⟨⟨(R u79 Z744 79),Z6026,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1967 102),Z7120,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z3118 u116 116),(R Z4242 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1202,(R Z6543 u104 104),Z1202,Z1202⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7505 u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3373⟩,⟨⟨(R u15 Z308 15),Z5101,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1429,(R Z6804 u88 88),Z1429,Z1429⟩,⟨(R u49 Z2706 49),Z7611,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨Z588,Z5605,Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6992,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2955 113),(R Z7781 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩,⟨⟨(R u79 Z787 79),(R Z6114 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,(R Z7149 u116 116),Z2015,Z2015⟩,(R u127 Z3164 127),Z4482⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1285 u90 90),Z6594,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2527 113),(R (R Z7524 u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨Z359,(R Z5220 u20 20),Z359,Z359⟩,⟨Z1494,(R Z6832 u104 104),Z1494,Z1494⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7645 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3696⟩,⟨⟨(R u79 Z659 79),Z5750,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1796 100),(R Z7082 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u63 Z3025 63),Z4038⟩,⟨⟨Z951,Z6302,Z951,Z951⟩,⟨(R Z2108 u42 42),Z7321,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3221,Z4630⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4953 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u26 Z1311 26),(R Z6647 u104 104),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7548 u88 88) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3524⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5293 u20 20) u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1528 86),Z6890,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 Z2841 127),(R Z7672 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩,⟨⟨Z714,(R (R Z5851 u42 42) u106 106),Z714,Z714⟩,⟨Z1886,Z7099,Z1886,Z1886⟩,Z3086,(R Z4118 u76 76)⟩,⟨⟨(R u86 Z1051 86),(R Z6378 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2237 u111 111),Z7397,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3252 127),Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4769 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z6454,Z1155,Z1155⟩,⟨Z2348,(R Z7491 u88 88),Z2348,Z2348⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z249,(R Z5042 u76 76),Z249,Z249⟩,⟨(R u26 Z1395 26),Z6738,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2634 113),(R Z7585 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨(R u15 Z518 15),Z5463,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1630,Z6961,Z1630,Z1630⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7726,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3855⟩,⟨⟨(R u79 Z749 79),(R Z6046 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7126,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z3123 u116 116),(R (R Z4344 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4831 u42 42) u106 106),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z6557 u116 116),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z7509 u88 88) u116 116),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3395⟩,⟨⟨(R u79 Z328 79),Z5145,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6811 u104 104),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2731 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3651⟩,⟨⟨Z618,Z5650,Z618,Z618⟩,⟨Z1712,Z6999,Z1712,Z1712⟩,⟨Z2965,Z7811,Z2965,Z2965⟩,Z3883⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6143 u104 104),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7157 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3177,Z4502⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4891,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6610,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u113 Z2531 113),(R (R Z7532 u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨Z369,(R Z5245 u20 20),Z369,Z369⟩,⟨Z1499,Z6847,Z1499,Z1499⟩,⟨(R u86 Z2788 86),Z7651,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3703⟩,⟨⟨Z688,(R (R Z5820 u42 42) u106 106),Z688,Z688⟩,⟨(R u100 Z1846 100),(R Z7086 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u127 Z3045 127),(R Z4072 u76 76)⟩,⟨⟨Z966,(R Z6322 u104 104),Z966,Z966⟩,⟨Z2128,Z7331,Z2128,Z2128⟩,Z3228,(R (R Z4654 u42 42) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4963 u76 76),Z194,Z194⟩,⟨Z1355,(R Z6678 u116 116),Z1355,Z1355⟩,⟨(R u49 Z2549 49),(R Z7555 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3546⟩,⟨⟨(R u65 Z449 65),(R Z5300 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1541 86),Z6895,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2850 127),(R Z7685 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩,⟨⟨Z721,Z5872,Z721,Z721⟩,⟨(R Z1896 u38 38),Z7105,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3093,Z4146⟩,⟨⟨(R u86 Z1058 86),(R Z6394 u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2242,(R Z7406 u88 88),Z2242,Z2242⟩,(R u127 Z3257 127),(R (R Z4734 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4777 u20 20) u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,Z6495,Z1174,Z1174⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7497 u88 88),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3319⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5066 u20 20) u42 42) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1401,Z6743,Z1401,Z1401⟩,⟨(R Z2669 u20 20),Z7592,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3620⟩,⟨⟨(R u79 Z550 79),(R (R Z5489 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1653 u88 88),Z6969,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2926 49),(R (R Z7751 u104 104) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3863⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6066,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z1975 102),Z7132,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u63 Z3128 63),(R (R Z4442 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4842 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1242 26),Z6563,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z7515 u88 88) u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3433⟩,⟨⟨(R u79 Z340 79),(R (R Z5175 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z6816,Z1447,Z1447⟩,⟨(R u113 Z2739 113),Z7626,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩,⟨⟨(R u15 Z634 15),(R (R Z5691 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7034 u116 116),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z3002,(R (R Z7831 u104 104) u116 116),Z3002,Z3002⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6234,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2029 u111 111),Z7172,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3199,(R (R Z4526 u42 42) u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4906 u76 76),Z139,Z139⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z6631 u104 104),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u113 Z2535 113),(R Z7538 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3495⟩,⟨⟨Z378,(R (R (R Z5261 u20 20) u42 42) u106 106),Z378,Z378⟩,⟨Z1504,(R Z6868 u104 104),Z1504,Z1504⟩,⟨(R u86 Z2797 86),Z7659,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3727⟩,⟨⟨Z692,Z5835,Z692,Z692⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7091 u88 88),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u127 Z3057 127),(R Z4092 u76 76)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6350 u88 88),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2134 u106 106),Z7352,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3235 63),(R (R Z4666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,(R Z6702 u116 116),Z1366,Z1366⟩,⟨(R u113 Z2573 113),(R Z7562 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3572⟩,⟨⟨(R u26 Z465 26),(R (R Z5436 u42 42) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6900,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2860,Z7692,Z2860,Z2860⟩,Z3799⟩,⟨⟨(R u15 Z727 15),Z5982,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1905 102),Z7109,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3097,Z4170⟩,⟨⟨(R u86 Z1112 86),Z6402,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z7413,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,(R u63 Z3265 63),(R Z4740 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19848 ok19848)
