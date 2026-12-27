import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 990873288056373268) (lf 57349)) (node (lf 1318945) (lf 864786790262095896) (lf 8117459208518689669180) (lf 1318945)) (node (lf 1053962173196812426) (lf 963883576398102606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 891817741928415288) (lf 16040911055) (lf 16040911055))) (node (node (lf 1188963496839159812) (lf 3342709) (lf 120952453464100) (lf 1188963496839159812)) (node (lf 15771984011) (lf 95667980976156) (lf 15771984011) (lf 15771984011)) (node (lf 46734814781461) (lf 74773770788872) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 111063493050442) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 14631067738) (lf 8707854085975643488294) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 105564391342144) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 122605479280660) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 846751500763168776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959644179) (lf 1116985076229275664) (lf 990902974870536240) (lf 3959644179)) (node (lf 516155) (lf 131953878499386) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 105014501195814) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 990868890009862156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3211601) (lf 7453331363877431509012) (lf 1335435)) (node (lf 319523) (lf 16107044888) (lf 990899676335702084) (lf 319523)) (node (lf 6241787917) (lf 981902372954128470) (lf 6241787917) (lf 6241787917)) (node (lf 16175186156) (lf 122608163815484) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403029131) (lf 10939924496) (lf 107757508788260) (lf 10403029131)) (node (lf 25841409253391) (lf 864776896805077020) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184283844) (lf 105012756086796) (lf 134155184283844) (lf 134155184283844)) (node (lf 1153058410315284664) (lf 129749620613200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 864793393975787578) (lf 9002857878166480322602) (lf 5570256915)) (node (lf 136901614297257) (lf 1117010366607327318) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510666338460) (lf 4228251684) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056439) (lf 6936804508817045258248) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 828760193340211250) (lf 33537050976269)) (node (lf 1153027620231151800) (lf 119860995244116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 1004411579963850794) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522847) (lf 7453367388276404027404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 909808493958610964) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 113256140750872) (lf 1062958370959196230) (lf 10847144907794593103878)) (node (lf 1071978770998051014) (lf 107764958093380) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1126035163149394098) (lf 107759119622212) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10537246859) (lf 10940022812) (lf 129749620686884) (lf 10537246859)) (node (lf 62126769446929) (lf 11678318638) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510272537) (lf 76972794044428) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 120959097700444) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670547) (lf 1080980469741125716) (lf 846774590507466800) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 11677728814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 12818448420) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 882780299124572168) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682637) (lf 963849491537641488) (lf 7453367412465659838520) (lf 121506840682637)) (node (lf 1630279) (lf 16912449632) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 108864469516336) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 1098955282677628940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 91262686642212) (lf 9597689991)) (node (lf 12349415590) (lf 131948912312344) (lf 1062970465587003472) (lf 12349415590)) (node (lf 63228026216531) (lf 860280996443275272) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513108) (lf 990900782491205702) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222795) (lf 11275624544) (lf 882796791798988838) (lf 11745222795)) (node (lf 1089971177395601554) (lf 14631108698) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139035) (lf 122605479002132) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 630578717038575624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 963849490866044944) (lf 990895278289027120) (lf 14429642899)) (node (lf 1423205656265465914) (lf 1116988373153349678) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990891) (lf 134155384815652) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 666609716033650700) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614215221262) (lf 1080949679992307736) (lf 101160573337656) (lf 86441664369572614215221262)) (node (lf 1622152) (lf 8855401027962940342330) (lf 1622152) (lf 1622152)) (node (lf 16980484331) (lf 129757338239024) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 7231871355800711905300) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 801722102901522452) (lf 548869)) (node (lf 6509830173) (lf 95663954444312) (lf 103361072988220) (lf 6509830173)) (node (lf 7315529803) (lf 1117005965339394126) (lf 7315529803) (lf 7315529803)) (node (lf 1974385) (lf 105015709335608) (lf 1974385) (lf 1974385))) (node (node (lf 92918464454789) (lf 3219847) (lf 97861903990820) (lf 92918464454789)) (node (lf 12684976269) (lf 105563585773596) (lf 12684976269) (lf 12684976269)) (node (lf 6241820693) (lf 1062972116733624328) (lf 6241820693) (lf 6241820693)) (node (lf 16577650871) (lf 1062972121162809418) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 909820588183650346) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 113260972736590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 81370840555540) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 7453250292487068925960) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 7895990169053459496976) (lf 120952453726256) (lf 12550643867)) (node (lf 1564859) (lf 116561118134336) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 91266445205542) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 801717704855011340) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 846758100785922068) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1080963973643681816) (lf 990899676335718468) (lf 1400995)) (node (lf 7315431437) (lf 1117010363385905238) (lf 7315431437) (lf 7315431437)) (node (lf 1990771) (lf 909834889686761540) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 89619862126608) (lf 1098986069003108388) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 8043735265026314502172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653250196) (lf 1004410478438940684) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140754200461496) (lf 120959097602130) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013707411) (lf 927847087293972544) (lf 8707746001783609655338) (lf 12013707411)) (node (lf 136352328261814) (lf 1135026964140097626) (lf 136352328261814) (lf 136352328261814)) (node (lf 138553297895580) (lf 105015306240036) (lf 138553297895580) (lf 138553297895580)) (node (lf 2023663) (lf 828737103730245640) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 7896071233846752313360) (lf 8707773027779420438578) (lf 85837127537679366701088780)) (node (lf 565315) (lf 138552693194836) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 105014769631274) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260709) (lf 8707745985290935238668) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 81369364037652) (lf 13221601413)) (node (lf 127005338443943) (lf 963886874261880856) (lf 1098989367538090058) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 134153237332063) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 1062972120760156228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 927831143905607708) (lf 91264834207782) (lf 10537246853)) (node (lf 1369155863667154960) (lf 954858789789138990) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8120868889) (lf 1062972117002059788) (lf 8120868889) (lf 8120868889)) (node (lf 68727732084829) (lf 1062972122370768988) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 116558702747794) (lf 119857706958938) (lf 1062947375842476080) (lf 116558702747794)) (node (lf 138001394393267) (lf 7822284274044454305838) (lf 138001394393267) (lf 138001394393267)) (node (lf 843843) (lf 6376013860) (lf 843843) (lf 843843)) (node (lf 8657838145) (lf 990866690986868744) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730829) (lf 1080943082923098128) (lf 882806689014251576) (lf 121508719730829)) (node (lf 12027736546106338197510) (lf 864791190456238134) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 122609103093808) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 1062926485121990668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 93461709930532) (lf 11208351879)) (node (lf 12349415560) (lf 1135043453861691416) (lf 1099008059235991632) (lf 12349415560)) (node (lf 102158438002440724053245970) (lf 891817738707189768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 122608834904134) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892968591) (lf 11677319203) (lf 9002893904764476096550) (lf 13892968591)) (node (lf 31339772796967) (lf 16912810108) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 882810540257738772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 8117197971152999383048) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 85771570872336) (lf 909834881834975280) (lf 963870385950048390)) (node (lf 106115557187741) (lf 105565330604086) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 860285396503117862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 882782497342259212) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 100066832859160) (lf 1098979471933440056) (lf 1564833)) (node (lf 7181295691) (lf 8855392024062220468288) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 891817741525762098) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277117) (lf 9002758786880050085908) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 828743700665794580) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 12214255640) (lf 103361073004604) (lf 4362346513)) (node (lf 5033730061) (lf 9150548947436481200212) (lf 5033730061) (lf 5033730061)) (node (lf 70926084153393) (lf 882810542942093372) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 756683911430455428) (lf 3506557) (lf 101160438923300) (lf 756683911430455428)) (node (lf 12617859212) (lf 119857237147676) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045637) (lf 860268902083624972) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 6376013904) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 87970662170760) (lf 16644595832) (lf 7453286339975785627690) (lf 87970662170760)) (node (lf 1515577) (lf 963886879764824148) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 1062972117538930708) (lf 6241820701) (lf 6241820701)) (node (lf 1007711) (lf 882780298319101960) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 100065222246416) (lf 129749620506672) (lf 12550627467)) (node (lf 35738222010417) (lf 131954281152576) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 828739302619283468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 882786896194338836) (lf 2483101701)) (node (lf 1315106069256880132) (lf 954868679756480536) (lf 1062957271447568452) (lf 1315106069256880132)) (node (lf 12249124504285802430476) (lf 1080983764853325914) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986896947) (lf 122608700489796) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 95668450738200) (lf 1062960569982205988) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 963856088607408156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135254830145734) (lf 909832137485139980) (lf 135254830145734) (lf 135254830145734)) (node (lf 8255135803) (lf 6980100178) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1116998271643877440) (lf 8707773023381373927466) (lf 1220629)) (node (lf 1531963) (lf 1117024660258488432) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 107758515421220) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7231970428395444469768) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186389) (lf 9298023783451228373008) (lf 1098976173398556722) (lf 103914386186389)) (node (lf 1614019) (lf 136353804124246) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1098983323848310826) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 909804095912099852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1098959680724140052) (lf 1543577607)) (node (lf 127005875364007) (lf 981902372551442456) (lf 1062960569982451786) (lf 127005875364007)) (node (lf 62128917192783) (lf 860268901815189512) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250566740) (lf 909835989198389318) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1140973575) (lf 1134996726765027356) (lf 6936777503711955402790) (lf 1140973575)) (node (lf 11289920813158002606098) (lf 1116988376374771758) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549304248285167640) (lf 105013292859412) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727329235005) (lf 129749620686943) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 138549404860512) (lf 909828284765110320) (lf 1237015)) (node (lf 9224227824150620029082) (lf 9298023799943902789678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 12818645028) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 990866690986885128) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939724) (lf 9298239956233342550032) (lf 891813886658396216) (lf 8117414157133615939724)) (node (lf 13893165191) (lf 1116992771199860790) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930667) (lf 12818464816) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 828743699055018004) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 1062942977795899428) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 864783497901375516) (lf 9003074078436385194076) (lf 10994736881380318601250)) (node (lf 6241820755) (lf 74773166686216) (lf 6241820755) (lf 6241820755)) (node (lf 8121147447) (lf 1098987173548294214) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 1116988376039227438) (lf 909818389563260966) (lf 26939175854089)) (node (lf 30239992635415) (lf 864793394311331898) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 1004411578487455764) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653501) (lf 6789068426640514777096) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18143619751945) (lf 11275468816) (lf 1062957271447273520) (lf 18143619751945)) (node (lf 139100906021021) (lf 136351656640566) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 1004406082137194534) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 7231871351402665394188) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 116559507521560) (lf 8707854095871248138296) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 9298122889031309770816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 105015306502194) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 7453250299084138692628) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8707691946493453205524) (lf 1335429)) (node (lf 12953329821) (lf 14227767320) (lf 909834882237677636) (lf 12953329821)) (node (lf 6241787973) (lf 1135023662652194900) (lf 6241787973) (lf 6241787973)) (node (lf 111225898279995991730552880) (lf 990896933999181884) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2885804043) (lf 3506559) (lf 103359462211620) (lf 2885804043)) (node (lf 129754989936780) (lf 138548935098396) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206597) (lf 76972189581324) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121032761) (lf 122610311200848) (lf 8121032761) (lf 8121032761))) (node (node (lf 3422724115) (lf 864791194952532022) (lf 828755795293700138) (lf 3422724115)) (node (lf 66524816023577) (lf 1117009267095699540) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733455517) (lf 105014500835364) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105591) (lf 1062924286098276360) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 117657408552976) (lf 1098999263142838320) (lf 1286173)) (node (lf 96718788228421268019740704) (lf 13825212494) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 860285396771553322) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 8707691942095406694412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 9002893894868871446548) (lf 4630618117)) (node (lf 30239724199943) (lf 1116998268757737496) (lf 990900775847329862) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 1135039055815114848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 990899682979577924) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 1597464) (lf 129749620490276) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 1080949679992864796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272597) (lf 76972189958156) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 129757338239058) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 113262784675918) (lf 1062942977796210730) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 102266258800686) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 122608834625572) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 8117414143935113560072) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 8855364976076177129488) (lf 846777890384609336) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 136354072559706) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 105015708942384) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 76971317526540) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 9003001981259928535060) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 1135024762163740696) (lf 6979993680) (lf 8486322021408760414342)) (node (lf 6510223377) (lf 74773166325768) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 122608834707526) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 1376323) (lf 8707691956389057855526) (lf 9731956875)) (node (lf 133602945163411) (lf 12886278208) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398212635) (lf 1004393986301149204) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 1099008064269221996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 92368640606224) (lf 1062950674377408560) (lf 5838675991)) (node (lf 35738222026781) (lf 963865984212058158) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 129749620613156) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 666609713080860684) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 864776894657298456) (lf 8117477220718175928376) (lf 778273)) (node (lf 13356277897) (lf 864793389479493690) (lf 13356277897) (lf 13356277897)) (node (lf 7584194661) (lf 6980100144) (lf 7584194661) (lf 7584194661)) (node (lf 3359031) (lf 1062930883167944724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 107756703318052) (lf 13745036271621)) (node (lf 11745452171) (lf 92369446502428) (lf 11745452171) (lf 11745452171)) (node (lf 51132995625029) (lf 122604673974280) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 122609103142986) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398541) (lf 12886237248) (lf 91266445082662) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 1135009371954053178) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 81370236452884) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 8707529810309797806088) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84626873552489231146975240) (lf 963862688898400272) (lf 990900775847247920) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 116560715481146) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 846753699786522636) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 131952670539800) (lf 8117450201319434911804) (lf 1826967)) (node (lf 129207314768011) (lf 9150666030031676768320) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 1062954527366152242) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 846758097833033748) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 81370840170516) (lf 90117)) (node (lf 2214830105) (lf 927837185984806936) (lf 891816087292264508) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 8855401038958056620110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1004411580903374904) (lf 16040911023) (lf 16040911023))) (node (node (lf 92918464454791) (lf 3252619) (lf 6979715108) (lf 92918464454791)) (node (lf 102816082649227) (lf 783712103512260636) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 122604674154504) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 111057654505546) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849055752) (lf 1335392) (lf 1062940778773151782) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 1080969474960392256) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 990896931314827284) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 909801896485879816) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107389979) (lf 1134999474738790416) (lf 111057654333488) (lf 6107389979)) (node (lf 516151) (lf 136351925076026) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 122606687240230) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 76972793659404) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3244369) (lf 846758099175309332) (lf 1597579)) (node (lf 352291) (lf 16643981336) (lf 107759119499332) (lf 352291)) (node (lf 7315529741) (lf 9150566962934502342742) (lf 7315529741) (lf 7315529741)) (node (lf 140753663541484) (lf 1098981670956818492) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 990899676335603748) (lf 11476770955)) (node (lf 61026049810471) (lf 927827291588378652) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960574849172) (lf 860285394758287372) (lf 120960574849172) (lf 120960574849172)) (node (lf 1153058410315284664) (lf 129757338239056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 927843788759089210) (lf 7453367404769078444074) (lf 5570453523)) (node (lf 136902151184553) (lf 1135024765116842070) (lf 136902151184553) (lf 136902151184553)) (node (lf 1135028616763703452) (lf 12818186276) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 7231952413996934955016) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 8855256889685120040976) (lf 8117414167024857743410) (lf 51129237020685)) (node (lf 9445602264933595545760) (lf 14227865684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642341) (lf 909832139498405930) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 882782498147827724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 909808495569223700) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1080977167783411736) (lf 990902974870585418) (lf 10847144912192639614982)) (node (lf 999912930287337614) (lf 122610311200831) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 122608700686404) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 819744752848519196) (lf 1099008059235991588) (lf 86321394720901)) (node (lf 1369129474381430800) (lf 819750800967778350) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120885273) (lf 122604942589964) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 120953259155548) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670533) (lf 117658683703382) (lf 882803388063301680) (lf 117108525670533)) (node (lf 94905178124558541550600218) (lf 131953073193006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 6375997476) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 909801898499457032) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 8855401004873196158992) (lf 882806687403638840) (lf 103914386137229)) (node (lf 47834057990151) (lf 136355548954736) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 122608834625584) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 76972793937932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 882796790993436708) (lf 10134560903)) (node (lf 11342758024) (lf 136347495694360) (lf 1098999263142838352) (lf 11342758024)) (node (lf 50033618214931) (lf 860285394489851912) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 1004423676470984774) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 131952670957680) (lf 882796791933206566) (lf 13892706443)) (node (lf 1089973376418857106) (lf 1376352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126021967399051466) (lf 860285395295158292) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 139105067245757) (lf 6789032397843495747592) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 79171279847440) (lf 103361072824368) (lf 12282159239)) (node (lf 1423205656064114716) (lf 9150666020136072118318) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925283) (lf 1004396186532397094) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 666609717644263436) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1134992876326060056) (lf 990893079265935416) (lf 1319067)) (node (lf 1605768) (lf 1080966172667281466) (lf 1605768) (lf 1605768)) (node (lf 16175177957) (lf 134148203995184) (lf 16175177957) (lf 16175177957)) (node (lf 3391803) (lf 7453232284685629177876) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 6936804515414115024916) (lf 90119)) (node (lf 2214797329) (lf 1080959575597105176) (lf 1062952873400860732) (lf 2214797329)) (node (lf 5436432397) (lf 9150666037728258162766) (lf 5436432397) (lf 5436432397)) (node (lf 62129722695761) (lf 101162049855544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731907717) (lf 3375485) (lf 846777889042399268) (lf 9731907717)) (node (lf 15906349227) (lf 113260167282716) (lf 15906349227) (lf 15906349227)) (node (lf 7852433477) (lf 1098983321566609416) (lf 7852433477) (lf 7852433477)) (node (lf 9150697582724241866934) (lf 1098989372571549770) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 16643981347) (lf 93463857463338) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 1080977171541786702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 122605479460884) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 8707628889501600137224) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 783705506442493968) (lf 6979977264) (lf 14698127515)) (node (lf 1564855) (lf 117660629778496) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 122606687420454) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 801717706465624076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3277139) (lf 8707709960891962720276) (lf 1089541)) (node (lf 1466531) (lf 864793387331960856) (lf 1098986069003223108) (lf 1466531)) (node (lf 7315628045) (lf 1135024762163822678) (lf 7315628045) (lf 7315628045)) (node (lf 7986913395) (lf 1004413780731969604) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 1080953530431176720) (lf 111056043720740) (lf 11476885643)) (node (lf 96218744414351) (lf 954848889352650780) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 891817738975625228) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 120952655151186) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 7453376411968333201450) (lf 12013723795)) (node (lf 136351858475176) (lf 131952670539872) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 105015708942372) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 8117396129536604045320) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 864770299735310352) (lf 97862038454322) (lf 85837127663781805736280084)) (node (lf 581699) (lf 119861129461846) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 1004423674591936554) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309861) (lf 9002893890470824935436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 990873288056635412) (lf 13221666949)) (node (lf 100616656707719) (lf 116554675683352) (lf 111057654399050) (lf 100616656707719)) (node (lf 6510223439) (lf 860264503768612872) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681444) (lf 1098986074036666436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 981874339434151964) (lf 990883183661023270) (lf 702640716170477700)) (node (lf 1466419) (lf 963865989043896366) (lf 1466419) (lf 1466419)) (node (lf 8120967193) (lf 1098983321835044876) (lf 8120967193) (lf 8120967193)) (node (lf 70926889558109) (lf 1098999263142862940) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 116558232961156) (lf 1080983768276009050) (lf 1098976173398310960) (lf 116558232961156)) (node (lf 138001394393259) (lf 7896071250339426730030) (lf 138001394393259) (lf 138001394393259)) (node (lf 843811) (lf 14965948452) (lf 843811) (lf 843811)) (node (lf 17249050873) (lf 74773770665992) (lf 17249050873) (lf 17249050873))) (node (node (lf 6936696433977169445004) (lf 1116971880478933008) (lf 8707746009480191049784) (lf 6936696433977169445004)) (node (lf 12027736550504384708614) (lf 8855301946572114755638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 5369225264) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 1098955282677825548) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 882798990016725028) (lf 13355835527)) (node (lf 1400875) (lf 783718704608559132) (lf 1098999263142838354) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1004411577682149384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 1062958376529264710) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7600842263877932630150) (lf 11678277678) (lf 7453376409769309945894) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 864791195288076342) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967331803290) (lf 882786897200971796) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719069) (lf 630578721601978376) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13745439023113) (lf 702640713149677584) (lf 107757508788272) (lf 13745439023113)) (node (lf 139101174472891) (lf 116560447045686) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 1004400584578973734) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 76971182948364) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 102265856147480) (lf 990893079265951800) (lf 1826977)) (node (lf 5302214667) (lf 963875879816708160) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 1004411580500721714) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 765693303735009300) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 828743700800012308) (lf 1106053)) (node (lf 6509830161) (lf 12482723864) (lf 990895279094595644) (lf 6509830161)) (node (lf 7315628107) (lf 981901273442500692) (lf 7315628107) (lf 7315628107)) (node (lf 62129454063665) (lf 891817742196850748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1138699) (lf 3539325) (lf 990893079265738788) (lf 1138699)) (node (lf 15839232170) (lf 10469769244) (lf 15839232170) (lf 15839232170)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131113) (lf 14965948496) (lf 8121131113) (lf 8121131113))) (node (node (lf 87970662154376) (lf 16912449571) (lf 8707664936990316838954) (lf 87970662154376)) (node (lf 35737953558553) (lf 981901278274338900) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 1098983322371915796) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 74772159791112) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 102264245534736) (lf 134148203888688) (lf 14698111115)) (node (lf 96716463925156082222497824) (lf 136352327729216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986798663) (lf 1098969576328912934) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 828739302753501196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 882786896328556564) (lf 4630585349)) (node (lf 1315106069256880132) (lf 963875879145439256) (lf 9003074065242245660740) (lf 1315106069256880132)) (node (lf 1695823) (lf 1117012562409160794) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 107764957986884) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 286744) (lf 5503582244) (lf 1155085)) (node (lf 1071961176664260774) (lf 8855401011470265925660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122060220711062) (lf 76972189941772) (lf 122060220711062) (lf 122060220711062)) (node (lf 16980599027) (lf 14966128722) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 1135012670153392192) (lf 9002920928561263624234) (lf 15944596496403)) (node (lf 33539064487979) (lf 1135039058768003184) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 122608700391460) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 7453331357280361742344) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186381) (lf 7822347307946563190800) (lf 8707854092572713254962) (lf 103914386186381)) (node (lf 1630403) (lf 138552827412566) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1098971775352168490) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 8117477196528920117260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 990873288056651796) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 117654187327512) (lf 1098989367538286666) (lf 6715398561535624495238)) (node (lf 53331750412305) (lf 666607518017028104) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028083) (lf 1004413780866187334) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 95668787241006) (lf 7231925408891845099558) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 1135002774884286510) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 81370236092436) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 129757338239080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910035) (lf 1117024659922944112) (lf 101160438923312) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 927837187193028654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 6980100132) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 990866691792273416) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 92369445945368) (lf 8117459206319666413624) (lf 8117414155484147122316)) (node (lf 15503909063) (lf 9150666024534118629430) (lf 15503909063) (lf 15503909063)) (node (lf 7584194667) (lf 120959097602096) (lf 7584194667) (lf 7584194667)) (node (lf 3227955) (lf 846758097832935444) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 97859890708516) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 954855490448949276) (lf 1099008059235991656) (lf 10994736874783047434250)) (node (lf 5704933445) (lf 122604673957896) (lf 5704933445) (lf 5704933445)) (node (lf 7986896951) (lf 1098987168514957382) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175837705) (lf 12214255651) (lf 8707773021182350671910) (lf 26939175837705)) (node (lf 65424633258023) (lf 102265856458810) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 909832138022010900) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 6936642379230459625480) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1677893641) (lf 864783497096069136) (lf 1098986069003108400) (lf 1677893641)) (node (lf 12953559197) (lf 138550679928886) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 882810541465698342) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 7231889365801174908940) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 117659019165720) (lf 1062950674377801784) (lf 1826971)) (node (lf 129207314800843) (lf 1080969471202164800) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 990896933328093234) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 765693305882492948) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 9002839851673342902292) (lf 1138823)) (node (lf 12953329809) (lf 14362001432) (lf 8117477227315245695044) (lf 12953329809)) (node (lf 7315529797) (lf 9150666041026793046100) (lf 7315529797) (lf 7315529797)) (node (lf 111225898279994892218925104) (lf 1004423675799896124) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 2885902347) (lf 3539327) (lf 990895278289027108) (lf 2885902347)) (node (lf 15839232140) (lf 7084369465202851627036) (lf 15839232140) (lf 15839232140)) (node (lf 121510330671253) (lf 122604942032908) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 12818645072) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 927841589735833654) (lf 7231970447087142141994) (lf 5570207763)) (node (lf 1405189058262908952) (lf 1135023665605214292) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 139103053766813) (lf 122606686879780) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1098953083654111240) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 9664462864) (lf 129749620686896) (lf 15944730714125)) (node (lf 106115557171361) (lf 131955220676686) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 860288695306485802) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 9002839847275296391180) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 7453376399873705295892) (lf 2483200005)) (node (lf 56628540203047) (lf 1135012667535654936) (lf 108858631127110) (lf 56628540203047)) (node (lf 131405532717255) (lf 1135043453861691488) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 990899676537126980) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 105564055535640) (lf 134148203872292) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 1116978477548699676) (lf 35737416622097) (lf 35737416622097)) (node (lf 8120885333) (lf 122604942409740) (lf 8120885333) (lf 8120885333)) (node (lf 16846315739) (lf 134153237332050) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 1080977171206242382) (lf 8707854088174666743850) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 105564793733166) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321745) (lf 111063492804644) (lf 6510321745) (lf 6510321745)) (node (lf 8658067553) (lf 846751503716155400) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914654638229) (lf 9150512881256066826256) (lf 8117414170323392626744) (lf 103914654638229)) (node (lf 15369674949) (lf 138553095848026) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 107756703440944) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 990868890010124300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 1062930883168501780) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 119853210615832) (lf 129749620506704) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 122604673597448) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 108864469614662) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956871) (lf 102265857007674) (lf 846767994779959334) (lf 9731956871)) (node (lf 133603213598867) (lf 13825802318) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 860280997248581652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 1099008059235991647) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691175955) (lf 783705503086870544) (lf 1098979471933243440) (lf 3691175955)) (node (lf 68723839311931) (lf 8855401021365870575662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 129757338239012) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 666609713886167052) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 927827290380009496) (lf 909828286778523704) (lf 221199)) (node (lf 1622212) (lf 927843784262795322) (lf 1622212) (lf 1622212)) (node (lf 8389533805) (lf 14966128688) (lf 8389533805) (lf 8389533805)) (node (lf 3424567) (lf 1098959680723779604) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188959098322862084) (lf 3195253) (lf 108856349163556) (lf 1188959098322862084)) (node (lf 15772016811) (lf 1080956280015552540) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045651) (lf 990896930509520904) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 111063492870218) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398537) (lf 14227767331) (lf 1062940778772955174) (lf 44533509398537)) (node (lf 101717107957927) (lf 927847087629516864) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 122605479264276) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 9002677715489687502856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 981877087407915024) (lf 1062958370958917680) (lf 1269787)) (node (lf 1135012671898730652) (lf 117660227125306) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 1004413778718703654) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 882782497342357516) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 136350717116440) (lf 882808888037507132) (lf 1564815)) (node (lf 1053962173398212802) (lf 9298239982621621616704) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 1098983324385181746) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 882786895388868628) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 1062930883168043028) (lf 155653)) (node (lf 2214830097) (lf 954858784151683096) (lf 909830484191166524) (lf 2214830097)) (node (lf 5436432453) (lf 9150548944137946316878) (lf 5436432453) (lf 5436432453)) (node (lf 16040714415) (lf 105015709139000) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907719) (lf 3449251) (lf 129749620228132) (lf 9731907719)) (node (lf 129204361715851) (lf 100066027552796) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241820741) (lf 1062954524547579912) (lf 6241820741) (lf 6241820741)) (node (lf 16577781975) (lf 122609103339594) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 786499) (lf 846770192460939306) (lf 79724190736521)) (node (lf 135801968418983) (lf 1116998271979421760) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 1004423673115541524) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 74772159692808) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 95667175669776) (lf 1062960569982206000) (lf 10537361555)) (node (lf 516143) (lf 138550948364346) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1004423674323501094) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 1062926485121531916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3342673) (lf 846758099309527060) (lf 1335443)) (node (lf 417827) (lf 16912449560) (lf 1062957271447371844) (lf 417827)) (node (lf 7315628101) (lf 9298140915524447191126) (lf 7315628101) (lf 7315628101)) (node (lf 17181843694) (lf 891820491177246788) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624254603) (lf 927831143100301328) (lf 107759119400996) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 8855364982673246896156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134155184283796) (lf 860288693293219852) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905708437688) (lf 134148203995216) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134659219) (lf 102265520914490) (lf 882798990822244394) (lf 10134659219)) (node (lf 105565532897448) (lf 119858042503258) (lf 105565532897448) (lf 105565532897448)) (node (lf 138553297944732) (lf 6375735332) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 7453313342881852227592) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 7600923328666862616592) (lf 882803388868755506) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 131955623329876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044900) (lf 93464864358442) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 8117450174931155845132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 8707773011286746021908) (lf 13221568645)) (node (lf 100617059377319) (lf 1117005965339246616) (lf 111057654382666) (lf 100617059377319)) (node (lf 1071978770998050958) (lf 12818645087) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 1062957277017636932) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940485) (lf 837759151358033948) (lf 7453250308979743342630) (lf 9731940485)) (node (lf 1369155863667154990) (lf 837765199477293102) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8120967253) (lf 1062954524816015372) (lf 8120967253) (lf 8120967253)) (node (lf 9298289549712696230074) (lf 122610311299164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 117660831187030) (lf 97861903990832) (lf 85771907383428)) (node (lf 103916399648939) (lf 136351119769646) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 14965932068) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 8707773004689676255240) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 9150548910053085855760) (lf 882806687537856568) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 138554572243056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 111063492804656) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 990868890815528972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 91264834125860) (lf 11208302727)) (node (lf 101166412513416) (lf 1117024657037197336) (lf 129749620686928) (lf 101166412513416)) (node (lf 102158438020456222141603906) (lf 882810539452432392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 108864469794886) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222791) (lf 136350717468792) (lf 882796793409601574) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 16107503728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999920078253801626) (lf 860288693830090772) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 139105067180253) (lf 6936606350433440595976) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 1080943082922508304) (lf 1062952873400696880) (lf 14429642887)) (node (lf 1423205656265465884) (lf 9298239972726016966702) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990851) (lf 105014500917286) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 9002677717688710758412) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 95668786282520) (lf 101162049732664) (lf 1319063)) (node (lf 1663051) (lf 927847082797678656) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 882810542271004722) (lf 16980517101) (lf 16980517101)) (node (lf 3506491) (lf 747678907372978196) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 7231952420594004721684) (lf 155655)) (node (lf 4362346521) (lf 1116988373152940056) (lf 1098981670956695612) (lf 4362346521)) (node (lf 6241738821) (lf 963886874932985940) (lf 6241738821) (lf 6241738821)) (node (lf 62129722695729) (lf 1062954527768805432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342520453) (lf 3391869) (lf 882806686598234148) (lf 11342520453)) (node (lf 15906201741) (lf 116558702215196) (lf 15906201741) (lf 15906201741)) (node (lf 5704818709) (lf 1098953083654496264) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 1098989367538212938) (lf 2039929) (lf 2039929))) (node (node (lf 79724123619464) (lf 16644333688) (lf 1062942977795948586) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 1117005968560816206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1062954525352886292) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 828737101985349640) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 9150368766067990708240) (lf 129749620490288) (lf 12550627475)) (node (lf 1564847) (lf 119859653066816) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 1062954526560845862) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 7231952416195958210572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3293523) (lf 9002857866071852417044) (lf 872488965)) (node (lf 160531180961796) (lf 1080966172666970136) (lf 8707854102468317904964) (lf 160531180961796)) (node (lf 12249052440094292082700) (lf 9150666042126304673878) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7852679251) (lf 107764957970500) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 1134996725959720976) (lf 990902974870536228) (lf 13624369291)) (node (lf 131403384971431) (lf 9298113862040845713436) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 891789698409218060) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 122610311200850) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 105564055797824) (lf 909820588586516522) (lf 12013756563)) (node (lf 1116998273120780456) (lf 136350717116512) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794719) (lf 105015977410596) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8707691939896383438856) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 8855301925681393827856) (lf 990889780731052082) (lf 85837127663781805736280076)) (node (lf 614467) (lf 14362083414) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 105014769811498) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326245) (lf 891789697402585100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3514795) (lf 81370840432660) (lf 1105927)) (node (lf 127005875314855) (lf 1080980466318344216) (lf 990902975675990090) (lf 127005875314855)) (node (lf 7583965263) (lf 630578720997998600) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272316500) (lf 1098986069003329604) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 89620667432988) (lf 91266444820518) (lf 1171471)) (node (lf 63225878470707) (lf 95668786692142) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549304248956272724) (lf 1098955282677751820) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 68727329366109) (lf 1099000919389798492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848892909928580) (lf 131952334995552) (lf 846777889042399280) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 864786792409727022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 120952655151140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 1062924286098538504) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117288054694580748428) (lf 1134986279256850448) (lf 9002893914660080746552) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 8855364996966898057270) (lf 14430101703) (lf 14430101703)) (node (lf 9224444023324234301610) (lf 12818448432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211569) (lf 9003074034455920082956) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 909820588183601188) (lf 11208417415)) (node (lf 32438747488267) (lf 11275567132) (lf 129749620686930) (lf 32438747488267)) (node (lf 102158438020456222074355730) (lf 909832137216704520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 11677491246) (lf 891803991053746214) (lf 1187857)) (node (lf 65424767508519) (lf 1116992774421282870) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 1004410478975811604) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 666607514057605128) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759301641) (lf 8855139796094808195088) (lf 990899676335603760) (lf 31337759301641)) (node (lf 12685107357) (lf 12214599734) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 76972793561100) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 105564391079960) (lf 1062950674377621560) (lf 1269911)) (node (lf 7181393995) (lf 8855401031261475225664) (lf 7181393995) (lf 7181393995)) (node (lf 7584211047) (lf 909832140035276850) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 6936741465019331723284) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 8117396136133673811988) (lf 1138821)) (node (lf 6510092321) (lf 12885426200) (lf 1062952873401057340) (lf 6510092321)) (node (lf 6241738765) (lf 1080980466318442580) (lf 6241738765) (lf 6241738765)) (node (lf 111225344864161882050265136) (lf 1004411581171810364) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2885787659) (lf 3359103) (lf 101162049536036) (lf 2885787659)) (node (lf 15839084684) (lf 131951865233436) (lf 15839084684) (lf 15839084684)) (node (lf 64327672045589) (lf 1004384090159480844) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 120959097602128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 16912769148) (lf 6936804527508742930474) (lf 1204243)) (node (lf 66524816023607) (lf 116559507619924) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 1098959680724262932) (lf 8389369885) (lf 8389369885)) (node (lf 115457138689183988937637950) (lf 990866690986606600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 105562780467216) (lf 120953259130928) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 138551351017536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 8117396131735627300876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 8117450179329202356244) (lf 1409392645)) (node (lf 1315106069256880132) (lf 105559559241752) (lf 909835981749305414) (lf 1315106069256880132)) (node (lf 44535523139655) (lf 1135026961187078234) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 107758515535940) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 1335320) (lf 120952453726244) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 981870487116922908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135254830145686) (lf 122604942393356) (lf 135254830145686) (lf 135254830145686)) (node (lf 16980599019) (lf 129755190755410) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496389) (lf 981897979403911246) (lf 990885382684540970) (lf 15944596496389)) (node (lf 67624059232307) (lf 1135043456814514296) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 108864469516324) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 846751502105542664) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 7896134284241535614992) (lf 7231970454783723536440) (lf 121506572230797)) (node (lf 1663171) (lf 14630518874) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1099000916034355242) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 909804097522712588) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 1098959680724156436) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 1080981565829988376) (lf 9003074068540780544074) (lf 8486322024707362447522)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320661) (lf 108864469598278) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301739535) (lf 1376291) (lf 801731998506172454) (lf 5301739535)) (node (lf 102816619585683) (lf 12215189558) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 122605478903828) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 134153237332072) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910023) (lf 1135039058432458864) (lf 990893079265738800) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 954858784957300782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 14966128676) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 8707854069482969071624) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615890572) (lf 783712100156669976) (lf 8707755016679445807160) (lf 8117414157133615890572)) (node (lf 14430036103) (lf 7896071256936496496698) (lf 14430036103) (lf 14430036103)) (node (lf 8389501035) (lf 122610311200816) (lf 8389501035) (lf 8389501035)) (node (lf 3277107) (lf 909808493555646484) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3506545) (lf 101158828245028) (lf 1122313)) (node (lf 10994736881380117200906) (lf 963862689703706652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852433491) (lf 105012487929864) (lf 7852433491) (lf 7852433491)) (node (lf 7986798647) (lf 1099000917913403462) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361882121) (lf 12214362166) (lf 91264968687654) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 1080966176425508922) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 909808494965243924) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 7231790284410349322248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825410069) (lf 927833891879370768) (lf 909835981346619440) (lf 3825410069)) (node (lf 16980123837) (lf 105565599039546) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 119858042454040) (lf 9003074058645175894072) (lf 1237135)) (node (lf 120410416439435) (lf 1116998268757999680) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 1004423675128807474) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 8707628896098669903892) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 7231970434992514236436) (lf 1204359)) (node (lf 105563922071696) (lf 14630469656) (lf 909834883848290372) (lf 105563922071696)) (node (lf 5436383245) (lf 9298239993616737894484) (lf 5436383245) (lf 5436383245)) (node (lf 140753663541484) (lf 105015977771068) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 103361072824356) (lf 5033517067)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 1004393985764278284) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283577) (lf 6980100176) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570224147) (lf 100066497658934) (lf 846770193803214890) (lf 5570224147)) (node (lf 106115288719529) (lf 117659019247702) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053717661) (lf 105014769303588) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105567) (lf 801715505831755784) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025421) (lf 131951059927056) (lf 134148204068912) (lf 33537051025421)) (node (lf 141300197728441) (lf 136353267253326) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 882810541734133802) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 846753701128798220) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8707754996888236507156) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 954876376337989656) (lf 1062958370958999622) (lf 10846928735012479320070)) (node (lf 113813078204559) (lf 12818571300) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 131952334995480) (lf 129749620506660) (lf 86321394720907)) (node (lf 62126769446959) (lf 1134992876326617116) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 1004423672578670604) (lf 5839167513) (lf 5839167513)) (node (lf 16846315707) (lf 134148203995218) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 1135020366734786638) (lf 1062942977796407338) (lf 10182981044251920580612)) (node (lf 67623924949035) (lf 116559910174766) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 111057050353700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 8707709954294892953608) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 954842292282884112) (lf 846777891995222072) (lf 121506840682645)) (node (lf 14295801989) (lf 16107044960) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 107764957872176) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 76972793921548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 1098959680724336660) (lf 4764917767)) (node (lf 101716168335497) (lf 1117012562409111576) (lf 134148203888720) (lf 101716168335497)) (node (lf 62128917192721) (lf 860278797419986952) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641205973) (lf 108858027163718) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745239183) (lf 105564391891008) (lf 8117414160427787976742) (lf 11745239183)) (node (lf 837769598262853778) (lf 14228455508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 1099008066416705644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 9663873040) (lf 103359462211632) (lf 5838921751)) (node (lf 68723570860061) (lf 9150548926545760272430) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 134153237332004) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 6789068428839538032652) (lf 3195139) (lf 3195139))) (node (node (lf 778267) (lf 963856087935844376) (lf 8707773031077955321912) (lf 778267)) (node (lf 13289160840) (lf 8855392020763685584954) (lf 13289160840) (lf 13289160840)) (node (lf 13429788193594314408036) (lf 129755190755376) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506487) (lf 747678905225494548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188963496369373188) (lf 3277173) (lf 111055640854564) (lf 1188963496369373188)) (node (lf 12550758539) (lf 1116985077034582044) (lf 12550758539) (lf 12550758539)) (node (lf 51132995624981) (lf 1004423672310235144) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 122609103159370) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 14227767363) (lf 1098969576328790054) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 954868685393788992) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 105013293236244) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 74770012209160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959660571) (lf 92368641196048) (lf 1098987168514752560) (lf 3959660571)) (node (lf 1564735) (lf 119859250413626) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 105014501179430) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 909804095509233676) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 138549740404760) (lf 9002893916859104002108) (lf 1826959)) (node (lf 981897982089117834) (lf 7896161339924160348238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1098976173398679602) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 909808493555744788) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 1098959680723877908) (lf 286725)) (node (lf 4362346525) (lf 963865983540641816) (lf 990895278289190972) (lf 4362346525)) (node (lf 6241787979) (lf 1080977167783559246) (lf 6241787979) (lf 6241787979)) (node (lf 8855513644349823500462) (lf 990896933730746424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11342520455) (lf 3187075) (lf 134148203610148) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 102265050841116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852499029) (lf 1062924286098661384) (lf 7852499029) (lf 7852499029)) (node (lf 16577781943) (lf 1062960575552520266) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 1597536) (lf 882798990016774186) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 1135012670488936512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 105013293416468) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 1062924286098178056) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 7822203192758487072784) (lf 5503582256) (lf 10537361547)) (node (lf 1581247) (lf 113262583201856) (lf 1581247) (lf 1581247)) (node (lf 134156258156740) (lf 105014501376038) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293461) (lf 1098955282677366796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3162451) (lf 8117414150532183326740) (lf 1597587)) (node (lf 1368227) (lf 100062001020952) (lf 1098986069003206724) (lf 1368227)) (node (lf 6241689613) (lf 1080981565830070358) (lf 6241689613) (lf 6241689613)) (node (lf 17181843692) (lf 1004411581708681284) (lf 17181843692) (lf 17181843692))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 1062957271447273508) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 7896161312436369653788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154714382484) (lf 882810539720867852) (lf 134154714382484) (lf 134154714382484)) (node (lf 140754200477880) (lf 134155384815696) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 882798992432857130) (lf 10403094675)) (node (lf 1116998273120780456) (lf 1117012565630582874) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135028616763703452) (lf 14965669924) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056383) (lf 828737103596027912) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 7822284257551779889168) (lf 891810588123512882) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 136353669906516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044900) (lf 122606955659306) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 882782499758440460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 9002920916466635718676) (lf 10000375941)) (node (lf 96218610196615) (lf 1135020364117164056) (lf 1062960569982255178) (lf 96218610196615)) (node (lf 1071978770998018190) (lf 129755190755423) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 1062957271447494724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537279629) (lf 864780749122306076) (lf 846767993437683750) (lf 10537279629)) (node (lf 1369155862660497424) (lf 864786797241565230) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6510256153) (lf 1062926485121916940) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 1062970465587028060) (lf 2072701) (lf 2072701))) (node (node (lf 954848892909928580) (lf 1080981569252753494) (lf 990889780730806320) (lf 954848892909928580)) (node (lf 103916399648923) (lf 138550143057966) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 12818464804) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 74772294270984) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 8855419019271705673744) (lf 8117450199120411656248) (lf 121508719730837)) (node (lf 12027664488512300269574) (lf 138555109113976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 111057050353712) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 8707854071681992327180) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 1062940778772611108) (lf 13355786375)) (node (lf 101166412513416) (lf 1135039055815114776) (lf 134148204068944) (lf 101166412513416)) (node (lf 102157552558725185994768402) (lf 1004410478170505224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 108858631249990) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706439) (lf 138549740724348) (lf 8707745999584586399782) (lf 13892706439)) (node (lf 1499191) (lf 16644374648) (lf 1499191) (lf 1499191)) (node (lf 1126021967399051418) (lf 860290892853379092) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 139105067180221) (lf 630578719991365640) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 1116971880478343184) (lf 1098981670956531760) (lf 14429905047)) (node (lf 12953559227) (lf 102266795671606) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 122606686961702) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 828739301008506892) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 1376280) (lf 1062950674377605176) (lf 1319055)) (node (lf 6107553867) (lf 8855365002464456196160) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 882803389875388466) (lf 16980484325) (lf 16980484325)) (node (lf 3522875) (lf 8707610881700160389140) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7453313349478921994260) (lf 286739)) (node (lf 6509830169) (lf 1135002771930857496) (lf 990895278289207356) (lf 6509830169)) (node (lf 7315480645) (lf 8855401042256591503444) (lf 7315480645) (lf 7315480645)) (node (lf 62129722499121) (lf 1098983324787834936) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11342585993) (lf 3416479) (lf 909828284765110308) (lf 11342585993)) (node (lf 15906349197) (lf 117658213859356) (lf 15906349197) (lf 15906349197)) (node (lf 7852433429) (lf 1099000913752653832) (lf 7852433429) (lf 7852433429)) (node (lf 66528440295481) (lf 1099000918181838922) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87970662170764) (lf 16643981379) (lf 6936777505910978658346) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 1135020367070330958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 1062930883168428052) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 846751500763267080) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 9297942718657935556624) (lf 134148203872304) (lf 14698111123)) (node (lf 1581121) (lf 12885688384) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1062972118746890278) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 7453313345080875483148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 7453367392674450538516) (lf 1409359877)) (node (lf 160535408844834) (lf 927847081589604376) (lf 9003002007648207601732) (lf 160535408844834)) (node (lf 12249124504285802479628) (lf 9298239994716249522262) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7852679219) (lf 107758515519556) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 11275624472) (lf 111057654333476) (lf 13624500363)) (node (lf 131403384971407) (lf 8043744272225569259548) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839151175) (lf 1004411577950584844) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 12818645074) (lf 8389615675) (lf 8389615675))) (node (node (lf 801725406134829203) (lf 1080969474624847936) (lf 909820590197129258) (lf 801725406134829203)) (node (lf 136352328261800) (lf 138549740404832) (lf 136352328261800) (lf 136352328261800)) (node (lf 778331) (lf 107764957872164) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 9002839845076273135624) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 9150449830861283524624) (lf 97863514849330) (lf 86322065875085)) (node (lf 680003) (lf 131955757547606) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 122606955855914) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162407) (lf 891789699013197836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1062930883168305172) (lf 1006706695)) (node (lf 100617059360903) (lf 1117009263874179096) (lf 8707854105766852788298) (lf 100617059360903)) (node (lf 5436465169) (lf 1004379691844468744) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781798484) (lf 1099000917779185732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973579) (lf 1080953531236483100) (lf 1062940778772693030) (lf 1140973579)) (node (lf 11289668611578869858322) (lf 1080959579355742254) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1549291054145634328) (lf 1099000914021089292) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329366077) (lf 129755190755432) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558702747780) (lf 136350381572192) (lf 882806686598234160) (lf 116558702747780)) (node (lf 9224227824150620029098) (lf 9150449847353957941294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 122610311200804) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 1098953083654373384) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939732) (lf 9150666003643397701648) (lf 7453376419664914595896) (lf 8117414157133615939732)) (node (lf 15503843527) (lf 8855392018564662329398) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 14965932080) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 81367081975828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 93463857414180) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 837761900137103388) (lf 1062970465587101788) (lf 10994520702000933650442)) (node (lf 1744981) (lf 1004413776705437704) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1062972120894373958) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175854093) (lf 1080959579020197934) (lf 8707755006783841157158) (lf 26939175854093)) (node (lf 65424767508503) (lf 1135007172930797622) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332555817045) (lf 891817739512496148) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 666607514862911496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910025) (lf 783718703803252752) (lf 107759119401008) (lf 1677910025)) (node (lf 16980091067) (lf 131953610063926) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1004403883113906214) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 1062926485121433612) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 113260972589080) (lf 990893080071340088) (lf 1269903)) (node (lf 58829979639883) (lf 9150548936441364922432) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 97862910869554) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 7231889370199221420052) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 828743702276407316) (lf 1204357)) (node (lf 10805813393) (lf 13825064984) (lf 1098981670956892220) (lf 10805813393)) (node (lf 7315480589) (lf 1117009263874277460) (lf 7315480589) (lf 7315480589)) (node (lf 111225898279995991998988336) (lf 103360469008444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5033271307) (lf 3383707) (lf 1062950674377408548) (lf 5033271307)) (node (lf 129754989936780) (lf 136349911810076) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327135043605) (lf 105012755988492) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 120952655151184) (lf 8121131065) (lf 8121131065))) (node (node (lf 1543675923) (lf 16912449603) (lf 7453313361573549899818) (lf 1543675923)) (node (lf 66524279136281) (lf 1080980470076670036) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 1099000914557960212) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 74773770403848) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 116557896908816) (lf 1062970465587003440) (lf 8043618171440365453450)) (node (lf 96718788228421268288176160) (lf 119860592590926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 105014769352746) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 828739304229896204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 8707745989688981749780) (lf 2483134469)) (node (lf 1368103) (lf 1080969471201902616) (lf 8707773038774536716358) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 1117024657037197408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 122608700506180) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 548888) (lf 6979977252) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 105012756365324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 129749620613202) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 113260637192270) (lf 93465468338218) (lf 46731190542357)) (node (lf 33539064422427) (lf 100067235512366) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 108858027065380) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 846751502239760392) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 927820694518611984) (lf 7305757431078695960632) (lf 121508719730843)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 105015306240048) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 8707773006888699510796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 8707854076080038838292) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 1117010363385823256) (lf 120952453742672) (lf 8486285992611741450374)) (node (lf 7584096337) (lf 105012487553032) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 108858027147334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 1376419) (lf 6936804525309719674918) (lf 5301985295)) (node (lf 133603213631667) (lf 12483625018) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 860278798225293332) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 134148204068959) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 702640708586242064) (lf 101162049536048) (lf 3691192343)) (node (lf 1548349) (lf 8855392014166615818286) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 129755190755364) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281792) (lf 1062924286098735112) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 270351) (lf 10469212184) (lf 909828285167910968) (lf 270351)) (node (lf 8486466157489704943750) (lf 8043645209526441345082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 12818645040) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 81369229459476) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 103358119936036) (lf 13745036271623)) (node (lf 12550791339) (lf 981877088213221404) (lf 12550791339) (lf 12550791339)) (node (lf 5704933397) (lf 74773166702600) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 111057050402890) (lf 7986667575) (lf 7986667575))) (node (node (lf 26940249612301) (lf 12483584058) (lf 990883183661285414) (lf 26940249612301)) (node (lf 93696104730989123407855638) (lf 1116994973444538426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869909) (lf 1004413777510744084) (lf 6241869909) (lf 6241869909)) (node (lf 139104664395965) (lf 666607517010395144) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3825410057) (lf 954855489643642896) (lf 108857020432432) (lf 3825410057)) (node (lf 139101174472861) (lf 113262180548666) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 891817740720455718) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 828739301008605196) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 11275075608) (lf 882808886426894396) (lf 1564823)) (node (lf 129206509461643) (lf 1135012667535917120) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 105015306682418) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 828743699055116308) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 7305757411287486660628) (lf 1204363)) (node (lf 303139) (lf 786456) (lf 8707773037675025088580) (lf 303139)) (node (lf 7315628113) (lf 9298276022413756923988) (lf 7315628113) (lf 7315628113)) (node (lf 140753663541484) (lf 103361073111100) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9597722763) (lf 92369916657680) (lf 909834881834975268) (lf 9597722763)) (node (lf 26941189349415) (lf 7896071240443822080028) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 860280996711710732) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477940) (lf 14966128720) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422773267) (lf 1080963977066709046) (lf 8117414162626811232298) (lf 3422773267)) (node (lf 136902151184567) (lf 1080981569588297814) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553297944788) (lf 122606955348004) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105535) (lf 801715505965973512) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477269) (lf 136349106503696) (lf 1099008059235991600) (lf 33537319477269)) (node (lf 869299194305118368) (lf 117661971955796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 891817740988891178) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 846753702739410956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 9002902902068126203924) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 963883575726948376) (lf 1098987168514834502) (lf 10847144912193109418018)) (node (lf 131405532684431) (lf 122606687084582) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 107764958167108) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 92369916755996) (lf 1062970465587003428) (lf 9731940491)) (node (lf 62125695688721) (lf 9298275991627431346204) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967255) (lf 105012756545548) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 134155384815698) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 116559172075604) (lf 9003074050948594499626) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 119858445107246) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 122609103093796) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 9002857859474782650376) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638221) (lf 8855391997673941401616) (lf 9002857885863061717048) (lf 103914654638221)) (node (lf 1026937276495052932) (lf 16643981408) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 107758515421232) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 1062926485121794060) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 9003074038853966594068) (lf 4765048839)) (node (lf 101166412513416) (lf 1135026961187029016) (lf 120953259130960) (lf 101166412513416)) (node (lf 12396716473473078771728) (lf 1004393985495842824) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104664461525) (lf 122608834723910) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892722831) (lf 117659019796566) (lf 7453367402570055188518) (lf 13892722831)) (node (lf 1089973376620322978) (lf 14362673238) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 105013292957716) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 5460866824533992112136) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 864770297587499024) (lf 103359596429360) (lf 12282159251)) (node (lf 68723839311901) (lf 1080959575597514798) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 134148203995172) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 6936642381429482881036) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 85768349646872) (lf 9002920936257845018680) (lf 188431)) (node (lf 13289160840) (lf 9298113878533520130106) (lf 13289160840) (lf 13289160840)) (node (lf 16175177963) (lf 129749620613168) (lf 16175177963) (lf 16175177963)) (node (lf 3178809) (lf 6936723450620822208532) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188963496839159814) (lf 3309941) (lf 5369102372) (lf 1188963496839159814)) (node (lf 15772115115) (lf 1134999475544096796) (lf 15772115115) (lf 15772115115)) (node (lf 64327135158341) (lf 105012488110088) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072140) (lf 14362894422) (lf 1062940778772971558) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 963875884648546368) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 81370236469268) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 828737101985251336) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 1080956279210246160) (lf 111056043720752) (lf 6107144219)) (node (lf 532543) (lf 12483035194) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 122606687223846) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 76971183046668) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 11677319192) (lf 891816085681651772) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 954876377143345230) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 81369229557780) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p35798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e4e0be81aaa723082442781ab0f2b1fe43ca538f8d720d3a529c4c9098a12ec529538d8bee17d42b44aeb830a00a24f4caeb13da0c544f44aeb86320c5c575538b80ca4e260218090a70f40e423b922aa70b0ea401e813d25260ee2576caed13f54e0e0c380c103954e063a685e50df94dfe29b868507a612da9bec3b50b9615a21a8c38906a14dee2da80950a9a09cc42c87c38fd61f0a576cb0506262bb29bcc01d01214dde0328258a6eb16742cc8732a6e709dc1a742d1844a0b425a7c2bf169d4dc635c83509ea3122423b8f50a5db1d34976536f8e9e0e8a9b6c58f00aa16ac03e880f90c61dce42087728f8b203c3e2536b81a60aa21a9c38906a54da61c486b906a54d9e10b80c7021d0ade1c682b6a6cb0e1c10c839ea6c715c42d5426f84460254137536185664d7630185ff0ad1134625784d0a6b7088c04a82749f8f4d6c9ae8fa5081e3f1a9aed35b26ba10347d4535f8ae20ee29aec41326b73edc7d984251f414d66210841d0816486a786d3591e1a03d47bb535981f203ec77153579fee05cc7865355a6aa4d5c5b4831916e14d5e189831717254d565118a11062a28529a9c7210e2e1a9a9a8c7390dad4d3e1c486390c760d52916c415082248b29a6c3890c7218ec1a7534b8446027413a4801908220029a4c11b0076120c9659347a58a04f23c3c8410f0d4d162c086f50cc54a4e40187898fd61e2242ac5590ab61b123dec59f25251df63a7870082b7117410987450a5a17c41c280d30662210c424889710e61e5c3e288950efa21c49a182a901fe040430b861904d616440298095005a16d42b682750f821ef442088830eca21543d980110a9a090c0ad867303c21c540bd86ab06a54d0e2f88385057e034c153534181ba043a99fc377267b1d3c1d2533b8e7a0e5299cc52d0e8a117429e533784360e9299ac0c701821c140348028a66715d4998c03104614cbe3dc87a2a65b1acc3a58732a6570ecc29c853707ad4ca60b9848f02794c9e04e82728fa309e413d84008227221c3e8410d8226079c08650a9a15215f42bc9232a153429c2ba90a8a64b15a432985e885ef0e0c17b52ef86fe4bba991c3b300d603a41eb52ff876614e497f8d7ea6430bec949531f80524a6c16c830aa63b02941fe531b8a6e4a74014818503fd4c6644b87c4a62f14b429e81a9262b21143c8c88f0f211ace35a86b30ad14c4e10d80dd0221095e1138256a62302941ff5293844e4a4a987d18d081e45fa1d3c3870ea60c7c1d35303a61e48949819218a61f4c3c208840f1f7d4c3e92384291f614c361c383a6a617076c07f53098d6e146c38053078766086c088806b01be0f5a982c21b02254c0e20b840f1f454ade29c80e9256d4c060528400888b0ecc15b844525ff01c41eb52fd8d76139a97dd2fb244a109c7df52fb884a10ac7d152f99f7649842149220a5ef14b410a92ef0a7a4bd63fa884b909a212a979c21b02214bc61ba86fca5df08541cc52ed8bea1cca975c65b0dfd4ba606e821b0211075631b85690cf6199a0e9c1d303c60752973c497023204fa972c59500be0f2a971c0ab0abe15742ac8287031a00a2970c23125bf01ec3b7c7a511121dba96ec5fb0c454b6e0238144a5b304a496b452789a61b1c29352d7808e1aa60e181448467087c3d182328d4b1aa438c86a4a5ab1d6c3fd4235843e00dc11a4869910621a2969c6cf0c9d4b46344816706154b3e0e28146a59b120c08d813ea59715f411a52c98d12059c25a52c7827e4b163d4878590da1e12961c1e703ca0adc394830ca58317ec15b414f8d6e139a0a4c14f002e05223b3c3b50ecd189e95d81448c43188438d86268ecf172c05783fe8ebf15bc3b787730ebe1d9c43d88630c9a151c2d552bf8d820d3a95ec5690c0e18e439952bb824e04940ff52b98fa2221c43c52b78c0a111295ac38d0569414e29c860508911c160d781b9018207fc09290528e071c0c38b8704a0a7089c0658029035e06e4829528784564a1a3dbc53908891dae3b587b6a5671ed4405c8411015203e44b886e900b221c407475b8eb62012958c6930b55001e00380010b220902953c3b1254d4abe2da85b320d91ee644387b89057001c00185b504e51d8e3b1882a8013002400092ad8b1e0f22955c5ab10bb1d7c42e52a98b56151c32447d58ec61f52403c75f100d1ec644487b0a54f161424f83be85630e3415848118ece2042952c7b111121eea3d7c8870f5d1f7e3d788870fbd1f4e3e988830f794a8e2c885aa8207040c950c849253f21cc3be529d82c20594014529b82c6057c01452998a6a037c27384e50b8e0ffa1d2c38707494a5e35b818b09cd4a5606982bb02014a4e038825891171f8444b888a872f0dfc1cb529182520b82947c083011200a2335c71f0e3609e415a46658cd6154c332528d898e131425c8a56a51711c424291c4a513184c30791f2a50f04a431d82e0a50b07940f681d0a5074a0c8ee842923814a0e20b841123954a060f381ef03a149fe17d83288463087c118527d844e156c16b825aa4f71c7c38b827d06a549e638f871703120d428b2d1650c1e182c8b15165a2ca184c90a527780d2414e03681fe931b0af4160898c9eb301241df4eed808e0532770c473090a414a76fcee11dbe00b40188f589dbf3b8477680371dbd3b86017803500763b8293ac2150729) (ReplayFast.packedGroup 6 0xd9c5c19335283b05f42868209108a1e4405c81aca8332a5c5e39419177d506e22e82c127c15066286873b04122b9c1ab84570bb614f44228849109e21b443887f70db21c3c357861717060d9c5c9940711320b045a2899f04ee03741589417848a4d529efc5ef27bd505615d80d32821504e02380caa8230e5c9f680fea81f4e34312540d8d7a063416d8354a80f17c415e9406a8170374a04c2772569501e9f893d50c2d224e36c87958f2a224aa02c08f0219500e06e93669763112c5ce85f901be111c1e68bb0a803019412b53ff84ae0c3a9fed3c30a794c2e98581aca7f7062c27453f982fe14049fbc6ad09b54f9e10493e6a7eb17bc5ce4709832a1b0c274461b879a110a30ac61b0e1218529f9c2090a794fc610393ee97632ec42608a22a7a30d5c104850b27c24f429f7c747072d4fb63bf87f4a7d7037495a53e98e920e5a9f3d339262a06b29f2c53d10961f229f1c0dd27914f863a4839725eb4bd429e53df81aa10da9eec06101214f6e8b6841d1f014f6620d8f7aa7af06b498a853ca7ab1fdc43b53d38916453a9e8c37517254f3e41f8101168a033406a8277256a18145ce53cd8a7a4f2e4258874a79317ec95a53c78c0a4ad29e2c7630ffd4f0e36c886d10894f0699c92a102014efe400879e8f871f0c3d053bd88b2267a9ddc18b17714ee6030806303fd4e1e3b2879e820711740819338a6f7078442b537381fe185c3c08876a6d7006c04853618af621fa9afc3cd096d4d2606a8100a67717e4312533588b214f2994c5fb05651f9e3f3884ea64f08245df5325835a02cc086531f8dae15d436c415b8712056a98bc047266911161c68444846715ec119529981b24a6297fc22326f54bee1c5931ea5f3160499252a98ade4aa215ac22705694bde1c69360a5db082498b52eb80624b82973d397270d4b4e0179328a59715f496952c386fe4bda956d2fb25f148b620b922ca52b00cc9af52758d6a4bb2576c38526d527a61c69372913727a4576489986fe4cea44bc21f2691225629b92fe911f16e499347d1876a1f42446c1e9258522261d592ac910f00ec96548838afa08c243ec03d25cd21ce33d869e909b1d2c97548418ae608c2167c225059d08b610f822c87330dfc1cc42a7870a0a9a138c22304e109d6111827484e7088c13943f1875a0fc241fc211252914f6296853c878b0eac1e243cb87560f2a17cc38305f1090e1108242847f088411f42418442090211ec22104790aa61c282a885eb0e0c17a42a5870a0a92117c21f045d0b4e11282d28ff30dfc93a439586fe0e521c9c37f072511a61d78468878f0eac1e343c987560f22232c3af08c911b61d7846c88cf0ebc23344db8a5e136a21bc533086d1e6e3fc879a8fef1fe43fb47e78ff21f9a3e5c7f90f951e063fc878083c321340f04793909a1e4a40dc84d10351fae426883e8eff21343bf478d909a1e32008c7eb00211eb63f587ac8eeb1fac3ba476590821d923bbc8410eed20b6420882c90e321cc438481990e62062436c88f111920ee447883a9027223c40947e3911e1f8a429c89710a51da644b87689073225c41c4815912e20523f0c8970fc11f6644b87d890b321b443e483590da20d23f4c86d0fd1208e44188228f9f220c3e74833911220ca410c88910411f3644487cc90a3221c4284759910e1d62413c887104d1c5644d871490af226438a4853912a1c522a6c8530a992146428854c8f4321642a6479f90ae15320f0c79f03c11e763ce81e08f371e840f047978f3607823b4c79703c100463b480108ecb1d9400847618ec200423aec75d00211d663ac8010a76f012c24d83be867f0e0419f434187020d021a1c381068510e6299843888d70ebc2354ee1891a3b829d0c3b127414e3e1c4938e829f14d40a7536f870e4dba9bbc22726ed3d661d88f58a6fb08a49be537187124dc2990c59f26414ce61099338a5df1d24977534b8b724d2a9a0c21b26814c761da931ca6030ed498053b58af208d2988c3b526214b961d592e4a5fb14d497e52c1871a4b0295fc389257d4a5e28d929685670e3415942b9871a0ae2224c5390891138e29a84e2877f0ec41df4403876a100a1fec3b507f90fee1da83faa52308ac94844438a72110a220c5390881111e29c844686130e2c184430d87160c32187c38b061d0d561c48354869f0e241a7434d87120d3212cc22704b10956113825484b7089c12d42dd84560b72170c22b05c1094e1138252896f14dc25b44b58a6e12d2183c38b060d0c2e1c5830a8cd7038433542e584560b9216fc22b05bd0b8e11582e2850f08a414343d787660f5a1ffc3b507fd10061da8400896314dc25844b38a6e12ca1d0c38707410e8e1c383a2873f0e1c1cf44eb8a6a13aa273c53509cd139629a84e489d314d4274539d87664e7299fc219267d4b2629b92c8a5a30e2c96852a780964a9a9d9c5fb0c494ec609b8ba6910b0104048478b910a1e2a15ac25304b2166415a47998f3207829d7cba71446131c5df53ad827e4a4c1dc53ab977e143454b53a98ab6198a3edc8850fb54ae695c82d090ff19341dc880110fd4e9e10c83a4a74b072c0c5851ea7471e1c43f53a18b060efa9cfc06500e20f7a9cec0710b3e0f5a9cdc0e501c200a21dcc3a907714e66800916103423e0293dc19124f54e5e23a848f091640ca9cac20706b2)) (q (ReplayFast.packedGroup 6 0x1da40bc817b0262072a336c33f04320e9438d873528e22f0c99f8bc7177e5184a2c8b4529162e0c33680b30bb646349fa828d256919b65e394572672212443885db0c2e17bca328b9c819f267c54b80cf067e2f0c3aa83a5144607ac0f183a1177e14b4a3087d1108e210c3ed866d168a4b74a4585e5170650745e3466d902a0c443aa8387067e0e140698ae7063a2dc40ab876902fe05f45dc8b830d860d4416582f709d619b438983e50e6610dc2fc8b9c8fa3512ca188bc6819f267c19f8bbf152e5184a238b450fa22b9c9d880b329162e0c0be850b26724f9c42192ed01aa033c5ce548ba89209dc1d281e303ce5112a21c72328114ec65739447168a0cfc5df946128fa2e0c0be80b90a164f9c99c835d10862f1c976874f019a035407883a1173a3b9c302948aa5db0cfc5df852d070205f41ae8769178e1d3c51183a102ae0c745b847d1952e511c5a28bbf0e8a5184a2a80b30a164ce48c48849253e03fc06681db01aa4bb45ce92b7288618145e392b50fa2288c28b93b0a8ab2a5c05c8f7ea88f0cfc5df874528c2034c15f9455016603fca29929f0b9e212499c944b178e1d3ca235455857e45743a28f7f28aa069c99c5495849e524e16a80288fab1d5499b476184ee4da20aac0dd067e244448680b3289e2e0ca0582770e460ac41a98247031a507a0a9c15502a60b443ea8760a92309ac9dec17d277906765b8884510da204c42387db067e05ec0bf817d17722e0c1a882cb05ee13ac38683e50db206742174187830a061c01453bb867e4eeaa47c5cf0525523611b8266a77713b427893ba8ceb1d14285853d108a2124436887104360cfca4483a5178e1c6c2ed86170e1e17bc2f886d9173a2d141ae80df0ce9522e12e82b6a77b0d749de548984364cf2a43c18b03a11e7694f879c902f20ec40b548590de185aa41c1850282073aa40c7190e421c02a3fc73d06b650429fac0cd01d24fd49b9547d84ee0a42a3dc33f0a1213c45e38bb90e9a1794984547997261d24488890d09da06d40e0853d2586212494f80ff0206033406a8b45173a0e3429c81ff25364d52a3bc6810e6551d61f394738be610da31ec63d0e6551c610c946f8eaa0e92a36c5f3054d51ae2b99469845a16aca33c85d0f4951960748605056e1d1419f85090bb61abc99c93c3108e21241ad87db10e22e4c30b93650e262b9c1888237048a2dc4511815705f1518e13b8b82a8c3084c5df545f8b920a1aa2ec26b052521de059945917261d142f880d3067e517c9a1826b052e173c30b887510ee1dfc3fb945ca8bf1f2498c877f0fda517608092ef02ee288aa2cc745267e2f1ca2c80b328b7176ca295459a67e2f1c10c8745067e515ca2a9338a8af0cfc27684f327774eec0e854558be2210c424931910e24d0c30b826b0b9e0a5aa29c0d30be24dcaa28c6370ccd513e0be8359035951361af873d072d5076102944b174f0d74a0e490f8e9a179496e490b908a1e44102833f06be50740d68b8302f605fc13b8bb90d860d4a33ad4091705040e06982bb01fd033ea218bc70a164ce442387db0a721d1405c833f122224341c3874f074a0e8451181e706220c745b88157019e0afc5a28605056e502411b824917060be40be866d25da1ccc09b86b3174e179c32f83bb0b0d033e0ab850b26722124438929f108e1f6c3a280b9040a243c485810301fe01e403b81db019e034c9768b45026618143ac82b710b608dc17c87130cea185c30c85d90b55510e2859339109221c494f88450f22210c3f093190e8a02e42ed944d057e2d14074860528122e0c1ae9442a89b081498580ff0c2e0d7406680d30bd62e0ca048b44a897143439d853ca89309dc38b871b06a607bca045447867e13b427a87010d6e2ee20adc2bf02b55116a04872306a5510e286817d0d5e4f9c9e180b30b9e0cfc14b826b26862d1413b8b8302fa4ef63578342867f0cfc9de8ae7018e50129ded3bd177d50de39e943ca77b4ef4a1b54418eaa1892a1ec39728731b6443687eea86f0cfc4cf8bbf287a50e45c98379178e0db45c186af286e0aec5a2874904262b9c1ab85090a7a2114427886d0fee1b643fc85cf287f0c442fd861f0e324d54122830d03ea4b02a1ed43f287a2f1aa1fc379067d50f6a1c8b9304260d5c28493e0a877037c9b3543797860cfc5df845706f22f1c5df8bc306ae1424a1c8b93042a506ca1b899ea8730dcc19f5437972608543a28ae706ae244448693e10a7a0af44278b450fee50ac44c53c38e8a4f0c99c543583b65042a19c7ad10054cd698c8778867f4cd419f94318bca1882a17c6b107ce136aa16c27b0b990cfe19f8bbe81130224062810ca8570374188935528560914044825ea8570c449aa824505620adc13c872927a34a6c186433f9786115c9e88bc3266a0dbc5c18375152e142c19f542981ae10e219fcb930e8e05f41038ae706ae14f49f08843109e0af43f087f7168a1fe406e831126aa091415882b704d61ca419f82cb06114f465e18a97266a0dd45c9899f05822efc22e93d0a8331b0c275533595ce50645e19335284f023ca12c62128470a3c08654218bc615a2a0fc0c5017e00a2a0bd29b060d4cd6a0c8bc3152e2f1c5df850d0e7608245738357133e4cd45c9837b08b202e429e9415109e2d143fb85fb04ee2264a0b82b2a66b143439d820906ae) (q (ReplayFast.packedGroup 6 0x4d72a6cd2b5056e09ec1248568a8e7035ca3954d78e321ca430f54d580fa534e3b78230a9a3065436184e6a99f036406d8028a99b4fb41cc54cb82fa1abc1a054c986de4da2a63c687061d531627883e70896490aa61c3730749530633b815d05f152fe10d94bd864652d2a5dc515112552e63d687a0a96f15fc1dc54b58ea64c32449c35d112552ce94e84b6977308245dc54b1862e055ca57c67105f147d68fa91f30d2e49ca8fac6930d3247d2a56c4c309923032a55c16703fd52a635693baa4373f1c916921b0852493aa53c5090a1613c455b49e38a12142c4f154a58a12142c2818aac937752944e5844b1375529622c844f181121de07385f910ed528e0c48352a9431c5c312548ba91630daa4fd49f186e273c2298c0aa93f527c22e84551811527e4e584511375527630280e9088d526e1ec8262a64f0574993549987b209a2a4bc1bb2575524e0478110a7d308549f4548b8896302aa3dd47b1396115c4e7548583124dc2a3dc45908b630daa3cc63b0ccd519610893430e8e4c643f68398977305f435884f506862ee40d65463840a1ce405c945aa8c3214ca42530b840a1dfc3c9930aa8b302e410284592896515e95080fe8ec306243b042a78e8a084c153545581ca093c15b479d8f3a03faa24c5810cc5511e0298242a87f1c8c27353738c0a4dcaa15c2b103ea0c3a9fec20908ae512a9fac6ad0db14f9e15f86168f1b1e343ee41ab977206aa9f2c5db27754f8640c8848830b06140a081cca79f04a416e53c782ce12da9ddc73b27f94ec615b8247049e0caa9d7d39b056d4e1e2608c22a6e703a415b53278cee0bda987c01d02894b760c781fe978f13a45e1c1ef0f6d2efe0a4905096e30c7498687190e362dc23cac79503592ee63c987e4976317c411b8aec912705f4357889303592e760298591270d2e4e13c92b4970721742a64b45848a0acc158872916892dc612282b7168b07d41864aeb86ce522a573c277152f03a49e34a238eca1f02488c85d0ff9042e0e9928103a22444085499f8a72111c0ff83d115d524460218085030d243602493a09217010c9dc8090867f07bc08840cf92162f0c5df833f1762033a485c0cf08ae2efa19fc33f133d20e63c881ac867f033c22c8bbe82f708549f041558252052a067c33f02aa033c063821726ce07bc0e58911121a036c06c810d008600a40a093ae82ab05ec0aa88388ceb06541a84155977e19d419f80cf02f652245c982bd168a2b9c3a3890b152e4c9c285853d262a0552485c33f019e05ec33a948917262a5c993943117861d1c5df850b0a7a2e4c19f82bd17722d141ac9463052119d65df8ae7067e033c0bd948917261d2454b850b25860c444858b9d017e0d645c186b91222243433a8268907350c45e146aba61e45aa33ad28f26aa063416a8350833b15442b0866682f72a5c5e393270a2a033c19f817b06be0d745c98b8304364cdc3ea839f29162efc39a871717860c445a2852d0a7a176c1c2884315ce0c745b88a2302ae023c0ce92f3019a1da20bdcbbf152e2f1c33a8bc310722e4c39e833f0a2a481c993853d0a4a2114427879110da1fdc1ca86ab016606b4a27817b17061b0c1a9828d0c411aae5c9873d019e0cfc488890d021a4b7436c86ab0d5e2e0c573808901064d540ca835306a24bb613e9492a5bb173c310467590722e4c39e8675264e033c5dc944b177d2ee65c99327109e1fdc5dc839490734c9c28a80cf067e4cdc3ea8b9d177e1cd438b8bc3016614f42ed884524161e4414681ad02f605f441c4675a64e033c19f915d06be2e4c3ea8bbf0cea2f0a5dccb931222243415e8ae728562d125cec0cf021a023c573490b867e457243bc3d1088d06a609b81a8907720ec42247d1872e1e2e0d687930fe919b6a1983b8854f17bc06a9372819f033c5c9899f28c20cfc33682a705820aec5738bc3168a243c5e387d110ee2e0c1ad878b177d21de2fd94490c491e2e5c9890f178e1cf4a3d853d109e1fdc19f9207113206d4a1f85cf051a1e2c35586af10730d4c5c147d185822f0c15d8b45121e2f1c39e9461067e51f45c1835b0d5e18842e78bbf0f1751ec9fe42a7977e0a9c06080c901665184a3c91890a1213c45e38bb90316053a153cbbf067e45745c982a7168a51f45c1835b178e243c5e1878b09da13c49dd8bb903c6053a3c5d1892672146c4218bb910721ac40c1942f09b62e741f292b6854f2e4c3a48f7f28c20cfc069887717861e2c3a685e50c460a5c2f5872304d61c0415384ed27c91e2ea308b930e920cfc8ae8bc706b62e0c284853d25862124188929f279e2b9c389c07504d119b60678b93133e518454b866d05820aec5e18b45121e2f1c38980b3177e512c286890a8e27243c5e3833f06be02e47ce466d952e033c5c9833f22ba0d7c1ac8bc7170619b45a2827726d207bc0ca8191256a2ee42ff860508062e741f3917e8cdb267c54b80cf17265154059946102064a7c4248bbf0e9203be285853c819f267c067833f043251c45e1933f178e4d941888bbf28c219b415f8ae7168a0c745b88a230706055c07780b30a12176c99c8843108a212440a8813253e1c4a077c2bf168a2f1c296833f28ae4ce44238843108a21243c5881510264a7c07785db0e2710c421783b707ca4adc5ce85ef01aa10e407e83c100ea0f72077c0ef01e6) (ReplayFast.packedGroup 6 0x12bc63d858f19ca318c31a84691052201c1e284332a5231b426a8a51184639ee2658c2099cb0e241c58d90938f163c2b786930b56216c4138c75095e046c31684688ee315bca9344d1938e312ca9d80552a5e33942688d071a26163c2b786930b56216c3ad83cb095e33f2268c05508de0e2c1c3802f02e601f43b888351cf60ca40b98dd309a23aba73dc02f02e6552a672d52f08de12647078ce5005e01540b9807d0eda1d6c4138e7b1d5e12bc08d83cb0a8e11a273dc58f11120f2c21984af2a523aa473d954307ce12fc52d4ce580aa1cb4a9681f7096e0e2c1c38d0719fa163c25783cb0eb6216ca9e869906523392a97c05508de0e2438f838b0e5a1a3434f865505be54bc6838cfd19c6163c25781230c6a554e1e584692a831d8c404552f805e01540b9807d0ee220d42688eaf1be2544c6a34cef88de3174a968e6518d233bc01795412aa61954a978d34aaa754b424c8e611c1e05cc1c583872a861a641948e00aa8729742788a62aa833174a968cef02e639c472d88971a6954ee4e38c4b1caa11bca9687270e3e07c439692a7276e1a7c27395432a7639947388e611cb615bc349862d2a8254b444087ad1a6a55460188840aa9f15bc2d5886110b25506324850909fa30caa9dc71f03e21c9c273872d0d3e54b40fb84b72a9e3b0475784af2a821c7c396869f07160e1ca9d554f80aa1c7c396869f2a5a07dc25b838b070e163caa78ebb095e0f2c3ad885b2a7654f61c683870b5a2d745f782bd2a79553e2c7856f0d2616ac42d875b11120f2c21984af2a5239ec1f38a5d2a9b130461955438e3e07c439384e70e5a1a7c0fb84b72a85552e02a807d0eda1d6c2c79539079612bc75d4e55938e54b4a76825d1caa3a6c7028d410b1e1a64aa4c5732a8f16acaa2c8650f5a08baaa1cc6918fe322c63d8c750d2612bcaa0cc2909e2308aa9fc35902f554f652b8c2917de308c0bb874909e24b0aa9dc3291ba5272e26184cb138127164e289670982272aa9cc56f0d264db2a88d5110b5554de3539354aa6b14cc06b81e08ebb201c3ae55338f4a08c2a98c17300f954be1c4838b02e6544c16f8de8aa270464a8955278c5e5472625d52d07121cc40fd838b071a0efc0098015002e00ac02580450092096c2ac855b0b120a1c625844707fd394670382309bdb20b43d54c4b87120e2c1728c4b1bda0eb404b952f2a4e39447328d9f1a6a37a42b982230b7208c43d188510c6a396aa93c3ad07120e2c1728c5718c231fc631821f0b7215cc11887a32a4e31d2a97c3ad07120e2c1728d0719a2336c6718573043e16e411887a319fa549e31a88509ca301541c4838b05ca394468e8d29044604643ac81730eda01f2728c05507120e2c172821f1ca21d6408d81191be139463d194de938f54b41c4873103f60e2c1c68447138e0efc0098015002e00ac02580450092096c2ac855b050e0ffc1728c4b081637b66798e511b4631b469d8ded0756088c04a80550232381ca6f4c4b997e32446558ca31962312c64b8c9f0756089408c8055013a2104703c7650f55271ea969527138e54a47038e0f8e4e07c424c84e6938f383c4e384072a5a394474081f70e621c7c39684b70a7639ec3128dc5095e184c613552d87160e34a95c59f00e2096a707d52703ee1cb424c84b5273a381e38f95270e5a1a7c1f094ed011e09744dd8dd39ba61a6434b8ed49ba738243498e0e938f0e2c4e387bd29da0f824e3c1fb03d2524c760871f2a4e1cb44e38c7b04ba1a9c70386991375271e76081f10e4e13a438f87310c4a374c07d861313722724a6289c6aa530e2c1c683fb07fa156400d825aaa4f1cc40fd838b071a111c1e783d104b554962df9300aa47006c06555218cda08c2a8fc58f07895476349848f0c99546e2c2951a8c971ea442c864aaa3712647ac55198b7e17a2a81c8690bb9000e001800504ea1f4c1694bcb97f20c5c5e54d19a74604f262ecc5d1a314d6e5c882bb1685364631d82de9b1b0d645c24d87893a36060e281489afb007c0a54d778b6a4d6a6b9c7b707ad35b61c58387065131766c3857318ba35cc01f88410f5620041dc84731b0135960e28eec99af1bcc3324c5d9b0e540c6b6873107160e341c38cd71b1a35dc62e808f06523594a71860d17222d0c15d899c9aef335c6c68d870ae6540c1c58387006221043d2885d2a2216bc3058d7c99af335c6b682631ad3160ca7b4cd79b0e15cca81838b070e11bc6c88cd71ad200ec42087ab0f4a1e1c42e813d06521a342d5858f02e635dc1ec8c5c950f2a24543835b153136466c3871f0e5a127c6c895178d3e545634980ceaa2704f49628840aa231a34194550f8076543609e92c50461542e38f872d0d4d54262c79362aa0f1a5c06755058c6a048c234550384c235b2a80c71f0e5a1a8aa7fc2310c9a53f642c87a89adb0e2c6b68ad4a9f753bc1934d6d87160e1c1928d6ca9f31614a7bc045077d53d6317864c9ad30e241c5811502320b746b44d6d870e35b4a79c9e706262b62a78c38b070e0c92a77c71f0e5a1a7aa76c38b071a53ae0328252a7cf17c49f354e987021abc42954e78fb21fb2a08c74704220b04a085433a86608c27f7c03f00763fbaa72c229044e0acaa71c7510c3d18f631f863ca9c31abc36c4b9380524e6c5c954df807608b2a6ec0b9040a06b2a6dc6570cbe)))) (q (q (ReplayFast.packedGroup 6 0xb2c110838907160e3416e93cf05be556c08a801f19d218a42b0803b09060a1c4208d9d0f46209c428846b0b6a16e42698e452a4a38a26fdc29f1b7937e61c4838d0b8255526f9c58f0c1616a26f8c58f1bd3184c2d44dc582ea04f26dbc3330005367e2c785a89b2f0afc1608a009a6b1dbca6f4cab87120e346364c8b892e0ee2642c095012e36746d88e2898ff00fca904c6d85360a442e082868f8716e43e1934a89a31a349b1423389a208cc62ecc5d0ae615c46974c5d9c7e15fc6a8423389a208cc62e47978fb61e5a634c5590bd12d2615f93e70f8a2bb2322c2c1057e2d221c8c5bf262108cea9682330c8a0f7a119c2332a160e42632d4f315a90e461c5838726aa0ca4695423384661c7c39683910d3e35b22eac05500f90e4638f872d0d42374c06743658d421a54067423384660d9403a952d07bd0d9632183650baa1604a968389070e31b46328c690c8a322c6e08e010dea1bcc7098e6107222dd419984271b3e0a346554c6d8b020e241c38c7f0c8a322c6eb8e090dea1bcc70e8ec107222dd419984271b5a0a3465f4c6586ca54a401f83a90b02087c39381f107160e3411887a30f561e943ad880110ba0ee4a84846f0d1a199433386f30ab618a42b0825b10a2139c026801b00ca0f2420083e918d90d96aaf952d07120e1c7128e3f1bca321436386f50de6384471c8d3518ca19146de8dff072208bc5ba87a906661fa46ce8365051a069c6534d358b1e0e2c1c3803104621e9442e85ab0d1a4d541948dfe990b38fca968e250b02322c63280311909322e38f838b0e5a0e34032864504b6156c3538662990b163c2c082310f4a21742d485ab0c121a342f48c578ac2198a528c4af07952226009801d0295191612e94ec8bab557ca968dfb1ce237dc01f82310f561e94400885d07725424237868d0cca1bcc6f884791be5174e1c5838729f508ce528952d0466389471f8d2f1c8a163c2e98c65006237a411845d3aa5a38942c794ed04ba36f46ff860d0d2a0b9611794670b4d08ce528952d05ca18bc6cb82331a6a39aca93952d1cd6103ca9d8c8b0b6a36c46cf42339b2e08cc6ab803f0ba63214a76825d1c1a08c434a87a510ba54222e9c03f1b8a0ee423f8eb48467365c31782330ba6315c2c782250752103c69d8db11a3a16d4707879e8ba7190c398871f0e5a0e341c394ed04ba187c6918d2b0d42183434a8b6317f2023c15d89ce85cb29441728d51007e174c75742e5875254b41728d351cd6087c01f8e5b0c5a11fc11887a30f561ea44008859252a193ca9485d510a10b966db82e51aae3ad401f85d388fe5482172c58f07520e241c5838d0466351c316847f0ba6096c2ac855b05ca007c094828719a2347401e82230b6a4efc1dc45d387520e241c5838d009a006c00e806505ca315c2b09295050e1fec68e8223111108ce01f821f0b1e0ea411882330f561e94400885d077254242d486450ba62142528ca511bf255626f4c7a510ba16a43068dbc9b6f54b46f28db71bd137e6a968e712ab6557c6dbcd291bf200fc118858f0f4a21742d4860d1b6d557e1c4838b071a557616f82dd0ab6007412d4e7187120e2c738555b87120e2c7258d911bc939c66f48d911ce155661c4838b1daa36446fb4a5194a2365c71f5557829a0de4334555581460a1a732c1c90525365e767841b1d3529465288e652a52365c7228dbd0c1a54f6677822e9b2f54b401f8d97190a39aca76825d1c1a21043d2885d0d3254226cbc03f2a52103c6458db12a7a16d46cb860d2a9733bc118553daa7618d4a9e4c8b807e54a4645553d807e54a411887a510ba16a43068dd0aa7700fc1d49529044a1e84a97c7ad046154a6a96838b071a16242c7825b00ca31a2732d52d1a5e34d46ab858f1a4618342d4885b1cca103c69d4e65875208946d88d1d0b6a39944284a51aa5a29447128d351cd6549e01f952d04621eac3d28773100221741dc95270c1a3702a93c38b071a16a42d7858904b60134264807c94a329446978d57081e34ec2c783ab044a36c468e85b51c1e1e7c732c6351a8d39562ac825a9c1f00cc2c7805510161dcc40083cb00fa12f41dc4a518b1e01540188a509b8b00c4a194db187120e346ccc5cb015e0a1a645c2310f4a371442e8c618c1a16a2528c2310f461eac3d2875b0ee621741e5807d098616aa268cc5d2a5a0e241c5838d09a2153c2b585510aa616142c1825b009a006c00e8065050e0b946308a511ce23b546fd8d5d1db236c41d5858f044a00c42da82310f46214431a8eba94a30e241c582e5071a0a1c5288de91a5237dc6cc8df90756163c10f80310b6a08c43d188510c5a37c2528c38907160b94112862f1916383c52884751cb5383e3498389071a0a1c2c78c750b563474444885a991718bc7328d511d5e00c42578475024608c4631cded08d122262c783ab0eb6214444485b90b6a10cc1ff8e8698c3322c6428c6918fe315c6308c630b6a0eac2c78693043e18bc5c185aa99df519c2d44c7b8b6a214263ac58f0b5631464328c4b8f5a5542528ce651a6a37a473880310c5e1a4c32694fd1081271e08c877127464b4a268cc5d18963954396952d03ee12dc2378389071654ec67784d118a231fc2c789c7191612647078c75095e046c528868d0caa0b7c6318c570c6a15cc23485ab10ba20a2528cc510236) (ReplayFast.packedGroup 6 0x14e4520955f88ae290a52fc5350a7251fc742955f14be0f9c523555fa8fe3a14ab786f314b7557c38e872b0a721a7c52d83e72ae3290425f8a4494b714d452d955f0e3a1cac34f95709bb70a7c6ed557394b655c625f8a5ca7474e8c327556f9d8a14d450f84f114393b660948ed8aadb559c742546d81ae51b2aadc5370a6a308429c955b18015586ab0853caad74a4c09d556990661ff2ab3c5350a724c74a3f8cc308523b4a4dac5370a72559c4e0844b1369559e22c85370a72113c600556586f21c02ab1c74508ba4ce4ab0d3cb0c31557e29b8a1aaab74c741f38e84aab300b407994d3a9a60202a79ccc30ae254d4a7983b910061eb41188c9aaaab0a7c120553b8de61274332553588e632eaa94c62d1975549e42c8860aa43130c5d655098de6147aa7dc1cb0a413276657939d193953ce01f8c9aa8ff14d429c94358b7e0fea3e8c51508b602e4102873906be0b04a1a87d0a88f2ab42798aa8a87b1b0c0ca8352a78f1cf4356943ca77f089c13053638ea21a9a488c9110b5149f62b886990b55272e17d927d05c127164e589c4a58f15bca8e4e138f0e20b4709813c9e87017c1204783827e11ac41387829db30db41714eb58d261332757c6b709c5387610f84830c5a046c44b8e1d110d3a2e0d08e71a58e08c2728c5bf07fd38763d187a9104e216470e4e4b8c9238e62ed85a49c671a4c2d24dff843e221a6fdc55904ad37e62e584009aaf15b46f98d47a8ce08c2631c62d0246318caa84d3b8f522164a8e4d2d85f60962694c591288d34362c785aa9a0755042334cf385f60b82673d3472769338e0b98f4299a31a249e34cb787ae019c1f14ca384fa06441a6411382460b4c08982308f67090416387cf0f65327e2bf803f04610d861c48387038e0d82136cc4508e632da11dc03f296d067e68e823b033e11bc622423b833e34742548ce929be37946748119007611bc3d187ab0f4a209c3c3885d027a046423782331c6618d423484c318ba4a8c71f419f833e08ec1364c918afa18bc2d8c23105a2044e08987a284db329c1c6826d167a0a246ce8dfb046509b6674848f0912392c2d88e388477067c68e8cd1192212342548ca304da327c08c857f007e0ea41c4838b071a2dac5bc8b3d059a08c43d187ad047533162078cc484db0464246826c99b71da43f6426d84660e241c5838d16d62de41368b3c99a331142428c45091a340c2d8848b1a2518c610387d084db09b42bf803f0752088411c8e5085d3048c17445b187120e1c0e483618dee0dea174c63508d5067e68e819f1c2200fc2bf82310f5620041dc848d19cd0b3ea9a885684e31604334419f9a3a12a40f481f1033e329c6518c91039600fc2bf82310f461eb4138423b846608841c4838d047509c608c83a919a209c41748333059e327a174c3a9046608841c4838d167208e43ac809319550b3e119822107120e341c382cd06b22cec11dc23b04721e843ac85b101260a1a138c48d1519067e68e84a905d233a42548de504660e241c6819f1b3a0ccc6fd8b38833f046401d8db11bf237fc7148e450b6215442b083ad0af208c43d187ad022609c4363819e84e308cc110838d0cd2392c31786cf0f420b4411d8b46833f00ec620857904621e8c3d487a70f72044c3f48869033e36746ff85b11b7a17743068e3e833f0464119837d066616d4138827505a60d841b182cf0bba0a8c150809b0c6218cc3a3819f05e24dea174c2e9188b15fc63f42e985d2123467142e985d2123466d8db11bf233cc2078d0c85d315fc01f823307120e34199823116721e8c3d487a5053e1fa442e8cdf06660e241c58b6704660e3459c82f105d20a8414f82390752088408c8759013636e41c4838b16ce08cc1c68b3904760e1c5ba837d0652284c346820d026e0d8c39e83990fea16ac62281e09a3b0e246a38d2d095234a46978c971a7634741998233071a39c459c4d3b9b6237e469d840f1aad351e6a38d2e9abb1c7c1c5872d070e1a7c1944d47992e0a3c6ab841b1a8133461c4838b070e2d9c5b483591509322e108947e8953322c6ae8c971a8e34bc1c4838b071a0b749e782df022a007c66886290ac218ec1438d1d09520a3c6ab85b51d160ea411982210f3e16446a84e8b890220b423584d3081e4c0469d44a9871215841c682871a3a351c6978cd1090208cc69684a91ce30a7c69144a987120e341c38b3d16722cec254835b06b22d1c28e8a809cd71ebc1204d5d991635742bd8d2e9abb322c1c4838b1b223572645c2cb191615fc2be955a9cc30b74712c017003e032a707c47f077138362468c7e9917383c7068c8b1a0e00fc6728eaf1c4a3b5272dc01f05b9383e7068e3319d200ec7078e25846218b4241811b0f461eac3d488270f0e2164234813d0986193270ec64d1c27130c2344e0f8596556a706c38907164f3a6ffc389071a5552645c38907164f3c6454cfd8d2a1932645cdff191633f42398e09807e19b26d4c80319971eb4420466d8cda2102645cdff007e21043d5880119160e241c58da91b22332a6d4c03f10821eac4008e091b520e241c5838d01460a1c2b082de9b5336a424083b89c1300fc4208389071638246c88eba9c1308cc2c883890716046c24082df0c5218ec1d4823304421e8c413885108d616d42dc84d31db254947454dff9c660ebc65382330b22)) (q (ReplayFast.packedGroup 6 0x17a4304953c99f7335401687850e3a1cac29a8cbb19f654a423d869f1c1d08fe1f68cd5005a1e1464d8d611a9615bc316823e8f4314dc29c8e688ed7088c14f888e847f14d4a928d3f1a960ebc39281f3051e0a3469383531a3e4f3c11185b905ce0bec68d8591053e1e843b5823e99ab0fb4016853519aa326ca9292a72aea34fc699840d1a9d34060fe82b699f70fb40169469197933561f6878519aa33ec3468573254e342caa34cfb99aa1a341f6802d0f0a14d4a799525007e15cc11887a510ba16ac6bd9575081a3a1267bc05329a9338666e9521143d337625f84cb1435308e2578c2299ab1e142b983ed0b0200b429a80cf192a3354a928cdd075200fc11887a30f5620041dc846f2aea199c3148ce1081a11e473e4ce18ae6087c7428e7f07d30fa44284cdd8a6a549429b8e2b1c6e55d471e84d5176a2eae25f8baa99ab53cc6544c95a54e0fb60168785192a33547198d1107da33725cbc2fb05bd0fb62b983ed19da00fc6d485352a4a33dc1dc840d08de542468243ed8a6a5494a8d8ec519f50fa629a853907da0fa45cb4cdd9a2e340429a802d192a38cc688952519ee0eb43c28cd50ae6087c66c8cfb19ba153442e8ce11bd315cc6f44cdd8a6a00b464a8e331a22549467b85b9051a3372719c02d192a14d429c954f19aa087c9d187850ae633eca7d8cd91a2e34041d6854d10ba182c719555b8a6a14e40528402a9f716cc2da8cf71aaa33729d1c02d192a53ec676951b27463412aa7d31d19ed53ee29a8539263a103c67b4d018c5a3402a56c85b0b49392e43c8e4aa8d353ccab98ca898f7088c2b68c7aa74714d429c931d082633da762cd05080e33da2e8c5d10b4939d636686489c1f1a4caa74de1803e05326edc5370a7216442c78e749b2b007c0a24b5580a64baa016c02d28fe00b46aa80b3052900b63c2802d1b2a52b42b980371c1e378411a94691d8a3a249d187250e3a55bc37e8ddb16a94e8e29a93a29d8b1e142b982350f4a217430684171af63b147198e8ea8d31eac400846f09360ee471584171c9137860168d95295a383c6e484171bc1383ea3480370f0a15cc11a87ab100253ecaba84111cfa383c74754698f0a11bc24e9573006e15cca3483b910061eb411a555382520512a34c0370ae6342c727869328d153eeab98e370f0a1c7439595750d3e393c34984751c43388452754ada95a53ec6ad554d886a0f22a7dc02d1b2a53ec2088d3ea9f755cc69954ad882e34fa9d1c1c70a414b36021937902953b16291849d0852376c7154e9f8b22014c1204e759cde4e746c74523838e14d424e85229cd316442c78e439a364e7469c4d8b8a6a12646c58dda9b2b33dc2058cfa99e31bdc334402d805a39a266cc5370a7216442c78cd9273a33c2016c02d082a108473c4d7b8a6e14e42c8858f1af64e747294d0b8a6e14e42c8858f09b335d49ce8e2689af136426b937a88c714dc29c8d95273a39d2016cd0b0f0a39fc76680971d3e00b472187851d9a15bc38e872b1d5a1a7c3498e85075a14dc29a85391d8a12bc731939d07b2361463e822100a616ac42d88630eb21dcc231954d00f93b1629b85350a72301661183e7180900b62378e850002001401c802d1c7a31f41ec8ead1cc618b425795529d3f39fc74f8e431d67012c9d04e9f882e3b22742c5370a7216442c78e7b9b0a4e747314d0b9cd24a9c6858e43082a342e6858e7e9cd3341420a8cf6846b15cc11a4e43882238f2685c4271c55330e31d8c8382520b8a5aac4111c911e163c28e7a954f005400f81990289296e29a853926391e165538a5b1d661e1424f8d0b02e6320c1ec8e69095e12647628e9f0a76556c2108cc2954f296c5aa8e430b0a4a9c1df8049154d388671085371822130460b4e218a6e36be26594ac954f330c6d78e211d661e1429b81eb03e6342c0e581a108ee2a9a6edd51b03d607cc29a92a729f52ff62638bfc9b5f36bc7628a5b16aa390c6ed92a71a15376e5aa8e431d661e1429b847d02e6320c1ec8e69095e3a7c29d8c0c9b5f296c29a8d8b8dee147a5aaceb308e62d52553caa709822aaa1e4c05f0b2a0f225aad2cd0a6e296c7598535182630342578b551b163b1437995769b171354ab64b558a7214dc734939d1b1614d46098eb30e5e07f4ab78ec509aa3a146aa8daf0572376c5aa52cd8f0a130429b8b9e99b7336c1ca4ed38c5a4e8c9664a5b94b639ee72195671d0a101474f4a5b9d3e39ec661840b0846296a73dc7850e3a14dc39585350a724c747428409080e3b4c762890d2afe1a7c73d8eb319060f9c1ec8e69095e556c2658c04aaff1e1424d81731a15296e52d8e849cf71e1438e85370e5614d434f8e7b2a9a308a73dc5370a6a130c73d557d80ce4caaabdc7250e3a14d428f852103921bf2a84c5352a1155d63798535093a147aab9c583276d55be29a851ea96f126c2904d558a6a14e405785cb0805148e37b852294bf18ec1714a5ba8fe3b4a3c2c5352ade297c36385250332147c237957528fe3a1452d8499093a390c6858eb3007a046c09d87850ffe52dc6aa55718a6a55c41f39572aae314e4ab84a5f94be55d6aba8e9eaaef14d428f85211da61c9438e95771c8655e4742841719860724a8d86fcaaf314d429c83fd07f600542a883beaaef559c2078e84aaeb1cbc38e861d2aea112c2268a60aaeb) (q (ReplayFast.packedGroup 6 0xec7384691a88e2aaa336c0010771175608e83c107b5157e486957a8abb046431792b90ee1152610f8887265e223a291c277299113662268b08824311dc0908463891a38da090c12108de160c231412188de048402293a108c755e423b8e7d1d26102475c412188de04740908f5908c631e42418d8b191d118e0988edf08c611dc6a5446380aa000c2b981730baa4db43b6875b09760f2a1f4c80b0f55048624484771d59047608e85370a72390a08ec11d0d2200c42b982310242118c2b980030f4a217495841218a921e7c1d7811d0d2200c41f483ed0242148c24f84d91b524a522a4c5370a72370c9ce8d668a470fa408e83ed0242335429b85390a464e7495383de8a471cbc38e861f04c6363c3068b1687d30fa408e869114ae00c42b981732a19136629b853909b11186094814c824300b409083ed0a6e14d429c846f0f3e11849ce85231c4e11e452e8e628a470fb43cf92a70a4511863cf84610a4711d4231446187da11bc3cf802d024214d42308d7508f229746c2446188de0fbe2c28f5886cb4b142a5411d86ca047472c42d1807e15cc246866c823b0d941688e151b86184c38e872f0c4a04742ac80031a7215cc2a481212ab6394c1d6821f0a6e14d429c879f17362ebc5db822f07de1184a5c42d186ca370c309871d0e5e1894168811d0ab214d42ae802d07da0484291955b0f3e398c72984d5176d15761b28d391b8600ec00187248a9315cc0168a5700763a2c1f4c4770f3d0d9629c8537273a346c29c8537273a0f646ba836507da12342b8803d07721ff442e8d7f000637a46b343658a7214dc9ce8d7f07b235d4168813119aa106c6c742d18a6e14e4231856f06ca0b449ce83d91aea1a4c245887f1a350d96316879e85a334e410f8d7900ca118c2b7811d0abe15742ac800306ca0fa401683ed0242010caad879f1ca60ebc42885b91b42028c01481290f420b421f4cd3908c600ec2b78d3b04610d9642d856f00064ac20fcc2fb25210476abe8d3903f20b4408e85492afa1c7439587d71c4e0fa41f6882d06ca118a416c71d0e56161424f86a728f11f5eabe87d7024210442148e5328fe39ba3ebd57d0a6a14e498e8e53080a39621f4c1f905a21e7c08e8549007615cc11887ab0f0e046c23b8dc4847f120c32641f9aafa35e403280030e5e07f40fc872b044a0b2c11f830b04b634e495a85731aaa394c1d687d7007608c43d1879f0c6a0fa23d0c2250f411f5e69c8573044a000c01681210f3e18d43d0cd551ca60eb411787a310a216cc1468e6e847f55f46bc825d280234e411f803b000639646e187258ae616c66a38de8847f1cbc0fe92b51cb208fc6aa8e6f0812394a08ed57d02390b4629b8539110504766bc825d00ca34b2001c5910b1e04742c785910f3e20b4392858f0b2214fc2a385890a6e000c16887a10b620fb424f8789974613045cf45b1823600ec0b9869107b235e468282e705f616c46f542d1800620b416887a10b22163c348882d0a7e00c411887ab0f0e1dcc03e800d0f110b46392858f0b22151c2c483d91af2341412e80651a5a0b9c6f587a102460b443eb87870f1332542a5c03b0279000e416853f0a8e342c2a58003093a336408d803d270a0ee43fd8803104e1e24234813f0986066429a80cf0cb61492001c54b1a161c942c78591094604c4001454b9a1620b4392858f0b2230fc001c02d000604842a58dda987f14fc2a3811b007a4e141dc87fb104e11a42608ba294bb0714290482d8b1e164452e8463105a1e7c2398d0a94bb163c2c884750f3d20b62c785910f3e11dc238802d1d0a546c09047258b1e1644416802d02421e7c392847108e611d47428d0b2a36118a392c5910b1e1e7c2a4882d0f420fb401681210d321cac38e86a70a7e151c29a8e091a16296c6bd8a5d08c61c9443c8881104e1eb4118800508d6135474281c5296d297624f8e2090ff00fc43f482d8b22163c4168a5782361e7a441cdeb273a35aa416c58f0b2215240ba872b0e3a1a9c34c8a630a6e295c25c853514ba14fc2a38539270a342cab884f11af63a1498e8d8b0242118c01a8d192a391e7e29b85391b064e7472f47258a7e151c67e46918a6e14e4635939d18bd152e29a8539081e4c746bd45498a6e14e4701939d1add08fe66a8785023b118c38e872b2a2d000e08e8cd5005a1e1429a85890a9615242c8858f0f42118c09095251af6000c6bc8d6b265601340338c5f006255443d1828d1ac602743ac81231b05000e3c285370a724e74146858f1bd614d4a928d7b0a8e15146d0809d051e3854199827500061ee43d18882824314dc29c8c9c823b00b43c285370a721e7c2c8858f193a1e143cf859119aa163c231858d0b16151c2a485890a8a08fc1f681290a6a011ca928d7b051a1aa42b9821f02521c940f9852b06a64f3c17d8c3f1b0635e46b18d7126560274026806718be08bc01887a30f561ea43b287b90ee6216408e8121269609cc03e807b0672034c105814b0f3611bc38a86910c991e7e3c2823f0ae60fb40948cd5005a14d467d8ccf1d7e011ca928e8f028a052c0e181c508de3b3426a828d1d7e0ebc10f872503e636d41a985b905c618a4428879f0f4620b4118800508d5341612e937699f71e1411f857307da04a466a87250e3a07cc67d8047028a07140e186ff051a0d4c17185610aa6) (ReplayFast.packedGroup 6 0x28d41018aa0abdb08a414a55eb8af255baaf4c7230e36145c3804bef96ba0af45f755dbabb62d62af3c59904c557965e2835f1529578e540835f168d578654a83591701574639887230e5e1c6cae855df8b860ffaaeecc3717ea0af45b055db984e0af45f555d98e621cbcaebc0a1013e07faaeac459089625d2ae9c013002a03aa1a3c12d068e0b72ae8d37504b55646ac887ec949312fc524433f83c60cfaae7d021080e409aae6c1ef06a956c60f295b0ab971c8c38d836b0dfa51bc31d81e326e1222e44594e0ab93195c320549381be524aae3c4cb1599571625f8a54ab870c4412f542b8452089c115942aab8332dc1ed55bf8dea19a2adec81b0fe956ee2ad85610c0d56e620a9472ab6f24341f155b586160c240b18256ab6707d408855b183ea043aad7c1e3074956b60f6814eab570f3425855a9811e099aad3c22704560c22ab6c16726fe55b296fc03125be5542ad2c31d274531ae3008c6aab4709141909528ab4309141908266ab3f4e741f04b71876612c2446c31d16e20914446559d87ae01bc187559b8452089c9bb559981d607faacbc58307c5205e71388171c65565609b8a80ab27112c69d53fb81720d7c6d049a58896269228dc51b27f5564633894e8ab1f11642278b52ab1b059c187558b89962562ac4ca95026e2e92ac3c07504c54e469c8853cab0b091413054cba9962caaa5bd4b7019d2c862608b20ab07019c2214f438f6a3d0a5e9c31906262f4aac0c3c119a155fe59584cb13f135ae0ab8d6aaafb132c4f652f58e924bd43fc557b8fda0e52abbc263048a0ca413455758b1e51aaab8c4c1181d55be01894d2aadb3344ab3c3cd0c0d556e94d830b2a9f04b40ff5283a5063e647c6840f1f1d551e1228328aa7b4ec411855338062554402a92deaa53059c1864e6b9cd61e8aa90c3710e015476a8187a6a7634ec43d152a1a54203f27a1c5951e852e7e0e48b9eaa2f1f34a9953f5840e0d7c44c479582fe1e549fa5513a73a4c8c158550d986e2994616c4c1185954265cd899d08a62ef2a7dc0cf16de0c5c5105289a512479c30691e496172c2c2258b2aa9e727e459884c3163d539e4fc8b17098e2caa60dd4b914ca306c2638c36a9b306541aa54cb89962cc2851d0a32162429c20690bea98701c412b544f80da513aa0dc743041a506a4dcc9b908962722a5cd4b914c2131452654b98996132460a54b7977a132c51054a989962592a50c95d292b266ca3ac4cb019d51a6933860d24d151963069224a8c7518c309860f20b5518e827860d2099514e38d87290d4d4a960328063061d202e332858684834a9412047b58f6a202c972544f86020962a23d44f0c1e511aa27d0c10c2642e2a26c30f0649512e20b8436a88f183485b4d758d5e35d2a17c4c325c9506ea5894e7072950563ad83caa80f071c0a453c38b2216a29d8c7b9111d4e8e10d930ca15b1c6c394869ea14742b48518413213d42b6207842521594dde06e82b0a6db0c645104f698836108c7b45317a14210a47b552fb83c607bc084476b853e1dac9528e9ea5bb04ac17052c3842e072a95cc85d0d2616ba958c21702114a661139316888b4c8c222529783de4a62089c6350225339e01b8ce68f870eb43e14b93a9ca2e4a94ad35d29b14a3639194a0a4fb03949d84edf84565252769c2bf28a53b162e184008acb159497d4d798d0235e273ac5751ce93a2e01b8e8a98c315b46304ebf89e652a2747c03b2a252d262f88b48854f11541534e8588b6518a738c747280d39a6108941494c7294c5314c5f8426317a72fc03b0461390e2c8927c9be715b46f94e3785825192719c0d728e9389e0c1942e820708440814e218426506a70ac7552619346e0b18d1a9c1f1a0425b4e0986ba532a3b0c36f0ec1380e103944c9bd70824a2543a987524a52447c223111d1fe63a487f89bb714d494b4dc5a26e0a7c87c4dc383c607bc0874db58b1e16448764da1889e0354108889927da03f23ebc4830fad363e04a8d838b6a09ca6bfc48d077135ee2bd83b89af3159c2b2929d00520f5425b410b842e042a6bac50d278535c610c94c29adf146469c4d6b8ce20bda6b3c36d1ac709dca1e4d618146027c95a4d3b8a7a4f8421c4d398316139a693c7290e4619049c644038b86100a68fc06b03fd346e125830c9a3304643b84d178b220902136c26d194d342e31e82e299fb14e406f81fe99f7081c108820d12ad33661ac8a9298530d645474a63a51a298c94684bd185132762e580af0a36100264ac375291131ae2fe856898bf0afc069845d28ae4ce261fc7492585309606a84550bde10e25cfc71b0e461bea557c74b0d3d295e29a92dc910f13c499c488384320e8a231c47708c521fe103944e905b0c541898a628faf00ec76945d58baa20b43eb8d8b1d591f5e416811d0fae17542578d8b03fa07ac74c810f136920b608e87d70baa14dc0f581f30a6a13b441684af254e0734428850b09fe3082428c5370a6a2abc2788ab0905b1f5c65d84211d251f5e2ea811d14b6546c3eb882d1cfa101c749482daa364a9c3eb8a5b0a6e07ac0f98535095e20b473c84d51842142c2098509155e3a8c61286f5039d20b6397871d0a6e14e429d8c01089a189461347d794b63ab473f84af0e5e1c7429b85391d3210d460084570c4a300a3d0c4af2a091e7e31d86628ee3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9697994948ef327fc15d8a148e6f178c14d43419f2203cc79342cf84520a420acc9d5143e4bc40ac89db13aa17e42278b9882b3275454992f1134e27544ed85f90ef22f04067820b0e3617ac39482cf06220c5c1d0930d17322d045b6835706ce0794299838502b10b3e97889a713aa276c5e085f90ef2033c1058b990a661cdc38d85eb0e522d041c282cf063a0e84986835706ce07940accb7f061605f435782cb06821f9440d81e1087205641e08cd117590b3e5a083850a661c8c38d85eb16da055c1678367074a078c1a882cb1ad61f7440d81e1086e05fc1f2956493b72d4c4eac9a725e251d44ea8a0f019e116439d82130bf2291c4ed80d50bf2276c2f58729097e280c4ee4a479bd6211c3ed850d0e76084c38d87230bd61ca450b8ba701aa34ec50983c106ce0e841d28311063a078c0f28a1106a20b2c99384b71435283e4ea821325e229a4507845901a61d042fc8a470bd61ca425f8a591407278c69d83c109612756979895c934f4bcca508aa325e64bc42fc94a1019e51d44d389d51429090e02f824293ab2fcc15d8b4b13aa280c3fa8453109637aaa48cd9905294d6e3f09490a5e34bcca5080cf26b638ce265961a96cb176ca70488b91164ef24d3ca0f057628ea077c71b01de35c44d34b53a5e6266a551cb65171d2a0e3a195dc8ef303540698b5281df1de40778a1e946301040654779946217d42fc931125e6548c4d380ef01661c8cac0896b15062a8c10580d3089e4bc403a804101fa032c3bc80a1102a38cc2758ab4abb30c74afb5581934e4bcc51885f50bf24c4407787230166266c101952316822e64069844f25e201d402080fd01961de405088151c6655962758bb4a5e357dc5f6c31d04d1269e0778b8f01de269c5b2c2bb16812d5e134830104c528ce2278c06940b184c30792728c8b19145028be8946303bcb0d89a6945f2d4415d8b64940b0aec5ab49a7a5e603bc4cd4987930e269a500d1e50d2647a24c3c9bf057a261a458c5bb0bd103be97884590e3603bcb1188b12c4650c4077831d25e2084c38d8d712c4617e42fb80cf0e8202cc97984cb2a46278c12d853d04c6212403a929f2c4922c61d08713851e1882077d6230bf24bc422c8a01019e02cc07780c9018222c4424929f0e265892458c2130bf21d04391871b099614f425f84ed11621794ab240ef819e12fc26592f3043a588c2fc92f108b228041098741016609a4b0f80750082032cb1295d9253e059c42480ef13b9280697896230bf2033c391871b1402032406084cb097e131445885e506f21c0428e8a05057628c2458c2130bd61ca445882bb01a622ec51d8a2f146614245f648b1842617ac39488b1141e280c503850901aa2fb6a5983c116b5280606784bf09964bc410996230bf21d042f5832917da27645008a2f1466142c06995811a75589610980fd099603540698a0287bb24341ee49b1881e49124c7c98f1361588e978947526b54bc697992f1019d537628594dcac43179c2b4561f84d2098403295d0ac3b21b436a52a1a54214f2b0dcb41057e2ef29adc9ff057e2882978c4cb12b9365e71292da97f70f346684bf9898626225f9c31917db0aec4ff4b63819e265418c895c96bf0dec1494b5197f60afc5a84b5b8e7634ea5a7c3750ef92d364d0835f12d12d2e15d82112b2e27541af8a0e9387270c4c24a37a6b60b0415f8b3a9387267415e8994935f1c8c38d92f0931f263c15e89d093530a7c2a4498d92be262c265895a931326bc4d48988931726344c549af935e0afc15d8bec931b26341608b4c935f2d2c1608b5a9317262c4e449a993520af44e1498d97e60aec5af495f92be26345fc82bb16c526364c68b4e92bf26bc4e7495b946e365c4af82bd12b52d3615f8b4c946f28dc4b282bb141558665048a61057e258a4c5c98b057a26aa4d7c98d135d585e14983a50146078cb014b5d96b22d842608b5c96b3132c2618b58ac2b006401080ca80e70f440395613a61a079418655238026548ab08ce2505c557ce00d95fcabcf178c31055dd8e6e2fda3d9c05f0f65576e2c085e8a5e7023c97942cf95262d045e08b9916da0b3c5bf55c584fa02c2adbc7470729254e185825d061d24c605595fc859f080c1c2817d0d5e19c429982ce91e3254c49882bd11e1567e9648328ab2f1d0c1ca52f38e364bccacb9423266d565eacb95b32b3e1ca425a559f84c617e4acf55a595422f641ae8bf6ab2f4bcc2dd95e70c0e4bcc08685bb07c20ecc1348263044e49fcacb85e918d65724adb42f582ae0bd2a86c149025d4bce38d950d2b4a4bcc06d95f6aa1b56cc3108729096a28e2616d50d185a57145304c2d8996130c6134bef99c2033a51ccbef1472576cae295f294732fbcaee8c2d14712fbe5f795db2be612fc51982bd140d576e26584c32bb52fbeaee8a3909822fbab07c59707ad5836905860d2411582e17d8262ac135824309860d1e9958267a5860f1ead581e31d82e0ac0b037c22155e1abc22e42ae4c7230e525722b01c72305120d44afe56018b1e31825e9ca29062a28da5e5cbd3179557fe10a8209041e2762afec5c5050d57ee10b80c7021157e600f82e2947328e453255f7aba2098a51cca39057a2832afac7230e36195c37e55f394c228d415e8a08abe3346c2b254b396e252caad9c1e52b65336666c8b7eabdf) (ReplayFast.packedGroup 6 0x217c6258ecb083e3b6c7598e5108de0f641e683d11d7a323476b8ded028236ca6f6c5730a5e14c4970800d2aa237b42334c4b9bc6333442f80a51892393402585330a5a0714ab980cb1db63b5c076860b07b2117c6468c4b1049378e6248e4d084610846c9cedb2ae63b2a42fce731892393402583b10a6214b40528d9310be07140d78ecb083e3b6c2c18eb32a4a16fc72881411bb6139c2f4872110ee12c46d9c9430051364e02585330a5e14c42a1853f0ad60f141df880908de1d8c2328ebc90bf3124726804b019603b4299852d1dae378c309845f1b3e208e411885e9893357c2bf8c49191a364c7398055083a10642028ccd1d963a3402381c5014a4b826c9cd5f18923234b2e8d9300e20ecc113803f0afe107420d8405199a3b6c7468047014a00a4147828d02523af47118db3270a37f2624cc49083a3332624c043189214ac20c841b080a3b2c76d8e8d038a16fc05293110196037c08392bb25b5598622f965f90461e9ab2ecde30afe03ec5aa565b8e9e0e82970c031019603b497056598a1a0d7c71056578e8a14f297ac21525e9524e10d9492acab194c32c8c6aaca70e2c33f8732a843177ca1056518bf658926fcc0af1bf149de93b825aac9f1a1425b54ff8c7a0b7a9dec57d29fd06ae0be81ab277903960728258ac9b038495a564b846a1e9c3e782c4aa2f545c16256498c7218dc39956478282050c9cd56458cf619e42b456218bc25882080c2110201590e33e869ea99b0f349af81f5088d0406a668100ac830b041cc563f879a0f82b1ec753274558ee3908aaf0cb212c41e986b2ac73196c55756378e961bea567c653155d020633e84b680ff0204000807e930f25cc567897f05762c0a322c645130d58d62cd8732938728dc4e1497392e60b0415e896e92e72b1c15f8972ac675394014939b00ca0ada15cc227057158c610893ca8f8b08441cb46178be2185c3e282a8a58b533407f4139807608c49628138a7db084407e93ed07291246248916d2332125c800562f86e64cdab16c65b2c57147438156298e2e1c8434f5627a2ca45722eac5d50f0958963a886249c0f381c1164a7b83b610da538ca6b14f60af453856238346069c7fc561f8b0617a2981c3b326052bc65388b0706ba2bc29c0d381163613cc58955a599b25692affc2ad2acd30c66188c390a022ae29c0c507270157de24b8c44abeb2b4415e8b049aff00bc6bf47d78afa1f5a742c2bf1d094bce2bf92f295071d0454155ef8d0212d2ad1c67f2b4535ae18b8d6aabbb1a0425854298be650a22afd51b0abd54a635d8d6e8a371adc28d54c38d1254a2a42c59f29850dc61b8948489af14bc26b4705808e1c12709c11b1c25516e22d945a82a7055c0a94f8f884610247c753038b2e15a27dbd3031f6e106c21184091f415606ac095dd0836108c7c655dd9f2210a48e15581a3ce472c20e8f98a38318141da95812bbd467620491c09b5f109c20c8f90982f1a5c34c919c8e1b1c3460b4a479b5e291aae5c419080e45a25e8cbd109161234803521f8b860fea7dbcfb70816107490f4fb79f5210147db558180424d729cbcb2d163a130c4fb52e7a0fe31148b55055a5ce4e5c246847320a95586ab08c14aae308bca7e8650aacf019490d4fb1881a3ec2609c4ff0a16304a585c62d20491366210842722d51256585849388ae1362248c493200e12447fd4493892a124c8b9556581ba0422ab0d561149a12e452a5561898e55c2529ca5317e94f363a293cd0c2d2d4e5a98b00a92b27e44f682bd13c92c8659089fb097e27ca590c4cb1641292e5258398a91727e49ebc4c1163d4f5625e8b1c9633298c4f88b1909962c5257acaf5160530262268c08a7974fbc525d3d514954e161998112a70313bc53b532784520a4a601c4c11805237e45788df09822382984c11b09024e12979c5770ae24302978c5730af215fc918522d880a43ca90dc59904ad43b685c840f21553f1e8cf849720093bd6207907c98231644a354bf38c5e193a5e8d173091e3fea5d3c62d0c9d2bd657a835914f52d4e59582bd159918c61ac863096a31d14ab04b4b80763bd2551c579046129a602a805321d9289e204841b22d1277e4ef8a2694b34f84a39463182fa18c2514cf9908164772513d5ff2bdd277618a8319145120b641689dd0632289a1ccc7470731294e5f584c31469293e08c8c9094971d1c30b4615a79618520d4c20303511c3660884c1149d0d0e3868342949336bc5298a479492292a517c279017e0a524efd5ff041a081c4ef478d84ee06241b6835282f31e340bc4a0f84ee0dbc1494a0381660a423f3cdeb0fce4ef24eec82d17a1276e0c784ea8f6716543d949d588ae522a4d3c5810f3d24c62cb95668fcb0de498447798e621cbc2e282871262029c0ff4737945e0b045a846758a2e1bea290c213134d05667e3921b245a10ac213921e81df21b4a70402786f20a6a011c0230e3635c43bc4023a5e205643bc80ef0bca0dd414b87370e462d3caf685f90bee17d43b380272bfa275401185212bea15a2013c71b06ea0e940f183a1063a1794ae5867526e2009c1704779a5e61f943bc895c934f02e428593d68ceb1794af685f70bea1c8c1b78737270219d42b447e58fca269c06749d581de17943918297126213aa33ac71b0e461c04afa863b0cea14824d3c4cb1545)) (q (ReplayFast.packedGroup 6 0x22443c98b1d03ba0764298852d2926023c5f5835f264920de31c8d388cc30654361835087a30f442b5c5310a5a2eb21e8c3d103ea15ac330852f0a5a30cc33e935e8cc30f440fa846f00661a341e6866128a24d7a419c3db29ee0f82330c58507b515ae1e8856b17861c8460a456b83ea4d7a240c5570ace19821eac3d5090113364be845b165512066fe8e3a87ab106420f8e4687a30f541e8445f879a2f0a1eac7292b550ed61da85810ad50f461e6844687631c6c38c94cc80670f54298852d00660f345d6403387b60f54019845f106e24e424084cd076214c429683e119023ac426783cd07a20f3c6848943181a1aec24d804b106a139c1fa8c58899b14cc298852d07b252747338eb11abe20a44038833078a4b9426685891b121a5ca00825d1c1524e6240803308be31da412c04b077d0f56299852d0066117c41b8531180224dc49c8825189a0f546298bff090231de243848f1d864edc6844c53877a0fe41e986bb19023ac427184cf093634221eacc4d104a14cc2968939126e14c4600883708be00cc6298bff077a0fe41ea83d30d76320475884cf1a124edc27380ad18b3063c0144c5388be120423a8eb0989b20941f14c3d802a3652412c83708be00cc61e8e41104a106c20e8ed10722330261ec5330a5a24e449b853118020f6402283f9abba12c425987210d0a07b494e856907f213aa60ac1ef087a13aa5e1c4b3096207d43948446872b50e41ca48378a5e14b45da483589c613943918bc290630654a0c48259d06101472046bb8d761afc2b448218bf21eda40fc0df088d051e00c8025028d169600a8de089bf1d34311445f8902117c20d881f0b4a107c26f481f8a6214b471a869308ea20dc266475f8092029406545a5806612042d2848f08ea4edc67f45a589021a4c22f860b0ade376441a883310c221ec2d285470c99137e7558475103d117e240856f0066117c26f8821104a0efc4868eb30056011464c8c93189a1a4c24781730ebe01f4006950e904b12042378c151bb20f6441888249043117c4108033090201141df83d908de3056663875b104e312c6af8e5c9043117c26f8033090220849db8eb308de108440f4c078b7a16fc271481f903e3aaa41bcdb31abd2086240882108de20946ec883188de20c441b88270f5a357caa88d48904b11bc6ec88311c4631da410c45f09be0f840198481077e2084298852d104a0f3460648258a6614b45ff48218816005441080f5104a39442478cf4904b14c429683cd1382022458e4821891e314a2b5c5bf0ad1137e26f8ec708be1204298852d0d26121c26688310eb6312c736856b07b2321a2b5c4810a6214b426f8ec7090e1a4c26688370f5a55446ac44df88be00cc24085310a5a4edc6878693091e13344188837104e1eb46a983bf005621046ac445f8ad6120420e8419104a15bc20284df014a117c2458c7f1a91117e2b785330a5a11fc6c98d5f005600fc01e88291a9a34946698821038a184c22f80ca904b32e423f881f9abe20a44198dd889bf15bc26f8d3c8ad712042b78d311b7e184c73945558a6614bc04e85b907e1117e076845e806700cc2c18621104a12040198ddf0c1614cc298852d0aaa309cb1f8c068aab12042b58551006620946568ddf0b06207c30585570aaa10246e380a5009214c42968c2707b230f240fc60b0c4239cc40f4823aa8a16ba40fc60b009214cc29686931046316440f845f083e10240768d4d1a7a029498080cb0a32352423a8c14903f207c3ad8c4b07b234da411c5330a5a03ec22f88230b5d377e2c1856b1bbe184c3498de30b5e20d44304de39bb211d475b4dd98a6214b475a4cad8b0632b46ac8423193132b62c1856b1bb232b2663c5310a5a20c475a4cad998e182c6568c4d006239345514cad87b232b42c78c4b0d261d6ca564dd98b063a342118dde9aa711bc6af8eb6904b00cc4128cc10b06108c76848258066354c2c18ed1090220940cc841f1d8607140e48eb11a12387c36787d6904b00cc0248d530b063b4424085330a5e14c42968dd90c1e378c06580ed08be207c41288270f5a37fc684841f1d86126c758862d08da04540a34de3814a10247414033890200cc6f14e8d8a6614b4309823501f259826f1cd311c8215ac7468dbf0a6614b43098de308bd3a366988e410ad6116c739c22f1c9b4ae43d24de3acbe08ba61ed29d096500ce2408de3006630f2711c8271abd37f620d8ec6987b15ac20c8d4d09bf00fc298852d09161a4c71183b8806710746fe8de3090215ac64c8e4d08fe364c6af802b006600f44148807189610142ab85550aa214ac61e8c5919a634dc69e8067038a02949888029024a137a726cdfd1a91388eab484cc9bfb12042b5848b18fd378e6f184809bdb019c1ed4de38ad6354c01f8eb11b2711fc1dc93c51abf14bc298862d08c934560838cfc89bf0104980843d014a137c0ff810701953236052802890bf028c014448190be34542978531191a393401e8ebd0236120423387630ffe0ee42bf8d5e991b364c646885f1a2a3af4267c5310a5a05cc23b84cf189236ce41388309b273b5c42f8d151d7a0f647398477189655046244ccd813e02943db4c4b8a6614c4a8f4c498a5e14c408d846690bf3124746885f1abd31266248e4d0812101c6c9485f9bc633346248e4d00960ec4298852d014a) (q (ReplayFast.packedGroup 6 0x1d6c403885910b615342e886488277108c09d91af0ada402495391b121121a4c9da87a90f4a216442e85af0bb64aa423a91aa875f18b42c78575095e1a4c2348829104e21747254011875e01542578011105e11a209dc423027611dc8d5413b884646bc3288173084642242b680352aa21eacab787870ee602e403e800d02751946211842b191a3c74211842b008a0f648d69089235e469c62085790b1e46c49da86930f521e9442c885d1c721942646cc8d008a46b4620848f2361323623b8f1e8f2f055c3cb8d6a990f081405c8ed28f1f14544498c7d0b9e1e3c9ad8292990b0d649f84c8186260af45254c7d82fa0d740d64c778a021e521d8c551076131d64ae808f13cd3176160899698b3127c0a44c53839e546c0e5483d853e3a7a40cc3750749154e2ea964889b714dca3b41d78aa617a20c1c3e70d62060c71384db107a075c40c843687a308641e84c4d82ce1a24968830f048a0cba621c18f09c9310624c8bdb8b0a0efa5b2cbcb14c91e0e08d8e8b0a861e0a530c38302ae1e6a36ac489090e401a323c64714c2113452046478896557a2ebc6470bae1b5241dc32f0619136e29e883b09b52d0e3aa83a08efb1ae43be452188b21482561c3752cb52a9e39c8b6495371d549d14a518bf651024b9c7531ae125be2a7855b0cd1185622e861526711c463a987108fc72ccc5838a7f057a0d64569827715f11ec618f867f0d4d18463088fcd1f56106c7e04777a2e63e1c20e918e8e8715cc11746118c22107421492688c2348cc21192268af715ec20e842924c915ee9188423244515de3949567061912a62df840084db09b464b437d857257b2161c5770ae215ec93942b98ac6155c2f4426f84520ae211cd2c90f7908b66689485298503de3a883210d4d02ee1c5815f2a9e025e33f830a80b74e3430f40579b7a016c3f180571c8a1cc438f838d1c7e187c3068b4280b7015c722838d0712366471484091c59015e02b8dbd07120e3402d87e30b820a341438ca71a5e00dc00f822d0f461eac3d2877710ba09bc6f280f7154e34bc01b838d07121f8c6cc8e29012e08cc05d82bf1c7e31749e140f7871a0e243f18d991c52025c1d68357046608840f4838b070e33a49c181a1023202ec3ac82bb04722a6a02dcd2f00ae0e241c6805b1b3a36641468e29194e025c07b426f87120e2c16e40f7994e36f41c4838d167200dc11687430f4e1f3c3d5877705860d6405d405b86ae0e241c6826b052202cc2548de506662ce202bcdbd1c220a2c3f18d9d046608dc620837d1c7e03dc1478ca71a5e09846428037046a0c4452887a30f561e9c02d80570f721ddc3e7826f0e860b0c16380bb0c22081c0be8cda8e8703e471640f79c2203dc1478ca681ef36f41198e3f1c220a2c3f18d9d01ee38a444787bb0f721ec43d18d2f0b6f001c42040f7990a02cc6de82331c7e1644620838903f607a41c5838d070e36c46ce87e3158a2b0c6978c5d006e21043d187a50f72217413985b7021e2b1c4c3896f12e6179407b85a715a60c543a195912b2d29466ce82330a821f8e119829f1b391d9695d852b8086052a1e1c20d0422258a0cdd6231eb606947bc405980b2353a090c223012a1d6202cc7850ae6016474c86131ba9016602c8e3d000616a442d88650eb61eb41189551000231f41ec8e6314a23ab202eccef2aa1016602c85350a724c7474c84051cfd016662c8c7d197a31d471e83d91cc6016473f947f1d924ed43d2885d0f0a37cc74c405980b215cc3c24059997a025c62c8c7d18ea38f41ec8e63075600dc10f82310f5600b4629876500be017463b80591d990176090878480b3313401b82310f5221643d587870f46209c3dc80970756087c621852b0a72314c3b28e8b2a1e04fc32793bd00be017402c8e1b0406066c3cc81e10fc61f7426594b1192237d4704934b1d5a36ac234834507862f6a63bc7ab07b2398c1d5802d18a61d9402f85d498eb32f42088e7f085251fc7644c59997a37540798c591cc654cc3c24c5998b200dc29b8539273a361463a8e7f1aaa36ac14f8c0c98eb102c74c4c598a6e14e402980551cf5314e08d8eac989b18b47564c4788ae595a619c62d08d530ae2c19518982b01240654c0d812a15025ffc18f025d15065ff85410a7e0906120827297ff08c455887a30a8a2fae3dc8272978f15cc63a4ab19cd608c2270c4e10945270601d954a928b1d5430f49398cfa12c2448c65d0caa15a2441c38d0c061cca41ac217018e07420c9c19318b100ce296853300662e622b5c04119190f5633e87530d4d0f461b9946e87631584334439fa71a58920ecc21b073d00ce01983b10ad500ce01983cd178600ce1e880330a5e14c42968c21128a250c60681d907aa30ac32b86b70cbe31ac5e383f30ad220d41e78446906b14b429883d5185614bc61081d90d6e07bc27343d58a6214b40ec852f184220d4296853103b24cec4488c270bb6220c3638943128a14bc61080330a560fcc21d95db07aa311c2c296490ad122462968531184e116c4e080df0bb61b1c2978c210066581422383f30e46576c76385151a722ac2441c52d0a62180422d89c1079e207a388c31f11051c2e35d856907e613a20eed4df007604649a341d9a67614c429683d1181a14bc61085191562145c615803309da190c388870b184e176c22d86d51382) (ReplayFast.packedGroup 6 0x38fe1e6843d100138d6653939c986f1a9413082370baa08749df945326a630dc71f859f076600a405d952b256a0ebc2e5818f09ce36242944c3784c2514c3db939d186e032c7db4c37843a098471a8c369c7f029471c4e3d92b638ee263898a986f0ecc35293bf04c2167c6c48529046e17549a983cd28a630dc7db83fb015a139a71ac6a5046e175410e8e350d4e1c6c692939d186e3edc71cc0af052934960718d249c6b167c394867f0cfa54ac9918d3c9b534bc497990a70ada42926c4c6530cb215a261bd52d1ac2575c411c1672a55200695b8ab88ac7019c1d98da9011a4efc130859f2656158c35294bd0ea6079c1d087b10d4e54ac394867d0cf2111495a80af0b9600a4448821903ca078c0a4836705be04ba2b1c56307b220046c48c37104538b61b99364986f4bcc3108c1b08de30dc63f90910d3242da61bca6528ea30da411d1c32142488c9788699104536261ec8563100218846c44e29977a11644ce4d89985a0f346c4949e90031884a2392f11c3e00fc11887ab10020ee42398a63079a389ca4f84c90c8d389e92d860d24b1387e70f861328c9387e911860f246136a62b180671b521ef470f8e238ea61ec270fc56310c6387c3de8621259230b270fc0432512518c0ba89e68ac70e1c1d9808b011e086c9d187190e361c743a98e1f044e52143de80dd26824fac6b0955b0ac5387e04780071ab2379270dc08f1c27532c2404e1182ea518a617c95f17f2256a5f1c95f12b613243224be1977a13045104ab993162ace4ad84c11311299e3de82b6945b28b480e848b205928b6246848f23f927869b98766835757840d58ab913c2130455941ab835630bc61c84c114cd06ae0d58be117c613045164e0b94f237f653e84cb13a537ee2b1810e8fc71f8c543835f15e137d68b2960c963f4f5c5954acb963e2b2c15e8afe9bcb2c849cb497995960afc4bc4de195a20afc4c04ddf95920afc4bb4dd98cfa1a241954da9800e23be00b809090c7019c048482b804a007c00b94168b6340e424390348903023c4fc4007890220ac20d88ef1056184c24085710b62419c2c885a910b6218c3d78801083a3dbc2b19071053e001c1dc8473217916c6477882b090215c401f8da9077211cc87f85910b6120ae47784810ae2376485c803f286615c441583b9008211bc2468485209e4b3c9304dd98ae20f643068dd920ca16442d4885b0f721ebc434906f0ac64c5a6ecc60d0ae200fc11887ab0f4a200442e83b90b5211cc2c890f49b8f166c33e83d68d530f642b186a8905715c47df8039077211cc92d448191de0f6424090e7244a164441591290ac63ea4853885f9bd2519c11a482b91de0f6424090e70b22489414f90a725e237a442d88650f5e1eb400382308ac708a403383b30082217a240c48107b2158c11490a1105626c6204909e8ac723bc30684810ac615b42c885a910b61ee43d7886907b241aa434c29f0b6a345c005827290570f648508067076615ac7b446a9815e3eda2b1c3d920c51206477860d0ada0f6403383b313621aa411887a30f4e1e94413886910ba16bc2d4868d0a8a16442ee90e108121b1c34990df21d215ac05285630456120420090e321a611bc26982e88d5300ec1d9806707b223bc4d880410c1a15b46e390e12062164435485a90052216c05187b9224a0a7c4154dc780760ecc03383d911de26c40208dc71fc21aa401480c102891aa602082290d520a4a6e3c3d90b2237a442d87af000e102414f8dc704523fbc96b82929b8f010403383b30ad600a40519122936315b44d8823504623dc47d1802b0b2237a442d87af000e102414f8fa11bb23dca4d8c60d0ada1e9442e85a90b22371c87048ef87b215ec1ec8ddf25e2019c1d980411bca00a44d88c7f04521884911923111de183cacd8a971156113c49d49b1845218846f082b32b3626c491192310c1e22ac22c894c9363159c2ab91c11361378623785670aae08a44778df508361234245904d1bc2499a6fac47324d923be11486212446439491891270c1e0a7c4774de5814a26c46f19222936326c46ea840524a126c64d892649bc737549184de1aaae0a4a2bdc57b1f9215ec6f08fbc9bab106c6ea4d539aa647226f0c57b08363e9a6efc3d9214a42dc20d90c09bb308a405780289b7f36fc195832f1922086c67e83d69bab102490e4dc788463dc26dfcca707ae33f410d83251b7b19fc1874db3894e14a26d5c9db0a49367624e940697cb113c5f246498ac219226cac1e7056d364e2278b08939352a44e44d898c8e132c51989c89b0b037c06c83fe9ab3058425a4d55813e1eda6a9d1e5083a3e5a6a7d58b12f935362fd80229a930a6c05182929a7b0a1495a4d378e321ca43124d318bca0a4a697c4771c2534961fb87b69a1f52143de8a9725a24e72684c6f32bb533fe26589e699eb462c349918e99df13041e68b8a99d357bc66dc5f92c1d334e50a84c7171d331e3a586fd0e422aba660d18f091645aa65ed3630e52589265cc0dd056d32b606f8820994f19f425a4c99942a033c2658b8e992f2244b214c9388b64f9a648c6892b1932361e6881e8ca31b041aa464984f64bda2e8c239273904ee09d8429084646922a6c7670529137620083af1bf50f2e2e384dd08010ebe6fc8a9707f9003e257858f07561a4c23a862d075e003c00683cb1012)))) (q (q (ReplayFast.packedGroup 6 0x164448883b8850b0f646d48285214242e498b8e25038a109485a4285850a216c43287af0f5a08c4000803f21c2345c9114285850a43849e19222850b31fc2398e47278643d20c7cda9288e387c63f84731c4d00ae03388ef050202ac04b802507b2019c1d98007046e167c9908d05112a0b9c048938b002a00ac14a828504f6158c2bd868d0c42063ca238fd721124284246855d162e224485d418f9b52063c11894670b5d158e14d839b065d154e2a88c56850b4e2c6828303289e08dc1c6829b052a09ec13b82ab2bfe07fc142831f06e60dd41ce81970e661aec270880a850b0a6c1978285155e0dec0db92ac850b1a746c496530aa60dec0c586c48503019c442418f9b52511c70f8e0d28c503f658f8480815702aca2383d91c3e36a46fd40ab8c4203f4595862101fa27e49eb80970156188407e818f000e05841408ca716610a06346832a81fb025c31083d9078201d40478281050a2954505895b12ca0f3406983231486586453285f308a6084c3a084391a762074276878101fa02cc9564285812e0a141918621296d0a16310808f0502025c05580071312262c0b084cb194e257a140c08f012e1884256828106462ae2140c4ad0c4230b20c7c0970c424b240c7808f063a0c84617418f8c4227e49648b1e81570974a4240978c42158c142808f13860a14130824505020a141308245012e158c9aa80ab1056007c142808f079a025c31083d90e0a0ebc1ff818f0d7e139c60d85191c4a5602382c0ab1056058400f828504c20914a96808f011a0f3429b80970ac6009431083d900ce0ecc3ec880106ae0a6c0658293030e0aac0ff87050382128ca5c482b8766019c142808d004a00a413082451a9209e41ab82950ad61f64140c28125111f661428261046e023c05583cd012e158c31083d9100253ec41587d913462594a0d89ac9057290c5e6941b17cd20066058b65139e1f6622791c323ce111620791d6850b02ac1e685d1050910f65178028850b02ac04b856300ce001ca6180170122188444d92891c2502ae04b8563004a019c1d980ab0e52583c3028023290a001c00b801f088902ae04b8563004a019c1d980ab000e098400b801f050a1f6421e838b27a220ac0af859b05aa04b41eb93731a2a52423ecc285015609842b18621130e4dcc354c76705650a160558007003e005c13080970ac60094310806707660a141eb859b088b4f4421ec62111364a24a794285a6e61edc06f8986815702ac14243f388364242142c0971bc902ae04b862101560914140928918590a0604b856326a902ae04780970ac618846174097804a514c142808d05023914222939d0d5202ac04b83d90d4a023c70882370baa167c2b186210766200421e83f3048a2a5c2e588911b122fa460e8a4d179e303c10694090e7a0c4ca608bdd0fb20d6cabd43f3887a167c1d9952b0c8a02ec32d889109460fcc0e0852490030a147228445273a023c2b1862110011aa603383b3005215ac6aa444585020a140468e4528a6009403383b31c6a4b240148d612a5502ae1ec86210156384471a817881570a04142808d004a019c1d98029018202aa140c6a5050a02340478e450b3e514c2b180250c42019c1d9844500521aa414084c70c422e4c4c5428180520a545c9828111221912354c62112b61aa4b26444587b20a140478e450ac60094222499f96de28841898b90888b38443108e35157238d435282370baa167ca2983b32646111495a85cb112238d431095610c4205e65f08a55098e309a04bc09702620f643528285011a023c7088e4528a64d4c2b180250c42019c1d9807502f2267c0148141015505e611b8be90c8a29344df8211048a2e4c5e78e350626055c60781792981267e2cf83b3003e052c4488d251c7e0f5c9648d3d2a55025e142808d0d4a391411b85d52a5a514c01283b308de05240a5801f0252049471a8097273a54ac074899f292e06e414d4e47a4da106c92c4e119b52511c70f8dfb98fe11cc713841b0c2649b261bc48d18890a163528e450b3e158c01283b3290a0a14020804301160a5413d88910c4230dca738e11251130de4ac89ed058227e2142ce450f7a521435282370baa514c033809101ba4fac1428217017637ea142ce45290a514c033809127d6037435282370baa1ef433f859f004a0ecc1428c370aca4a6c32e8ca726fa1112722ce4503ea001c00b82610ac6019c6538621012203742e64e45800e0984a2985630c420adc5a99495098238d45654025844e00940034c37a8a602ac1428e450b3e30da722d4530156158c1ec8da90c420adc5a9949529ce131ca238c7f1c3d38d60b08ca6986f019c995945326a6158ca4287bd2ca61d2ca048c371c6a01041bd829a9c6b158c1bd80cb053530dea2993532ca61d2c03383b3011600a405d837b020e0a6a411c6a70e9619a22e6cb5315961304a4a428580ce0ecc00a801f000e2e4ca4240aba8a64d4c35285630766023c9df8261043a08dca96859f0baa30dc4488e351a4a4e7471f80ab256a1734a9580ad295502aea9680ab050a208c0ff4e3f814e02a42e64e3584c2167c35293bf076630dc4488563011e02341ec806700521a9432d82370baa54b410e945326a638d495d80bb2a56128c95a85cb1b5538d60fa8e350c4238fa61bc261011e02342b183d90c42019c61b81f51c6a) (ReplayFast.packedGroup 6 0xe1c1d9854f0ab6165c1e783d30b364bdc39995d302d21a9c34f8855073619a427081fe83fb03bc07e87530472001c2e781eb03fa1cbc1d282b706ae35c41b38ae513b225c207ec0ef0ea6001c10d83a501fa07f444a40fd80ce001c10d80ef0ea60e9407e88af070e0a0444248af8b360f5c06f8895851e043a442c00701de1d4c3f1d5db0d3d03f6003823901de0e1c3a9821b074a0d5c07e85cf076614dc1e983cd0cfa1a7c2c082812c5e0d9c0c792bd11c2239c45f8a0b11b503f61d988e3165627e42638b1701fa14dc1e9867d192e0a062dd85bd0e6503be14088851c3603ba140c28111ca238426588ae850303bc14095b1000e0ecc6f283d32bde50822bdc3cd1bc9035e06b85f32b2503be4428239000e0f042bd80ef10c600641ec80070472221414080430af60f0403a85e51a9e1f8c10988950576034cabe944107a217ac2fc95d5099627f44f18b5b13dd22561d984cb1bca27941e992c1284207d4af747e38ac627dc3f18b008ac751041e885f914f22c2405c844f1f463ef47b585710ac51f8e2f282bb06322b349b992c126521f8c0f781e70516072a449cb1b1d7e2c4a445c97d111625d2077cb2d1302084c2e78459112629444879329160a2cd43a4850904ee14f457b884506b603ba449c98108b2084c56882bb01a617945828b3528821cec28485eb0bf234ec5864795abae5662240cad912e20aec5604281850222140038105051a4d9c2408b2d16560a3c05985cf0faa17944ef8a83165e2c0453c835f0f1e14543ca8af3287a2c92240c10526ce001c147828d016622142e78481166227ec53e87d50bca083c2858b05166a1d241af878f0f2a2bdca1e8b26890304149b38007051e0a3405988850b9e1d04265848113a61f542f282090a1627b44fe889306be27ac3ca943d13e9221611c8007110a22545159377051a4d02515c885112a086c0458007076628ac0ec83a50e321c5c51d8b2d13ee238451780bf1486130c94e8b1c9487130c25a8b1c947733fc0674a2f87660a44114828d1b86043c05394cf18da0d4416a832a94572254442800706ae173c64a836706e6268c5158af713d6132c5794a2b95c637f4505c6af0a1a082422b93ba93b30afc5698acd158a35d45354895912a26fc6f049c1a0aa377a4dfc9b71a9e0afcae349b793ca0afc4ac49b1896a379244ac885047222543a7937300ce2b0c1ba83a503ce0adcb0792c90655225644a89a3966a2cbc26589fc912b08e49b98609078222544c0949f161a2cb42f780d5042614245ad497b9b2a0e924b2c54f18d1222ea62897a910b221411c818f2bea222c1978609292a08b42618aca91171824a4a95f5000e0f6444d832d0992222c30991c9188a425244fc8dd0582227a445d091238647942b98c7f090a1a4c23791e319ae47a20c7d37300ce0ecc045959b26ee037413c82b7031e00a22bdd4cb13f108e6a428239121e1ef42bd89110e9e1ec44774239911652142fd86250ea2033c11c8ce092232214572488b91161742477c0cf112b33fc571488b8af64e2c003948507b24adc2df95db094e415456e488595b20b044b8482ba6ba15a42e092b48fc729e458493fb165d1e4eac48a208af7019c1d9808b011e52142bd882b172515ee047948501ba15ec08782012b624d041d98067044e54b42cf932b01161ef440580070b9e0f6400f888527d6502413585d125924adc488889511de128425384ed0262137428b89650d4a19fc34f83110e6a06ac3f189a3111656dc3fa884b0f264e5457c93fd15e5222e44589ad97ee28ec2608bf09117222c5ea8bd9098228aa4d1c9a3154227642608a9e934756dc3f78a6f01de29fa4b2c08f1bc924461da86830c765924185869d065d23be04787bd2592521404580dd0af656c46e183b300ce089ca96859f2656202c58c86a52642543244ad3b328421c6438b82d90c8122160479485105718142e8457b811e1ef4a42822700ce0ecca0f815f0af5202e0c3821703fe043c05e929a887b19fc055c74b0d4d00ae2dd85c127d50096557832e800f019c1d98025015600ac0458007087915ee033801f01ba023c1c6810714ae137404bd2b70ba1001e00f80070056023c05580970af6167c990944f17fe1744400c3af256d15ee055802b01ba019c9b982b7031f1ca46ac960e800f02ac01580dd011e0e3404b802500ce001c0948125024e063c15b85971b7d063e047838d07b20ecc2cf8d050ba20c0c95b8a971a2a33f42e59341042e0cbc0a488910d3e161c38b864126f9001e055802b01ba023c045838d012e009403383b3000e05142cf944f030e085c99581fe805702ac04b802b031e200403380910056063c30983d9008215ea400c25d26e6157622b845b089a26da0c7c097015600ac0c780670086024412e93730c4254220c7c02b012e18840c7825d12fe1164266418f805602ac1ec8da9000e007c0c782850aba429c20290b08abb106c4d8418f803e0a140c7855d083610243ecd0df205e1c162c886a980761c922aec55d080a31fc24690448abb439c3829036831f063c6f14285a6e6577c354418f883631fc246905a805702ac14e809707b236a4015825d000e063c142855d0ac7158c9118e0d2099158e2b190e120621c162c889c08ac700fc63f82310f4a21742d4848d0b223f922aecfd720ca428485b848d007a)) (q (ReplayFast.packedGroup 6 0x84c29688eb18ee089c114826f02ba0b0421b93e91a2e539415887290bd60334a1582f3123510de475890304de05741608183845608a48a28333221505763a48c770452248c68a815d06ae0d6c1ac8955119e0b3c14994e5072217ac28d81831295057606a8213044e08a4a7282b10e5217ac39181ef03ea50ac48f815d062622f20aec74906fe1fe497a87f509da206c21c843707820f9425b84e9128e252c33b815d09ad09be475890304de08ac113822929ca4ca415887232b9a249a491cc77044e08a4994893a84df084c63b822b058209bc0bd93e91a2e248c0ca893509ea13cc46483711279345e3fa881b0efe0b049a48c25054f01d41e083e084df31dc114835704de248c16782930166173c15342f3870608ac113822905821d1c10891452216432419d82f1867a0bc4179937a9a2b089c1149328925705f429048bb917613044954d0181aa040266bc8eb18ee340466b88a89a0323ac63b845d08aa24da67fce2102f6335e22888a4990f14340bd434d8ace155c334869e84df08ac114834d069e07bc391826e98ff0d6c3e24c7781d218141374c6982e63a3a62bc22905260a442e780b318ed30762e795ec981f1794b0a95ec981b1abca1b4bff845608a41b7938e831308ac114836d03112fde22b8bf18a1605ea5f4c0c7059d2f9e1ba8be1845234c25eec22915f258541484bd9844e431a57cc229192a1f5415cc2b90525236e1a681e311b60d3a0cac19515f12f565ea847308ee40325ead013091a4712383c6a50dbb19fc19246db8dba1c1c36d4bcf85aa0d525b8c1c5014a504a5b7c49927412d6e2fd8576966b16442b985aa965b15fc2b89082963b00f458e4b27974611744cb4b1f8daa400258ed56b07712c6e0f381ef0192073258ccb192b964604202916c963345fc8c4840d22d52c4e245847524512c36243848508e248aa27dc4fb0a26141c61a419b83364e62581c35d17292bee7ce92070346408a57cc22b04521b0c1aa4af78412142c22c80b925412bceb0a82ce959b2ea41af8a8c8f0706843c14acb9126195432e9294958f084c562c45d1da52aa61918ac295431d4434f4a9f8ea21a82541c7230dfd29f633f830c94f71c8437f47e388961f8a537c217018e5592535c81b0fd611341f38a7b27ed282e1ae93929173587442248939172224c50580ce90331d3c40c4a659dc240d423b922894a311c4819487f8f2221fa169c63505a5290e14d829506ce0a1a418c8310a4923fe3a983a4917322e447f49078ea64e9a45cc907098222e251dc45b190d28be2f882bd08ae4f32515c0b918bd282e48384cb11711f4e33f83088b371a9406742d382460ccc16987d3269506260c4834c88db14c4297846c8ac7166c2b149fb806e30324fac753074127be25386f7094503de33f80f693c74b541dc49df8e421c5c35142438b2a090a4ecc6a1102f1c8437e47e389e2205a1b4c3690fc527067168d710ea60caa4dbc30304b125e610993cc92eb0864a5e490f843252d21bbc21906ee4dba472c40f2485236e38b83a491a71d3c1b595af26e1060e2788182915f0d74a70489f83da07940e748938cfa2dc2445c21506b63afa442c0e920a51f8e93c93a6829f297c096814e8f63153c2ad805a8d8b115c2ed93cc8b370d7c54345639b1a2a1a21fc58110550f460c895c487673b3c2148cbe869713c42858503155108e621484111d0d07f62e4834b050d063e2848503163503f63628ad881df238c46982bd11b9001e033800701de03f43a8862519b6514c964818f064a1d4499b828f2b62329a06bc73b041e035a0c7c00701fa0ecc11c80ef0ea218942f285f900ce336c2fb85bb0e46173c1ec859b07a2024400a80190082010c7288c97194e14a40f681e509d251bc4458357031e57549c0821324ae48842398892831f18242b140fd81de001c07e874b031e10fc2f385e1292a2d4c3d886a7064a4b240fe47b1876619f446f9644887f063c07e80ef000e019c1d98c950e961ec404885e70bc20dd400a801700320104b228c6d074a2b3c0f182e126e1063e07780fd0e9608e4003806707664dcc6e38aaf159e160436f86f5031e52241d2809103ce07ac00c88831055063e00380fd01de019c11c93731b8e2abc36f8581159e1d2c1d9818f01ba166c15b418f831e58849ae8d011105063e44f88e281fb08e421f80fd031e24422cdd4532c1e4b24192443f81fa10fc2cd898701162d4ca4a820f018e50ec9b386c5019a085c1e083b316062b1c46e8afb0be2533c2288b5b09da14140c28afc8b3703f421f8a710b361b1657282bd1581166e5a9850d292a2b1c39d820f0782130457f83cd01ae2bea21fcad316660af458341fd89822b2a07ec0ef0472019c3a987b101fa024400a8017008207f41d281e303ce10fc39087290cf20adc17084e186a231b221fc00701de1d4c07e8067012201040fe82910b821f8a0fec35703fa019c07780fd0122010c00c8753070e08e400385cf07b235c4145836709c21b140f3930d087e1a7c394867d0566166c4db897913b213044be459ba9162caa21fc1f507661a6c2cd843f194e583a362c36705161d4c1c382b10d8a0e6c35286a728a6592433e83b51ae51b163a98387261a1b1439485bb0fc51b161d9859b0d36129c4e08ae48b371a7c14087330b02592435d86c489c3006400b87530f62) (q (ReplayFast.packedGroup 6 0x507449942cf83060dcc2f9818306ae033416788a51152228c9f4817b0fea13b440d947307ca062445684f3114e062c27242cf83060b3c356874906f225423a4c1830e920de449e4749819a060c1ab87491cd24fa43fa881b2b7205ea356c18306f224ca167c18306ae0334167892d0e7a1f143fa877f107e01d4470822704c50b3e0c18357059e18ae284817a859f24a446e873b04261b1c31582cf0a7918ae1138849253e561c9a445f3819a24d445082bb11f1164e06595ec844703342f985331182081448a818306ae0e141bd88f90662065415d873d1c0624043fa87ed0fde1ab428093c70fd6206c98c885310da1b5c2ba93f9285251b42c9862b0445347e05c8e6894c71604adf470d9492298c386406f80de347a6b9c74527e5355605c930a9a9f14246234d43830e073269ec0e7005134c606480c11285349e25a85172b59349622e821327811a062588cd10d020b8268bc001001a04f2535c4fd0bde29aa350c7290e361a8268ac21f1c0d1b1628486c499f30de40e947b58f6a090a2d7c61301f601fc3ba88650b5b16bc29f85ac99af00bca984cb38b2e58d2449c63b025d0e7e449839e9057224c415480b9126202a21fc893087d325e4498d889917224cb1047b191261ec263fc893275d1926449864898ef224c64b4891912622422b5c8930ad51c2e449870a8d77224c35d43f991260fe202dc89300b5064e449819298e3224ca074c6b912658ca62bc8932c8d061e4498186983b224cb1d4c13912659125f4c89327a12f86449965497bb224ca104bd991264bb25e7c89318d52ee64498d268217224c0854b939126536a589c89317252be644994ce95e7224c94a4acf91264d72563c8931dbd2b16449941e945f224c9c64a0391264bda4aac8932531253e449932c929b224c97c494b91264c6a0eac89303a91ace44986b29293224c94d494791264a5a4a1c89325392506449928e8053224c0144569912615a249fc767075e487cb26493b9b8602c249ac373030524be0c18bff06f22312493c03b124b18bc9de492385420f5a48fc67d26c5247611582271b790e8e39c83a292371cf463f4919890e2c4a2b1c38f0ac519d635b867491e3028cb01433d8ace0cf219dc567067523ae0c68bce919f15cc72f43c3842a0f0a466c2112c81232e33c8ace918717f46924033806633e245fc0331c5d22f60198c70917700cc74e48b580663a5a455c0331bdd22760198da4909b00cc6a147d3806632ca3e1c0331d411e3e0198e768cef00cc748466f80663a92318c0331cad1596449829d019a4e6a26bc20927210e8e15f945a82a708940a9433d8d0657c2111c2230f850cee3418564860f1444609407381ce01ca178ca972a250b3e284893283130de40c1c18917d2060a150c0df0f6d06263e9818303124cfc16780cd0452240c45089090c620a82167c229019a228c49782cf052602cc2e7892d05471d1456342a1842a0b3c14980b3074506b60f2830e83072f7447c88c1045608a40c4938f03060d6447b418384520624183833d0306230c5ee8d31123203340d6891e83070cf4115822903124e3c0c188c505422f7449042a1845608a40c4938f019a1f4c49381ad857a2fda0c1c22b044e0a84868818306760cf411482a3052619bc0c485e515e60b3c57c80b3118e22d449781ad262a311a151c2a117b2033415e87d312110a860c1833d0cde135c06682a1054614b40c4838504520cec1788d310c6119be10a82130412231c57c889c8c631d14484433d860e060c115822903124e3c0668385044e2494466891d02fa135c579829315f21f4c2e7892d129a39c410387470be20af401990c705420bc2183c183045608a40c4938f019a0c1c33b892d124a23343e9894d0be20af43a38c850fee280c11582271922250c298822903124e3c49280cd070a18c4276851109fe24fc4a486b7109a253c3378715067a135a33bc3070456089c64881890f1e4c9c2e785e5117619dc183822b044e324445588bd019a0a7447882bd097e251a45ec6770456089c6488bf7185922ae10a80cd119e17c415e88aa916b142c463478f860e1e3a455c45727951e3e066829d11ba1f4c077878e8fa72f840c443078456089c648830711bd060e0c4818329122bca3c7c8bf17ee238a0c1c78f031203341148183125a23341ac8293220a179415e894c83071e3c0c48229059e0a4c2f288f9016603343e98359119e0af422b81828fa7062406685570452006488282bd119e2ee4285894b223e1bcc28b912112820efc245911a8f1f08ac1148189271e2314492822b045206249c78921041208ac1148189271e033414985cf0bca249c2858a2e84df1e3c286826e8f1f232c27988cc84df14044a4418984de2454167878f018e062405980cd11ee228406982bb19161164481478f8e7a0b3c05987d31182081c62b8901032a1e3c47b47d386be230233bc22b044e0c843e944d7819a08ac1138229221e450414f90d088a700cc70b426f84de23e215cd4570a79044e31a8db7022509be57c822904de0ae21d1c5cf15890c1e1158227063a0c24183871903ca0e8a21bc32313e90bce10c948684df1d546b88af282bb02cc60e40cd91d6240c066959b19ae248c2298d151155033647580cd2b362282066c8d711d6240c06688f90452089c15881e7297a51d445a40cd9206) (ReplayFast.packedGroup 6 0xc4a744638006189a1f6c00325750ee6001873283ff000c0ff405d80ba0ee458a84c116210ee626393d480bb27c44f984b913ed016660986a2805b15bc32695270b55000e001802d0a6e0ee4a9a846f0006017402c853514ba0fb21dcc72b0a71000e29b87850ae2000c01e861d080a118c1dc87fd10ba1cbc29c8de91b911cbe29b861d083a106ca3f8a5b1991118e29b83b708c514e630e8537080a106c29a85391ab650d469f461d8c3a3514395cc450a6d1c761af92f48c3b14dc2398e928abf131c5d645378abe1c7429b872b0a6a14e43b788a907b21874a1a87850d3e1cbc7538e591cf23a4c34984af180922b634989ba8e5f1c7429c872f0c4a125438e876f0e56157c34f88c0801f15bc007461d8e3a1dbc395869f0f0a1874a8a8ea68c3b1c743b7872b0d3e1cbc30e87850a7222b43058edd0d26275460448ad8e3a1dbc395869f0e5e187429b8c2c91531dbc38e872b0d3e1dbc72795150f091dbe29b88a91a66017402c876f1952361c6768785000623223b7c05d00b222a4456849d19da1dbc46848c999c20472456c02d0a6e1c343b7c8a90f0a000c346811d1a6517563d2885d1b3d157e3b788ad191e24044688c5b0d1a1e142ea8003166a51ac08e8865007e31543d6855f18cd22b64808c5b0a6e22b462a848f00762924464862d18f123269de8c5a915b316c2be8643120231e43168475115a193444087ad1192157e62d805d00b2157cab98c4f276a3222464cc5b18ce00fc46448ad98f211d4456490198b611bc4808903188a319a481cc5b00ba016424d8c5500761e14001869328d52406237805d00b2323c24c8c67188a316a3b7c76f11a122b629b8a468edf1a3438e872b0f0a1a7c00189011a9622b40b984770edd2406018946a8edf017402c878514321dbc24c8d331a9622b42b8930891f300c467b476f8f0a17543b7955091ef287c25c8a1a91bb1dd466b48d18a6e2fba464cc6726c2323a463c49b280d230604785390c8e51ec26189b48edf1dbc46048c588e63112460c03100a601f2456c05d00b214d41f6802d093a297464d48a980ba362c02c48a78ab64ffa452c96312c212fc4b348a380264c3a450c0432aa5053624d814c90df12bc3b595412a092146021814482270ccc089476b895e4b9233dc037277907ce2be8bf283d71b3460c411d807651aa02ec1eb00ba101c2068e3103e607ac02e8415080e1e1433d811d196a39641ec878518e6373c146876b1b4d19ee0f981eb00ba105420387850e3a1cac65a890d08de2144753869f0d263a4c29b85350cf521462ea8cd51d26135408d84af1a064b9233dc4d5184507ce0f981eb8a6a14e4a3f81eb07f5017602e8e2b083239e202ec78500ba39e43098dc880bb19ec29b805d18de0f6473c8e530a76309c2578e7c80bb1e140018d3f0ae6017233dc72f0e3a1892280d4a70a022f020f9c1f3083e104c73c41f39d12101c75141eb8ab214d429c931d07fa19ec00d9579265607ac0f9842b195e333c65d8575001e1e120f9c4ed199200b409884a483d719ec27681eb03e6127c0e6886f1a223ae46648e6f095e068c428486f883e10ac65a467b8cf639242158ca88cf710942138cc88cf319ec33c872917ba538a40ec509187d1faeaf38c708f8b2b3c63f4451898211445fe47818f0211445268c1b0972329c52a4781947a12e42628a3f194e29123bdc01526d51d2628492f48db3521466846818d0218ae0b084b28b27142427e8bb48a032a4c2808bb48033228400c89150c5624240c1837511f20de42c988c08c57060c1bc8c0e803318ac06688a105760afc484801911f118ae45080cd01a6060c1ab89030c56516447c8373118118ae22c862a8d5b1ce42ed8c928b271d1c0c18357019a116c68f426faaa21e8c3d287af10ba34a4173951080331d5499d80188447084c07f415d8e8a186200cc15d0032113c22c893682bb229400c844b115100660c18357019a00642f8815d04de0afc0698593044658c4a08842b19fd164e10980d3057e1d1440e88150f02210c43780ff0a7a0b3e21593e6844709bc00c82230b264f7c0ae80cd0e8a0b3c43a93e70826105c62f45f38a1628aa2c9c59303050b3e0668183059e164e49e837512510b3e10980d3057e1dfc07f8745109614f420a93de84df088c0c188ad04de0dd4451426f914a057406680190be2060c1ab82bd19fe4fa410a93cb0fea206c20994728447228400c815d019a062615f85f104261b120aec0cd003217c40c1835711420afc069818902ba24b20c4c1890032060c1b986092c2a0df20c4c18306ea088c0c1818906f223220c4c0cd1142034c00c82bf044617c40c183570312231c3a3963128221f143fa881b082e4f7a111c8a90306088c1ba801911f2033406982bf0be2060c1ab815c844700644a88e8501990576b18815d2821006616780191142240c0c1826f0b26088c1b388f6844724a44908bff0445164e0c18357019a0aec5f8426f83060d5c06688c5125e06541b388d1118e09bc15d817a803322842f982cf1212008400c89030d5a2f9c2c9818306ae173c3a4877b0f2221b43f588d10d5e1cec28486d88fd7060c1ab817d29b91d2610980cd01a603fc05c88c08d5b0cc4167818306f60b3c60789088be70b3c4608903114224242f98be7283a24522f9c0cd11420aec1678909181e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36546c680c70c120dec44d88b9211646f479085732a6646dc3de8b5521ad18266c680c71b2a1ec454d860901da1884147828d27c653ac45c889b222a435c8a687b3000e46da6c6c10d0f622a6c6ca889b1b2a1ec469b95b11b1a0f6425b8de49b1b0f6c0038d8c9bc7369c8e34aef95de27f26cac7b11979336666c8b8e9833144428a8c189b1306345624d5b867e0d4a44ac32306f50e565c78a1f17822dfc106835b0e7a0e523d8c6210f622254047828d27c6356a44ad4050f6318846ca832b021a1ec44a78dc3064a086c30e88e10ea2189485685f9112a583c6c442db84fe0b6c1a84b0396062dd2566cc73159a2e226adc3e11a9754ac1314af1928612d23d8c7b115e2352a3d8c7b1011e098c6ad83e095e31c4c086808f0f6122e62b18af08f631ec4195453d8e7622e429e4d95851e1f5419247b19c0e1d4431086250bee1ec4086828f03061f542fa89ed098e2bf2676c5f510652f9e6f1935919d91ec63d888d7112b34dc04586210ea237f499b821b1b2a22523d8cd37154202143a886250bf2583c46f8d888d4319f40554571a77e1d345f394d70f621a842b88c969c4f1bd40c147b3853e1eca70dc319019d136e26d83b89c2f304cb1c4e13a11242cc855906f05a64262708cc13155d383e6098cf70dbe0ee21a4c34905bd383605683fc81871b3c7a740bd817a030c0144db39b6612aa4d4d15d223a481486d9099241a26a48114e07871e0c926fec75119361892385c3cf0e1537ee35b83b89bdf1c8c3804d898bee022c6c483da8a7308cc29c46d98db232426f1d22126b23e926efd5ef2c1d373e0f680b112913726278850b14ed2df605e80c31b8d2b862848ae096ef2df45bf94c516ed18f61a9818d0c7a0d3a6e3c38b129200a40ff812d061d36fe0148e5113b536f65b783da8dbb1b7434f4aff95fe2c02591cb2313fa13045974db78842101c20c8fa094e7142c2818a7294f32c9427f8a789b5f0b6457c4ae18a2a29e23f1cad715b62b8c56087e315c136a6707964f0ad12f263428bc89b4f36bc8f1841d1f2936962fd95669b2b356457c4d8d9eee454c20e914e9b1741fc8b58c371ffd36262fa8bda9aff060c64b86fc956f196c1df44ef89de2ada6bdc4091f690cb64a4832c9af343ec91690e69aeb438420790f09acb05cc7eb4a299f1e28a26add6512a5504762c8811c9a971f541944d45924210742028f7c9a7f00f47e74d339a6e0c2a4a0c1071281347e0ba81771ddd25ae105896a9a2327141874b61896637925accd591af12bfe4f684c115fd28265048b5916c1250608283ed1281342eaca89fe9a07315482c4cff8e5a07dc25b4cf798261a7a676c4051f651b0e36194d899c3304c55045f58bea313a0b4c01b02d133569cf825a999f07a40fd810897db2fb412d4c31a94e30c23b7c76f0cce153c3454cc9922a094a65dcb2704c532d610b81cc996714e43994caf938a0ee2654c38d05664ad40348c7894bb006c52e4c9b864a514a649c74b0e5d2b7e4f38ae309822b7a647c5fb053a03341c6875118260ee2577c31315dd322600383da98f314e412c46bd8b7a1af42b44bf589421c3252ec01314b9136e26d86850ad126464ca895d062626425e4c3d30b4128d65e48a3517e931ce5c48ba90e922e8a637c0cf144a52c45b94c678a064bd2360d40d06aa1b042b44c5b8d76190255dcabf0a0a2aea62ac48d091e122491749c58d0e1a0c2b448a5938a2292274c19309d117fe14e80cd0c0617fc627c8912159309e3a5829d019a1a6c4418c969847171c1dc4c1b819e28642658ba2981f1a6c34e83b8981317042b44169803e05a2602cf970d263e6a5ffc45713352ff60978564946b0c5c51a4bf383d207ec0884bf1814e03aa5e9cbd30d321a5c90b4be78e3e1cc430f4bd3a37e1a4c8de4bcba5f64b0a5d6c7671f6d26de4db8f9c96cb02b472846a18d42538a4dbc0f901e63cd22cec59d136d2c9ea9583de963b1d2c37e4b1184b2061c4a481fe94bb00746354a5b83de079c0e74a59838206d40ff4a55801a04fa46ec48d02e635fc58e8803001a2372526cb2717490b6e16d85688a6b304c29a4a498e9e25ea523c6e90edd291612e9400947f086c0874a3d85f654aa515c53904b5289e047826893e74d8c3528581182527c6094802893ab0184ac14137932e257409b8968936b26d47b7856d1ed926d62b985791f91259e0f7896183ea04ba4aac6b30df50d961b294de92a3064c273494f83d207ec087493d8d76138a49bd18922fe104c8c64283850629b249acbcb17a62d92369c6d30da249a2499c12f06a60b7a497c943096518f631e82e0925b4014493914885072b0456d8ae905062b8a494c87b10ba16b2490cf7b22d6102c8b446ab8d56289c8c2840522e10a0e52c8dea82bf057c097419185060644a22491580da01a40ff490b8ade4a8a43ec49710fa4a4c6bd4909893a35920b0c4b502c2052a481c04308c5240635c836b0dfd23461ff83fd0b8e139a464c1ff030e118a037c579045d000e001806e9183000c65948a9800653fa3cac0030f290a0600182809017000c40548838006220a3b2c0030ec902ee00180ba8ffb000c68547858006575a3b7c0032c911cce00192768e5f000cb29463d800618f2395c003292d189e001890a8c3b000c9dc4571800649d229cc00326e914de00189548a6b) (ReplayFast.packedGroup 6 0xe7c2e4802b129e248465e85e911962b3c58f4b35924a4512490c921000e1724ad88b6093ab32542f449218b9215ec1ec95b11bca334425b832b0e3224849d1889a937f04a425345c993aa17240228019073e024403289bf00c22cd42c283bf0caa38ac2af4b359b4a1dec1cf90ad18d6157a4dfc39f1bca01140488063000e12dc39489be8abf2b944b882bf158112f625e855e93ab32242e4477988861104a4e81e703ea1de24dcc7530cfe35122e4c39f0af60f64022809100ca2754031801916c21a3472489b9231645dc83f90c9166a216c3ad876b230d17162e485c5181d398ea788c0e9cbb14742504a5d871619fc14046278d3a189a519cdc3287e111a205ca3314ba102c7c24a5d884610247be4a339efe45fc20b918c8817102c8c249b98c8e15744dc8a5d14653786452845b1859300e2ac802b280129762258c02937f01140488a5d137e378272ccf7f22fe10548c44e57850217a267fccff09b532be1c58cae9ca7481c7dd81a120952eb64c38295293a2eb2707d14f20ea383c6224e4f850a391a4dfc9bf2afd234e1f492e486d3198446983690a4936ce4658c8a8d7f179c58f43fdabbe0ffc1fe86bf181d21f69038fbb2442412c931887d235911166d984449c9b1cfc51d4aef95de2c1a6fec27b1bf9392e05782969bdb37b4048492da10a24b48cf49279ffe41fc8c79145091e249a724c67d010252ccad8877a9c8f37e43308d9895f32be451f4e458e521c8c3208bce90fb068443e4ad3960e0af456940ef997a03ba707d3d322b52c7e3a58e0e8cf7459c8af862d22ce19ec7bc46d58daa2c7c24791989c7f43248bb914510de461a718c3cd00b9305e60b91570d26456a6f0cde1166138be5e784469c572b3c15b4e07a8aa2c4a15ad4ed00ca53ac06e82b49bfb09442b44db7abb615862e0829083af15840eb4da5802e4de266eccdd019d356e2b995168c4f1a6c1408890892312440d886269a8b0c7cb094c7f83ca072a565ccbd159520ae65e882a887f32f421f4c55841a31522fac5f70be921f601e887c95e7539463f46498aa21922501ccbd15e518fe65e8a02869318fc1a44d038b7e36120c8c0e1032124063a7890099db11549ef4cbdab360062640c08d010e023c00c80288a7308dc29c479787061e5a62ac5f119012f6623787928baf1cfc2eb478380761e0a54dc22b17b1042e0c1810a8a773fdc8a790752bee456a1cfc0830c4200642f1853b008202440338a9b0ea20e7c312855b19d92a6e041853b008202440318a9a8b63178c041801917ba28bc2d0453b8c42178c041877b003214ec3a8839f0c4a156c2fc95df0bea20cc1ec85b08a7714ec60cc32b18034b246f24a41889e11644dd8a4109863002248c851024e189a222c529088a1244550d4a518322aaa29dc0830a7601140488063197a2a6a490caa122a514ee04186210bbe1dec29d83ff0e270f6c2d8c0070af73514490917f08223dfa29dccbd0af60f6a222c777200245b4afb9080880b101420d8444880b477420291e687bb00a416dc18d05b508b6242822c869f31542d84345868a356a0f5d16d22e645c48b5853b03d508b62458d0281070d3c389867f0ea208b404186212ca218942fb8da5284a0434ad98183061e17d4a4283dc9b4b1c4c3a886250c420d3c33f822d01064a940458db71b4a02fc1478107020a060c6e34de397822e3c1af8a929b6f0d3c389867f0ea208b404186252b6236941874cada90a0f8251ac42523111f5618595a712911c4e65680bf018a08b4041834f0e26060c3ea894914691c4e3898cad821a08b40418cad069d24ee0148af9127532b6ad88d3706160c3c6d29441065d2f9e5ad92431f7610449104b5b9b6e2f9a51ac32f1a650cf614a833d050d20ee41d8f8527b23dfa41dc83b22d610a48c6483b884610748b84345946a106420f91ca867b0a541a2829a845b188441d834f045a02fc11580c51292178c2ef89c501060a3c3ea832f061a0a349f19485195908b611585df067a27cc116833d0bc60d3c11585df138a020cad8810d061a2d6c032829101162f646f18b1301ba094416c882a9bc75004143855b2bf108b614593e3067a0d3c041822c9b5f424462291c2845b08b46f24cad99a23792550d15108163dda19ec34f067a178c11585df138a0e7c31d8aa090771d442f1822b073e189431d90ac867b0d3c17e82fb0bc608ac2ef89c5010620ec3aa9305147e31c40458dae81070d3c19e8321280a509c0c18de3195a020c31095e7018a02fc4a485df2a4a27141878953049a092c19f8bdd0d762b14273815f2a761902041c183010618826f1c34f280a031405f94270306252419e808f0c4234dc041830f049a2f741f08b592739020e2f185df138a02fc062831d064249fc1318107020a020c6e34be99db2554a19ec34f0c42177c2f19405018a02fc147833d03062f744e2824d17d13776ad38be8946b479c8e1842523c51ec66d38de308423e321a7c34f0f62289a416c82d146915c62f285709b2b2e3c50f831316d936361b78286869f50c41a742db83060b6c1a94d5ba3e2471c20d91e2825b04b40ff46099bba10a4650434f8c4236543048d8d069e0a346ad4a79a94e29e26add28d1ab536563898d8c869f1884147828d251a060c1a78353025a02145624a9b9a6e26c23d9c5df13e518263d88a9b01da)) (q (ReplayFast.packedGroup 6 0x1040328091020e02ec3a983a70ef60e9205dc00f008201940488107020a53b41138ac5018e23bc041825128a64d4c05d88eb29d60ad43de874b293a09dc14682890ece0f6c4ed8dab09ba319494495e1186246ea26ec7fd126d094619280650b3a003c0208091044e2b1447794ed020e041471a812d07da02fc06380830602057c52b818d09ba025c405825100b9202e03294010a9e4b8c419963912ca2d7a128c2512c721294b148daa812f025ca4247fd810624823c1c3d903551dee14482b48eef153c9d44317819e2b5418b89e68b9b38b406545998e320e822a6c2e32b761ff205ec3ed1206070c0c180bc807b00f49d6412d825604b2259cbc90d65128610883a289230fb40a543f7844e0c0446442518caa19741c58e2b159e094495a85c511210e7e1b981d282f305e4ab0433d93362574260899884772ef451084c1175d085e1ba829a83fb1a9438641ab99a22fba098c28110c5043e2e183fa8117149425140618b322c7a010c485091a4002007c1fd004238e4030800f03fa4d04010849080c307f40458021001e1534ad883d907fe207ca4e87290e36559c19e830f064a1a9c477400f83fa0084045839f001e1dec02282950b960244032810f050a1242007c0210262463404583d9231645dc7bf804508564624620918f001e461a010c39f011607f461580450b060efc2df83d900c256c40d58021015e0a4437886f51b5233dc5f741ab9a0612a472885171465018600c877b0122394403180610966111c6f28be12159022e644883b0356022c51f80d9156e12820d5c13120fe45ac1ed8067186e02440218ffe821f1dec5cd83fe81173224098808b11de0c447bf81fd073e20ec26c85bf23123424352408b8262454c11d81fd107616fc6c2810f042e04c419783250cfe56c448e839f07ee20ec83f868d1efe45ac01c808b07b60f3c0d5894d2aa6463c6608b3487ef20ec2df8e510ece007c42885cc847704c40fe839f0ef608ec477883b1ca216fc1888dcd0d4a19ecaed423b9b4a1dec098916b1efe07f48a9832f107612a4269907f230e29c4239852b04763ffc3fd811b0f06209c235915d186618a453187768263202c098839f07ee24861ec8921092924ee60b80ce9243207ca2988ee901732241fb813103fa0e7c41d85bf11de125441d94530d4a207c4318e308cf7160437a865303062f3c58f454d8b960a52250ce5103f9124614a85cb148511163a78dfa826304c41c3839f07ee370cad8821b19fa12521fbc39f099904c624881fd073e0c9433f893b2b62022c48e813107b20fdc2a680df088e2bfc5ed90ac87ef30ac4908aae8263322457c81fd026202bc49d8325092256c448e838b0116021406f880b003e21441fb867f073e1732098cc89064a124449d95b1123a022c042802907162be406f880b03fa0e7c41d85bf095204c40a483db035720ec1e7894d1b661112098c83b0b7e0e2cad88dc319fa08045fd867f0d1a11bc431897f094226fc09884ed0a2e0c3c4b283db290a10eca0582f106f609ac0d584572b4a19ec83b4af9873e12522e6c83b05221734557844492ff16fc43184a692771dec24881fd073e25fc57c92cd17362d841ec8045077e02442c2806112752e6e003949d130d2d8641d85bf07b620ec00c83cf129a2e6a57cc01903fa29c41ec804515fe2d82538c1fd073e29c441d8007175929c62df8863094e010c6f648638cb6576a248c1fd065e0e1c57c832f065607f41cf877b12fe1244538886317f61c32538c3d919a23782431c39f03fa1dec4bf801910c620ec6f0800719a1218e53884a68923010c431849098070d9c6cc45c38b86308a5cdcbd114992d869ee844695ff170c3008c4e95f356c46e1821b19fa28fc06c897e956f037c51f44919b4a0e1c0218851012208640308491088e1c6c9d34a718b7e576c2c0874f0cae1b7c5e78cae92ff1d9c7288294929f0114620493ba15a111a490c585156e30aa2a6c54d03f91c4e2a995da8e0f3e8c20a9218899b133422c845712fd15762ae95088b9b1bd4aed45c9977a112c5cd4577959e15da1d8c3b12bb50df68b5907f231e57dc7ff41fd924217243898c0307b20df49a08295147e03643a9821b074a0d9c0fe80452bda2be4b0289db0fc50df6601837d0b9256c4490871307b20204b02894f073e17343a5829505360d5c1bc893b16c21c1c57f8a7098f3324c1924aff96a61254285805d15fe196c97a83110d491c1e65c827b215a309ca2945cd86fa0e7c2e4871318060a5414d87072b6224841ec85cc98071724490871307b20e7c6018c950ea6086c1d2960526820d9c2c18dc30bd216f427587e298071c4c2c1837d008a24841cf80ef18061d2c2f08ab719ed300e1cf85c912421c4c1ec837d1806160cad880ef18f2173604085cc98f303740158cb91c56304c85694530c7651321bec37d08152d8603295ff11d524ee371962891d71cbc63c4707a80609dc1bd437d8b9256c4490871307b20204022839f0e0e32543a98d710b0658142f4837d0b7a2be46d58d448e0f1c4c2c18045124223ac1df96390cb61c1a475cb610e2601141ec89210b920e7c1be80850b0617a42e0893b1b8616f427595b10102581447592a7188232d46a2cb23092a2b848c448eb8d4a0c9447587e298071c4c2c185c9073e300c2f44c6b8cb61a925b0c7130b06) (q (ReplayFast.packedGroup 6 0x369650984cb16fd352e18e8d4a9b271d9c1484d8597f62fba259c4b309b535f68c48fbb01e63d22503c4bf0996281a6a2c0cf16822a4c5de8e4d133534f699182b6812302441a545358452092415685349a3f0a340864c23984654aa58bc263064254aa57ecb8f05822ef2564cae515b225c471b8ac092ef2b2457e8b171c6e25da688c32525920172684c95d0582285262ecba518ba2e2255ac0c1019200a2313c2fb2ab90d2e0eb89650c4e0ec2030c237046617842f380611b650ad61a58ab50569039e221844101ce486a651cc8b0d6619025adcca316b5340e122826299f3147467c44d989b24f6c8c444d989b23dec20c8f7e99f7096c190825696c30a4437385e10bce0cbc1948263138a093417d8b6097272e4c2924cc199221c3265ac9a7196932e625f8988996b154c688832899130ac40f78bfd83ea2ff20e5c1ef03ce072a627c23704652f4613183210e652b466278bd115a131fe131832e989f38f43224c4392ca096a2ffc5ff056530e61818e5686ab58a41aa4c33856618fc15887290e4615940948640986317fc2b292b49607330c72e95528c4f189ca244a878ac62c0c5434c23a5924e725ffc5f110ad27364e6845b18712f9e0718d3c97cb488462290b495071c6c5414a7b8e3229ea5e4c45109722e2c5bd835b17652ebe67d8a4a975b14e46454a7194e212d2568c997174a116c5684b9b802a35f2058c0b112852e4e4b2951914a12df63498c108917122c2398eba96c319046454ab18b222ac2568c99717122cf45d2821115a12d7e26280ce96b7252418744b38e4612ca586d09b188a47e2288c5110a1e29fa48ccb0d123113ce5d484f317412d362788ba0966b2e8c2858a8c856b0d2c15a4b1fa5921c32582ca13144a0d6c50a445188a22e3a48cc919245e11cc9354af98a0614445494ad18be2292a55ac4f70a222ad255ec593178113e655e84f915692ade28184f717692aae2c085e1172602f2121d2b3048529e632b86df1182322a098c69b026129c639087290e5a136a532ca95178a0d745c044fb89f638a2516ca2d23ee311484c4a6387b60a0434f8581194e04144b795c08b8f171c9884795838206d43ca4a5795ae29b41ac8ad894a31aec2754a43a38611fc8f04a418d2e1a647e54a3f9c4a3bb2519c6b30df926de4db80f901f63b924edcf7922ba03d478749b9913636e24d5c8b9240d26968f48f9b083a47324ccc01d01d604b24bfc0af1c9d25f60e2941292c72d344ca49578a1214f24a6c1f51b9d235e46b894d084e10a48f8494d9f3210947ca492d819e2e3c18c8a1e800705040d78003005124861028962923b084c10489568f672474490808300321eca490c26711dd247613394d726c623ba481c6570cbe15a2475c0c90182377246fc21d0f0a032a46bd1cb238e10ac7c648c98bf6381a448cb0505762b42361c6c30a49218eaea8d9312f9214620991e29077033c40fc4c51017132450f47fdaa3a08c2202c405239646748e147b1a3b61a4c8ef4781882e475a3bdcf2702e64042383cd1f26ad1b0662291b486833c341a09152832f006c0cb89148613271418446bf812e0f822cecbcf054114163d88da7238513ee22d8bfe873f0e7c29444ef979e11021cfd3a5073d137627d850509dd11465bf835b17810d3e7708a6509122942116c22d069d0e9e25787b4869b0d3422c89a4869b2f944d5430794822292040cb5b17ce020438342b5860e2aaa141c1931c1909460bc84510f0107ae22b844d173106562be9272820f1a4c08e41059b66165c58f40ef8bc21afa05ec6e90dbe32ba05dc6052c1d02163ab82808103109c7d8406383da31fa007c00f008223bc05d8063010a041c0828081070e1d4cb1e83a5017a001c07780c7192a0a241b39377032a20cc29485510b0a42b4b14881f2622138c3f14195818e0eec0ca951b1272237c32a80bf158a38bc1fe8c430fc5065604190ad2c52207c24a828311ae1f8c1f2818d832613aa077cc89017b018c47780812c7a003c0838753074a02141c380bd017626e4082804101de0f6406380bf192a0d9c0ca88330b0a06320cac08307760634a8d86551272237c717802907fa310c53c849523110636041868d215a207c454819481df018c47780812c7a003c0838753074a02141c380bd017626e402083db018e02fc64a828f06ce03bc294818d0d360d340148e3500b9063634690ad17a20df445481eb083624b2077c0bf094e128c35583fd079610ec731408191de018c0078105020e021404180bb0082020407780bf031a0c94a298cb901f9063633f8dc6810323bc0318085001e020c05d868d031a0f6412894532a16207c24a918b219202f4040425191de018c0078105020e021405d8041064a19fc96480bf11be371a0cac495124d06360318085001e06540c680bd1b720e2c63240bd820a041c05e418d80c6003c0ca88ef010a020c1ed86a528a6542c6c58495079e0f34150805d018e041408380830cb6197432a937d2a320a4c1bd88d7158a04b40c686c0832b003c0318105020e021405d88ef064a0e2c33f819512062df40e18182832b23bc192867f00c6003c0828107010a02ec02080c7017e371c1158c9100ba060cb1c808b032a0dea048c38b0649020683f811d1ffd018e477800f00820244033806301022b7a0ffc1bf036607fa05dc8ef001e) (ReplayFast.packedGroup 6 0x463c864907f0b2215f413740a7848e2c4a008c0a705160a3c2d0806b0096160c1df9573003209f461585e912ca075c008826307b22fa423d401183f208dc119825d08de00643288141036206ec5d78915065200a496483f70126038c1eb84152296464c843917d1e36089431a81230062004220ac4150f6d28b678a9081178e45e220ac0cf0d26465420a8f828f6f54548c1427d85160a3c2f086f106f2385c13e814516c21ca432540a780d6160c05385e90b8216f40eb804b15a201ac0258583077e029c2f485c114f21684ab987b707b211ee277847a8f6f01ac2c180a70bd2170402583bf14f2098a053c01900d6012c2c183bf0bc2385cab98a830b420ca451682e7014e098a1d3c7b70aba3962053c06b07b2029c2ae90c922ee0e9c8c34abb9626096a2d0c5a1051601ac0258583077e006458c85e912ca075c55d823704ba08cc5ae8321175e4a443284baf828206c40dd8c3117a119460a2837b024e19425aec329259209146174b198bc21bc41bc8e1704fa554c01195c9159d2b46aa994a31905168603585830b4217a400c804b077e170453c8abb8c922aeca4d893915712aee4ad832912be4b245fc4a79846e08cc1488d97028214da2d0c01900d6012c2c183bf0bc2385cab98a8306524b2451685a102522bcc51c45a1871629ec00c830f0b4207b40f281f50a2607442314a2d865249fc1268a0d94f6328a23dc47b1c7d168654185a088f7463c8c4847b230d168653d85a11945276e54188b093a308cc6e0876b1ba113be00c81d72a3213bc2ae49cd99e6156c696497f950e24c613b89c28c9704940a0864a8e6f1cdc4c5895b25ea083c75f93bb0d5e2f5a2ddc9cd08ae11644e8459797ce111a035c06b07b515ee3158bee835706ac19440af85220e7c057812919010e7e4bf829080d70f8c047806a8327064c528406b87c6003c046825d00320e7c2dd872900d624c41be843b803e2bc21bec08d190202ee13c8aba80d70e7c03585bb2bb642b41f1800f011a165c39880670176008c21d857b13b6144c1be49db80d60e7c2dd95db215a21f21cfc3e3011e0e7a322c71914e113862d28af0873f01ac1cf858100320d2c1d8951903f6015c23787b7188a15746a0439f87c6003c1cf832304ba01ac2e7831109c2191456889bf88de276a322d37305660adc13b855d05160a340e58a871459138603581d712ca0e7cb1483e3001e0234190825d25221384322846f001e0c8c4ed464595e638d469e44e187c6003c046832304ba00640338149173614ac0c38e351a7a138448c8d390c8a12a458c44e1a80e0714270439f80d61c4c43e839f137d281e40588a5057e30b24dfc46f019e13ec973898f1c66528243ec83b18350df627d837c8a2700646cb80c100050e7e1f1800f011a097403582b315e60a2c1cf89bf0a260ca44bd8719056609e400c8af1140d144e15b81f52592531c69e439f87c6003c12e82b703ce0acc146828b04ee02349b9806b141a25ec18e871914f2072c0eb855d0a260e7c16f887c94f305845034a0d87c6003c12e83292592281e4b28d3c8dcb42ec62292268d0f18bc26d464b8652554c4a944db8c9608ba16cc279190109f62f085e70dce0b62053c08d011e006426d85e70882111c0538be71c4a376ca92406b80d60f6a053c25d0522029c35c827d19020b6c2d0868706510f7600c8e250ad501ae1f183dd00d512ce2f085e7155e389c0824081810237e414843dd8e9617842f3808f119600649818c8b1c2e03bc67b83cf070e0e3402b86f30aba373474a84850c8901ae1f1806b011f023c007406b896601ac14786f909b101ae03583e30966003c2f385e100324c0c2cb85eb07c6019c2e7831104ba02341ee80b3051a281c498843b16321b9437988a5185a4cfc22d8d9706f91b96452870d101630b428e82a308b62ebc52943dd8b2e0a441ee843b0af50f7639486e480d7006425984db07ba0e1c0fd8dcd0aba1edc6d8829100d60cba26dc5e10bce0dd437386f105b10f761f1800f07c6179c2f084b314120064033808d07ba01ac26d83911631282612e800e91831ba453c44b387c6001c12e85e10bce0234047801909660a2c1ba86e70de2282416c44b387c6001c047808d04ba23041468a09056612cc1c3898c9413165c503802289670f8c003808f003209742f085e717de4b24259874f065101ae1f1808f0032023412e85e10bce0f3c6668c8b01964cfc03548c187c6001c0478019011a097403385e10bce0a444608d6d07b92306394802326061b9613c8b5901750f7614880190bc2179c1ee87670102136e37286ef09b62304ae043dd85220f3c9b986b307ba1edc0718be705b631b24c7ca2112ba0afc4ff47378e6e263a3b6c53f282a1db2503c2b315760bc43948d5893b713ec4e192e6800706e400149b786e620d2405ca0916ba281c5064779936e276a289d4a51542202c28942d785ae2d6a303cd990ef110ee21d8606834f06940d38f6087bb060c6cc80af07b92fd602b8c451a390b666578328814f4dcc1488c6d13c2029a035c01906520e2c4e292c912920c3c16c863b005201ac52c8bf49b67015c6228d2293c327846cc40a7814e1122399c387063a1ccc1314da793ae132c5494b35a09635f409b4af995f22cd255dc56505610b4e8118ff32012410416990488a272aec28385131875)))) (q (q (ReplayFast.packedGroup 6 0x2e8a34ac6bd294502c60f681f501611a0e38c93a68c7f050c0a08028834f069c72940f981f603e4774461584ba0f8a300c17502ee3bda2e0c20f123914de0678d450e82528426589d7144228ec4ff44c99902098a256cab7169a2e8a1c8c24529850cce2ad86832b690b662b282d3959e4ad2151cdaf148647a2077c333099203bc03585830bd2170413e8c2b03320a44486846f054613ec70982d30076537c3d58787027e046c08c91aa854703bc03584c90b0617a42de801103ae259425682e0837b08dc119853681df0ccc9b280cf0c02132427d861505b2359c0de82a301de47a48dc86d123c50a8e8a6915b22aa11443688390837b185419982d9071a18049b282a32ae607140de85190522383c488826904c20aac3b242d98c2a13ec1999365019e180415184c90d2a2444077859323c6071428f829104d2050416c46158c020ccc9b280cf09920a8c4e1914d22b618548aa86d10c7d1a5630a91550b2618fe1c88bc08c2b55cc70746018666173c067936511de2d8c41886010632116c39f8b490a9308dc13043198632033a1c8c4cb14490a8e2648333019e0a8c9b284fb182e270c1c885c12c3e1582151c33326ca13242e7883116c628dc06786010a9224b4276850903a62d1c05982a28a9313ec067892d16c61804109861512f21a5438785f112ae2d1a264c33309924cfc00844c989920ccc2a487610bce00644779585279e18fc14681c5008e30cc1248a0c8c7f0ccc2a48761099200642f3837711de56149e788310c7e4edc9408a0d0ab6280a31fc0cf06ee383c31f94a109962bf2264c33306ee152441880cf09f60e441468cf90992305a418c8ef2b0a4d52415c92d08b22d8a2a4c33306ee15223dbc213132914ee38480ce8a230f6c1f1806727110cce19988ee874f144455043338f6e0e9c03585830bd2170429d81d712ca0c742de82e111b622c4615827d0b9e00641488e252a46012427d8abb005232244d488c30142351427581b70a4a2ddc89a833323592096a9582668f6f033c27d870982c6280229dc53b00221c220b1c6970d32499a039c0870496058c03946c18d82422a39bc6bd06a514ee008853b2b0a1522322d2d117dd14ee008853b0a93033c4e18c168a774d5429d80110c8a13ec1c8827917de09a4640862b07b2129a1c8c29d05222a5c1c891d72022424488c854923d119160088d9705221cdc2f382790b8200645f78269011a2bc44a186448a7705249aa80110f6e023426493a10a75132626480ce8e131c2406747b7802209a2170c2e105b60b7a39bc0110522033c5e9897f182d1c264888c16899318fc2648c5c8c7f3424510431996760c644ff4601a6da2e422b0d01123d24244afb91c285bb04b416e4415a5922fba1d3c011103207943a785e1003201ac2c18a7117dd09f6008801900d6160c025827d267e17a42e0837317de35c4148871901822bc213ec011074e0e741c3806b0b060dd42f482812ae6301c0eb8367082a2594412804b028a09f4256c31d183109f6237868b095a18ac1ec83cd0aba140413e444587a612c21d3c06b00960e9c7128144874f01ac2c1804b2aa6051400f81250ac201ac0089573070e00642c185e114f62a0c3a784451202328c2008a71074a156c0f383a70c024ad45034601874a079c1438a0312f637f419544cd879e1804220441585be0e2c17f8280836f13c42858a9081df26845e282c11729038e1ec8b16802301ac04280ef0f6e30ac1478415036e3964035808501de1edc0088415036e0c4425281d712ca30ac2c183bf01c62c6c41589c281c70dec5668709056a038a20acc2b0b06157427792b707b22c5c26641b780d61edc4b2801101de0a2c61581b722163ffc8c7917f20fe152420a829d020e0beca958a4507c106de27687b703ae01ac2c188b1002203bc1ab828b1856173c1888961077a20c41b68519036e1cdc31f92b5172e2ff2418c83106f525861ab8c5d12c22bf463384c7142925864cd8c6713291bfe57c855d240d03be03585830dfe17a42e080ef00220a44252890c924f358495a8a5b01951bfe07780850e9658a437f40ef80d6160c3db85e90b8216f40eb896518562584042868d002203bc0248a2d2946249c16f8b9706421682493c4fb124d258603585830f6e17a42e085bd03ae2594615808500220a444868049145a528c0da891106420b7c4e18a0312c230c2516c0192a46064c29247b780d6160c04280190bc23842077c06b010a00642c190ad29de03bc2b0c5610bd103962f4896503ae1924072882a8f074824349920c8ca3498c349925e869325a4285899a868f0d241a38cb281cf4adca4280e687d30fa4aa64085810a0cba2d0c4cd020d11ee93d8028820f3ffc8c7907f2316041c8644085865201ac042878304c5105667a8926810b08dc119801900d6160c19482fb06060934651808487ef0fdc01ac03500763daa1fbcfd7006e3d8213ed26324ae46b492f8f4918c642d20d3c1a715f5038e07192570906412a137cb7b18522e2a042c0850bd107e678a80f51f01038e828925d08fa498a008c06b03f20044137832f064a19fcb1c8c2b001e050402585830bd2170461889870d7e1334071426f84de0044007806b00960064a7890ad01de0c940a295530cfe04941878c2b0d7d09be008832e844b28b48ca41f99d6601aa071d18b1e26) (ReplayFast.packedGroup 6 0x2cc07b43d180c61c4c07541f980c636dc07541a7849209820c9c90d052103de00789870e0e27f44f289ed12b212844fc408180c603ac00c806b01020ec2056d161240e184c909408b97923172040cc2b0b02126424f8965069624f41c381f103d20e2462980f680c7018c04585df01d600644f9866480c7020400c85df00c60ef40758499011627cca248639015a16043cf92a7168609a41ec95dd034e064c66e892c834f021c1e881d2832714048dd83d323c5020604580190bbe27cc47740638116177c075801907c602bc04689f3289218e4031849d015a098411b823307b6144c040406381d6022c00c85df015e27cca2486370b021e7c3bb83e3011a021c23784a304c2064c1ed9529034e0a4403181cb1bf257bc41095c0834f0a3406081f916b20bc412d419381d616043cf877701162d0c2ef80190a4a064c33082d707ba2a1c1fa86c1106231b2057c00f07c5022e075801901164a9c0578751267658941f183db0bee17d42958e35196d02be075808b254e069c2ef858100321994a2487770f3e18dc1f183db0a221854194804308960e2c3258be71042144c05740f7950e140470c408b834e177c07585810032022c1ff869b0ea203dc191933b04e225bc31c863b191e589441987312a560b5c13180e3010e023453195c1031a07b40f28af10a3e0d449c18a870a0247e4586848d204d0ffe045866501d50f4644f8187018204bc640408b8032022c2fa96248117069c2ef80eb0b0251243bb85112b3e00642ef81a7251a03ac69b858128921ddc288808b09320ef4056879f07fe0f44280889f19690f461de80eb093211bc07585810f3e00641948cb516b6227c54388a507a2481c8b083d901f63ce21ffc25d07c201c400c832907fe22942668778811716043cf877707c60f6c30a808d196a0ca44a481e503ea112c9c1808b07ea2082288c01928de51c43aa944103c6079499d8d4d14e2570424c92fd060f1404183918887a70f4c6f143ff83f2074a187c59309e22eea0d3c0eb034e4a9c28841a78bbe03ac2c08019034e51c4187866504e225bc0ea87510c7218ec64783ff0c4a20cc2fc8c9b08974b24ace43ff92de5004656439f8f6e2e3a187c01901d6069ca38832f0ea20ffa0d3c00f061e14a407582710c7618e433287510b02189441983e30bf21744486839f10c6138c0d3430f801e0c3c3a8801901d60ffe2c0865518e10c3e075858128921e7c31b83e1065e0caca37944103ca17e42e8830e879f2b8451d8a7e85af4c446c940eb92f203ac077c5e501dd02b6273895109c602b443b83fe820f112c22c89b281d726a42ef85e312f200644f880eb28de2d0c3aa81e505ae003c12e933b079e129c1ec94411b5235341838106879f51c400c88a11772510216bc9a901d651bc0f381e50eaa51c44f885e300320f8c1de82d72a46032c052944107c231c44108dde85af27c400c89791352178c2ef80eb0eaa2d0c2d8832b10de0f8c1de89c528de07940f1829128820f8463885f90bf6377c1e782d72be521be4d480eb28e2228ca3781e50eaa178c00c944107c233a4638463fa7562afc2858c3a8b6326a407584c98eaa4cec131944107c217ec61143cf8ba2521499085f902be381a075c0eb12f223ba0d5c34112e103ae4f889a912f200641e783bd01d606ac264875f0196028494684eb0a4a1292266c263046e08cc13488df065113261de80c109920f6469b94b317dd1326131826924fe0ca412581f88953142428a8a92835712a41e7897909920f640d58901019d13264bc8269082b105419444a981d6018c4d48d37096a290a1e9c459114903ae4f883cf077a26a424d83d3099203aa1e9c3cf13e2126c4d483bd07a603ae9468d370bc600644518c3d028a554c10e895109522ee4320862517ba1c7c26683ed01d60924a4d85b087a70f3c4f8849b135234dc4bc9285096a2fba1e8d1a3241e480443790dc879f27c425383d113520f8c046928d1a6e0f6c4f8897900320514aa98127024a192c320835112a62f74543935512020f3c4dd91b887a327c425389a907c6021c9468d3707b627c400c863f0182290c1e983cd259235bc5ee94352bde19040fa83d1279d13260608141146e1322521c97917dd28ee2858b2e946f05040de4a2dab1e0aec1a648df96ae237a3bcc0f90ef22a1c6f194d1294d280662d852483f30324060818702be00a207ccd7d01f207e24f8c97910f927565cd8af0935303bc4bcc0190a0625e24bfc291299239824bcc6a500220c8c3a9964315bd140e2f185df19c1137626e8ba30a1e2f0226ec5030a122ea20d3c1a709ba2cd24b0c2ab17e1255e2f185df18262a7a259c1c5147d04c62c1838700321a6c098834b096620ca4a6cae515d22b0453689710e7228ea4a1cc130d4d24762c08b9292032f4c384896308b2378a471c3cf1c5d02a60548e2e8ee32b5c574835b15b111f608d847d0ee1236e24c86f30761222e3b9800d00f911ee16a847a8edf253453e433d84761dbc19e8b49167e2d1c59d888b1671230e32b86df0dd22eb2279c4f30a0613dc2878c348edf266c50f820b17822e3c5bf845118190f76a9183dc8d0b020c4ea44458d0a1112324ccbd0c911d9611589f08e8308a460446d18032020c47146bd844e2c422b3c5671b7d1a4638c876e89f31d2c6bf44dd8d22137427c44f389e6)) (q (ReplayFast.packedGroup 6 0x9a4130808d1a6e4a3407b86651066167c5ee80f902aa190207cc0610102178c07b8833012209a404683bf0cca0a3c07c81070ac21c341e689a5115a354a07bc01900c202042ef8091031a0414237928d04d20234043828f0516058c3bb9345093e36741ed895103560bc4452880b0a0a136441582bb01ee2f920b1c081012234dc13481630032018404085df012206349468d3704d20234130828f05160f6c2cf8bdd035a2284320418d80c2020404880f904d2177c2f1828f051606349a2879f03a60f64aee8bee83a709a4046801907b6128c0cd81adaa522fbc0d5c3cd2bde0fec058419b8d860dea0c6c081012234dc13484a702c70f642588bee820f20ac0b180ce81f3510407c8d4d134e24ea082c26906e6228407cd28d1c2a1d54a2081e50bf634cc082409190fa1054237808100321d54a20933b0fd63534264825d01225774a4d92e701ca5282048c06101021d5499d8373288200642f18367099202340438d4d0bee1fac18e928d1a6e336c0488951060d02466de809081ef294c28489ac81d70c3c55e4097820e26f2040c00f11de0184075837906e6020407b828f051600640eb89650d4a0ec41da83e107c60ef404b89710ede31941a040eb8102018400c80eb0dea17842f386f100b223ba075c06111de020407b828f0032075c4b286a507c616041da88db127a03aa07bc5df010200644f980f700c2020400785df0bca178c147828b00321e7c1f08d0f06120c5c0d540f7810200644ab88ee81cb113c22c8b98817b12641a581f1039902b62f280ac812314945008e5b0acd02060408061015a006405e83730122004205ec08100c202b404080af0b060184007828f003222c42f485bd017a398c07288a3009655cc4a880eb8a0203e44b840e5815e160c04089650032004418f80e504aa157c2d040bd815e160c04085e900c20cac197838b0b9e0e7414083030c922532056c3750dea0042040c061003230643a8808106e618942fa8d108117287c51287491429020660c8751015e018400c86250bea003c3a886251d6617e42f2828f0a52218c1d38b3480c73d3c7e080f3231d018600c80eb0b02018c2f086df0dd201841c6808b017a02b407b8667148e02040c983bf055a011412f40818032022c075858100c6178436f86e900c202f4b2d80ad10620e3407b8667148e18142f286f30aba02046d740f78bc2069c48140ad803203ac2c080630bc21b7c3748061015a02f664b8c13110502b600780630116018407585e10b02006405680f7017a199c302863b06124b44156939d03260f7a098c047029503de00780eb00c61b7c2f28061015a022cb2d86f30b02226c333863b13d203dc953890d03a6244452b914c81ef03ac03186f30bca022cb2d80f68103157404040f7922203da056c061071a02b2045c06301d6179403586df00c2178461385810032022c098832915560914a3c8cc0826303ac03192a700c20e3437486df0bca1bcc2c0933f074a078c0f38a030cae291c48683bf09ce181402282b50aba2cd2045c6df0bc2309c2f2806b0dd2160404580bd138a2aaca3c8193065e0ab40d683a481171b7c2f08c270655018607580630bc2160400c806101160064075806300c223bc098826111862c7a098c0eb00c6018447786e90dbe04161348261010e14e412d40f7913641d48aa914f090a3112030c0eb00c61ba436f85e10bca1bcc2c08019062201ac95380f70d1a196c0988061121a0efc0c981d3002a01141358cab04c625dc33d810507fa261c2718225033613dc53b40f7882a03dc18e80f700c60e1c2f2806b01d61ba436f85e10b0200640c681d5077e0ee4009808d2bb1063600c80eb00c617942f083870dd20e940f281e703c64cfc379858108de240c461865711824dfc71782d70aba0634146897f140e38fa0c6ca071cb103de197801901d6160403185e1065627141c5800f0bca01ac37483a503ca02b41df866728f2004c45340ad80c603ac00c88c107c1022e60980aa8103478c8e1847923c1018e07b808100c603ac2c0801903f256141e889f504e230ac0d3826904c24d4ca2992b7010e02341ec818d15762dbc49c82db05b224341998125011613cc056823a811713cc228825101164622199c1d3150e1bfa16ccacb12c22b2c32a8c31093e07bc0fa9353126509c607b83d1010209a404681f9034e018c07585810032075c501874105b203a471a95c083f307e407b808100c603ac1308271049a16040eb83b10e8229e2138c269010e310c13041f980c603ac1d8808101ee07e400c80eb00c630ac2c08499077a075c4b285e90e261d0449e868d13ea09a4130808707b2096c277893914ba0ccc138847b257d0cce9049023213247fc01d957484e31144559830f231107e603180eb076203dc040806301d616042e7801903ae2594a8c85e90e261d044fa829104d20984043808d046e335452e873503f2030434a81871902294471a84a309da270c27d833c83f316040eb89650e820a4400c8a310142247425140f780c603ac1d880f700c603ac2c080af09320ef424f81d712ca22c43a08927052103de040806301d603dc332827113ea18ec199898718ca45343b88ac904d64d3207bc00f0102018c075846f01ee127c0fc80470e2627d44c38db30a260f7a07bc08100c603ac2c081d712ca1c4c3a089f50522) (q (ReplayFast.packedGroup 6 0x9c00880c706f2072c67c8d692bf5009e1bc843f0832009ca8d8585077e227ca4084b50cb62fba225cc2d114a202c62f84f117564e1caa1443fa54e10661bc8415ac560fdc557887c87ff0b5c26f43fd963e0ca21fbc719102d0efe06483be87eb423c207909687cf194c02d43d38af21ff21e8c6b92a4106762ac8551033a25521e1c261001d0ef64ef86fa839b4c7470681cc876b0e9407186dd065d0e961c594ef0651086e041801081f3020c07c420387ce33b2084ca4b0fea1dfc40d944b01fd036ea0283c281b3036c007821b0406042406f92fb01b20ef4040800f0436042406f92e906ce1f8a101c0db001e0e7457183bd076a086c1c3808301da070c96b92d90292118c09380dd01be0e94590831f19920f8c1478947092a127c64a8873294e4c1c10143a59c6a1b6419540db843604441da821b01b2036c06e8765074a1d4c19586d91bc904460078110877b0ef4a03800f09360f8a1e1c00f02190ef610d83bd25920c7c6f243bd91fe0caa1dac043008e04321d8c5b504e908e611c8cc519610e9e2be84da872b15f411787a910b21934a7a862d235509062ca82408727489490c841324410d5621288e4869b4a2c8e3847323d50d2e38d8dee868f0dd4524434187720bfc454433d80625352199c5e500d50b660cb8fc722e1038e086824b05b2020c146806b07c242b49f580e285b3043406383e3021a092c0448149093658a4b1b804b028a049c71a9553064252fc16c8351150e0d0216cc28905b10c5eb149636861f0dcc14d424b84960432183c3b9060628aa125c30f060e060c04480470106031c184806b051a098c45195532ae60f844ed859f27d6092c12d8a0d0eae30e2187c3070112011c06388a32aa60f8419f82630526167c12583291a064b244788e4712450c1e04481c302924b6c61e8127024a0c1c1b38c95073a086c67e9313063a098c1258cb310aa020424d8cba860f0ca413192c907c20c1c9ce42039e9242d453482028113022408643079b0a0ca2044c0c70111092e19f821b26261cca044c30704c6089c12580892c521d2c4658bad1639022664a808884970c1c1448263192a022419090ad27d60cca044c263044e0224194824b06062b1421d8bee860f0c5c1878263067a098c187927f215a56cc653830728164fac543828d06830ad4041823a860f0c3c131830724fe0dec856940b067b28f41f0430785f6086c9898306866754ac1f0430f811202fc131833f2b660c3c1f04317a626352c1f042d985b20dea187c12f04a90c262c1806a860f0e741a342f18c1a0b1a16dc60d1ea5090614f805f04810b661aa832885af1c6c39186fc858711c4243925c85773cdc23a8f3e856b37d4b1342a390461a9213ec1830b0e28ca138d0ed214109561138071005109460c18736844b0b0c85441b7895206da096c1f103de04b4b034203a5d607e42bc927083f315f497541eb968e2f1415e8b9483a715cc2b7856d218506de54c850b178106c60f585c8835b06dc0d641138b6a044a0cac231154606520d6ca9309fe2ed20d5c3c30f6d069ea238c451c3d065e8b88c452109063659585db165d058e1018920821f09fc149410780220a6a082c1c31b2d03e60088620817b10648b840b1965a41e42b9916e815b1e2450c4091848a4dca045d16d188a4202040c8d109c901860d8814480b345cc7fd9143149e41e2008c01900c2004437a85e10bce1bc4056805900c2004405686e70de2179c37c85e10dea0dd42f286c701020a3c14580190116024454b81a70aba322c314883123d242447c891e30afa00dc24382310f5221643274091a93202444e1882b02090246a4c8019020e257c4c5802319fe32e2045c061051e00442f283750df202b428280f909b100460408061051e0a2c00c80910d1a022c00882692932021c04686a526a6514c5b79625185613a405892b503ce2dbc2c18019254e13bc1fb8d430a0242d492f9575247102c6030808101160044a4c809128a6589461586a504d202345b7808704c2160c147896509de096c7118cd115723962008c08101220c8c00c80610116043c008828f076202c495381e9071202f444a410f8b065944b1280e30bea20ca07bcbb309822f02058c01906960042045c09100c20a2c07b808b03ae25941ed80b1087e0bc4072c1f5194d02c607b809101160204035826112ca335471189bf0761022e04880190bbe27cc030808101221d4499d80190cf203dc321828f05160d5c2e7831106465944b1283e30fd61cc42fb85f5011a298cae089d503da02c49a7810f06f620dc276808b1b160d341e183930fde21b436d80e51341025e8b5848d1ffd022e0458a2d012e058c4ae408b811631cc0b1c4c7072a2f043578b7e81ef024407b806b0d4903de04880190a05024607b80910e25041e8a98f7708424552082d07f1efe463c8a991770afa00dc34b82310f4a2174686918a81ef020407b8105293202442c184ef01ee14ea082c10501ee24ea082c09109f6024407b8061020a03e4151410586e60a8ca8392270dca12342378bbe81f320c44e140f781221c4c43e8091002201841ce839b01020c741b38373070e01ac61585830b9e00640eb896504fa17a445885bd05021a2c07b86490a6d03de1de80f700e22aec6d584a481ef08dc11983bd07f218ac0cb8aba8123020400c85e30122) (ReplayFast.packedGroup 6 0x3f2c23a87a1105e1eb403741139f7a107c7e2806d254e3f2c025849b276e3f0c0aa8113038e3e2c091862d0aa20f64775803108ea136423584d30b4a100226cc5792a5e20ba089cf8b0af23e7c36781131eea391c3b3949d07b23bac25294fd2665044e2bc8112899b04a4025814a80db039c036440f82e6152a073c0e7081e092c204922282eb05d4a87424b81ce102426c951b24ce13342bc824b0936413470e9258896700ec6ff950f11161eaa125c0e708121364a8d9267099a15e4125904d09b64962125c1c504963d2c0478a3e84973a6c03a84b301da2d5412586bf21f113866a480ca89b715e470e44d981ce104c204925e899b039c20490b6894b11d45d340e7a48a3754036841f249a039c26484a52085132624d81c50a5112960368409215e00ec2048dd5083e4934a8d92530aea08c4925843b8f5221643d5803b0c5a34bc11f40e78812107c9268dd5094a020c07382a10876410c0478ce30c8d10ee063843a81cf1b1ca8d92530b9e0b5c0e490af0876410c2ba82891bfe460c07387a70c1e16d4a8144a58d8e10246ea841f249a546c92985750b9e129416b81c9051238948c190af225e183c2da85dd10d61eb46ff904309363bb2252c4df004e01240658ccd0ab910ee24d814880db01b42118d7a80db01b47de436b8e5212921aac1f112810c2620d835485a7005c21d41e386d61df2096c1e30259058e104816284b3178c184425384b2156c113854f05a6094a25bcbd104d1051e0a384e0896b352c1344003808e000a258c38d0a6912a658b8268894f0e2431e44a58e5a1a42251c57d0d0d12861148dfc8487090c1e4448b8cb658da242c29b08b20a42240c1db0a4111e610d862287f7098407e40a9880202a41fd44638652340c19740e381c60c9222cc08f1a3d11465049372815702ac574444b861217a221fc0dd14050c3661e876485c3197435240898536363414a402b8112417c015844b2071022607c802b00d6406c81c8fdb0afe0044076808f1df605dcab7402b81123d9482e802b1df63f6c1ec808f207e4144008905f0812411c3af82e1083e399482c42e18b1e1d9c80384331bd2355c0d5c85b0eb60022044d05100563bec070842320bd00ae803802b01f64142015d05d03563d94015905f0c1a03e40448fdb2aa21e9442e89c90b590226828905d03563d9403a83e100ea56cc19f802b20be18342b68d13061a406c07186d11fb610fc1b19321025d00ae03a80f91a26160c48682e108b240fc828830d2036004401280890bd200ac7ed9485087d06ae228905f016606aa22cd5331fb506ae03a81aa88a3108c828444b8836414221fc03120a23fa42c88725200d01b620b924480d308dc119952300d201b452c41a39f22068c80843a5863a16643ea41f1816607c468e8057087e122c62241f183e210fc0fb872d29de26c20f8c3a51ada07c21d2c43f29dd07c621f950108a207c40fb872d0e1a0f6425b41f188a20e9421f81f70e4e07c439680b3093612d4273838b071a0e1c0478dd3089651ec4168e0488a3523411943a5887e0e1c22883a50a9208ca228c43f0ba61c7c041838b0e5a0e341c3869f1ba6260444889b8889f1c7c1c5872d070e54da21fd2a70166015c5fa848508e6361c754442d9caa0a1a1dacb9506f22a2207ec481010603f2093c4f109fa2cba030c12700c1009614780248497038c1344025885a52241da8a7b011e2abc0128263189e092a012ca7b004910b6635808f04d223ba1dac3b5085a145c047810d2a4a09a435f442d8dde10b41da85e70df2060c2f0894311dd10b604795a908332fcc07143b58dde023c64a83b4877f00dc60843af9452479c3c08f9086ef510c4f4423f8c5a08fa09cc00d00ee04e2073c0e720d90c360bb86990b5d039e18680e71e110c361d7830d14124312073c30d218a0ddc073912d010612521bbc377224644bc2b98075075e03b46d180e32ade05cc9538ff0875f0ebc88b912f006215cc076817729a50ebe0478f0886ef023c784857f076e020c076912d083655bc898817700d6445a1b1c0ed158a0134975430d811e3c24896912f006216443929108861703ec97542e181da004203dc4af00aa4bac3b6807a849b15cc2ea955083ab15cc2ea8e5e835704340084143843601aa070c08f002102ae536835f15b1025e3df87e906c500f60858379012e0324060803d0d4202ac28e887c8157060ca408af0807b02ac1bc810b2902147404b803d004e07145ea80ac815700f4085802701561c3428e8344812f00f4085802711ae00f4085802706f20efa01ec37702160de40a193550e9627641bc837702864d54329865903aa1ad43a5810b0e0231940708571004e00f414b8c9d1f6d00f6276855905c2267c6ca81990166031c0e281ab1386311c22b884510261aac1f2842f085a17647ff91450232025c01e41d582160ddc0a193550cb20de4b16818303a903863298659140603841bc8183159e58b43a587e5075e09340eac1d50155093635a942c8287042c01383790306106428e962b0cbe520432d88ef1a360c3412686b30e02050c51b84a282870de4085851d2902009c0c18cf9250a050c185847b16050c364759285061910f60638794883310f458f43bfa506327414b41cb97ce186a085c011011e0044063810c804f0de40138011018e072cab9810a8397))))) (q (q (q (ReplayFast.packedGroup 6 0x136445f44cf899e22f226cc7d309b222f445d884d0a021e8c11a45018eb6312c1ec863089b300cc267c4cf0ced11b603592a7117d048e31a812308d901ae035866f08ea19da035c66f00d622fc33b8d5f1052201c41787ad109a22ec625863107b2554445e406b8cde01ac3e1884d0cee00fc26c8d5e80d701ac27fc0db0021109e3e988b5084e22fa229c57d087501ae00888bb109a19bc1478453051a2274063821b0a5a1d0c3d18805104e15543c79525287a13fc0c9806b03b2336227fc46f1abe19da012c025121910760e081b5071610720f9c6cd090e07ca27ecf2d1e4e108c77144f7a1223d9c21190968617015418544f3a11a10a484b44d180da499225bc8cd2b7a3092250c2112589125e732829489230c44716447981062e9216dcf5505b63c52227c08f0831065639c94ba81c721040ca40398072038a21ec0390921107601c843c868300e41a0430780720c1a16ec03905b9000e01c8002881b00e44604401807212da1fdc0390b8907fe01c81fe87db00e42e143c38072303a1dcc03912290ece01c86bc850300e4140439980721e121c6c0390e550e2e01c861c871300e44a5438780720ee21bbc50d041237ac98a8c7c86c700e42a6801f1331042610882c10bde035408488cc86c3351c2d3435586aa003a00ac015003e029a05dc01501750d0e2b98ab085f31fc43f687db0fc20d0c17c435380220a4a184cacb0d4902ee00f80ba814f029c57942f58a1a1c72169c6530cb2128419242cb802e0b543ea42918c4215720dec039037236644f082ab07da06f2136c129121101ee1849247081a4982004d029204601ec8158009083e409a004c07b2056408c00484231ebd0026811800900f640ac3058ef31fa609b480e951b00561a4c62885ac801309b480e83d9204601ec815901f1be6163c1d5807b205609b480e885b00123fb42118c7b083e3d7c813951b161600aa004c85b0eb6163c7e9807b20563fe439284090522002215ec7b90f5e21a2148c4330ece408207fd33501fd09b603d902b0836408a0fccbd30b3501ee00884850022023c7798459010603b40c18fd304da4074486807b0b0600ac01281f90afa30ac458805300aa0d8c15093eb1fbe407c9ce952b0d120b4a03dc039002203b40478ef304da40744868fd3018a020c0c18c41204a01ec80f88c1204630acae7407b806201ea136cfd3076e15fc0a1956f02ee402a11fc04b2aa506461c7819101560c445134191871e06420f5ca2506be275a0c8c0832bca2a1c1ab81eb06be275c13695e301ba358c13b837703224ad41588a91152e0b2c391823715160d4c53582910fba0bd411f429181ba09dc1588ac7048a031400792fa84db0d7c4eb820d0106579415e85f10d8a378a0f5c083150e0d5c0c1826d03d602ac06e8277256a0ac4123872328fa36241a9426d9532081c04195e507321fd44258de3036e311a11fca8516d20d7c5b942398582380a119c38517fd088e07390c083f73524518829a83ef462c2c7917683e315e42b9919a83d34214204907c833f0afc0698222827f1ea442c823e80af12ec7474039807208cc11b87310e3e0e341c3813f08f2098c047898b00ae263209fc0390e6207ec38f81e9071a0e1c088836080af07dc1c68387194e2aca01cc0390d1a04fa01cc03919be348c01d82331822375a01ccd2303e2067c65080371bae21043d1875b00ae36e401c8233046e0e2c1c38327293627420cfc2331bae07c4650868d077d04fe02b8d6d1b71015e188844e807309b402b8039027e08cc11c819f1b72348c42087a510ba390a0cfc389010601ac0cf82908713067c00882918472182402b4239833e0ecc047838d07120a446cc8057002208e21d9cccf046608dc13187310e3e0e341c3836186c2261a148c0570522347420e8d4085230a441c58387065208cc09f859100ae327c3d2885d09a10a461d98233046e09841488d9b194a34ac003829f07850ece18883b2878727ec02f8e00876708cc11b83c305210d86008861e852308cc11b838d070e099c3d98ccf130d04fe02b8389071a04fc0cf8cbf08223a046cc8290833f02cc0cf428b8436546209fc05709e604fc1458361084e3b02145cdd7046608dc1c683871aba0fea09fc23300ae375c6a88c9f0f561e1c68384f3016608dc1c4838d070e0a2c76a8ce51bee046407e8261027e0dec19983b2827f015c01c8199080204fa145c23300ae375c6a88c9f0f561e1c68384f3007202cc11b8389071a0e1c24b80fd0766098414583331b5a0dec14f819914aa27ea279c19f197d09b6136819f83e2067a277c6e10dd614e2274cd4d128913965f3844281eb3e1407a918c89c7127c33244db80a6335c349880f1215120e07980fb1f7d11ae07d807e88c306847bf440fa49249a420b8fc08803123402b42e98be20aa209dc63b19e1044e037842302264a9c826842b24be31040228f4b216e05cc2bc95592315044e03784230856499c089904d0096497c24d90b724b218b423a93b50f461ea44138859259648240e3846102760ba429381f28227108c089923b07b23d2a089c11308464962089c4230906046c0b98ce7216d01be7b68fc300de3d8c7de841f1f8a044c7e58c41008a11dc775803b1546046c3d58787081d044e03784db1ec501be0898faf00964a9c7de841f1f8a126c0aa8f8b1f86) (ReplayFast.packedGroup 6 0xb2414e8295071e24c46cc43939f8200dc93388410f4a2174934857907b2367c91f437180820a6a1b5c047037228dc21e43618ae60d821b1ca210bb628921a0c9fd0bb627e2199c35f190d0a367fb8333051a4032199cfd1065b0edc5ea8c44860b16e4120428da022405c30983051de201141ec808f00320a3480c86210812107c211900f202a3d744a780a50d4a24bc6164305851a188480c901101f6405c309841f084640547ae951b00561a943498b31144e273a146c4ff20220a348078407202a546c182802a851b0a342c190172022184c2df80112a4a031c14786850106289ca1e8af520150c1632190170d4a545201ec69b007a194c32c8ace85c74984367926285bf1b84375838685ab4bf41f183e107761c2a091c83902450b4e2a7855118ed0ade22c93ea855f004414c42ad8ade12ca151c693007637fca3587a90a8e2164963428b80e22542136c5091649099601084891ff5086e10d8751010600642fa861e84bf224c331423387ea42320eec17303b908ae0188b4a81eb120c07a407b80f60e4a0cec6590ca62b3c6494159819e2a4c25f8a8e829f09dc149412ba4fe31fa00ec01d06de364200ec0170cb630040a7960b0c76005c32f86f50256007421f836f19861bdc37a801d0106053c00b865b04be0564a4c826d007a581401187070c8e24da0acc2ff060a097a0a7c0170dea023c00e812a8113199c33f83210545005e31d836f05c6005c5ed863b06de0b8c00f86f7029e0b7c37686f50dc608ac119872f007a0674182826501124dcc49f8158846718ec1b782e3003e1bdc0a786f507c6023c1198ec502b109961198243811e0f8a095c36f198627ba00ec63b06de0b7c00e86ed0dc61cbc964828b1bc218ec1b782df003a00f418286ed0dc60d04397812b05be4b241328de4825704ac31d836f05be007401e83050dda1b8c39792c90516090c9b983751471090e31d836f05be007401e812b08660c1417383d92192090c8bb412b8c760dbc16f801d007a0c142c286ed0dc608ac657828b004e19241b183750439007631d836f05c6005c5ed86f70466161431d836f05c60a2c1158bcf029e007c2018acf0dda0d8c16f92c9003a583c09580270cb60f8415685770046102a156c39b04390a2e31d85850dda08ac02d41a38346478a119c36f046509b637686e3045614e418283ed120508ce31d80272c2107d60418019145d078625e88f6819b0a740668ace800b001411941c7800a4dea0e0c00528c106f60028796836b00145304131800a53a2097c0050f39048e0028798822b00140f0410b800a1da2053c0050f350216002871480e7001442b4069800a214a01ec6ed0dc60e1a014c0291a7e41e2014c03f00763fea013c03d010a042c37086eb0a3a009c199807306f2045400c933f0536352406481c5036a01a401480a70a9e15642ad805b130e309c3e2832d28f204ba053c10b004e0ccc1bc8293010a1b84091933f065e00a6013833306f20a4c042810b0dc214740398115267e029c01481230046137c5f1412387f613e2014c0a7004e0ccc1bc8d49022a006414d80c9021606d40e0806904c60e2c0148293010a1b8428e854f0ab2156c143837105aa4b74a3c841d17c20f0a053c06904c6042c013833306f20a6c0e280c905260214370851d04f6309c091854f0ab6180ca3c80a68247042c0138333022a01a4042837905261b843b08d4900320a6c06481b503820e2c01481c50dd6048c0fa82af068204ba091d37300320e2c1c495c080d3042c013833306f20a6c0e081b501920a4c6a480850dc21bac28e8073022a00642778069026209ec15582ad184e048c1c48387048a0daa098c257148a0c1c20080228217009c199807306f2045499f834b09be06f41368027066606f40428379052604c499f865907f6071c085426d94120cbcabb89c2837b009c199826d06f20d2c26f8027022a00643b082b326e60adc9408a5b18ae06f42ae851b00f612b4910426d86f2009c039833302620d2c26f8085022a4cfc149810b131904c60608e4b02b1042e3a583fb07a20a1a039c379010a045499f810b007a04c414d8293019232746fc834b0d6e1f941e1876700320cbc19480911b32391c039847a817b09b48c680bd232d09b6136916b083e45b2136c41b1469071e25882d28263042c01386aa81df1d2c1de4085807a0de4042829b02620454077408586f210540988115010a0454008874d07fe2e7c30f4085a67e0212098c10b0261029e5018967014d04c6557837907ed048e15583b2822b031c08a8123038e1212091c08f25620de49404115811e0de45e5406b9f7a18347df403384361d4432c808300320f9a002c84d006630dc0028631117e00cc1ec84ce806700cc236884d118a19da002c677000a0454237847108ee0f14035812304d9045608a8829100e312c45d406b9052201c002806b254e312c7204115800a14bc2988c490246119c08a8131006601ac24f8de7250e10446614131851604c41e2c28b00d60fbc67540058a6614bc2988473078a119c232800508910f16299853110521d8c40387ff078a0f1c29f866c84db0a2c03588ab04da22d2224c00d0a86278c1e34427879a1122208c06b0a5e14c4296849d29a24b24610428b8fa6136403584290f86160421386f308220a2c3c7442789b20edc21344d988da)) (q (ReplayFast.packedGroup 6 0xf64b1483510aba0e4c1a942e182c2011c0a58e35038a0b0c056416187fa1c340e180470d060582169cc4d06510b4614981c3052908a65c8835b170104fe114813e8597155c169419f88ba067a084c44d0211092e2a7824a84db196c136422b803a1e7a01fc03f0455007e00f82ca80b300a402c429f830611ea147c2e11285092e2ad88e2848314249f241959146010c186414d811e0b5208ec57d0af249a2073c5db032900060008057811e0f72000c08f1462028c000828f06a500060078001011e015c0fd810501ce0f9c61b923080af28c400883d90146024c08e825d00ad047612591f280af015c073924124a244f4182910280af092c8cd4001801e047402b811d011e28c405180010ae6003c0a6825d06a60044082829f1aea090442d8865057a1eb464f9124853f4894168904e848318349e18d74829b023c000814d051e10120a6ca3101460d4a08ec08f14620004007811d07da028c12e8353002204140a6803f08361c942c88d78829b1f6420490e70e0a40da08ec08f000200443554001811e04740a6840907b228c40518573001e090412e83b300ae36d40828c6110b621943d787ad0462397c0008ff32aaa3f92120c3d9146230f42e78361051905361ec808f023a15cc008814d23aa163c8ac91e703571c946f884350355053651880a3012600442b9800f04ba0ecc082814d200a4634867917b07d2397a0a6c14d247a43bc382903c829b163c0a6830522721aa47fa414da1f61aa47f3411d801e04741ec808f14620044051923723ba44c412e83b3230a43cc082805f053e411401d8342823b0f64020811d0146023c065411d811e003c5188093023a475c896923504ba16d402b824121e1047651880930b9e15cc007860b029a09741498105023a397c0ea87a321d645d415e912a823b3fc481d8fe3023a3ff20a6c60b1c4a01048e781d5083e0a340a691d886c30d84944840903aa47421b0c40922a50abe246828c85031a34a354107890a041a0fbc61504c5010e021804b07c5068633f8ddc830f020ca4d8494828311bc5ed86d4827f0fec64b413b8c861a9209cc71b2c2d04b6140844a825305cc80240e1811e04b409c849f001204a407083d9056a0a4484c920903aa47fa09cc12d01c204e4047813b001e3524a098141190104ee070829a827304a4070812d08de023c310855d00120ad484c920d24121e0c01d83610a8e4ef2094c045030604b41ec81390276079c0708129011e003c04381fb030e296c6298519092e42b46fc84408277110c57f84468273038431083d9178652740478a071bc200b2094c12d07760f6404780450306127c09c812917ce165c71785fd028a54a46fc9301055d04a60c1804507b204b41dd849f0272527404781410252389472382ae8273110427281291c8904b643e83d9008a4e8415a8621127205e208ec5b5048102a609f8dfe805b00b47ff80a9230e046c237918b20fe15cca878057005a3ffc0b983d08153015c0078057005a3ffc054918909122b72054d18b1e2600b47ff8173015241fc2b98403231e101c2c2813b1eb245747bf807d2ade068409c40a9805a3ffc8a2811d025a02a208ed145023a100c8c794f9080d047602b846f001e02a683f918b005a3ffc6348f1280af462c203802d1ffe07dc864907f04c600ec1ec917701524514420811d0f461d6c97284c300ad02a605484070806463c2c281f7005a3ffc83f803b2192462ca3c868d182107de054918b0806463c2038585005a3ffc83f803b0ae607dc789840b02e6457442087ab0ee6335c03f81391eb211820fbc02d1ffe00ec8c5840707b209740fb9153081f1a64a35440ba0fe02a48c58403231e101c2c2802d1ffe3c4c0b98017228a3a3c096c477230d005e31d80170cd102a6054802d1ffe3c4c0b99187023611bc8c5907f0ae6543a054c02d1ffe101c8c3811b08de462c04783d9003202a483f825d0ae605d48a940a98806463c203918722ee12bc0168fff023612648c4846f231616148648e3f0ed61ed431d88090eb60b9c3b1885b08d2119c2a184d309aa34348bf868d1bf202a409685531b2200749b44407805a362a201c02d1ffe41fc2be8dff0876461a156c173091e0ab2016d18b080e00b43468693231e070624f83c509c500b6203840b2ae646242e7840320fe462c2b98dcb254e463c8c381c10c5a55440168f1307b207da0e0c7a90f4a216442e92a90b5a16ac36586c90381102e203840320fe462c2b9840b231e1a4c207914529ea220443d87ad10ba55446868f1307b245da207d18b0816463c349918d080e100c83f8573081e126c8c391890c5a39d443d885d1a1a45dc20883d91e2510468c5840b231e1a4c201918d080e103c24d9189230e18b473a88810f5a554483f440f899a101a205d2a7080f4b9c201c40322d611cc8c344038806463c23a9186880711bc0258bda8383162c2c681c087ff18043bd43f5801e0f821f6c0a5002210121f3c0e720b50f460078f1285f7009c5e2426d8e9619d203ec03b1a6a01f2037c42300dd057e17d815e824f049c1368b28878f01b4937418f831e2cbc2878b14844308845ce43c5804e05221decc79065d0ece02480cb00223522161c2c324ae11d49314393a93a181a178c6cd240d018e9348fc1006e499c31088410c1a1e9c3e7840f0c220e4c031810d05e2) (q (ReplayFast.packedGroup 6 0x516231895e80c3012c0a28c3d0b3e01c403088c7044e38d467d939d05aa20020c2c59f00e2012c08681c10296127c46381c3037606140678cfb215a2c4a0a5c1491112052c1c683e103a62c7c1b9832883a7167c71a932319f507060e080ce813b498c04e90b4821b282408681c1a54e1a92086c1c104a100e63d2885d1a1a0f648e84037808600dc87c92a721fa1a4c87a847521ea18b406f90fb21f2231c87b802d1cea1834494403780720434859862d08ea037c85c80370d264a9c0e98591005a511c2d388c710c242d442c8e74821b00dc01c8693254e037c0e9802d118e0b0c086860d072a4b641df8fbe821b1644172409d85860e5201cc0df006e4a9c85d9269005a1884031860d038608d4572403781be49949539267216e00e41448fbd276a1ea442c8037235e07cc463925e806f42dc93392651f7a00dc9da87a910b2496423a862d013a043424d842b0ca102764928e75235e497c24d810c807300b485b8295226e0b446e2823524ce15f4128800f1e96014c01893310a821e8c04e87af248a08f43af82e701b200e211ac26105c2098a092c75b285d03de07b8a2481873d340618f3481e7517c1c34097812a025a033c0951446363a021c0f9005a0ae4033922300863e8c07992230ada0ada079cae5005a428414e82352c961e9c3d2838f0f9e217416393c30b5216b407990e10b121a347a082451a0a24d48e1404380ce0a74911802d01be489470f804315ca4284092825d21c21644630885b10ca1ebc3d685b6824b049414491f72142019c13b9223005a037c70f92250ada0a747a080312662545c3d2885d0b520e3c2a2822907a5049601680df1c3e2b940218311244a0af41494043805a488c8e1806701be387c572829d2142010c81888cf0f4e1e943e7885d058a56144ee85ac8087010c85092232386019c1ed87430f461ee413c824304c2092412a8251024a1a640678ca726460dac5658148848700b412185cd12210af630a8289224a4284911856d005a438413182bd0f46397c00081c32061019e033802d0486270a033c02d01be387c16583db096a0ba412e952b158638b40338295052602cc1b382f397022a545e283771779019e1ed806705e647dc1b88d49074a2a6c53242e9805a037c70f922305d24382179cc0305123eda174d225214215b49e188650f5a1d0a165c2cb005909e614e8279014a4494447921885c30c4400042cb95ca0ae606f8e1e856f037c91242a199da4f8499c426584ca108c21091f084cb3e6420f8f9484b3034c15f8d2484a31a9429d424f87660a6a125ca8913ae0c4c542420d89e63d9a103c1150f920ba20fcc211040e25b20ebc0df052506d62ae931100f505362f8873f0c3104863b3812c815b02b45d18121086e2b72090c997143225cc0a6836706ae2e9422e8121153a0dd455686af048104865d28a1906ae04840da837517bd06d65d2874506ae24aa090c45d0e8a1a342868deb1086211442787e10f2221b49648b7902fa1abc50587e706ee382498f935111fa2dac09a813329ea06d443c80d10241068610982b883270c8c1ea4187817206820aac24926e505360b185c112d5025e2ed80970761050e95587ba80430084132916c825b157403d401b81f22b92009c0130036093c6ee410d8086055206fc0250021018e85d80630059035e8fa859a804b090c04180250b02035c04784592846060c0ec819309fe0cfc1f08499018e103406f826912ca075c3de814d04a204340c389aa804b023c19f80d7011e020c121942303b20094134858312ca116412884ff018e22e40fc410d8106160c615859c804b090c01284fe81af023c1f0808f025a10640868259010622c415b814318560a841e08ae313ce2b04574812701ae2b6a086c08f028604b4012810c825b023c22c812d0dea060c0a18193081a0f82096c0830e261a6c34e812c83fb05ccaf541cf82fa048a0c7c2050172039a0c6cd0b1679049e0dc8027024e142457141278372049c276814d031a063c1b9818b8432062c1798003039d063e716818d831a2ccc4fe8b2f1646132c96480cf064a247a0c6c98313462c1c59192c90cfa2bbcad58109161d05360dc818f024e05344738b2f13fa132c59180cf1ade111438b82cb0d750536093818f037213b4284818b136e023c0418b2b13ee0634470818b160207f4106814d092a2c242f793cb14de2d4a0fec357106906e61e78ae309da142c6e48a730d6e06e42458e0a8373274c00886b7098229d469384e71d5e1ca46468b64835f1cec2409458834314549fa835f0f15037e047826907c60f840868049017e037ca6181a11bc9037e038859f01be4b241eb40df844e023c06f824b07c20f8c03883cd009206bc95b8a97014a172ca4c87bd067615a42c283bb03f906be04783e104d252120b0c41901b20cba023c693074d000e023800f00060f82023c1c3037207140239483030606bc0b0838b156905860238a3704c5000e02381c303060304001404782c2011c0e18906808f05840e18183008e34c4653404780ba058407c81c50372011c21e8b9b029638d4170802712de0c1400892a707b64c8c55c80bc860b070c0c181af03720d5406e840085c32e6c0e1818305c20d5420c42e181f20b8452682e102c2011c0e181b9087a03e40aa81c5035e2464182855d01d20c3625483e0860b) (ReplayFast.packedGroup 6 0x1fec3dc817311ba335c03f800b009e014410281cf04e9016e02d822700e200840dc808a80e306e4113805b00920504007811702ea037c8009081232e3c542bc81dd02e6451c4e688f92195016e007822701be06e403882cb03860f1c00d860d05b6016c85f82ad20ad0b2e0388227095608b456e40718372003c14483e3044e003c06f81c307de0f1c23782cb00e20b6c00d40718ae6037c99887a30f721ebc038924f2276415c0ee888f269620f48d9829d0662189c88042cba17e01c6306801a80b706e49384047808e01c200cc01900b507e602381f8849f011c12742c3808e138215ec0471c750aee0238c148243011c09041b5808e06d2056c04701590ae602383b2856f011c1f6403d803200f214bc0471261067600c819c8523006455a428b80320a2a147c0471bc10a0e00c83f884f3011c14841fb808e07ea0e5c0190395058e0238162820b011c0824261808e263212ac047073d094600c828e848b011c1a44243808e263a11fc0470b7508f602384fa846b011c62e4227808e365a10ec0191205085e02389628403006414141fd808e157a0f9c047132104de023813683b3011c5b841d7808e24420e9c0190ad5070e023875e8383006460e41bb8032304a0c8c0471385060e0238b6282eb011ca91415f808e26220a3c04712b504b6023898a823b00645e74117808e3892088c04728f5043600c838881f7006435940ed80322522065c04701950376023821c81b7011c4cb40d9808e264a063c0471341031602389948187011c4cd40bf808e2572055c04712e1028e0238984813b011c4ce408f808e25a2041c0470259018e131877717da0dea00cc019008f023c041804701b6106403183e28107023c1348047808e020c572845715c501c65728ae912e229b40c78ad680b71d4402d401180223c02031d2a70b0a018a008cf3500223cc406f841b1e79004600880df1e79004679a841f08463ce4772951b1e7e3cd400880df1e7a106c798860b083e102479c8f33014a0a8c15d800912fa126c23c406f81be085a012c1570ce601a431982f6802301bc07091fb2412009420d801080df02fc0378263013901be79d809d0156523c051909d0af200c411887a70f9e01bc02485cf01f24824012818322c609a415a830b01f60b2490182c7071e01c42cf829d04b633ec1818af1185d02762e780f9013902ae90484231f3d01be904841b23f500460089214804b031400480c3015601bc01292150092482420f92131882485c908889721390316055806f2412009490a841f2426126c6c040c3815601bc07080492412009490a841f2426310479d817302ee00248de84c90936071420c83f7028e0172037c0ab241201bc05fc0df242902ae01291fb2412106c90a406b80a2045c3ac403581be0a5a00bc0171ed623147dc401780d63d8400b8fc11ed637fc2298fb8802f037c7b5806b1ec20a6c00b846f1f72046c01a40179f4616140358f61002e3e2408c803508ee3ee2035cfa3254e3f0403280df1f7e15d47b5822f0f5221642528fb8806b00d40558ee701be3efc4da8aa30f4a217403540ab82e60d92035cfbd1f46037c1ec8fad00d6367a054c5ed25fd02160698085038e1f2c1758aec80a70194574404d8afa02a2025c37503ad011e047804b1e0a023c012804b1e9a15e47a3804d1e9e011c70e8ef6808f023c0258f47009a014c0128037008d014e7a7847f18890136047804b1e8e00947a6857901b6031c46280430b0a4a9ca8d8ef71e923d4408d81b902ea018c79340478186011a025c08f07c6036c047804d0096014c2c2826900c7023c19f95b3017e03141f0826304aa018c2cf889302be10fc12d4053809a012c029808f0106113c1ff8a2080a700b40298025288d014e026802d004a03b402580d9209e05ccab7857324c9012e1db80db018e4a9c01b8065089e04340ec804b03222e52026c3b701b6020c572804d005a049c02980dd00ca02aa06ec02501da0364827926102e6546c08e956e81b3009407695eb02e6518a029c0db009a023c19f931301062b9402985db0156359409380dd022208040418ae5018e02cc4e9834113da27dc2918c4713d621fc42240ab811e4c4c1db80db018e4a9c01b81130156012a026c0db017e0314026805501b23f5c1db808315ca4a9c01b8065022607640dd40d9876e020c5728fd7254e019406c811303772b4c016405582e6279a029c0252171013601280ed009a014c97592df0af24992029c02501da015402981fd038101361db808f004a03b40dd8b5525d601346568fe50eca4a9c03290d521fa43e434984a2838348f4a4290fa837704742bc92a7209d06161bd8a8700110586842919f0297466c1519004828b3bd483c412982523c62089c043006e043606f870309360f12025c0df241648240708f35213200b4018856d1bea4cc402583d2813b0ad45724065813a010c01b80df021a4a9c03282f12419043690592a700c9027602180372ae61b1c264829a80d701ac01640479e9e3d2c7a3862d008d019636982e280971e942a2885d18c100de021804b006d018e032807107c101863d185b517d5012e95380610e120184346804b01be28240a5849f02c204141f0806307821a4c089926480c304341f0804b021a037c0e0814b093e231c0c2823f00c20584310802d013a05141cd88190c7d)))) (q (q (ReplayFast.packedGroup 6 0x9c507802b00160d2c087811706d255b4b03402b804e045c014800b01be00ac0f1836905be0bfcb03402b8d720ef2014c00b01be009c0ba811714be00a4015803f1a920a4ca2f95fd050e0f0c2ac832704ae324201fc029004e05d400580df259200fa015c029004e045c52f81750016037c3a7802b063a00fe0fd8d49052610b4131402b81be37646a48293027203ca014d2c9004e045c52f802905a60c9432c865301ca280a014d2c9004e002c06f933d03ca00a40fd82b903ed00a6653832a801703e4015801503ae00a401f830d002a00fc015800b0052051c09680c1190238d4260815e807f002c0df80290392030406482890006037c54b81b1007e016c2ff82b307de42b202dc00b037e0a2454b81b304ba0ee4124829107c238d41eb403f80f60f6c0e685c705160a12014c03f0016009c06080c9051200ac00a81b30392000c06f802903fe09842a98a970aca06d42c2825e807f002c06082890056005401381b3039206440678a970362194404080ea80570dcc005402986e603240768328802b00b4006c0f90479002e06f8621001a00ac1138289022e05d406f800b03860aec0248093002a00fc13180590052452480290851e3207740b0951b028100a60ba81170512089c015800d03860aec0498015007e098c02c80df00b600a403090831dfa41f483989c7210e546c209908080c307c472f402983860a2403180290576024c3d187b907620cc42da81c3007600b41f084b506f61b1c1e9860b00d9016e0e1805b1ff900fe0e180df062200040f4802c802b037c14e8023002a00fc7e78eef1fd6400c0309550807f00fc031d07d00b71024016403f83e200ec11887a30f72360c014d1090812442a00ad10d200a42148c281f1007654f2005c00d0056089c08b80df002a008c023829d05122a5c0598289044e003401f80b1005236ec83c91071e223fec8b782310b6a1e8c3dc82730016026c04c92df067a05c40b581b1025d01664e58626802b003411380df002a011e8b89005091a065a00ac015001a0d5c2ed8a95013a06bc5de4015808e003401580b3002a098c11b8bc5018e116c5e28b471532031c06985f10552081407f4047801a00ac00a8263164e00ac0068227002a0dd406f82e7064204ac0238059007e0b62023c6f7017900fe20d802c802b037c188805700020514842400d802a0dd407c8117005600340c883e3004709741be4015802a010400683e2802b00340158289002a0d9c01180cb013e00fc1588030807f032c06e839902ce0ca4052811701be097407c8b27152e30c42948082804700541b380cb014a0034015828901be0c4406e839902d20bf4180819b214600041314015819600ac00a837b07360c740b48398802b00ac44a80cb014a028404f800d051205d406f83110046000401f806327922a5c00a872309d61494041403f862200040068227007e00ac44a809f06ae02cc06f822504621e9c3e7837b071e0e6c18e839905ba0544274804700b601c40b1806a80e3023c15f8a8080d701ac06c80e7018d01ae15f8b3901ce2d1a023c225007e02cc1649517070a034c54a804702c601aa023c4ed008d01ae091817d1701016e00a805b0e521c8c320405b81be161c5014047895608b45d240238196037c00680a508be09e4138400d8056089c144811702ea0d5c05980df0622070c15d804901f2011c1cd839d06ea0d9c18e8323073205a4038800d0046016c13180010396511c0d882f280b754ac12d83070a9e0a0c42a400d86460c7415d80930386045c05980df053a2a5c00a80bb0bd608dc12e805b00d60fbc006879280e3070c113828901be01c414e83e700da088c89e9251111e4cbca6f407181f2070c11380df06220f9c036822300023d5c0b9824280d711bc06f806b00e215cc72f87a30f7201f44478f45055a077492a9607235101f606f8f0b055a077489f9607222501c67839071216205cc44787c10ee611ac85c406b88de0c4403592af00e2102403e827320dd01f6204856d0c1a1f043dd87b9102221743e68867058a0b1c2ee81f911321fd440d807d01aa580421c407d83f22a941f8817f030d01c6781906d02e609cc3e0877308d642aa035c56d0c1a0c4401d8e5f1ab61e8c3d381f90f721f3c163806b1b063c2415681dd2266581c888406b8ada397c3d1803b0c1a0eb420485b307a6226439e87f10fea1f6c40d806b1b424fb46058bcd03be52ba035c03b043e093403580f10872302ca578bcc80b7070c06f83e700b615b4038807d1fe210247f9407d8b6a09cc3dc87a3045d01c67ea84091fad016e77c8fd9208a3fd49d89550808f045c01582bb006219ac00a82890e52011caa380ba808f012461883ef0d3d00c607c8190805700ac07c804f008e0142006d609288e518c018817301c601f43d5800d0f0e4b4c5029468808f0d9c023405181fa075cb2888ee809f03e41ba81d6805702bc027805b001e089c144811702ea0aec0248c41013e0fd403880511dde00ac7ee900300622df2028c0df00a200b407c8ae503e205cc0b088f90c164332038c253290a2a5c4648ae5092600b2028cf1b05463c5a027c00f1dfa089c7e7802f051241a402d80b32106013c0248c41210e05cc26d89c72a724184839932120f5013e77e9079091a41e406f9085210615b42da8d2109da0d5c1d488030eea) (ReplayFast.packedGroup 6 0x3e401792a7233e126c016919108ea2e9422b8ba2805f011c026803b210a466c8028f19005e21043d587870ee6014c8cf8cd700fe345c24491972a3603d2029c14b21090136094803ba00a466c02383d922f6163c01d9159009a421201dd0052336011c1ec917b14124214867803b00ae014c42095750976234a02bc04707b240148cd917b0d02421401d858f005a0a0407c828e80a74014842803b1412433c8cd804707b245ec8a488412aea3a3c09287a2809b00ec2074045a2e2421462284732321010e1bc8018807b0abc000403986da053a00bc0090079000600b8011229e037c20291c901be03e402191cb211a108c7c682b70c1a00041a2849703b20f2c6fc8d6f17aa2e9200bc01100ae005c01c868d001e014c02280a501f20f64640862b051d011602280df009a3104132405381be0ebc20f840923b2546c3d8404d8846014a01cc05700720134305860f22ad013600880f9008a0f6420f81110d4a310495391d323de0754146403981be107c27b909301f2546c3528110802f4794848804d002e0f648e8858f2a924a9c3844017a3ae005c848828d23ca15b401c8e5e802f105c00b87092a362142026d1e50ada4244022804d23d231048f1805b051a017c72f805d007300e48f2405d851a424434684890b0a34648d0805d0456038202fc1990386068a02ec1a508fa478202dc04d254e47a2026d1e50ada424432186930d4a01348f186cd090e55c2026c64323c211d4026828d093601940898c1e80af004406f804500ae035c620812723e1015e00880df23ce47cc02d91dd212e0f6404391d50b1e01748ac80f92512217c0ea8f99051a015c0e98a370c5605e202ec01101be0f648ea91f300b6477484b804521b20174953828d0076017c21983c91996203202fd097051a00ec8ea90d900be0eac10f8bdb093208048f688d10ed6046c049875c80bb037c8f9857323ea343442d875b0ed647b202dc0df23e6479c02d90970ae64564a4c91d50b1e06aa02dc0df006e4562008cf2700b63c8c06f8f2d083e102427e8f2b1e4a546c0e181d91e5e3ca40cc81c9051a004436787d71dfd016e02d80df1e59016e20d8f2680b30024352403d81be0c5a019c05909da031401e8a89040a00cc02e8b910bde115406a8b8f0e8a34ec1538af680b300f454480c5017200cc02e80df1722115406a8b8f0e8a142c93082a103420f9430684d0807b00cc06f80c500ba2e4422a8027172a00f45c785db0a12498201eccd3171200cc219805d0a3200f2019c05d1722031422d8b87193201745c880c5171e09540198b3b032217c42f986c5172a0ed400c403380662a24074860504aa2e3c02e8b912812009c5ba8b950d5e0164059806106ae041a02cc027172a285402e8255171e2e446a78509108a204c6778058806701745c8803300ba2e440628b95031e016a02ecb8f142a326410d84c71711016e5738b74807b03145c68b91170e080c40a8843110e2e3a019cb8f0e8a031400c835706de24ac5ba40218a1a4ce4422886d0f22210c3f0884f08ba1cec1c088af1c1205f463e86af0fce02d436b862f02a600ac08580d100cd007600480ee8033002406f8cc68013002406f80830e96006438081c103c100661ba808b0012020c06f801d0dc60064003829b00c6008200cc659003a03ec371801901be022c01980090106196c131824900fa026200ec01901be002432c865b0e961c04044801d04d2098c29c8f59027e0a5200ec03d0012037c3a58701003a196c02d83250db2017202dc65b0d42017201ec0090032037c3a587010cb2067401e826900b502260458033003200240418021000e022401e826881330084044c2bd028d006632d94f9004e196c0a48009069e020a004c6530cb20064004407d9eb20a6a004c07d0de61bdc041865b004e052400482b517b101f63298659013207d408e80830cb6078403e84c7177a2e6457180c3032602245c78d95021101f632c8653013204740fa81b1019a1bdc2768083017e22cc45b82431442287c4ff933902b6279c03e8aa91429026637b86e1078602643a583a081331b843a586f70132196404d40998dc21d2c1c3867d0106009c13784b919b1022e32d83c48107020c32d80810ca61964013874b151a2e24045835706b22de404d80df0e0213b404c409b8e5e0e1c253827f037502665d188fd11f6036c08e80cd03ea06c459e8ba502b635ca045c65b01022e240138a8d174600cc5d2823517ed020e32d8ba30cb602045c48027151a1ae45bc83590d6e2e8406d84f51c424a345d2408181f202b203ec027098e275c50985072a7d01ee57e80c28033037c00c407181be0c3a001c003044d01b606f8b4e80d7037c4d7406380920502030c457048101561c282ed05de081a029ca41180900de477800781f207f40578061000e0c7c0284007801e0f841db80df01f2001c3de937315ca018c4b987532c12125402a9463006e31644bd82d700a5018e192806181f2075c1fa8753261a079ca298e2314cd016ea2986a7195209ec0dd4059910a0f942ed842e807f08a417d95e080570e1406980a6805300a435c80f90016037c01382c3057205d408b8371141e0a4c015826300b20d4472381ef007e0c1c3758427024100fe1318a0f25925742015c0df0052002c0878a0f01f200ac01f956d064900fe07c80df0052)) (q (ReplayFast.packedGroup 6 0x1f6c98c856d26862bb42da82370b22000c0448a6c80071a341b9890f086e1c4418889e70006009456a40098002141c40f80cf0012006c0428009000200442f980230002141c1048011001a595c4228791033211bc06380d9026e282a011c00100460cc40008507103e002400885f104120034b2b884910e24a7c42193190e8a0afc9a1819f15da4f9c0ae8d770b2215b40a1401b853a00041048011001a595c0cc8033006205ec19983570032085c48b891302b6158a004c0010412004400685072cae213c3fb80df001200a401982f525de1fe4466801b0089002600480298002141c0cc846f0022037c0a4802f0a5200a40c68b470bb6415a017c81f010a033a014c029033211bc0a480010412004400685072cae211440987910a5202e40178a2515d606a40be8b84805f037c05c85db0862123482b40298002008e26380be80130c4440f80cf0002141c00880330052008c00c874b00120d5c3518e210cfe07ca014c0110002028c3e88e2101162d1a011c03300020824008800d0a0e595c42787f7033211bc0118e21098e07aa011c199029200cc18880c7026e07cc70181850046014200dc00f06b20362008c00d00020044019801b06ea00bc024401b800200a40088033086e006a017c05306ce0dcc02b941d00b5001e21b80068053033c265804e801f0dbc007402380ce2d12008c04f00be000400884c700f9004600e80cf071e000406f8e35002209b465392c9009207b40f2816500ba0bd402d82910a3207441ab87488023000402384f1005a0074067838f0002037c00380312b46017400892f4803b132c000401186ae00fc007c0670525000e2d588d511b22e0a000c0010622000c0078ac31781003e001800f152601340618e85031e2d045758b7e8007019406f800300ca00cc0618211009a1d1c00883970fea0004188800d01be008c1bc8a931aaa13b400e892c8047008c000401180020d5c0088023803224b2008c06501be000e01d8002801f1244000c0010166004406180b900e22a4a000c0230022000401d8375001e037c14d82b907c50006549800115c6004418e8b6d0646033c50f804d001a030c06f8003005e2bac5bf817d031e2f043a78375006a2e640aa829b057209f40148bee806b055c1c186710e7e082c06f85ef01aa071c0de83352415008e0008ae30022287c18e8b6d02ae0e0c19180cf0ce2013439f80c30416003c006890501be08641b98d71004e0a4c38d8bc100760e8c5a08aeb0cd649f45bf86af00462e643b385ef01aa3d349238073022a01e403b83eb0302345485c402381be03a414d80c9021a2fba008cae3009a0034061803300ca1d1c466801100462d0401a84a103b6077c06a8b9926e62a5c5738091046e09ac5bf8b6d05f200ec0138cd8806b0044061803b0172009c54940238022030c0268033119a1fd43bf800d1c6e040c13580b3006a030c01d80b906f22a4a008c0650081003e000804d001a030c03a800f006601943a38d0102022e6406984511681003e000804d01be003c1918015005e008c41d857b07b2069a000c0010022287c0468087009a024c0618e2d15d62b0c5498b7f031e2f02046c09315c602340198975297a052404ac1e70611024e0008ae3012a00cc04c81930126388c41240998132013406780950066030c5a085f1005e287c57687c70fb652c45b68e2d032a191204cc001291a2b8a04aca1f071e02340434011851a00440b98a1e811b287c00080c3009a23343fa881b011a02640f081730d4a2e8c146849f07c5024e352809900020f7c50f81e102e62e8c24f828c811b24e402680c307820f34049408780662fbc04383290119021e02680c317f633440438b98811b033c2618bef0186013401988cd0fda4c640328ae3011a05bc04a8b6d0722530c5d88b40812b030c03c804d00ca003401988cd0fe621c43fa881b0efe1fc43ed87ed0e8e0dfc1058905296235ac04d85f101a6053462a8e370206009408a85a30b6a025408f8220813708dc02680c316823d0c9b98093984a2e62046c03315c6013403280c3041602644968d9501364a7c3bf87f310ea4fbc1ab808d00322f04ad086ad1681023633f8d1b00660134061808d0d4e01645e0809304722dfc549829f24f1026e0198ae30132365403280c30416003441f9349168202445cc409980020042049c0c30066019448d408b86ae0062042c375003101fe03f800280ab176c020403d8be2034c15f838500aa0212000c08b007a01d41968000811701d400080df07e6425a01ec075000200f462280750002022c06f83b7041a08cc21281d92125022e01e80750002037c6229096807b01d401e800108e611bc1db80df23da0d3403a8001029207142148f9281130c8c133407b805a009c03d4087878212da022c0450091020e2ed8002807f03e401f407f81f20d8a03ec0f9174901ee07c823e80cf03e414b406581f201ea031c0f90485017e07c823a80bb03e44cf405b81f22a5202bc0f91701014e07c809c809f03e4510404d81f22ef2024c0f91789011e07c8bb68083037c001400b80820414020804f06ea011c0058058808f003c197870713cd0106023804900820f8a023c0df004e0b0a022c2c1018d00ee07c8bc10bb62ef2017c0f92c36030a001c02f008a4a9c01d800301ad00ee7c2803b232e1084016403b808a) (q (ReplayFast.packedGroup 6 0x1e4b98006801b000c0068001006600c400780c705ea023c0048006801f00cc001800d0002037c013800f011e03641ac824525e9002e001800d00020e3c19982f500a200c40338311168a07ca004c0030016002406c400b81be00e2004c003000225cc01982150086031c008835b0d5e0182003c0cf00060004002c4cb017d000e004802700020044006800b0066001c0188003019e001400b801301a617c410987450be610ac30b8a4b046e056418894c326a9005e2858a8080271d142f880d3033e12843bf869910ea0572002c011000e000400180cf0996001405c8c5f13fd0016003800b006200cc008800d000230fc7108213000a2a02001c0090006002c01980110002037c00c804304da0d5c0d68e208013001c00580330002004400496590be62d1a004c009002600440058033119a1fcc43887f50efe001c018800d000230fc3a282cf033d004e003800b006200cc0068001103a2d1a004c007001600041098011001a0c44004870f0be20c645a380130bb604ec29e40138a120002004c00b000200244eb824b09824b2454740098012001c0058031006600041098011001a4fbc3fa877f0026062441f81771449004e003800b00620004109801300210026003800b0062000410980110012004e3628b468013001c00580310002084c008800d000a142403d4003800e002c01880010426000c0088b3d0be200243628ba88013000c60d800b0066000c00880010032010c1ab8a8d00123882005c00b0002004c1ba8a25002e03dc2658193019d004e00580010026289400b843728e9005e0058ae88027005c008800101be206410c829304d64d0c00987c8802f002c0038001168e021406784cb13fd002e00880df001600dc041400b800e00040088745001a002c0678973086e0d5c1b3801711d223b44ff8a81167214340be801b0266135a00bc00b019e0c8c4b98011002e0afc2f887c90a922bb200bc0110002004e42580132671002e363800701be0074031807e800f001c00584ed002638b41b98027031603aa009c4ed036e06b435b806c801700440068033058200b2004c50b0001001e06f80010022001c0198e2106ae0024005814f0ee1001e0038e23001223ba005c009000200440058ac3006638841ab801911dd002e004800b0002004499c884f0fee0c44466806f006500260038011001a00044468033058230fc1889584800f000c06f800716d600245b98027002602141ba874f15864cf419581e7003e01ac1a38249002d007e32f86571405004e003800100224ce442787f700122dcc0138a8501be00cc1608e21190a0d5c0a78b668013001c5088009142251d400040098022001c56a8009150a25d401982c10025002600080112672001c56a88f511e621143c882132cb200cc575843716ce0d5c50581330035001e0008011001a001c01982c11c4230fc18983150012004e02a801080130d5c06780191449001e003800915d202141958ac28013001c4e08a6d000e2bac0008011053a000c0068ad726722114436879110861f8410987450d5e31f44578a0b0fce38241ae931f26a202dc08c8d8f059a1f043df878710b204f4265864c800f00040089339108a21b43c888470fb6210c10980030012001c00980cf297a0204191809480374ce442287910426008409a8a0a8027091c00080df0ce2132c45b801304320dcc7168d7105260c44083866b05565304064810d1435004e008800d00061a3460d8aeb1b4a092414e800101be369c0098c6f06ea1d3c025827b043a005e127827c80271f843a28c7d0d5e3824457813106ba1f9c2eb93510c5e02a2003c00100224ce44218003000e033c0098080800f0e0c0038000802719243a980128013000c11b864900121d4c040801386460942004c2370706000400893391086033c003c67109964dcc5758003000200443a280df1426286450b85ef026201a451286b106ea0d1caf48a1c800720ec00480430026031c00380010022003400b8033042a595c422886d00060d5c1b68aa701b1000e00180130146002402180c7000e0004008800d002e00cc10a9657108a21b406f829304ee03641ad8aa680270024021800700020044006801700660854b2b884f0fee000c71088cd00262d1c1ad8b3913fe0c4c5608b3701be0d5c33f8311003e346c148829a8027001c0008011001a005c01982152cae213c3fb88cd062238841ab82c10012010c06f80132b0a0a4c13b8b0500f60c4c1ad8b668027001c0008011001a005c01982152cae213c3fb88cd1c420d5c004804301be1dc4188878d04ee3194390801f00260a4414c4009800e0004008800d002e00cc10a9657109e1fdc0018009011e2a0446683110496561453640178002002400b84c713ad005e4b9883a8007000c003c001098a033c276846f002e1372001c0110be20a74004800d0002037c00180330062085461f817b2cae0d5c4219319000a001ca2e82a4800f00cc11b80ab2b86001c70d8c74800f0d5c0008033042a0a7401880110be2006436280c6800b595c42193191096213c2f893cd16a21d1462f825926862bb404b8337067200ac002803d02da1a3c18d87df1a51000e0008b5f002217c40048001010a000c063808f06e602fc003820f0d89000e00885f1070a00043a2800d04264ce415f8259108e210cab193cd00ea) (ReplayFast.packedGroup 2 0x540018001000a060c0018007018e001401880330012023c005800e800f00140008311000601640c1400580020c4456180068003000c000800d000e021400240078006001c000800f06ce00dc21b8005800a033a007c003018e0044000808f04120364357835d00c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35798 : (runProg 6 (evenMask 217) (s35798,get4 s35798 0) p35798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h105 h108 h112 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7091 u88 88),(R u1 Z3 1)⟩,⟨Z758,(R Z4955 u76 76),Z7701,Z758⟩,⟨(R Z1922 u102 102),(R Z5824 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6458,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3849,(R (R Z7211 u82 82) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1059 86),(R (R Z5088 u26 26) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2145,(R Z6019 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z6618 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,(R (R Z4402 u26 26) u90 90),Z7393,Z378⟩,⟨Z1375,(R (R Z5264 u20 20) u112 112),Z1375,Z1375⟩,⟨Z2358,(R Z6148 u105 105),Z2358,Z2358⟩,⟨Z3227,(R Z6753 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z630 15),(R Z4782 u20 20),(R Z7542 u88 88),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5529 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6270 u105 105),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z6955 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7120,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4976 u26 26) u76 76) u90 90),(R Z7750 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1939 38),(R Z5853 u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6524 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3994 u26 26) u90 90),(R (R Z7250 u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1141,(R Z5144 u112 112),Z1141,Z1141⟩,⟨(R (R Z2183 u105 105) u108 108),(R Z6046 u88 88),(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,⟨(R Z3119 u116 116),(R Z6647 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4470,Z7443,(R u1 Z424 1)⟩,⟨Z1429,(R Z5301 u20 20),Z1429,Z1429⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6177 u82 82) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),Z6818,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R (R Z4825 u26 26) u90 90),(R Z7571 u104 104),Z688⟩,⟨(R Z1654 u88 88),(R (R Z5567 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2645 u116 116),Z6316,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3467,Z6993,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7145 u104 104),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z5032 u76 76) u112 112),(R Z7794 u116 116),(R Z940 u20 20)⟩,⟨(R Z2024 u104 104),Z5915,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2961 u105 105),(R Z6559 u116 116),(R Z2961 u105 105),(R Z2961 u105 105)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4134 u26 26) u90 90),(R (R Z7290 u82 82) u116 116),(R u86 Z281 86)⟩,⟨Z1202,(R (R (R Z5208 u20 20) u26 26) u90 90),Z1202,Z1202⟩,⟨(R u44 Z2249 44),(R Z6091 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),(R Z6690 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z492,Z4662,(R Z7490 u88 88),Z492⟩,⟨Z1470,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z6841 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z712,(R Z4890 u112 112),Z7644,Z712⟩,⟨Z1765,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6366 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R Z7021 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,(R (R Z7174 u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5051 u76 76) u112 112),(R Z7828 u104 104),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2095,Z5970,Z2095,Z2095⟩,⟨Z3012,Z6586,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4238 u20 20) u112 112),(R Z7355 u104 104),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R (R (R Z5230 u20 20) u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2331,(R Z6116 u88 88),Z2331,Z2331⟩,⟨Z3209,(R Z6714 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4745 u76 76),(R Z7518 u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5504 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),(R Z6232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z6894 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z741 15),(R Z4918 u76 76),(R (R Z7667 u104 104) u105 105),(R u15 Z741 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5695,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u86 Z2788 86),(R Z6396 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3589,Z7058,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7100 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R (R Z4962 u76 76) u112 112),(R (R Z7715 u104 104) u116 116),(R u15 Z762 15)⟩,⟨(R u38 Z1927 38),(R Z5833 u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2859,(R Z6482 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z179,Z3868,(R (R Z7220 u82 82) u104 104),Z179⟩,⟨(R u86 Z1110 86),(R (R Z5104 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2149 44),Z6024,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3063 127),Z6624,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4410 u26 26) u90 90),(R Z7403 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R (R Z5288 u20 20) u112 112),Z1389,Z1389⟩,⟨(R u38 Z2362 38),(R Z6159 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),Z6785,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4807,(R (R Z7548 u88 88) u104 104),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5535 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6283 u116 116),Z2594,Z2594⟩,⟨Z3420,(R Z6964 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R Z7125 u116 116),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4988 u76 76),(R Z7755 u105 105),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1943 38),(R Z5858 u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2912,Z6538,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),(R Z4034 u112 112),(R Z7256 u82 82),(R u65 Z233 65)⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨(R Z2187 u105 105),Z6064,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6658 u105 105),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4522,Z7451,(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5306 u20 20),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6182 u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3257 127),(R Z6823 u105 105),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4853,Z7610,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5571 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6326 u105 105),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3493,Z6999,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R (R Z7152 u104 104) u105 105),(R u65 Z68 65)⟩,⟨Z950,(R Z5036 u76 76),(R Z7802 u104 104),Z950⟩,⟨Z2029,Z5951,Z2029,Z2029⟩,⟨Z2986,Z6564,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z290 86),Z4158,(R (R Z7313 u88 88) u104 104),(R u86 Z290 86)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5215 u20 20),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u44 Z2258 44),Z6096,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3183,Z6696,Z3183,Z3183⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4694 u112 112),(R Z7499 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1480,Z5457,Z1480,Z1480⟩,⟨(R u49 Z2516 49),(R (R Z6211 u82 82) u105 105),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3274 63),(R Z6865 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z717,(R Z4898 u112 112),(R Z7649 u116 116),Z717⟩,⟨(R Z1788 u36 36),(R Z5604 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6372 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7034 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7188 u82 82) u88 88),(R u65 Z126 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5056 u76 76),(R Z7832 u104 104),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2107,Z5994,Z2107,Z2107⟩,⟨(R Z3016 u90 90),(R Z6592 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4313 u26 26) u90 90),Z7361,(R u79 Z346 79)⟩,⟨Z1343,(R (R (R Z5234 u20 20) u26 26) u90 90),Z1343,Z1343⟩,⟨Z2345,Z6130,Z2345,Z2345⟩,⟨Z3214,Z6727,Z3214,Z3214⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4754 u26 26) u90 90),(R Z7523 u88 88),(R Z562 u76 76)⟩,⟨Z1529,(R (R Z5510 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2540 113),Z6242,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z6907 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4924 u20 20) u76 76),(R Z7672 u104 104),(R u79 Z745 79)⟩,⟨(R u38 Z1874 38),Z5735,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2800 u102 102),Z6414,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3602,Z7067,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7111 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R Z7720 u105 105) u116 116),(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),Z5841,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2877,Z6494,Z2877,Z2877⟩⟩,⟨⟨(R Z188 u76 76),Z3878,(R (R Z7231 u82 82) u104 104),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5110 u26 26) u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2153,Z6030,Z2153,Z2153⟩,⟨Z3082,(R (R Z6631 u104 104) u105 105),Z3082,Z3082⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4416 u26 26) u90 90),Z7415,(R (R Z404 u88 88) u104 104)⟩,⟨Z1394,(R Z5292 u20 20),Z1394,Z1394⟩,⟨(R u38 Z2366 38),Z6164,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3239 63),(R Z6796 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4813 u26 26) u90 90),(R (R Z7555 u88 88) u105 105),(R u79 Z658 79)⟩,⟨Z1617,(R (R Z5539 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z6975 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7130 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5005 u76 76),(R Z7766 u116 116),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1950 38),(R Z5863 u112 112),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2927 49),(R Z6544 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z244,(R Z4062 u76 76),(R Z7270 u82 82),Z244⟩,⟨(R Z1176 u88 88),(R Z5179 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2236 u105 105) u108 108),Z6070,(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6663 u105 105) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4546,Z7466,Z459⟩,⟨Z1447,(R Z5310 u20 20),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6829,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z703,Z4858,(R Z7617 u104 104),Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5575 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6346,Z2700,Z2700⟩,⟨Z3500,(R Z7009 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7157 u104 104),(R u1 Z90 1)⟩,⟨Z961,(R Z5042 u76 76),(R Z7815 u116 116),Z961⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨(R Z2991 u26 26),Z6570,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),Z4186,Z7321,(R u15 Z305 15)⟩,⟨(R Z1259 u26 26),(R Z5220 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6102 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3196,(R Z6703 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4718 u112 112),(R Z7504 u88 88),Z512⟩,⟨Z1496,Z5463,Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z6870 u105 105),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z721,Z4902,(R Z7653 u104 104),Z721⟩,⟨(R u100 Z1798 100),(R Z5648 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2755,(R (R Z6378 u88 88) u105 105),Z2755,Z2755⟩,⟨Z3553,(R Z7041 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7200 u82 82),(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),(R Z5062 u20 20),Z7851,(R Z1045 u22 22)⟩,⟨(R u44 Z2137 44),(R Z6003 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3025 63),Z6598,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z359,Z4362,(R Z7370 u104 104),Z359⟩,⟨Z1355,(R Z5247 u20 20),Z1355,Z1355⟩,⟨(R u38 Z2350 38),Z6136,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3218,Z6736,Z3218,Z3218⟩⟩,⟨⟨Z576,(R (R (R Z4770 u20 20) u26 26) u90 90),(R Z7529 u88 88),Z576⟩,⟨Z1536,(R (R Z5519 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6252,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,Z6922,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4930 u20 20) u76 76),Z7683,(R u79 Z749 79)⟩,⟨Z1897,Z5742,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6426 u105 105),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,Z7074,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7116,(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4972 u26 26) u76 76) u90 90),(R Z7741 u104 104),(R u79 Z787 79)⟩,⟨(R u38 Z1935 38),(R Z5849 u112 112),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2884,Z6518,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R (R Z7241 u82 82) u104 104),(R u1 Z206 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5114 u26 26) u90 90),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2179,(R Z6035 u82 82),Z2179,Z2179⟩,⟨(R u44 Z3091 44),(R Z6640 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4426,(R Z7427 u104 104),(R u1 Z414 1)⟩,⟨Z1413,(R Z5296 u20 20),Z1413,Z1413⟩,⟨Z2381,(R Z6170 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3249 127),(R Z6804 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z4820 u26 26) u90 90),(R Z7563 u88 88),Z671⟩,⟨Z1631,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1631,Z1631⟩,⟨(R u113 Z2633 113),Z6298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z6980,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7136,(R u1 Z42 1)⟩,⟨Z934,(R Z5010 u76 76),(R Z7778 u104 104),Z934⟩,⟨Z2002,(R Z5870 u112 112),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z6554,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7276 u82 82) u104 104),(R u38 Z262 38)⟩,⟨Z1181,(R Z5187 u112 112),Z1181,Z1181⟩,⟨(R u44 Z2243 44),(R Z6079 u105 105),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3154 127),(R Z6668 u105 105),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4636 u112 112),(R Z7472 u104 104),(R Z480 u26 26)⟩,⟨Z1456,(R (R Z5419 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6835,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,Z4880,(R Z7636 u104 104),Z708⟩,⟨(R Z1736 u36 36),(R (R Z5579 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6354 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R Z7016 u104 104) u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,Z7169,(R u1 Z101 1)⟩,⟨Z967,(R Z5046 u76 76),(R (R (R Z7820 u104 104) u105 105) u116 116),Z967⟩,⟨(R u38 Z2045 38),(R Z5963 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3002,(R Z6576 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4199 u20 20) u26 26) u90 90),Z7341,(R u79 Z328 79)⟩,⟨Z1277,(R (R (R Z5224 u20 20) u26 26) u90 90),Z1277,Z1277⟩,⟨Z2304,Z6108,Z2304,Z2304⟩,⟨Z3201,Z6710,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4734 u20 20) u76 76),(R Z7510 u88 88),(R u15 Z519 15)⟩,⟨Z1503,(R Z5495 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z6227 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z6884 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4910 u76 76),Z7663,(R u15 Z730 15)⟩,⟨(R u100 Z1848 100),(R Z5659 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u38 Z2765 38),(R (R Z6391 u88 88) u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3572,(R Z7051 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3842,(R (R Z7205 u82 82) u88 88),Z152⟩,⟨(R u86 Z1052 86),(R (R Z5069 u20 20) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2141,(R Z6008 u105 105),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6604 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z369,(R (R Z4378 u26 26) u90 90),(R (R Z7380 u104 104) u116 116),Z369⟩,⟨Z1366,(R Z5257 u20 20),Z1366,Z1366⟩,⟨Z2354,(R Z6143 u104 104),Z2354,Z2354⟩,⟨Z3223,Z6746,Z3223,Z3223⟩⟩,⟨⟨Z586,(R Z4778 u20 20),(R Z7535 u88 88),Z586⟩,⟨(R u86 Z1546 86),(R (R Z5525 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z6948 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4934 u20 20) u76 76),Z7693,(R u79 Z753 79)⟩,⟨Z1917,Z5750,Z1917,Z1917⟩,⟨(R u127 Z2840 127),Z6442,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,(R Z7084 u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R (R Z7092 u88 88) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4958 u76 76),(R Z7702 u116 116),(R u15 Z759 15)⟩,⟨Z1923,Z5825,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6460,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z173,Z3854,(R (R (R Z7212 u82 82) u88 88) u116 116),Z173⟩,⟨Z1063,(R Z5098 u112 112),Z1063,Z1063⟩,⟨Z2146,(R Z6020 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6619 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z379,(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7395 u116 116),Z379⟩,⟨Z1376,(R Z5265 u20 20),Z1376,Z1376⟩,⟨(R u38 Z2359 38),Z6154,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3228,(R Z6756 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z634 15),(R Z4783 u20 20),(R (R Z7543 u88 88) u116 116),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5530 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6272 u105 105),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R Z6956 u88 88) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7121 u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4977 u26 26) u76 76) u90 90),(R (R Z7751 u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1940 38),Z5855,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6531,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R Z7253 u82 82),(R u65 Z226 65)⟩,⟨Z1142,(R Z5168 u112 112),Z1142,Z1142⟩,⟨(R (R Z2184 u105 105) u108 108),Z6050,(R (R Z2184 u105 105) u108 108),(R (R Z2184 u105 105) u108 108)⟩,⟨(R Z3120 u108 108),(R Z6648 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4482,Z7445,(R u1 Z426 1)⟩,⟨Z1438,(R Z5302 u20 20),Z1438,Z1438⟩,⟨(R Z2397 u112 112),(R (R Z6178 u82 82) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3254 127),Z6819,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4835,Z7584,Z689⟩,⟨Z1655,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1655,Z1655⟩,⟨Z2658,Z6318,Z2658,Z2658⟩,⟨Z3488,(R Z6994 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7149 u116 116),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R Z5033 u76 76),(R Z7799 u104 104),(R Z941 u20 20)⟩,⟨(R Z2025 u104 104),Z5938,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,(R Z6560 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z284,Z4138,(R Z7292 u82 82),Z284⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5209 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2252 44),(R Z6092 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3166 127),(R Z6691 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z503,(R Z4678 u112 112),(R Z7491 u88 88),Z503⟩,⟨Z1471,(R (R Z5428 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z6860 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,Z4891,(R Z7645 u104 104),Z714⟩,⟨Z1783,(R (R Z5584 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R Z6368 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R (R Z7024 u105 105) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7178 u82 82),(R u65 Z116 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5052 u76 76) u112 112),(R Z7829 u104 104),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2096,Z5978,Z2096,Z2096⟩,⟨(R Z3013 u90 90),Z6588,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4242 u20 20),(R Z7356 u105 105),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5231 u20 20) u26 26) u90 90) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2342 u105 105),Z6118,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3210,Z6719,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4747 u76 76) u112 112),(R (R Z7519 u88 88) u116 116),(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5506,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2536 113),Z6236,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z6898 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z4920 u76 76),(R Z7669 u104 104),(R u79 Z742 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z5702 u112 112),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u86 Z2792 86),(R Z6399 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3591,Z7060,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7107,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4963 u76 76),(R Z7716 u104 104),(R u15 Z763 15)⟩,⟨(R u38 Z1928 38),Z5835,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2871,(R Z6483 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u100 Z180 100),Z3873,(R Z7227 u82 82),(R u100 Z180 100)⟩,⟨(R u86 Z1111 86),(R (R Z5107 u26 26) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2150 44),Z6026,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3068,Z6626,Z3068,Z3068⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4413 u26 26) u90 90),(R (R Z7404 u88 88) u104 104),(R Z401 u104 104)⟩,⟨Z1390,(R Z5289 u20 20),Z1390,Z1390⟩,⟨(R u38 Z2363 38),(R Z6160 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),Z6791,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4809 u112 112),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5536 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6284 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,(R Z6968 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z7126,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4991 u76 76),(R Z7758 u105 105),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1944 38),(R Z5859 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2914 49),Z6540,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4038,(R (R Z7265 u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z1167,(R Z5174 u112 112),Z1167,Z1167⟩,⟨(R Z2188 u108 108),Z6066,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,(R Z6659 u105 105),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),Z4530,Z7453,(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5307 u20 20) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2401,(R Z6186 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z6825,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R Z4855 u112 112),(R (R Z7612 u104 104) u105 105),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5572 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6336,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3495,Z7000,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7154 u104 104),(R u65 Z70 65)⟩,⟨Z951,(R (R Z5038 u76 76) u112 112),(R (R Z7805 u105 105) u116 116),Z951⟩,⟨(R u38 Z2032 38),Z5954,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2987 u26 26),Z6566,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),Z4170,(R Z7316 u88 88),(R Z295 u102 102)⟩,⟨Z1235,(R Z5216 u20 20),Z1235,Z1235⟩,⟨(R u44 Z2261 44),Z6098,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3189,Z6699,Z3189,Z3189⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4698,(R Z7500 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,Z5458,Z1482,Z1482⟩,⟨(R u49 Z2517 49),(R (R Z6212 u82 82) u105 105),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3291 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z718,(R Z4899 u112 112),Z7650,Z718⟩,⟨(R Z1789 u36 36),Z5605,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z7035 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R Z7192 u82 82),(R u65 Z127 65)⟩,⟨Z1023,(R Z5058 u20 20),(R Z7839 u105 105),Z1023⟩,⟨Z2108,Z5996,Z2108,Z2108⟩,⟨(R Z3017 u90 90),Z6594,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z349,(R (R Z4314 u26 26) u90 90),Z7362,Z349⟩,⟨Z1349,(R Z5236 u20 20),Z1349,Z1349⟩,⟨(R Z2347 u105 105),Z6131,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3215,(R Z6728 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z567,(R Z4764 u112 112),(R (R Z7524 u88 88) u104 104),Z567⟩,⟨Z1530,(R (R Z5514 u26 26) u90 90),Z1530,Z1530⟩,⟨Z2541,Z6244,Z2541,Z2541⟩,⟨Z3328,(R (R Z6910 u82 82) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4925 u20 20) u76 76),(R Z7674 u105 105),(R u79 Z746 79)⟩,⟨(R u38 Z1875 38),(R Z5739 u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2806,Z6416,Z2806,Z2806⟩,⟨Z3613,(R Z7068 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7112 u105 105),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z7727 u116 116),(R u15 Z767 15)⟩,⟨(R u38 Z1932 38),(R Z5843 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2878,Z6498,Z2878,Z2878⟩⟩,⟨⟨Z194,Z3879,(R Z7234 u82 82),Z194⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R (R Z5111 u26 26) u90 90) u112 112),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨(R u44 Z3085 44),(R (R Z6632 u104 104) u105 105),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4417 u26 26) u90 90),Z7421,(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R Z5293 u20 20),Z1400,Z1400⟩,⟨Z2367,Z6166,Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4814 u26 26) u90 90),(R (R Z7556 u88 88) u105 105),(R u79 Z659 79)⟩,⟨Z1627,(R (R Z5540 u26 26) u90 90),Z1627,Z1627⟩,⟨(R u49 Z2608 49),Z6291,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3456,(R Z6976 u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R Z7131 u105 105),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5006 u76 76),Z7768,(R (R Z888 u20 20) u26 26)⟩,⟨Z1977,(R Z5864 u112 112),Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R Z6546 u105 105),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R (R Z7272 u82 82) u104 104) u105 105),Z247⟩,⟨(R Z1177 u88 88),Z5180,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z6075 u104 104),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6664 u105 105) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,Z4550,Z7467,Z460⟩,⟨Z1452,(R Z5311 u20 20),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z6831,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z705,Z4876,Z7628,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5576 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6347,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7159 u105 105),(R u1 Z91 1)⟩,⟨Z964,(R (R Z5043 u76 76) u112 112),(R Z7816 u116 116),Z964⟩,⟨Z2039,Z5959,Z2039,Z2039⟩,⟨Z2992,Z6572,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R Z4194 u20 20),Z7322,(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R Z5221 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R Z6103 u82 82),Z2295,Z2295⟩,⟨Z3197,(R Z6704 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z513 15),Z4722,(R (R Z7505 u88 88) u104 104),(R u15 Z513 15)⟩,⟨Z1497,(R Z5484 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z6878 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z722,(R (R Z4904 u20 20) u76 76),Z7656,Z722⟩,⟨(R u100 Z1799 100),Z5650,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u38 Z2756 38),(R Z6386 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3557,(R Z7042 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R (R Z7202 u82 82) u88 88),Z139⟩,⟨(R Z1046 u22 22),(R Z5066 u20 20),(R Z7852 u116 116),(R Z1046 u22 22)⟩,⟨(R u44 Z2138 44),(R Z6004 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3031 63),Z6599,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z365,(R (R Z4369 u26 26) u90 90),Z7375,Z365⟩,⟨Z1356,(R (R Z5254 u20 20) u112 112),Z1356,Z1356⟩,⟨Z2351,Z6138,Z2351,Z2351⟩,⟨Z3220,Z6737,Z3220,Z3220⟩⟩,⟨⟨(R u44 Z580 44),(R Z4773 u20 20),(R Z7530 u88 88),(R u44 Z580 44)⟩,⟨(R u86 Z1540 86),(R (R Z5520 u26 26) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2545 49),Z6254,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,Z6936,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4931 u20 20) u76 76),(R Z7685 u116 116),(R u79 Z750 79)⟩,⟨Z1911,(R Z5747 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6434,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R Z7075 u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7117,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4973 u26 26) u76 76) u90 90),Z7744,(R u79 Z792 79)⟩,⟨(R u38 Z1936 38),Z5850,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2885,Z6520,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z211 1),Z3886,(R Z7244 u82 82),(R u1 Z211 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5116,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2180,(R Z6036 u82 82),Z2180,Z2180⟩,⟨Z3101,(R (R Z6642 u104 104) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),Z4438,Z7434,(R u1 Z415 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5297 u20 20),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2384,(R Z6172 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z6805 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,(R (R (R Z4822 u26 26) u90 90) u112 112),(R (R Z7564 u88 88) u116 116),Z676⟩,⟨Z1644,(R (R Z5563 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2634 113),Z6302,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z6981,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7137,(R u1 Z43 1)⟩,⟨Z935,(R Z5011 u76 76),(R (R Z7779 u104 104) u116 116),Z935⟩,⟨Z2015,(R Z5871 u112 112),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6555,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4078 u76 76),(R (R Z7277 u82 82) u104 104),(R Z268 u22 22)⟩,⟨Z1190,(R Z5188 u112 112),Z1190,Z1190⟩,⟨(R u44 Z2245 44),(R Z6080 u105 105),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3162 127),(R Z6670 u105 105),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,Z4638,Z7484,Z481⟩,⟨Z1464,(R (R Z5420 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u44 Z2465 44),(R Z6202 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3267 63),(R Z6836 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z709,Z4881,Z7639,Z709⟩,⟨(R u100 Z1752 100),(R (R Z5580 u26 26) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6361 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3519,(R Z7018 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7170 u116 116),(R u1 Z102 1)⟩,⟨Z969,(R (R Z5047 u76 76) u112 112),(R (R Z7821 u104 104) u105 105),Z969⟩,⟨(R u38 Z2046 38),(R Z5964 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3003,(R Z6578 u105 105),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z331 79),(R Z4206 u20 20),(R Z7346 u104 104),(R u79 Z331 79)⟩,⟨Z1280,(R (R (R Z5227 u20 20) u26 26) u90 90),Z1280,Z1280⟩,⟨Z2319,Z6110,Z2319,Z2319⟩,⟨Z3202,Z6711,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z524 15),(R Z4736 u76 76),(R Z7511 u88 88),(R u15 Z524 15)⟩,⟨Z1504,Z5496,Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z6887 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z4913 u76 76),(R Z7664 u116 116),(R u15 Z732 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5683 u112 112),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u38 Z2767 38),(R (R Z6392 u88 88) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3575,(R Z7052 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3843,(R (R Z7206 u82 82) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1053 86),(R Z5070 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2142,Z6014,Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6606 u105 105),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z372,(R (R Z4393 u26 26) u90 90),(R Z7381 u104 104),Z372⟩,⟨Z1369,(R Z5260 u20 20),Z1369,Z1369⟩,⟨Z2355,(R Z6144 u104 104),Z2355,Z2355⟩,⟨Z3224,Z6747,Z3224,Z3224⟩⟩,⟨⟨Z618,(R Z4779 u20 20),(R Z7537 u88 88),Z618⟩,⟨(R Z1549 u90 90),(R (R Z5526 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),Z6264,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R Z6949 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4935 u20 20) u76 76),(R Z7694 u116 116),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z5751,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z6446,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,(R Z7085 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7093 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4959 u76 76),(R Z7705 u104 104),(R u15 Z760 15)⟩,⟨(R u38 Z1925 38),Z5826,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2852 127),(R Z6466 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3861,(R (R Z7213 u82 82) u88 88),(R u100 Z174 100)⟩,⟨Z1065,(R (R Z5102 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u44 Z2147 44),Z6022,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3061 127),(R Z6620 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z7400 u88 88),Z380⟩,⟨Z1382,(R Z5266 u20 20),Z1382,Z1382⟩,⟨Z2360,Z6156,Z2360,Z2360⟩,⟨Z3229,(R (R Z6757 u82 82) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4799 u26 26) u90 90),(R Z7544 u88 88),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5531 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6280,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z6957 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7122 u105 105),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z7752 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),Z5856,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6534,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z4018,(R (R Z7254 u82 82) u116 116),(R u65 Z227 65)⟩,⟨Z1151,Z5169,Z1151,Z1151⟩,⟨(R (R Z2185 u105 105) u108 108),Z6054,(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6651 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4498 u112 112),(R Z7446 u104 104),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5303 u20 20) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6179 u82 82) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),Z6821,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z4851,(R Z7590 u104 104),Z690⟩,⟨(R Z1656 u88 88),(R (R Z5569 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2668 u36 36),(R Z6323 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3489,Z6997,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7150,(R u65 Z65 65)⟩,⟨Z948,(R Z5034 u76 76),(R (R Z7800 u104 104) u116 116),Z948⟩,⟨(R Z2027 u104 104),(R Z5943 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2968,Z6562,Z2968,Z2968⟩⟩,⟨⟨(R u86 Z285 86),Z4142,Z7299,(R u86 Z285 86)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5210 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u44 Z2254 44),Z6094,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3175,(R Z6692 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4680 u112 112),(R (R Z7494 u88 88) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1478,(R (R Z5429 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z6861,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,Z4892,(R Z7646 u105 105),Z715⟩,⟨(R Z1786 u36 36),(R (R Z5585 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6370 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R Z7031 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z7181 u82 82) u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5054 u76 76),(R (R Z7830 u104 104) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2104,Z5990,Z2104,Z2104⟩,⟨(R Z3014 u90 90),(R Z6590 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4246 u20 20),(R Z7359 u116 116),(R u79 Z343 79)⟩,⟨Z1287,(R (R (R Z5232 u20 20) u26 26) u90 90),Z1287,Z1287⟩,⟨(R Z2343 u105 105),Z6122,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3211,Z6720,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),(R Z4748 u76 76),(R Z7520 u88 88),(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5507,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6238 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4922 u20 20) u76 76),(R (R Z7670 u104 104) u116 116),(R u79 Z743 79)⟩,⟨Z1871,(R Z5728 u112 112),Z1871,Z1871⟩,⟨(R u86 Z2794 86),Z6410,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3595,(R Z7061 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7108,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4964 u76 76),(R Z7717 u104 104),(R u15 Z764 15)⟩,⟨(R u38 Z1929 38),(R Z5839 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2872,Z6486,Z2872,Z2872⟩⟩,⟨⟨(R u100 Z183 100),Z3874,(R Z7228 u82 82),(R u100 Z183 100)⟩,⟨(R u86 Z1112 86),(R (R Z5108 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2151 44),Z6027,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3071,Z6627,Z3071,Z3071⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4414 u26 26) u90 90),(R Z7409 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,(R Z5290 u20 20),Z1392,Z1392⟩,⟨Z2364,Z6162,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z6794 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4811,(R (R Z7550 u88 88) u104 104),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5537 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z6286,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z6972,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,Z7127,(R u1 Z36 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4999 u76 76),Z7764,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1946 38),Z5860,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2920 49),(R Z6542 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4046,(R Z7268 u82 82),(R u65 Z238 65)⟩,⟨Z1168,Z5177,Z1168,Z1168⟩,⟨Z2189,Z6067,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6660 u105 105),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4538 u112 112),(R Z7461 u104 104),(R u65 Z449 65)⟩,⟨(R Z1445 u76 76),(R (R Z5308 u20 20) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6827,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4856,(R Z7614 u104 104),Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6338 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3496,(R Z7002 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R (R Z7155 u104 104) u116 116),Z88⟩,⟨Z952,(R Z5039 u76 76),(R Z7812 u116 116),Z952⟩,⟨(R u38 Z2033 38),Z5955,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2989 u26 26),Z6567,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,(R Z4174 u112 112),(R (R Z7317 u88 88) u116 116),Z300⟩,⟨Z1248,(R (R Z5218 u20 20) u112 112),Z1248,Z1248⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6099,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3194,Z6700,Z3194,Z3194⟩⟩,⟨⟨(R Z510 u90 90),(R Z4710 u112 112),(R Z7501 u88 88),(R Z510 u90 90)⟩,⟨Z1494,(R Z5460 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R Z6219 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z6867 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z719,(R Z4900 u112 112),Z7651,Z719⟩,⟨(R u100 Z1796 100),Z5629,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,(R (R Z6374 u88 88) u104 104),Z2750,Z2750⟩,⟨Z3546,Z7036,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7194 u82 82),(R u65 Z128 65)⟩,⟨Z1037,(R (R (R Z5059 u20 20) u26 26) u90 90),(R (R Z7840 u105 105) u116 116),Z1037⟩,⟨Z2109,Z5998,Z2109,Z2109⟩,⟨Z3018,Z6595,Z3018,Z3018⟩⟩,⟨⟨Z353,(R (R Z4315 u26 26) u90 90),(R Z7363 u104 104),Z353⟩,⟨Z1350,(R Z5245 u20 20),Z1350,Z1350⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨Z3216,(R Z6731 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z573,Z4765,(R Z7527 u88 88),Z573⟩,⟨(R u86 Z1534 86),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R (R Z6914 u82 82) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4926 u20 20) u76 76),(R Z7676 u105 105),(R u79 Z747 79)⟩,⟨(R u38 Z1879 38),Z5740,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2811 63),Z6418,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,Z7071,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7114,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z7730 u116 116),(R u15 Z768 15)⟩,⟨(R u38 Z1933 38),(R Z5847 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2882,Z6500,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R (R Z7235 u82 82) u116 116),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5112 u26 26) u90 90),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨Z3086,(R Z6638 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z406,(R (R Z4418 u26 26) u90 90),Z7423,Z406⟩,⟨Z1401,(R (R Z5294 u20 20) u112 112),Z1401,Z1401⟩,⟨(R u38 Z2368 38),Z6167,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3247 63),(R Z6802 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4815 u26 26) u90 90),(R (R Z7561 u88 88) u116 116),(R u79 Z660 79)⟩,⟨Z1629,(R (R Z5541 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7133,(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5008 u76 76) u112 112),(R Z7769 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨Z1978,(R Z5865 u112 112),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z6547 u105 105),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R Z7274 u82 82) u104 104),Z249⟩,⟨(R Z1179 u88 88),(R Z5183 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z6076 u104 104),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨(R u127 Z3152 127),(R Z6666 u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z470,Z4630,(R Z7470 u104 104),Z470⟩,⟨Z1454,(R Z5312 u20 20),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6832 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z706,Z4877,Z7633,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6348,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z7013 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7162 u105 105),(R u1 Z92 1)⟩,⟨Z965,(R Z5044 u76 76),Z7817,Z965⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨Z2994,(R Z6574 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4197 u20 20) u26 26) u90 90),(R Z7325 u104 104),(R u15 Z309 15)⟩,⟨Z1273,(R (R (R Z5222 u20 20) u26 26) u90 90),Z1273,Z1273⟩,⟨Z2300,(R Z6104 u82 82),Z2300,Z2300⟩,⟨Z3198,(R Z6706 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z517 15),Z4726,(R Z7508 u88 88),(R u15 Z517 15)⟩,⟨Z1499,(R Z5490 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),Z6879,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z723,(R Z4906 u76 76),Z7658,Z723⟩,⟨(R u100 Z1800 100),Z5657,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u38 Z2761 38),(R Z6388 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3559,(R Z7045 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R Z7203 u82 82) u88 88),Z141⟩,⟨(R Z1048 u22 22),(R Z5067 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2139 44),(R Z6006 u105 105),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3036 63),Z6600,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z366,(R (R Z4371 u26 26) u90 90),(R (R Z7377 u104 104) u105 105),Z366⟩,⟨Z1362,(R Z5255 u20 20),Z1362,Z1362⟩,⟨Z2352,Z6139,Z2352,Z2352⟩,⟨Z3221,Z6738,Z3221,Z3221⟩⟩,⟨⟨(R u44 Z581 44),(R Z4776 u20 20),(R Z7531 u88 88),(R u44 Z581 44)⟩,⟨(R u86 Z1541 86),(R (R Z5521 u26 26) u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z6943 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4932 u20 20) u76 76),Z7687,(R u79 Z751 79)⟩,⟨Z1912,(R Z5748 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6436,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,Z7080,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,Z7118,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z7745 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1937 38),Z5851,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6522 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R (R Z7245 u82 82) u116 116),(R u1 Z213 1)⟩,⟨Z1129,Z5131,Z1129,Z1129⟩,⟨Z2181,Z6040,Z2181,Z2181⟩,⟨Z3110,(R (R Z6643 u104 104) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z421 1),(R Z4454 u112 112),(R Z7437 u104 104),(R u1 Z421 1)⟩,⟨Z1425,(R (R Z5299 u20 20) u112 112),Z1425,Z1425⟩,⟨Z2393,(R Z6174 u82 82),Z2393,Z2393⟩,⟨(R u127 Z3251 127),(R Z6811 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z679,(R (R Z4823 u26 26) u90 90),(R (R Z7565 u88 88) u116 116),Z679⟩,⟨Z1645,(R (R Z5564 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2635 113),Z6310,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R Z6985 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7143,(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R Z5029 u76 76),(R Z7780 u104 104),(R Z938 u20 20)⟩,⟨Z2016,(R Z5887 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,(R Z4110 u76 76),(R (R Z7281 u82 82) u105 105),Z275⟩,⟨Z1191,(R Z5189 u112 112),Z1191,Z1191⟩,⟨(R u44 Z2246 44),Z6088,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3163 127),(R Z6671 u105 105),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4646,(R Z7486 u116 116),(R Z483 u26 26)⟩,⟨Z1465,(R (R Z5424 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2478,(R Z6203 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3268 63),Z6837,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,(R Z4885 u112 112),(R Z7640 u116 116),Z710⟩,⟨(R u100 Z1753 100),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),(R Z6362 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,(R (R Z7019 u104 104) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7171 u116 116),(R u1 Z103 1)⟩,⟨Z1004,(R Z5049 u76 76),(R (R Z7822 u104 104) u105 105),Z1004⟩,⟨Z2050,Z5966,Z2050,Z2050⟩,⟨Z3005,(R Z6579 u105 105),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z334 79),(R Z4210 u20 20),Z7349,(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5228 u20 20) u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨Z3203,Z6712,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R Z7515 u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1510,Z5497,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6230 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z734 15),(R Z4915 u76 76),Z7665,(R u15 Z734 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5690,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2775 u22 22),(R Z6394 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3578,(R Z7054 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3847,(R (R Z7207 u82 82) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1057 86),(R Z5071 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2143,Z6016,Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6608 u105 105),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,(R (R Z4395 u26 26) u90 90),(R Z7382 u104 104),Z375⟩,⟨Z1370,(R Z5261 u20 20),Z1370,Z1370⟩,⟨(R u38 Z2356 38),(R Z6146 u105 105),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3225,(R (R Z6750 u82 82) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4780 u20 20) u112 112),(R Z7538 u88 88),(R u15 Z621 15)⟩,⟨Z1553,(R (R Z5527 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2550 49),(R Z6266 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z6951 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4936 u20 20) u76 76),Z7696,(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z5817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6447,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z7087 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7094 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z4960 u76 76),(R Z7714 u104 104),(R u15 Z761 15)⟩,⟨(R u38 Z1926 38),(R Z5832 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2855,Z6478,Z2855,Z2855⟩⟩,⟨⟨(R u100 Z177 100),Z3866,(R (R Z7214 u82 82) u88 88),(R u100 Z177 100)⟩,⟨Z1075,(R (R Z5103 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u44 Z2148 44),Z6023,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3062 127),Z6622,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7401 u88 88),Z390⟩,⟨Z1388,(R Z5267 u20 20),Z1388,Z1388⟩,⟨Z2361,(R Z6158 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z6762 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4806,(R (R (R Z7546 u88 88) u104 104) u105 105),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5534 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6282 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3418,(R Z6958 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7124,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4987 u76 76) u112 112),(R Z7753 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1942 38),(R Z5857 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6536,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R Z7255 u82 82),(R u65 Z232 65)⟩,⟨Z1153,Z5172,Z1153,Z1153⟩,⟨(R (R Z2186 u105 105) u108 108),Z6062,(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6652 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R Z7450 u116 116),(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),(R Z5305 u20 20),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2399 u102 102),(R (R Z6180 u82 82) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3256 127),(R Z6822 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4852,(R Z7598 u104 104),Z691⟩,⟨(R Z1657 u88 88),(R (R Z5570 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2669 u20 20),(R Z6324 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3491,(R Z6998 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7151,(R u65 Z66 65)⟩,⟨Z949,(R Z5035 u76 76),(R Z7801 u104 104),Z949⟩,⟨(R Z2028 u104 104),Z5947,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,Z6563,Z2976,Z2976⟩⟩,⟨⟨(R u86 Z287 86),Z4146,(R Z7309 u88 88),(R u86 Z287 86)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5211 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2255 44),Z6095,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3177,Z6695,Z3177,Z3177⟩⟩,⟨⟨(R Z507 u76 76),Z4682,(R Z7497 u88 88),(R Z507 u76 76)⟩,⟨Z1479,(R (R Z5430 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R (R Z6210 u82 82) u105 105),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R (R Z6863 u104 104) u105 105),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,Z4895,Z7648,Z716⟩,⟨(R Z1787 u36 36),(R (R Z5586 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6371 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,Z7032,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7186 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5055 u76 76),(R (R Z7831 u104 104) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2105,Z5992,Z2105,Z2105⟩,⟨(R Z3015 u90 90),(R Z6591 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4250 u20 20),Z7360,(R u79 Z344 79)⟩,⟨Z1341,(R (R (R Z5233 u20 20) u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2344 u105 105),Z6126,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3212,(R Z6724 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),(R Z4749 u76 76),(R Z7521 u88 88),(R u79 Z557 79)⟩,⟨(R u86 Z1528 86),(R (R Z5509 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2538 113),(R Z6240 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z6905 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4923 u20 20) u26 26) u76 76) u90 90),(R Z7671 u104 104),(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),Z5729,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2797 86),Z6411,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3596,Z7066,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7110,(R u1 Z15 1)⟩,⟨(R u15 Z765 15),(R Z4965 u76 76),(R Z7719 u105 105),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),Z5840,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2875,Z6490,Z2875,Z2875⟩⟩,⟨⟨(R u100 Z186 100),Z3875,(R Z7230 u82 82),(R u100 Z186 100)⟩,⟨(R u86 Z1122 86),(R (R Z5109 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2152 44),Z6028,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3080,Z6628,Z3080,Z3080⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4415 u26 26) u90 90),Z7412,(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,(R Z5291 u20 20),Z1393,Z1393⟩,⟨(R u38 Z2365 38),Z6163,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),(R Z6795 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4812,(R (R Z7551 u88 88) u104 104),(R u79 Z657 79)⟩,⟨Z1606,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6288,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z6974,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z7129,(R u1 Z37 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5004 u76 76),Z7765,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1948 38),Z5861,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2921 49),(R Z6543 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4054 u20 20) u76 76),(R (R Z7269 u82 82) u116 116),(R u65 Z239 65)⟩,⟨Z1171,Z5178,Z1171,Z1171⟩,⟨(R u44 Z2191 44),Z6068,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R (R Z6662 u105 105) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z455 u105 105),Z4542,(R Z7465 u116 116),(R Z455 u105 105)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5309 u20 20) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z6828,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,Z4857,(R (R Z7615 u104 104) u116 116),Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5574 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6340 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3498,(R Z7006 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7156 u104 104),(R u1 Z89 1)⟩,⟨Z960,(R Z5040 u76 76),Z7813,Z960⟩,⟨(R u38 Z2034 38),Z5956,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2990 u26 26),Z6568,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),Z4178,(R Z7318 u88 88),(R u15 Z302 15)⟩,⟨(R Z1256 u26 26),(R Z5219 u20 20),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6100,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3195,(R Z6702 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4714 u112 112),(R Z7502 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1495,Z5462,Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6220 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R Z6868 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z720,Z4901,Z7652,Z720⟩,⟨(R u100 Z1797 100),Z5635,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2753,(R (R Z6376 u88 88) u104 104),Z2753,Z2753⟩,⟨Z3547,(R (R Z7039 u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7195 u82 82) u104 104),(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),(R Z5061 u20 20),(R Z7849 u116 116),(R Z1044 u22 22)⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z6596,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z356,Z4358,Z7368,Z356⟩,⟨Z1351,(R Z5246 u20 20),Z1351,Z1351⟩,⟨Z2349,Z6134,Z2349,Z2349⟩,⟨Z3217,(R Z6734 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u44 Z574 44),(R Z4769 u20 20),(R (R Z7528 u88 88) u116 116),(R u44 Z574 44)⟩,⟨(R u86 Z1535 86),(R (R Z5518 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),Z6248,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z6915 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4929 u20 20) u76 76),(R Z7682 u116 116),(R u79 Z748 79)⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z6423 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,Z7072,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7115 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4971 u26 26) u76 76) u90 90),(R Z7731 u116 116),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),(R Z5848 u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2883,(R Z6507 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R Z7236 u82 82),(R u1 Z201 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5113 u26 26) u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2156,(R Z6034 u82 82),Z2156,Z2156⟩,⟨(R u44 Z3087 44),(R Z6639 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4419 u26 26) u90 90),Z7426,(R u1 Z408 1)⟩,⟨Z1404,(R Z5295 u20 20),Z1404,Z1404⟩,⟨Z2380,Z6168,Z2380,Z2380⟩,⟨(R u127 Z3248 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R (R Z4819 u26 26) u90 90),(R Z7562 u88 88),Z669⟩,⟨Z1630,(R (R Z5561 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u113 Z2632 113),(R Z6294 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z6979 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,Z7135,(R u1 Z41 1)⟩,⟨Z917,(R Z5009 u76 76),Z7774,Z917⟩,⟨Z2001,(R Z5869 u112 112),Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R Z6548 u105 105),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,(R (R (R Z4067 u26 26) u76 76) u90 90),(R (R (R Z7275 u82 82) u104 104) u116 116),Z258⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2240 u108 108),(R Z6078 u105 105),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6667 u105 105),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,(R Z4634 u112 112),(R (R Z7471 u104 104) u116 116),Z472⟩,⟨Z1455,(R (R Z5418 u26 26) u90 90),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6833 u105 105),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,(R Z4879 u112 112),Z7634,Z707⟩,⟨Z1712,(R (R Z5578 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2713 49),(R Z6350 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3506,Z7014,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7168,(R u1 Z100 1)⟩,⟨Z966,(R Z5045 u76 76),(R (R Z7819 u104 104) u105 105),Z966⟩,⟨(R u38 Z2044 38),(R Z5962 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2997,(R Z6575 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4198 u20 20) u26 26) u90 90),Z7332,(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z5223 u20 20) u26 26) u90 90),Z1274,Z1274⟩,⟨Z2303,Z6106,Z2303,Z2303⟩,⟨Z3200,(R Z6707 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R Z4733 u76 76),(R (R Z7509 u88 88) u116 116),(R u15 Z518 15)⟩,⟨Z1500,Z5491,Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R Z6226 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u112 112),(R Z6881 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z7660 u104 104),(R u15 Z728 15)⟩,⟨Z1817,Z5658,Z1817,Z1817⟩,⟨Z2764,(R (R Z6390 u88 88) u116 116),Z2764,Z2764⟩,⟨Z3560,(R (R Z7046 u82 82) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R Z7204 u82 82) u88 88),Z146⟩,⟨(R u86 Z1051 86),(R Z5068 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2140 44),(R Z6007 u105 105),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3037 63),(R Z6603 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z367,(R (R Z4374 u26 26) u90 90),(R Z7379 u104 104),Z367⟩,⟨Z1364,(R Z5256 u20 20),Z1364,Z1364⟩,⟨(R u38 Z2353 38),Z6140,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3222,(R Z6741 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u44 Z585 44),(R Z4777 u20 20),(R (R Z7532 u88 88) u104 104),(R u44 Z585 44)⟩,⟨Z1542,(R (R Z5524 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6258,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z6947 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4933 u20 20) u76 76) u112 112),(R Z7690 u104 104),(R u79 Z752 79)⟩,⟨Z1913,(R Z5749 u112 112),Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R Z6438 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,(R Z7083 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,Z7119,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z7746,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1938 38),Z5852,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6523 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3982 u20 20),(R Z7249 u82 82),(R u65 Z221 65)⟩,⟨Z1130,Z5142,Z1130,Z1130⟩,⟨Z2182,Z6042,Z2182,Z2182⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6644 u104 104) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4458,Z7440,(R u1 Z423 1)⟩,⟨Z1427,(R Z5300 u20 20),Z1427,Z1427⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6176 u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R Z6812 u105 105),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z683,(R (R Z4824 u26 26) u90 90),(R Z7566 u88 88),Z683⟩,⟨(R Z1653 u88 88),(R (R Z5566 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6314,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z6989 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7144,(R u1 Z45 1)⟩,⟨(R Z939 u20 20),(R Z5030 u76 76),(R Z7781 u104 104),(R Z939 u20 20)⟩,⟨Z2022,Z5890,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z6558 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4122 u20 20),(R Z7288 u82 82),(R u86 Z276 86)⟩,⟨Z1192,Z5192,Z1192,Z1192⟩,⟨(R u44 Z2248 44),(R Z6090 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),(R Z6672 u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4658 u112 112),Z7488,(R Z484 u26 26)⟩,⟨Z1468,(R (R Z5426 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u49 Z2509 49),(R Z6204 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6838,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z711,Z4886,Z7642,Z711⟩,⟨(R Z1763 u102 102),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6363 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3522,(R Z7020 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,Z7172,(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5050 u76 76),(R (R Z7827 u104 104) u116 116),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2055 u36 36),Z5968,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3008,(R Z6580 u105 105),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z335 79),(R Z4230 u20 20),Z7354,(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5229 u20 20) u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,(R Z6114 u88 88),Z2330,Z2330⟩,⟨Z3208,Z6713,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4740 u76 76),(R (R Z7516 u88 88) u105 105),(R u79 Z550 79)⟩,⟨Z1516,(R Z5503 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R Z6231 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4917 u76 76) u112 112),Z7666,(R u15 Z735 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5692,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u86 Z2783 86),(R Z6395 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3581,Z7057,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3848,(R (R (R Z7208 u82 82) u88 88) u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z1058 86),(R Z5072 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2144,(R Z6018 u116 116),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z377,(R (R Z4400 u26 26) u90 90),(R Z7386 u105 105),Z377⟩,⟨Z1371,(R Z5262 u20 20),Z1371,Z1371⟩,⟨(R u38 Z2357 38),(R Z6147 u105 105),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3226,(R Z6752 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),(R Z4781 u20 20),(R (R Z7539 u88 88) u104 104),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6268 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R (R Z6952 u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z7698 u104 104),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R Z5819 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R (R Z7088 u88 88) u104 104),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35798 ok35798)
