import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s22864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981886979388424216) (lf 57349) (lf 57349)) (node (lf 62126769446959) (lf 7248535564) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003407855819) (lf 801731996492890150) (lf 138003407855819) (lf 138003407855819)) (lf 3326217)) (node (node (lf 1946296333) (lf 1080956277062271016) (lf 1946296333) (lf 1946296333)) (node (lf 136902151184567) (lf 108864469516356) (lf 136902151184567) (lf 136902151184567)) (node (lf 15503777959) (lf 111057922768944) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 116558702747780) (lf 12482723892) (lf 116558702747780) (lf 116558702747780)) (node (lf 1663051) (lf 747672309497905160) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 134148204101700) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11274616867)) (node (node (lf 2214830105) (lf 9298140914424935563348) (lf 2214830105) (lf 2214830105)) (node (lf 120410953375891) (lf 1098979471933243404) (lf 120410953375891) (lf 120410953375891)) (lf 9298289549712696230074) (lf 1080943082922737680))) (node (node (node (lf 873778601320824964) (lf 16912449560) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 102266796662930) (lf 1004403883113906214) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103053766813) (lf 91266444984358) (lf 139103053766813) (lf 139103053766813)) (lf 3490077)) (node (node (lf 1187857) (lf 8855392010868080934952) (lf 1187857) (lf 1187857)) (node (lf 1581243) (lf 14966161476) (lf 1581243) (lf 1581243)) (node (lf 68727060930667) (lf 945853783786160178) (lf 68727060930667) (lf 68727060930667)) (lf 3359067)) (node (node (lf 3825410057) (lf 1135039055815114804) (lf 3825410057) (lf 3825410057)) (node (lf 7315628107) (lf 74774039003144) (lf 7315628107) (lf 7315628107)) (node (lf 136905641205973) (lf 1098993765584797778) (lf 136905641205973) (lf 136905641205973)) (lf 16913031292)) (node (node (lf 15302197380) (lf 122604673818632) (lf 15302197380) (lf 15302197380)) (node (lf 46734814781461) (lf 1098989367538040844) (lf 46734814781461) (lf 46734814781461)) (lf 1056887) (lf 7822347307946563190800))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 122610311200810) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 101162317971498) (lf 942183) (lf 942183)) (lf 3440943)) (node (node (lf 114359947894926) (lf 11677368366) (lf 114359947894926) (lf 114359947894926)) (node (lf 1564847) (lf 114362027933776) (lf 1564847) (lf 1564847)) (node (lf 8855513644349823500462) (lf 909828287046959160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397)) (node (node (lf 51129237020685) (lf 8855301948771138011194) (lf 51129237020685) (lf 51129237020685)) (node (lf 100949364644900102929432590) (lf 1098959680723648524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880279) (lf 702640710196887568)) (node (node (lf 1035927981531652230) (lf 1004423672310235144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134155184283858) (lf 936830091722571796) (lf 134155184283858) (lf 134155184283858)) (lf 2056431) (lf 756690501989793816))) (node (node (node (lf 9740061028098951421956) (lf 136349911810076) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 35737953558553) (lf 122607492431922) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 936849882931986480) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 14161436819) (lf 9150449847353957941294) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 747672307484426248) (lf 1630279) (lf 1630279)) (node (lf 140753663541456) (lf 990902974870536260) (lf 140753663541456) (lf 140753663541456)) (lf 3187075)) (node (node (lf 778267) (lf 119859653066816) (lf 778267) (lf 778267)) (node (lf 14027448465) (lf 114354578391052) (lf 14027448465) (lf 14027448465)) (lf 1153058410315284664) (lf 8855193839290336739344)) (node (node (lf 101166412513416) (lf 122607894986764) (lf 101166412513416) (lf 101166412513416)) (node (lf 8120885333) (lf 909808493555908628) (lf 8120885333) (lf 8120885333)) (lf 17249050817) (lf 954858784151683096)))) (node (node (node (node (lf 155655) (lf 12885426200) (lf 155655) (lf 155655)) (node (lf 62125695639569) (lf 134155384815628) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029609626) (lf 91266444820518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297)) (node (node (lf 1140973575) (lf 9150404808059149271080) (lf 1140973575) (lf 1140973575)) (node (lf 1116998273120780456) (lf 122609103093828) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66528037642281) (lf 120953259130928) (lf 66528037642281) (lf 66528037642281)) (lf 3408207)) (node (node (lf 3691175955) (lf 1080969471201902644) (lf 3691175955) (lf 3691175955)) (node (lf 129207314768011) (lf 74773770403848) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867061) (lf 936859780415881290) (lf 68727597867061) (lf 68727597867061)) (lf 548916)) (node (node (lf 4362346521) (lf 9298239993616737894484) (lf 4362346521) (lf 4362346521)) (node (lf 8929188018558074372242) (lf 115454224400396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14020102025499227619436) (lf 8855256889685120040976))) (node (node (node (lf 1409392645) (lf 7084306414808068325404) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 1004411579695415334) (lf 31339638579221) (lf 31339638579221)) (node (lf 1135028616763703452) (lf 936839988938145830) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3440927)) (node (node (lf 44531361882121) (lf 8855401018067335692328) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980074653) (lf 1004418178912763974) (lf 16980074653) (lf 16980074653)) (node (lf 7584211051) (lf 936846586007912498) (lf 7584211051) (lf 7584211051)) (lf 3162467)) (node (node (lf 6107389979) (lf 8855301946572114755638) (lf 6107389979) (lf 6107389979)) (node (lf 7315529797) (lf 936823496532164616) (lf 7315529797) (lf 7315529797)) (node (lf 1117027414004498644) (lf 134148204101736) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 79168327057424)) (node (node (lf 88859811084653856798556166) (lf 1004384089891045384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241820693) (lf 114356457701388) (lf 6241820693) (lf 6241820693)) (lf 1007727) (lf 8855391997673941401616))) (node (node (node (lf 13355835527) (lf 7822284264148849655836) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 134155384815658) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 134148203773994) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419)) (node (node (lf 3422724115) (lf 100067235512366) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705503264) (lf 122609640243282) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 62129722695761) (lf 945857084065988664) (lf 62129722695761) (lf 62129722695761)) (lf 3482023)) (node (node (lf 10478164982626875768844) (lf 119859250413626) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 131405666967751) (lf 936839987327189004) (lf 131405666967751) (lf 131405666967751)) (lf 16577650871) (lf 7822122127965194256400)) (node (node (lf 57727649128487) (lf 1099000913752653832) (lf 57727649128487) (lf 57727649128487)) (node (lf 134155184283796) (lf 909808493555744788) (lf 134155184283796) (lf 134155184283796)) (lf 2023615) (lf 1116978477548142616))) (node (node (node (lf 11342520453) (lf 783718697629237288) (lf 11342520453) (lf 11342520453)) (node (lf 66524279136281) (lf 105015306715186) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 101162317971504) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 46731190542357) (lf 117659421818926) (lf 46731190542357) (lf 46731190542357)) (node (lf 14430101703) (lf 909801896485683208) (lf 14430101703) (lf 14430101703)) (node (lf 7852679219) (lf 990906273405468740) (lf 7852679219) (lf 7852679219)) (lf 3416479)) (node (node (lf 1319063) (lf 9150666030031676768320) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222141603906) (lf 134148203610124) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 140754200461496) (lf 6715398548333900709904)) (node (node (lf 26941189349415) (lf 108858027065356) (lf 26941189349415) (lf 26941189349415)) (node (lf 189124053745748) (lf 81371108769812) (lf 189124053745748) (lf 189124053745748)) (lf 1157563659344281792) (lf 1135002771930857496)))) (node (node (node (node (lf 1106053) (lf 13825064984) (lf 1106053) (lf 1106053)) (node (lf 32439284441139) (lf 1004411578487455764) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389369947) (lf 801731997700866086) (lf 8389369947) (lf 8389369947)) (lf 3277077)) (node (node (lf 9731956875) (lf 7822284270745919422504) (lf 9731956875) (lf 9731956875)) (node (lf 136352328261800) (lf 122609640030276) (lf 136352328261800) (lf 136352328261800)) (node (lf 13282196226605860044840) (lf 134148204068912) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3195219)) (node (node (lf 12282159239) (lf 14227767348) (lf 12282159239) (lf 12282159239)) (node (lf 1053962173196812426) (lf 7674674271766769500168) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 64328208916533) (lf 1098989367538319434) (lf 64328208916533) (lf 64328208916533)) (lf 13826023502)) (node (node (lf 12953329809) (lf 138552827412566) (lf 12953329809) (lf 12953329809)) (node (lf 6241820755) (lf 134148203773964) (lf 6241820755) (lf 6241820755)) (lf 16980599029) (lf 7896044212248988041232))) (node (node (node (lf 1122437) (lf 9297915703657241051164) (lf 1122437) (lf 1122437)) (node (lf 1387172460663054386) (lf 105014501408806) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 778327) (lf 91266713714726) (lf 778327) (lf 778327)) (lf 3227943)) (node (node (lf 82209907429028706310520840) (lf 136350717116456) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 138551351525532) (lf 1099000917913403462) (lf 138551351525532) (lf 138551351525532)) (node (lf 7449731119) (lf 936849882932084792) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 12550627475) (lf 117659958689846) (lf 12550627475) (lf 12550627475)) (node (lf 7315529741) (lf 81367081844748) (lf 7315529741) (lf 7315529741)) (lf 8121147479) (lf 954842291477086224)) (node (node (lf 100616656707719) (lf 860285394489851912) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045637) (lf 120953527566348) (lf 64327672045637) (lf 64327672045637)) (lf 909407) (lf 8855401004873196158992))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 6375899184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 134148204101674) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 10134659219) (lf 102266258800686) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231119008) (lf 1099000919389798492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454063665) (lf 9003002001051137835064) (lf 62129454063665) (lf 62129454063665)) (lf 3195253)) (node (node (lf 10805813397) (lf 113262583201856) (lf 10805813397) (lf 10805813397)) (node (lf 113813078204559) (lf 4563746828) (lf 113813078204559) (lf 113813078204559)) (lf 66528306077753) (lf 9297861653864642740240)) (node (node (lf 57728186064937) (lf 105014500835340) (lf 57728186064937) (lf 57728186064937)) (node (lf 103367511432038389123694614) (lf 81371108605972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8658067577) (lf 864783491727163416))) (node (node (node (lf 2885787659) (lf 7895990182247599030312) (lf 2885787659) (lf 2885787659)) (node (lf 31339638497305) (lf 101161445654584) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892455) (lf 115454224400432) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 83418980840614172431630340) (lf 138550143057966) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14430036103) (lf 74774038544392) (lf 14430036103) (lf 14430036103)) (node (lf 16846332147) (lf 115455700910148) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 1269911) (lf 117661569302606) (lf 1269911) (lf 1269911)) (node (lf 102158438020456222074355730) (lf 101159633616908) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8255135803) (lf 7895990169053459496976)) (node (node (lf 104465350049934) (lf 115455096930316) (lf 104465350049934) (lf 104465350049934)) (node (lf 189124053729304) (lf 936830093601931284) (lf 189124053729304) (lf 189124053729304)) (lf 3219847) (lf 426008)))) (node (node (node (node (lf 1138823) (lf 14362001432) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 1099000914557960212) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820701) (lf 828753597881057318) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 11745222795) (lf 9150449844055423057960) (lf 11745222795) (lf 11745222795)) (node (lf 11585104751532957843482) (lf 6980100164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181262891) (lf 828760195219259442) (lf 7181262891) (lf 7181262891)) (lf 3211609)) (node (node (lf 1677910025) (lf 14630469684) (lf 1677910025) (lf 1677910025)) (node (lf 5436432397) (lf 909801896486141960) (lf 5436432397) (lf 5436432397)) (node (lf 136905641320661) (lf 1098992666073170000) (lf 136905641320661) (lf 136905641320661)) (lf 14362894422)) (node (node (lf 417827) (lf 136355548954736) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 945866977925742604) (lf 51132995625029) (lf 51132995625029)) (lf 17249050845) (lf 7896071233846752313360))) (node (node (node (lf 2617319431) (lf 9150368772665060474908) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 105015708942378) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 828760191729549354) (lf 1827023) (lf 1827023)) (lf 3195179)) (node (node (lf 114908697059465) (lf 819750793317351470) (lf 114908697059465) (lf 114908697059465)) (node (lf 516143) (lf 111057922941002) (lf 516143) (lf 516143)) (node (lf 16175194287) (lf 101162318069816) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 14698373275) (lf 138550679928886) (lf 14698373275) (lf 14698373275)) (node (lf 7315628045) (lf 945837291111350284) (lf 7315628045) (lf 7315628045)) (lf 16712130803) (lf 1116971880478343184)) (node (node (lf 819750800968704134) (lf 74773166587912) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134705007206611) (lf 747678905225494548) (lf 134705007206611) (lf 134705007206611)) (lf 2105583) (lf 136349106503696))) (node (node (node (lf 9739988966106397196292) (lf 117658213859356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339772813353) (lf 12818677808) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990891) (lf 97863783039024) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 12013723795) (lf 7822284274044454305838) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 134153237332076) (lf 1630403) (lf 1630403)) (node (lf 111225898279995991730552880) (lf 909835981346619460) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408249)) (node (node (lf 990879889489084564) (lf 9150539929242110165056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436465169) (lf 97859890708492) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445950943288) (lf 7084306408210998558736)) (node (node (lf 12416524455) (lf 12818186252) (lf 12416524455) (lf 12416524455)) (node (lf 999917328870719638) (lf 7453313349478921994260) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034753) (lf 1134999473395925016))) (node (node (node (lf 13624369291) (lf 819747494782468136) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023593) (lf 1004418177973239864) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040911047) (lf 134148203774000) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 85771907383428) (lf 954863182198259764) (lf 85771907383428) (lf 85771907383428)) (node (lf 14027382921) (lf 8117233999950018412552) (lf 14027382921) (lf 14027382921)) (node (lf 16577880243) (lf 120953527566404) (lf 16577880243) (lf 16577880243)) (lf 3506559)) (node (node (lf 1564815) (lf 138552290541646) (lf 1564815) (lf 1564815)) (node (lf 133605361361107) (lf 945857082320945164) (lf 133605361361107) (lf 133605361361107)) (lf 16846315707) (lf 819734300642934800)) (node (node (lf 35737416622121) (lf 12818645004) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003542139091) (lf 9003001981259928535060) (lf 138003542139091) (lf 138003542139091)) (lf 3178761) (lf 954863182198259736))))) (node (node (node (node (node (lf 155653) (lf 12482723864) (lf 155653) (lf 155653)) (node (lf 62125695688721) (lf 14966161420) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 828753594659766310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 9887580933094851559428) (lf 1134999473396023336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136901614297257) (lf 108858027065412) (lf 136901614297257) (lf 136901614297257)) (node (lf 1108016365720617126) (lf 114356457701424) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260743)) (node (node (lf 1237015) (lf 1080966172666970164) (lf 1237015) (lf 1237015)) (node (lf 6107553867) (lf 747672312182259720) (lf 6107553867) (lf 6107553867)) (node (lf 2007157) (lf 909835983628353606) (lf 2007157) (lf 2007157)) (lf 11274838056)) (node (node (lf 2214830097) (lf 131955623329876) (lf 2214830097) (lf 2214830097)) (node (lf 133605092909203) (lf 108856349327372) (lf 133605092909203) (lf 133605092909203)) (lf 2072701) (lf 7084369458605781860368))) (node (node (node (lf 872488965) (lf 1117024657037197336) (lf 872488965) (lf 872488965)) (node (lf 133053390700723) (lf 105014501081126) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103053717661) (lf 91266713419814) (lf 139103053717661) (lf 139103053717661)) (lf 3522845)) (node (node (lf 26939175854093) (lf 9150539916047970631720) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980123835) (lf 134153237332036) (lf 16980123835) (lf 16980123835)) (node (lf 8389533805) (lf 990889780730953778) (lf 8389533805) (lf 8389533805)) (lf 3490139)) (node (node (lf 84626873552489231146975240) (lf 102266795671606) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 6241738765) (lf 1098953083654275080) (lf 6241738765) (lf 6241738765)) (node (lf 139104664461525) (lf 120953527664732) (lf 139104664461525) (lf 139104664461525)) (lf 702640708586242064)) (node (node (lf 1368103) (lf 105012487356424) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 945870276460675084) (lf 64327135158293) (lf 64327135158293)) (lf 1056879) (lf 113259361976336))) (node (node (node (lf 11208302727) (lf 8855256896282189807644) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669491) (lf 12818645034) (lf 135802102669491) (lf 135802102669491)) (node (lf 843843) (lf 114354578554922) (lf 843843) (lf 843843)) (lf 3506479)) (node (node (lf 936836693155233928) (lf 1080959575597154350) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581121) (lf 114356457824336) (lf 1581121) (lf 1581121)) (node (lf 1974385) (lf 936849884542795832) (lf 1974385) (lf 1974385)) (lf 3285391)) (node (node (lf 10477894764999764770828) (lf 113262180548666) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 114912858300615) (lf 91262686642188) (lf 114912858300615) (lf 114912858300615)) (lf 16577880247) (lf 6715317483540607893520)) (node (node (lf 1384489) (lf 105012488142856) (lf 1384489) (lf 1384489)) (node (lf 120960574963860) (lf 801722100888240148) (lf 120960574963860) (lf 120960574963860)) (lf 2056415) (lf 864776894657298456))) (node (node (node (lf 9731907719) (lf 138548935098396) (lf 9731907719) (lf 9731907719)) (node (lf 66524816023607) (lf 1004411580500721714) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 945857082320945200) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 113261375242286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736550504854511682) (lf 74770012012552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17181843664) (lf 111057654333508) (lf 17181843664) (lf 17181843664)) (lf 3219847)) (node (node (lf 778263) (lf 131954281152576) (lf 778263) (lf 778263)) (node (lf 16174948497) (lf 120952453464076) (lf 16174948497) (lf 16174948497)) (lf 1153058410315284664) (lf 9150341744470226436112)) (node (node (lf 10994736874783047434250) (lf 12818350092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839167513) (lf 945837291111743508) (lf 5839167513) (lf 5839167513)) (lf 17249018097) (lf 11677319192)))) (node (node (node (node (lf 155659) (lf 1080969471201902616) (lf 155659) (lf 155659)) (node (lf 62126769446929) (lf 1004393986301149204) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956382669815962) (lf 91266713255974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490065)) (node (node (lf 3154255887) (lf 7084387486198430908456) (lf 3154255887) (lf 3154255887)) (node (lf 136352328261814) (lf 114362027737156) (lf 136352328261814) (lf 136352328261814)) (node (lf 13282196226605860044900) (lf 120953527566384) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440975)) (node (node (lf 5838921751) (lf 1116998268757737524) (lf 5838921751) (lf 5838921751)) (node (lf 1053962173398212802) (lf 74774038839304) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528305913909) (lf 945866979670638666) (lf 66528305913909) (lf 66528305913909)) (lf 1597492)) (node (node (lf 4362346513) (lf 119861129461846) (lf 4362346513) (lf 4362346513)) (node (lf 8929206032956583854226) (lf 120952453627916) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 14020102025499227619420) (lf 9150404794865009737744))) (node (node (node (lf 4630618117) (lf 7822176177757792567324) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 1004417077253636134) (lf 64325255864371) (lf 64325255864371)) (node (lf 138553297944732) (lf 936839989206581286) (lf 138553297944732) (lf 138553297944732)) (lf 3490079)) (node (node (lf 44533509398541) (lf 9298122875837170237480) (lf 44533509398541) (lf 44533509398541)) (node (lf 1581213) (lf 1004423676470984774) (lf 1581213) (lf 1581213)) (node (lf 7584211047) (lf 1098976173398786098) (lf 7584211047) (lf 7584211047)) (lf 3195235)) (node (node (lf 10537361555) (lf 9150449851752004452406) (lf 10537361555) (lf 10537361555)) (node (lf 5436383245) (lf 990866692060708872) (lf 5436383245) (lf 5436383245)) (lf 1135041812513980628) (lf 819734300642705424)) (node (node (lf 88859811120682653817520134) (lf 1004393985495842824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852433477) (lf 115455700910092) (lf 7852433477) (lf 7852433477)) (lf 1007711) (lf 9150539902853831098384))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 122607492284464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 114356189265962) (lf 1892581) (lf 1892581)) (lf 3309875)) (node (node (lf 5570207763) (lf 8855256906177794457646) (lf 5570207763) (lf 5570207763)) (node (lf 96718788228421268019740704) (lf 1099000918718709842) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129722695729) (lf 9002956965054864048184) (lf 62129722695729) (lf 62129722695729)) (lf 3506545)) (node (node (lf 10537361557) (lf 131953878499386) (lf 10537361557) (lf 10537361557)) (node (lf 114912858267791) (lf 91266444738572) (lf 114912858267791) (lf 114912858267791)) (lf 9150697582724241866934) (lf 7895909104260166680592)) (node (node (lf 31338833174537) (lf 105013292728332) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 945837291111579668) (lf 1761367) (lf 1761367)) (lf 1958111) (lf 783718697226534936))) (node (node (node (lf 11342585993) (lf 6862972514117985091624) (lf 11342585993) (lf 11342585993)) (node (lf 35737953542185) (lf 97863783407666) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693637) (lf 1098979471933243440) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 46732801155093) (lf 119858445107246) (lf 46732801155093) (lf 46732801155093)) (node (lf 15503843527) (lf 936823494652559368) (lf 15503843527) (lf 15503843527)) (node (lf 8255332403) (lf 114356189265988) (lf 8255332403) (lf 8255332403)) (lf 3473789)) (node (node (lf 1319055) (lf 7896161339924160348238) (lf 1319055) (lf 1319055)) (node (lf 102157552558725185994768402) (lf 828760191729549324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056315) (lf 6862972500923845558288)) (node (node (lf 91277957943850287122169870) (lf 122608834625548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 189121772027928) (lf 1098959680724041748) (lf 189121772027928) (lf 189121772027928)) (lf 3162371) (lf 100059182432280)))) (node (node (node (node (lf 1138821) (lf 14227767320) (lf 1138821) (lf 1138821)) (node (lf 30240126951443) (lf 909808494965243924) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241869853) (lf 828753595465138214) (lf 6241869853) (lf 6241869853)) (lf 3293461)) (node (node (lf 9731956871) (lf 7896071247040891846696) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 120952655151172) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860028456) (lf 134148204101680) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3277139)) (node (node (lf 14429642887) (lf 1080980466318344244) (lf 14429642887) (lf 14429642887)) (node (lf 8634058124478159274122) (lf 8117396129536604045320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389332) (lf 945870278205522000) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 14227767331)) (node (node (lf 105563922071696) (lf 131956025983066) (lf 105563922071696) (lf 105563922071696)) (node (lf 5704933445) (lf 909835981346619404) (lf 5704933445) (lf 5704933445)) (lf 16980599005) (lf 102264245534736))) (node (node (node (lf 1220741) (lf 7084333436405832597532) (lf 1220741) (lf 1220741)) (node (lf 11363716797751741530132) (lf 122606687453222) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778319) (lf 1098969576329019430) (lf 778319) (lf 778319)) (lf 3309863)) (node (node (lf 82209907429036952849072140) (lf 138549740404776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 532543) (lf 1004418179181199434) (lf 532543) (lf 532543)) (node (lf 16175194347) (lf 945857082321043512) (lf 16175194347) (lf 16175194347)) (lf 3178857)) (node (node (lf 14698111123) (lf 119858981978166) (lf 14698111123) (lf 14698111123)) (node (lf 7315628101) (lf 828743699054886924) (lf 7315628101) (lf 7315628101)) (lf 8121147447) (lf 963849490866044944)) (node (node (lf 127005875314855) (lf 1004400582565707784) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 7248609292) (lf 51132995510293) (lf 51132995510293)) (lf 115457138689183988937637950) (lf 9150548910053085855760))) (node (node (node (lf 13745036271623) (lf 8855392004271011168284) (lf 13745036271623) (lf 13745036271623)) (node (lf 9076653868811560468630) (lf 14965833776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 828760191729549360) (lf 1925351) (lf 1925351)) (lf 3506485)) (node (node (lf 10403094675) (lf 8855274920576303972398) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 12818677864) (lf 565315) (lf 565315)) (node (lf 111225898279995991999184976) (lf 101162318364728) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3277173)) (node (node (lf 121506840682645) (lf 7896161332227578953792) (lf 121506840682645) (lf 121506840682645)) (node (lf 8781650092016033906830) (lf 114354578341900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121131065) (lf 6420223621556246741008)) (node (node (lf 57727649128457) (lf 122606686879756) (lf 57727649128457) (lf 57727649128457)) (node (lf 135804116164807) (lf 1098959680723877908) (lf 135804116164807) (lf 135804116164807)) (lf 8658067569) (lf 11274616856))) (node (node (node (lf 2885804043) (lf 95668786282536) (lf 2885804043) (lf 2885804043)) (node (lf 66524279119913) (lf 122607895085112) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274567) (lf 120952453627952) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 9150666020136072118318) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15503777927) (lf 666607514862911496) (lf 15503777927) (lf 15503777927)) (node (lf 16443662547) (lf 115455969345604) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 1269903) (lf 119860592590926) (lf 1269903) (lf 1269903)) (node (lf 120410953392339) (lf 891813885987192844) (lf 120410953392339) (lf 120410953392339)) (lf 16980599019) (lf 95667175669776)) (node (node (lf 130854635823270) (lf 122609640030220) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794139) (lf 8117513229723985657876) (lf 1794139) (lf 1794139)) (lf 3285391) (lf 131948911951896)))) (node (node (node (node (lf 1204359) (lf 14630469656) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 122606686912550) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369885) (lf 828753598149492774) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 11745222791) (lf 9298023796645367906344) (lf 11745222791) (lf 11745222791)) (node (lf 12550824091) (lf 14966128708) (lf 12550824091) (lf 12550824091)) (node (lf 16040943819) (lf 891810587452407858) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 31337759285257) (lf 16107044916) (lf 31337759285257) (lf 31337759285257)) (node (lf 6241738821) (lf 945830694041976840) (lf 6241738821) (lf 6241738821)) (node (lf 139104664576213) (lf 1098992666073202768) (lf 139104664576213) (lf 139104664576213)) (lf 1117010363385823267)) (node (node (lf 1384581) (lf 138554572243056) (lf 1384581) (lf 1384581)) (node (lf 64327672045651) (lf 990902974870536204) (lf 64327672045651) (lf 64327672045651)) (lf 16980549853) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 864776894657495068) (lf 4764803079) (lf 4764803079)) (node (lf 93694038668630720082395158) (lf 12818350122) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 843877) (lf 97861098684458) (lf 843877) (lf 843877)) (lf 3309867)) (node (node (lf 114909770817673) (lf 864786790262145070) (lf 114909770817673) (lf 114909770817673)) (node (lf 1581247) (lf 122609103372362) (lf 1581247) (lf 1581247)) (node (lf 16040943791) (lf 1098979471933341752) (lf 16040943791) (lf 16040943791)) (lf 3342697)) (node (node (lf 1286173) (lf 9150666024534118629430) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 990873288056143884) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 1134986279256260624)) (node (node (lf 1035927981531660455) (lf 122604673859592) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 121510330785941) (lf 747678906567671828) (lf 121510330785941) (lf 121510330785941)) (lf 2105567) (lf 138548129792016))) (node (node (node (lf 9740061023700435124228) (lf 8855401011470265925660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772813337) (lf 14966161456) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925315) (lf 101159633616944) (lf 1925315) (lf 1925315)) (lf 3522871)) (node (node (lf 14161207443) (lf 7896071250339426730030) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 134148204101727) (lf 1663171) (lf 1663171)) (node (lf 111225898279994892218925104) (lf 108858899480644) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3424633)) (node (node (lf 270351) (lf 117660629778496) (lf 270351) (lf 270351)) (node (lf 62127843434513) (lf 101158828245004) (lf 62127843434513) (lf 62127843434513)) (lf 136905775554745) (lf 7822176171160722800656)) (node (node (lf 11342766217) (lf 14965669900) (lf 11342766217) (lf 11342766217)) (node (lf 1108007568553951382) (lf 7748461254658811691028) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8657969217) (lf 95661001654296))) (node (node (node (lf 111061010333835) (lf 864783491727261736) (lf 111061010333835) (lf 111061010333835)) (node (lf 66524816023577) (lf 105015709368376) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 945864778902454320) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 954848892909928580) (lf 12214255668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1704134) (lf 666607518621007880) (lf 1704134) (lf 1704134)) (node (lf 16846315731) (lf 1098999263142838340) (lf 16846315731) (lf 16846315731)) (lf 3539327)) (node (node (lf 1826959) (lf 117661971955796) (lf 1826959) (lf 1826959)) (node (lf 120410819158163) (lf 990893079265738764) (lf 120410819158163) (lf 120410819158163)) (lf 16846250203) (lf 864770297587728400)) (node (node (lf 26941189333009) (lf 6980100108) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439131) (lf 81371109064724) (lf 121510733439131) (lf 121510733439131)) (lf 3211529) (lf 12214255640))))) (node (node (node (node (node (lf 286725) (lf 954868679756480536) (lf 286725) (lf 286725)) (node (lf 35737416572945) (lf 134153237331980) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191345281055680184474) (lf 91264028901414) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375377)) (node (node (lf 1171471) (lf 7084369471799921393704) (lf 1171471) (lf 1171471)) (node (lf 136902151184553) (lf 122608834625604) (lf 136902151184553) (lf 136902151184553)) (node (lf 66527500754985) (lf 115455969345584) (lf 66527500754985) (lf 66527500754985)) (lf 3293511)) (node (node (lf 3691192343) (lf 954868679756480564) (lf 3691192343) (lf 3691192343)) (node (lf 129207314800843) (lf 828737101985349640) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727329415221) (lf 1098987168515063878) (lf 68727329415221) (lf 68727329415221)) (lf 11677319203)) (node (node (lf 4362346525) (lf 136353669906516) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056162730178) (lf 111055641018380) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 68727329366109) (lf 7822239221555506102288))) (node (node (node (lf 1409359877) (lf 6420223628153316507676) (lf 1409359877) (lf 1409359877)) (node (lf 133053122240658) (lf 91265841004582) (lf 133053122240658) (lf 133053122240658)) (node (lf 138553297944788) (lf 1098969576328691750) (lf 138553297944788) (lf 138553297944788)) (lf 3359007)) (node (node (lf 26939175854089) (lf 9298113868637915480104) (lf 26939175854089) (lf 26939175854089)) (node (lf 1532061) (lf 134148203995204) (lf 1532061) (lf 1532061)) (node (lf 13429788193594314408036) (lf 97863514751026) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163)) (node (node (lf 3959660571) (lf 7822284278442500816950) (lf 3959660571) (lf 3959660571)) (node (lf 7315480589) (lf 909801898767892488) (lf 7315480589) (lf 7315480589)) (node (lf 1135043461982863588) (lf 1098999263142936668) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 756683904919994384)) (node (node (lf 30239724216359) (lf 74773166129160) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241820741) (lf 990906273405468684) (lf 6241820741) (lf 6241820741)) (lf 1056863) (lf 7896161305839299887120))) (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (node (lf 101717107859607) (lf 12818677802) (lf 101717107859607) (lf 101717107859607)) (node (lf 843811) (lf 6979878954) (lf 843811) (lf 843811)) (lf 3211569)) (node (node (lf 114359947894920) (lf 1135002771930906670) (lf 114359947894920) (lf 114359947894920)) (node (lf 11806492703664705568816) (lf 1004423677276291154) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129856946225) (lf 936849884811231288) (lf 62129856946225) (lf 62129856946225)) (lf 3408241)) (node (node (lf 10478164982626875818004) (lf 116560715481146) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 131405666967755) (lf 828753594659684364) (lf 131405666967755) (lf 131405666967755)) (lf 16577781975) (lf 6862891436130552741904)) (node (node (lf 31339370061863) (lf 74774039224328) (lf 31339370061863) (lf 31339370061863)) (node (lf 134154714497172) (lf 828743699055116308) (lf 134154714497172) (lf 134154714497172)) (lf 2023663) (lf 10469212184))) (node (node (node (lf 11342520455) (lf 9150666010240467468316) (lf 11342520455) (lf 11342520455)) (node (lf 31339772715033) (lf 1004423675128807474) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852597349) (lf 990893079265738800) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1220629) (lf 116559910174766) (lf 1220629) (lf 1220629)) (node (lf 12027736546106338197510) (lf 828737101985054728) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990771) (lf 111057922768964) (lf 1990771) (lf 1990771)) (lf 3375485)) (node (node (lf 86441664369572614215221262) (lf 136352327729216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131955422773392) (lf 6979715084) (lf 131955422773392) (lf 131955422773392)) (lf 136905708437688) (lf 9297915697060171284496)) (node (node (lf 10994736881380117200906) (lf 6375899148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120885273) (lf 990873288056537108) (lf 8120885273) (lf 8120885273)) (lf 17249018049) (lf 1080959575597105176)))) (node (node (node (node (lf 286739) (lf 1116998268757737496) (lf 286739) (lf 286739)) (node (lf 11216124826914795094032) (lf 81370236354580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 1098969576328527910) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 5301739535) (lf 102265856147496) (lf 5301739535) (lf 5301739535)) (node (lf 136351858475176) (lf 114355585286212) (lf 136351858475176) (lf 136351858475176)) (node (lf 13282160193960349040680) (lf 1098999263142838320) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490127)) (node (node (lf 12282159251) (lf 963883575726948404) (lf 12282159251) (lf 12282159251)) (node (lf 981897982089117834) (lf 801715505026449416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727329300533) (lf 990902975944425546) (lf 68727329300533) (lf 68727329300533)) (lf 13087719478)) (node (node (lf 10805813393) (lf 131955757547606) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056095482002) (lf 6979878924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025499227553884) (lf 7084387473004291375120))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412501) (lf 1004418176765280294) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553297895580) (lf 9002947947960004640806) (lf 138553297895580) (lf 138553297895580)) (lf 3162407)) (node (node (lf 44533509398537) (lf 119858042454056) (lf 44533509398537) (lf 44533509398537)) (node (lf 2072769) (lf 108858899685446) (lf 2072769) (lf 2072769)) (node (lf 7584211023) (lf 891813885987291192) (lf 7584211023) (lf 7584211023)) (lf 3260771)) (node (node (lf 10537361547) (lf 113261912113206) (lf 10537361547) (lf 10537361547)) (node (lf 7315628113) (lf 74774039298056) (lf 7315628113) (lf 7315628113)) (lf 1135043461982748884) (lf 837748699420622864)) (node (node (lf 100617059377319) (lf 122604673646600) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704818709) (lf 115455969345548) (lf 5704818709) (lf 5704818709)) (lf 974959) (lf 9298113855443775946768))) (node (node (node (lf 13355901063) (lf 8855301932278463594524) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 105015708942384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 1098992666072973354) (lf 1925349) (lf 1925349)) (lf 3375413)) (node (node (lf 3422773267) (lf 9150404811357684154414) (lf 3422773267) (lf 3422773267)) (node (lf 12953526433) (lf 120953527591004) (lf 12953526433) (lf 12953526433)) (node (lf 62129722499121) (lf 990893080071340088) (lf 62129722499121) (lf 62129722499121)) (lf 3539313)) (node (node (lf 121506572230805) (lf 136351925076026) (lf 121506572230805) (lf 121506572230805)) (node (lf 131405666967695) (lf 91266713174028) (lf 131405666967695) (lf 131405666967695)) (lf 2039929) (lf 85771570872336)) (node (node (lf 57728185999399) (lf 81370235961356) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839151175) (lf 990873288056373268) (lf 5839151175) (lf 5839151175)) (lf 1958079) (lf 92362466721816))) (node (node (node (lf 756683911430455428) (lf 7084333443002902364200) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737953542169) (lf 122607492759602) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 111055641018416) (lf 7852564549) (lf 7852564549)) (lf 3473729)) (node (node (lf 46732801187861) (lf 131953073193006) (lf 46732801187861) (lf 46732801187861)) (node (lf 13893165191) (lf 990866690986311688) (lf 13893165191) (lf 13893165191)) (node (lf 7718199347) (lf 114356457701444) (lf 7718199347) (lf 7718199347)) (lf 3506557)) (node (node (lf 1564833) (lf 116562057658446) (lf 1564833) (lf 1564833)) (node (lf 102158438002440724053245970) (lf 97863783038988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615707) (lf 7084333429808762830864)) (node (node (lf 91277957943850287122137102) (lf 111057050353676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1549304248285167640) (lf 909808495837659156) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3187075) (lf 105557411659800)))) (node (node (node (node (lf 1204357) (lf 1117009263874179096) (lf 1204357) (lf 1204357)) (node (lf 32439150206995) (lf 81371108990996) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725718605853) (lf 7305739406784581795878) (lf 68725718605853) (lf 68725718605853)) (lf 3326229)) (node (node (lf 11745239183) (lf 105564391079976) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957909034) (lf 122610311200836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925227) (lf 828760192534904882) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 14429905047) (lf 981902372551442484) (lf 14429905047) (lf 14429905047)) (node (lf 5436432453) (lf 828737105206640648) (lf 5436432453) (lf 5436432453)) (node (lf 112434528969722038816768052) (lf 990906274479308880) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 14227767363)) (node (node (lf 319523) (lf 136354072559706) (lf 319523) (lf 319523)) (node (lf 7852433491) (lf 108858899480588) (lf 7852433491) (lf 7852433491)) (lf 141304224719069) (lf 8855274904083629555728))) (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (node (lf 1387172460663054356) (lf 1099000915765919782) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1827035) (lf 97859890708522) (lf 1827035) (lf 1827035)) (lf 3424553)) (node (node (lf 82209907429036952849072136) (lf 9150666016837537234984) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516155) (lf 990902975072010314) (lf 516155) (lf 516155)) (node (lf 16175194343) (lf 990893079265837112) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 12550627467) (lf 131953610063926) (lf 12550627467) (lf 12550627467)) (node (lf 6241689613) (lf 81368424022028) (lf 6241689613) (lf 6241689613)) (lf 7986896951) (lf 9663873040)) (node (node (lf 100617059360903) (lf 1004403881100640264) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 134148204068876) (lf 64327672045589) (lf 64327672045589)) (lf 2105595) (lf 119856431841296))) (node (node (node (lf 13745036271621) (lf 9150539909450900865052) (lf 13745036271621) (lf 13745036271621)) (node (lf 1515577) (lf 122608834625584) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 97861098684464) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 12013707411) (lf 9150422825756193669166) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 7248609375) (lf 581699) (lf 581699)) (node (lf 111225344864161882050265136) (lf 1098979471933636664) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3309941)) (node (node (lf 14832378013) (lf 116561118134336) (lf 14832378013) (lf 14832378013)) (node (lf 1712209) (lf 6979665932) (lf 1712209) (lf 1712209)) (lf 8658034793) (lf 756683905725431824)) (node (node (lf 57728185999369) (lf 12818137100) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211661586583) (lf 801722102096216084) (lf 118211661586583) (lf 118211661586583)) (lf 8658067521) (lf 1080956277062172696))) (node (node (node (lf 5033517067) (lf 8855220874082240544808) (lf 5033517067) (lf 5033517067)) (node (lf 66524279119897) (lf 1004411580903374904) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 6979878960) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 117108525670547) (lf 9298276001523035996206) (lf 117108525670547) (lf 117108525670547)) (node (lf 127008023109831) (lf 666607516205088776) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443662515) (lf 1098993765584617540) (lf 16443662515) (lf 16443662515)) (lf 3408255)) (node (node (lf 1237135) (lf 131955220676686) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 909828284765110284) (lf 133605092925651) (lf 133605092925651)) (lf 16980599003) (lf 8855220860888101011472)) (node (node (lf 130854635823246) (lf 120952655151116) (lf 130854635823246) (lf 130854635823246)) (node (lf 104576584825608357357895706) (lf 945837292588253204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293443) (lf 136347495333912)))) (node (node (node (node (lf 1204363) (lf 16107044888) (lf 1204363) (lf 1204363)) (node (lf 133602945163411) (lf 122606686961702) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766869) (lf 936839987327434790) (lf 139103053766869) (lf 139103053766869)) (lf 3391773)) (node (node (lf 13892968591) (lf 113260972589096) (lf 13892968591) (lf 13892968591)) (node (lf 16845856947) (lf 12818677828) (lf 16845856947) (lf 16845856947)) (node (lf 16846250187) (lf 909824986230325298) (lf 16846250187) (lf 16846250187)) (lf 3293529)) (node (node (lf 1677893641) (lf 16643981364) (lf 1677893641) (lf 1677893641)) (node (lf 7315480645) (lf 990866690986770440) (lf 7315480645) (lf 7315480645)) (node (lf 139104933028069) (lf 9003002015344788996178) (lf 139104933028069) (lf 139104933028069)) (lf 14631329882)) (node (node (lf 1876137) (lf 138555109113976) (lf 1876137) (lf 1876137)) (node (lf 51132995624981) (lf 111057654333452) (lf 51132995624981) (lf 51132995624981)) (lf 1153060609606975708) (lf 8855301925681393827856))) (node (node (node (lf 4765048839) (lf 10469408796) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 6375899178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 101159633616938) (lf 942181) (lf 942181)) (lf 3326251)) (node (node (lf 87970662170760) (lf 954858784151732270) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564859) (lf 1099000918181838922) (lf 1564859) (lf 1564859)) (node (lf 16040911023) (lf 891813888537444408) (lf 16040911023) (lf 16040911023)) (lf 3178861)) (node (node (lf 15944730714125) (lf 9298276005921082507318) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929465414) (lf 81370839941132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712130775) (lf 6198808649475800924176)) (node (node (lf 1035923583082487942) (lf 1004411577682149384) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134704470319253) (lf 9002758786880050085908) (lf 134704470319253) (lf 134704470319253)) (lf 2105535) (lf 9150666003643397701648))) (node (node (node (lf 9740061028098481635332) (lf 119857237147676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279136309) (lf 134155384815664) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 891813885987192880) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 12013756563) (lf 105564793733166) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 134155384815724) (lf 1728707) (lf 1728707)) (node (lf 17181843694) (lf 936859778536783940) (lf 17181843694) (lf 17181843694)) (lf 3449251)) (node (node (lf 221207) (lf 8855401031261475225664) (lf 221207) (lf 221207)) (node (lf 7583965201) (lf 4563795980) (lf 7583965201) (lf 7583965201)) (lf 141303956283577) (lf 7895963147455695224848)) (node (node (lf 101716168335497) (lf 122607492284428) (lf 101716168335497) (lf 101716168335497)) (node (lf 1108007568553853078) (lf 828743702544842772) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050873) (lf 819750793317302296))) (node (node (node (lf 1140957195) (lf 954855485616848936) (lf 1140957195) (lf 1140957195)) (node (lf 66524279021593) (lf 122607895412792) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577781959) (lf 108858899480624) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 116558702747794) (lf 1080963973643681844) (lf 116558702747794) (lf 116558702747794)) (node (lf 1622152) (lf 666607518889443336) (lf 1622152) (lf 1622152)) (node (lf 16846315699) (lf 7248609348) (lf 16846315699) (lf 16846315699)) (lf 1597464)) (node (node (lf 8191210140627507527822) (lf 9150548947436481200212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133604958691475) (lf 101162049536012) (lf 133604958691475) (lf 133604958691475)) (lf 16846250171) (lf 954842291477315600)) (node (node (lf 62125695688745) (lf 14966128652) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139083) (lf 1098959680724336660) (lf 138003542139083) (lf 138003542139083)) (lf 3260681) (lf 1080963973643681816))))) (node (node (node (node (node (lf 90119) (lf 963875879145439256) (lf 90119) (lf 90119)) (node (lf 62126769446953) (lf 134148203995148) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956933029675162) (lf 945847186716229670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913)) (node (node (lf 1140973579) (lf 100066832859176) (lf 1140973579) (lf 1140973579)) (node (lf 105565532897448) (lf 111057050353732) (lf 105565532897448) (lf 105565532897448)) (node (lf 66528037642341) (lf 1098993765584617520) (lf 66528037642341) (lf 66528037642341)) (lf 3359055)) (node (node (lf 5838675991) (lf 12885426228) (lf 5838675991) (lf 5838675991)) (node (lf 129206509461643) (lf 74771354484744) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867093) (lf 8117504252211544850506) (lf 68727597867093) (lf 68727597867093)) (lf 11677491246)) (node (node (lf 2214797329) (lf 138552693194836) (lf 2214797329) (lf 2214797329)) (node (lf 8043744303020015894674) (lf 114354578554892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852675792889672658419804) (lf 100065222246416))) (node (node (node (lf 4630585349) (lf 756690502795198492) (lf 4630585349) (lf 4630585349)) (node (lf 133053390676114) (lf 122606687125542) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510666338460) (lf 9002902911963730853926) (lf 121510666338460) (lf 121510666338460)) (lf 3408159)) (node (node (lf 26939175837705) (lf 117659019165736) (lf 26939175837705) (lf 26939175837705)) (node (lf 2072763) (lf 134155384815684) (lf 2072763) (lf 2072763)) (node (lf 1957999) (lf 1098976173398458418) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 6107144219) (lf 105565330604086) (lf 6107144219) (lf 6107144219)) (node (lf 6241787973) (lf 936823496263729160) (lf 6241787973) (lf 6241787973)) (node (lf 1135043461982863572) (lf 1098999263142969436) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 783705503086870544)) (node (node (lf 88859811120685952419553314) (lf 122604673400840) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7852499029) (lf 114356189265932) (lf 7852499029) (lf 7852499029)) (lf 1007735) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 8855274910680699322396) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 14966161450) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 7248314410) (lf 942187) (lf 942187)) (lf 3244337)) (node (node (lf 1204243) (lf 7084369475098456277038) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 115455969452114) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129856913457) (lf 9002947957855609290808) (lf 62129856913457) (lf 62129856913457)) (lf 3457393)) (node (node (lf 10478164982626875817996) (lf 117660227125306) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 114912858300559) (lf 91264028819468) (lf 114912858300559) (lf 114912858300559)) (lf 16577781943) (lf 7084252365015470014480)) (node (node (lf 26940786663433) (lf 122604674187272) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653364884) (lf 81368424251412) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023647) (lf 1080949679992307736))) (node (node (node (lf 9731907717) (lf 9298239962830412316700) (lf 9731907717) (lf 9731907717)) (node (lf 66524279136297) (lf 105015306682418) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258181) (lf 101162049536048) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 29139004497941) (lf 8855392014166615818286) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736550504384708614) (lf 74771354189832) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679251) (lf 1098989367538040900) (lf 7852679251) (lf 7852679251)) (lf 3391869)) (node (node (lf 1319067) (lf 138551351017536) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 7248150540) (lf 1728595) (lf 1728595)) (lf 140754200477880) (lf 783705503489703952)) (node (node (lf 1433647) (lf 14965833740) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 81370840334356) (lf 8120868889) (lf 8120868889)) (lf 17248952513) (lf 1116988373152940056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954876376337989656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 122605479165972) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 6789203551122010554406) (lf 68725718605909) (lf 68725718605909)) (lf 3178773)) (node (node (lf 5301985295) (lf 9297996775047603634216) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780456) (lf 115455096930372) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 13282196222757368004648) (lf 7248609328) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162451)) (node (node (lf 14429642899) (lf 13825065012) (lf 14429642899) (lf 14429642899)) (node (lf 1053955576127045770) (lf 828737102790721544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329169461) (lf 111057923014730) (lf 68727329169461) (lf 68727329169461)) (lf 13087752250)) (node (node (lf 12953329821) (lf 136353804124246) (lf 12953329821) (lf 12953329821)) (node (lf 1744981) (lf 7248314380) (lf 1744981) (lf 1744981)) (lf 139105067245789) (lf 7822257235954015617040))) (node (node (node (lf 10000343173) (lf 8855193845887406506012) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864341) (lf 1004423674323501094) (lf 64325255864341) (lf 64325255864341)) (node (lf 778331) (lf 9002956955159259398182) (lf 778331) (lf 778331)) (lf 3211559)) (node (node (lf 82208726765350394861289480) (lf 131952670539816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2072733) (lf 122608834936902) (lf 2072733) (lf 2072733)) (node (lf 7584210991) (lf 909828284765208632) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 14698127515) (lf 116560447045686) (lf 14698127515) (lf 14698127515)) (node (lf 6241787917) (lf 1098953083654602760) (lf 6241787917) (lf 6241787917)) (lf 2023543) (lf 864770297587499024)) (node (node (lf 96218610196615) (lf 122604673695752) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852433429) (lf 120953259130892) (lf 7852433429) (lf 7852433429)) (lf 974943) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 12818350128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 7248609322) (lf 1990885) (lf 1990885)) (lf 3391797)) (node (node (lf 5570453523) (lf 7084387489496965791790) (lf 5570453523) (lf 5570453523)) (node (lf 17248559289) (lf 122610311331932) (lf 17248559289) (lf 17248559289)) (node (lf 70926084153393) (lf 990893080339775544) (lf 70926084153393) (lf 70926084153393)) (lf 3178869)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (node (lf 131405532717255) (lf 101158828195852) (lf 131405532717255) (lf 131405532717255)) (lf 8121131113) (lf 9150287701274697891856)) (node (node (lf 57727112241161) (lf 122605478772748) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839151127) (lf 81370840170516) (lf 5839151127) (lf 5839151127)) (lf 9445859000902036996286) (lf 819747494782369816))) (node (node (node (lf 1138699) (lf 7822203205952626606120) (lf 1138699) (lf 1138699)) (node (lf 66524816023605) (lf 1099000916571226162) (lf 66524816023605) (lf 66524816023605)) (node (lf 2007269) (lf 114354578554928) (lf 2007269) (lf 2007269)) (lf 3506497)) (node (node (lf 83418980732527781374738436) (lf 136351119769646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15503909063) (lf 74773770108936) (lf 15503909063) (lf 15503909063)) (node (lf 16577896691) (lf 990907372917112900) (lf 16577896691) (lf 16577896691)) (lf 3539325)) (node (node (lf 1826977) (lf 9150539936938691559502) (lf 1826977) (lf 1826977)) (node (lf 102158438020455122562727954) (lf 1098976173398310924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615675) (lf 7822203192758487072784)) (node (node (lf 131403384938639) (lf 114355585286156) (lf 131403384938639) (lf 131403384938639)) (node (lf 189124053745688) (lf 936830093333495828) (lf 189124053745688) (lf 189124053745688)) (lf 3195139) (lf 116553870114840)))) (node (node (node (node (lf 1597573) (lf 1135023662652096536) (lf 1597573) (lf 1597573)) (node (lf 92487031301390908245950482) (lf 122605479493652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369941) (lf 7674674288259443916838) (lf 8389369941) (lf 8389369941)) (lf 3408153)) (node (node (lf 13892722831) (lf 8855301938875533361192) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957909018) (lf 12818645060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315742763) (lf 828760194950823986) (lf 7315742763) (lf 7315742763)) (lf 3178841)) (node (node (lf 963870385950048390) (lf 14362001460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7315529803) (lf 828737105475076104) (lf 7315529803) (lf 7315529803)) (node (lf 139104933028083) (lf 114356457898064) (lf 139104933028083) (lf 139104933028083)) (lf 14228676692)) (node (node (lf 352291) (lf 138553095848026) (lf 352291) (lf 352291)) (node (lf 5704933397) (lf 936859778536783884) (lf 5704933397) (lf 5704933397)) (lf 17249050869) (lf 7822284257551779889168))) (node (node (node (lf 1543577607) (lf 8855220867485170778140) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 105015306240042) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 101158828245034) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 82209907429036952849055752) (lf 9298275998224501112872) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516151) (lf 1004423676739420234) (lf 516151) (lf 516151)) (node (lf 16175194319) (lf 101162049634360) (lf 16175194319) (lf 16175194319)) (lf 3228009)) (node (node (lf 14698111115) (lf 136351656640566) (lf 14698111115) (lf 14698111115)) (node (lf 7315431437) (lf 909808493555515404) (lf 7315431437) (lf 7315431437)) (lf 7986667575) (lf 1080943082922508304)) (node (node (lf 127005875364007) (lf 105012487815176) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 134148204101644) (lf 64327135043605) (lf 64327135043605)) (lf 2105591) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 9298113862040845713436) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737953558581) (lf 122609505796144) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 97863514603568) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 14161191059) (lf 9297996778346138517550) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 14966161512) (lf 680003) (lf 680003)) (node (lf 111225898279995991998988336) (lf 1098979471933669432) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3252619)) (node (node (lf 14832345237) (lf 8855392024062220468288) (lf 14832345237) (lf 14832345237)) (node (lf 7583965263) (lf 7248101388) (lf 7583965263) (lf 7583965263)) (lf 8121032761) (lf 6862945479326081286160)) (node (node (lf 10920940896786378440712) (lf 14965620748) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1108007568553951430) (lf 828743699860488212) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034801) (lf 1116985074618007576))) (node (node (node (lf 13624270987) (lf 9297942731852075089960) (lf 13624270987) (lf 13624270987)) (node (lf 35737953443865) (lf 1004417078461595704) (lf 35737953443865) (lf 35737953443865)) (node (lf 6912794663) (lf 7248314416) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 117108525670533) (lf 864791188308672564) (lf 117108525670533) (lf 117108525670533)) (node (lf 8486466157489704943750) (lf 7748299118475156291592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 120953259130948) (lf 16577880275) (lf 16577880275)) (lf 3441023)) (node (node (lf 1826967) (lf 136353267253326) (lf 1826967) (lf 1826967)) (node (lf 118211795902611) (lf 936849882931986444) (lf 118211795902611) (lf 118211795902611)) (lf 16846315739) (lf 9150368766067990708240)) (node (node (lf 1071961176664227982) (lf 122610311200780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 9002956945263654748180) (lf 121510733439179) (lf 121510733439179)) (lf 3318163) (lf 864791188308672536)))) (node (node (node (node (lf 1597587) (lf 16643981336) (lf 1597587) (lf 1597587)) (node (lf 133603213598867) (lf 1004400584578973734) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733455517) (lf 945847186716393510) (lf 121510733455517) (lf 121510733455517)) (lf 3440925)) (node (node (lf 7600842263877932630150) (lf 116559507521576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998078618) (lf 7248535620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 137454927306954) (lf 936846584397201458) (lf 137454927306954) (lf 137454927306954)) (lf 3342681)) (node (node (lf 3825410069) (lf 16912449588) (lf 3825410069) (lf 3825410069)) (node (lf 5033730061) (lf 74773770567688) (lf 5033730061) (lf 5033730061)) (node (lf 139104933028053) (lf 115455969525842) (lf 139104933028053) (lf 139104933028053)) (lf 16644595832)) (node (node (lf 15369314437) (lf 9298276037806919712880) (lf 15369314437) (lf 15369314437)) (node (lf 64327135158341) (lf 111057922768908) (lf 64327135158341) (lf 64327135158341)) (lf 1056891) (lf 9150449830861283524624))) (node (node (node (lf 9597689991) (lf 1080949679992504348) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 14965833770) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 936849882931986474) (lf 876647) (lf 876647)) (lf 3359023)) (node (node (lf 114358941237384) (lf 963865983540690990) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564855) (lf 1004423677142073424) (lf 1564855) (lf 1564855)) (node (lf 16040714415) (lf 8117477220718175928376) (lf 16040714415) (lf 16040714415)) (lf 3195245)) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644900102929465358) (lf 81371108376588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712130743) (lf 6420169578360718196752)) (node (node (lf 1035927981128999046) (lf 1004418174752014344) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134705007206549) (lf 81367082024980) (lf 134705007206549) (lf 134705007206549)) (lf 2056439) (lf 9298275985030361579536))) (node (node (node (lf 9740061028098951421958) (lf 131951865233436) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 35737953558569) (lf 105015306387506) (lf 35737953558569) (lf 35737953558569)) (node (lf 1089999768121016514) (lf 909828284765110320) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391803)) (node (node (lf 14161240211) (lf 8855301942174068244526) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 666607512983797768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175186128) (lf 945866977925742660) (lf 16175186128) (lf 16175186128)) (lf 3473785)) (node (node (lf 221199) (lf 9150548936441364922432) (lf 221199) (lf 221199)) (node (lf 16174948559) (lf 111055640854540) (lf 16174948559) (lf 16174948559)) (lf 140754200477940) (lf 92368640737296)) (node (node (lf 12416524425) (lf 105015708942348) (lf 12416524425) (lf 12416524425)) (node (lf 9076798001593970114710) (lf 9002839851673342902292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050865) (lf 864786790262095896))) (node (node (node (lf 1140957189) (lf 11274715176) (lf 1140957189) (lf 1140957189)) (node (lf 106115288719529) (lf 1099000916973879352) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781927) (lf 990902974870536240) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 116558232961156) (lf 1116992771199516724) (lf 116558232961156) (lf 116558232961156)) (node (lf 1704072) (lf 6789149491433807593480) (lf 1704072) (lf 1704072)) (node (lf 16309182643) (lf 134148204068932) (lf 16309182643) (lf 16309182643)) (lf 13087506460)) (node (node (lf 1318945) (lf 119860995244116) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 101162317971468) (lf 133605361377491) (lf 133605361377491)) (lf 16846119099) (lf 9664102416)) (node (node (lf 35737416622097) (lf 12818677772) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733373595) (lf 1098959680724369428) (lf 121510733373595) (lf 121510733373595)) (lf 3293449) (lf 1116992771199516696))))))
set_option maxRecDepth 524288 in
private def p22864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab637986ac8beb1bcc2fa46a18de61a82343c6f30d0d1976379865c8cab1bcc32a46c38d861b4a34dc6c30d35191e36b86468d331b8c34c46458dc61912354c6e10d5117ae37085ea8d1f1b8434745b38df616ca378c6f50b651ac637c85b28d5f1bdc2d946ad8de216ca224c6ad08911aae35584488d531aa4224462b8d621122314c6af0891059631581648c4b18a40b245f58c4a0592007c5f5001d17be2f7800e8bd717ac0074297856a0a5a14cc2b505310f4621883d0867b10cc19e434188660d021b7c2d706dd34ae1d68d2a820310d40804dcf83b6373a6e4c2dd1b91360e0c88d829af713fc6bd4d6b856a35aa2fdc2d50bf517de16085f683e70b040f9435388720d4a201c43508050c4e16d8312861b0b6c186430b85b60c2a126c2bf0499094615f825084a70afc129438585ba0e1214fc2bd053d0e3616e838c870f0b741c343df886e0f7a1eec43707b90f6e21b83da84970afc125424f857e093a296c0990a590bde16c82f6861f0b6c187431185b60c421c5c2dd07150f5e21b83d687b310dc1ec440b886a102a203c435080d101621a8404881310d42044df185b237c26dfc2dd1b7d381e2378d7c9aaf10dc6ab4d59857e356230cc6dd0c3138160af81429c0734f417e46278c4e0592700c02d05bd37fe22a85248c6b1b7431a46598dba19626fec693042d37ee25c84dc9bf306e40dd80110896068236ac51505be19ec36a4df78c261b526fac47f0ac137ce021804f05f907be2e781ef02f937c6027848105ed026e04d809900410b7e16982de9bdf0e541d783ab17c50e2616e838897770ebc1d58bba9bdb06146f5c125028937a61d18cee9bcf0edc1d18cf09bcb04dc048817c8c4719cc3114de387ce0f8440c4de1896a12cc22f46db8dba1b6a6efcddf1bc21f4413187ce9bc309ec13488849bbf09f413382790fed2e8618e8337174137765f5839719e9376e5fc8cfb074234726ecc5b70b7e16726e5c2d3005a03c46c782de871313fc1c4492b9256372a6ebc4370a8a0bbc1ee4dd598f22f4c1d08c86871303841c44dd39146205402b87aa9ba30bf417f834305ed373e018804300d9373624b80710892078c358863d8cca18f2495c92b04ee0984444492b913209944954dcb8ffe1f5c12f880c9b93035c1c54dc79b7a37026e2c02f01f6370e00d806c9b83010c0df4dbf886a10dc1c24dbd88fe11ec2e742178332085a6ddc20311c136e616e80d7071135a62ef8d689b6f0b741c44db580ba36ce35c85ff8d4a17fa0f6c08b03d936c62e885090b1536be0c680c083ef0b040fb4dad88ce123a6d5c1f31b5312f425d845e9b4f065c03881e49b4b0bfc17e834905ed2e6e090811d1665242e4858b9b17160c745d84b9b92162e6c18d8b8e9b47119c16f4b9b8642242e5cf8b9b06662e12054c90b160a02a45ad490b815602b457248ff978a047458247f59a761fd448588f704f623fa485c26104d2242a3facd3b0fea1fac13187ec9b4300cc07c4d9f8b7e16d42b34d9d83a6071c5a54b0396062c2c0e48b2c9b37174c2c54d99980a073c63a4d97857a13c427a829e9b2b0c8c18f8cf88cf71a9433d4d9388de1492309c6a50c25364613e85149b1f19f430ac6650c293636199833515e1362e22984550b013626226844f0b0134f62408d3c9b0f03b40a24d85895e0ae4101808b03d51b1637386e90d89360e04a80c09b031754163460f89d20ebc06480f1042e0314307464985b210e421b82f680eb01d40f140c58dc2192205fc0c502d602fa6bfc11d178d35f601981a08edb07f4103876c9af703841c6423d856e08f22b4c5690ced35e616c8049013a0bda10ec0211a820874127463f8de618fa30ec6e90c3935c624d84c085a30aec2f2828105a12e5e5cb8ced1ae233725cbcb97063e0c745d44b979a120cdc5cb4d77893a0c2c2bb845e9aeb0aec1684d7382be02ca6b8c325063a2e1a6b7cd6f19da0cd45d44d6f86660ce45c34d6d98560cdc5a44ba5974a345419b8ce89ad715c409482969ad312cc2e74d67834200cc1e44d6589fe03841124d63812a35860c880bc9abf13bc22f853b0a5117ee23b803d05cd15a637185fa8acb15a42db85649abb177c2ce4d5b8bda19d2360c6d70d8135662a48115049d355e2a4811507b5184636186108da305ac0b481f70b8a09422fbc4b903ed04062ba840681fb040400a80fc89c7355407c44df89be16e427145f188ca17ec2ff85f10bee1b4435c85150882123a6aac0d301a205f2349c6490dc21b3a316c6930c5907d616081f49aa710e425f83529aa31acc2474d4b88de33fa342c6a50d0919fe0528d4a8bdb17b433f4005800a000423a81a89a9f19fc349c6e10d6518de37086368be717cc3494d4d891e1ad62f886b48d0317c43404d4b804e008c5ae462f8dc618ba0f8c2c103e1352631786e30c71351e370862c9a8b11d424746098d9218226a1c10f022600826a0c111021a008269fc08b03fe02d269ec04f037d0b2615982c88a5b16f42dc81f48a4f14b422785269a7734ec69e827504ba1fda69ecd3b1256096c4064d3b84de095c13687fe9a7313442668cd29a6f035427a82249a6b34d46608337195d34d6192831f197134ce2de85bb029a054c0be4d3181aa008422e82269a5f08043b5c20b0ed534b6023804b02f91dde100820b0eed34ae1c983a517e5) (q (ReplayFast.packedGroup 6 0xafc551846b14462b62785c4e504452a8e1078aa29ce30af415f8e708a2b154428a4f09823e03c2783cf07004e008c4f14f07936e00ac4d14f0588e61232781c20304161f7a76cc4f31b6d274676c89d09e03180402e4ee3857a0afc3c0879504221e2276ccee31db103ee0ab80fa9dff082c10188d8870b0fdc1c24ebb9d7621e277ec03b00b93bee2a8891c9df3029c02d4ed99db20bf277bc4590a493bd6008801b01fd3bce00d81c095470af415f8aa31446297a778c4cb0919396e72d848e9ddf125c3544eed83b235f2775c2bd057e288a76dc465045a3b6a774c36d1dcf17cc3414ee58a9e207a771c1db1d5d3b861f287ae9dbf10cc04781649dbb047402e4edb89d2192a76cc2bf05823b5e240804f038137de185830d08a600640e04d9188e60b8a325c54f075e1452131c26304c237da309c4e901923b5c10b864b018a184c3678d9101e13b5e13282671bef03c46fb8514946324240ff88c2944713d411149d19462288c19b89d09dab007407f4ed3892e369a768c55f1d9f153c48e4ecd88e63b2e01d82e69d9316f42e485669d8f11cc6d64ec589da033c1b64ec3877a3b0606b80fe9d7f16f42e4856285133adc1444ebd89e6372275dcebb04be09943f64ebb8f9a098443d4eb9857e0aec1434eb78b7a17242af4eb580623ace23781a09d630af415f82230442113c00a81a09d5f0afc1608043037139e62578e789d5b19543334eab87060f7a718c5e309b913f627e8e309d53026c0fa41478102060c0a34ea78a36148c6d44e33811e38ca752c36505fd3a8e2db85c509b93a861af84de9d3f04e42bf84069d3b024404980209bcb37941654e9b824a3a662b782969d2f151c1294e9583223a3e1428e8e9d27196433046ef88361bba748c65f0de13a3e2f28d749d1b350c1ee4e8b8a6609a42ac4e8984d2041411fc533047d3a1e7438cd30aa634a2743c54f0aae335a686c3e507ce25ea670c11507bd037e48586dd19c20cdc68640db81be036c0be4e8586f610aa741c37307ad3a064bb8999133a265426d88609b0b06242ea826d058d14de3dc835912ed042e08585369ae705446aa4625831636142ed863f0cce0b2a30fc1830c1618846b942b586e60f6a052c125056a060c05281430146029c31285f58c32048a052c61f0c3618642fa80a5024539de73b8133044139b625f8e6c9cef359473b82229cff05740914e7d81ce06040a24e7b8ada163273cc20309ad399673281449cef13f42034e75821a092a6b5c2111ad539ce10882969ce30354110465b822a0f722d9c65b0b6539be04d81f69cdb02740fb45378a6e08f2735c01b01f139a6099817c9b5736ac05a4e5984fe35d42db85b91cb1399e31181469ccb18843314e63895e068c0f646ef824a15bc37781469cc306f41284e5f807211d469f4e5d856a19742fa82970206083c1274e5b8d6a1aaa72bc1ad03e607c42e28e569cb306b40fb8e5782ea094272ac3731aad365604e8d94801f003c31d4e538d6a19da728c02f1ad20082727cd6900d939360b980c29c97035407f4e49889a11642944e479a820a32722c6210cdd390e23785289c5704947154e41825604b40104e3f8346078271ecb6316ba0c6c5af4e3b8bbe137271cc31f18ed38de2a085ce9c6b0c0c719c4b1067d38c627c85ce98ff31fc19a832318d931fe639831f18fd2e96251808b095e2e92717c08b03fe02ca716c4b1068138ae2b782989c531754164858d1c4f1b4c3344e259c4a16dc6fd4e25835a09440ba85f69c4718fc30243f58ae20c0c1fa4e219a82094270fc57f081538766a0824a9c3707fc0458e1985923794059421f8af204c410f829e9c2f19c426b44db8946174c20d81270ada0c0c2c684db07e9189e30e86268ddf1634311c6230ddd38561aa84de9c2702546d74e11808606f26b9cd73028d383e09784088ccb12b419f44db8cca1bb226ac4db0b461352706c1851c17176c1644e098b1a16a426b4de58c1619ba6efc09503e9377601881a09bab023419f4dd18d8e1362366c32916b919c633886cc8c2f187430b4dcd810205226d5c6870c09368e25c81f49b2b12fc0fa4d819bde3752306c0b50c1a13626bbc5f30cf118a633d86289adf31a462d833716b535a601f804102f934fe0078628974b02cc26b860d8c1a1b32495c01900d91b5623686d48edb023405a46fb86c6137a37cc4b903e51bde07084ff044d07be16081ee8deb0b6c6e846f3832e373210ec2bf04391ba61608daa8c1f066430746e79bde3772371cd6f17491b8621a8de48dbb0c946ca46d7804e368a2b9c5731ad107b615c81ec8da3377c49546c984121db224cc2b31b0101d624c80748d4f05b436846a585b635da351c53b0abd0b2e15982ca83d70ae40f541e5832e07920f1c19703c519ce0c58d3e85c70b5417142e785aa0b9a11fc2b7047d06ae0ca81aa834f06540d341a9832a06a211dc2b704750a5615a8294858f0acc16342c585660b121b6c2d706d90b9616a82e486d30b5c1b4437185ae0dc21b5c2d706d50fd621783f4867f10cc19f46718ce619c232dc6730cb51836339860c82cb1a9c0b246218d4e1882346c6a70d19199635386a28c171a9c30546018cca1802007c6a5001d1a76352869c8c071a9430146c78d921b1a328c6dd0ca11a5636e86948da71ba4373465f8dd2197a327c6e90c9d) (ReplayFast.packedGroup 6 0x11c451481db1bba110c2278a2f045e08b44eb8a0b1379110e0ed8eb480b311cc21d84711a7e110c0e181d3090a10fc012811d1e9a0b7c33e860100b2192452a4059887e039401285bb086e171c21a8011006a006c0d08059089e11bc050838d0abe0f146e9444388e611d4221844508e2286c4de8a211452192401a843f004a047406489cf147d288621c84371be2287e02882fc943711cc23a85bb0b8e286c4eb856702422a2250dcf331a7e11cc23a85bb0b8e10fc072811d143628bc2af854f078a205250dc4f508ea11cc7998a2d087e032c08e80250886111423884370872282c6f88649147e00d44e7c5f9139e17ac0388a1a9417172c0bd8a290482089400d81f5038126f621b8439143d0e1e5178dbf1459077611b824114c6032410b40f3945207740218ce0818f11d423980c7144228ba063cd3f155211cc23a843b088211c421b843501e628b416e8d7b070e13cc5058f4d071a00b4063801b05be372c3248675023a28a44de8a63018a3c7c4be40f39a7e10ec2208f4d1b4e3b441df8a0b019600b46e582df0cea19f4347861506da03cc1f2813b086a247428f842a9da3369c1b383c31c7b039421f4da7922234fe2398475071e2b245178dbf145a0e4c7a64ac9875e10fa554caa9087d287e5318df1143d2aa6239847513ae047c2e385bb0ace2a262ab881e945b10dc21c8a2d1be22aa251fc649006a01724d5c437087226f46f889aa9443140c2dd85c71da1275e21b843914ea37c451049cf886e10e471e497d83ba370238dcd470bf1161621b848b9e4a1fc21c3c3bd070d10fe2c28a1712de16ec2e389cf1406118c24589eb1e722824793871b0abe153c21f84cb13b51c6e79c8a0912de122c4f58f1313e616ec21b85c70abe153c1e6839512f9122e501896f09163ce4504448b887210dc6f889d30e36118c78989f305ae3c9c1ca848b0d9e275c2a7851293af10d42c1815708511c6e23a84631e2627cc16b838f077e28242a78f2709161acc35fc6cf1dbd122e23a85c313ad10fe2398f1313e60b5c21b838f079a122c38d86b30bda1a3c21f86a88b87065c2318eee8b0b285c4b785c30b7610dc21c8a3f0b0a160c2ce846f1c0e070c15389d71406276c7a2849708c6132c4ee84a50d7a1afc6a386b5151227840d389d31be2076c4f589a708e63bc20d3c47503d208e40d34a8988c63bb40ef89d31592269a2c2ca3f142e2a2469f896f0b9605ec2dd89f714061614504846f1dda07d44eb84dd13b6274c0f484cb11d934fe2dd816f1b4e11bc6ba8f3b13c205dc2e3852509ea34fa6d3ca0913ee16145014a89942e25bc2e585bb09ba276c4cd84cb140528fe4e78a17947e285c19b8a0e950b0ee46df4a3f92de285c2318a89086a10e46d38f131eb23d6c51f8f4d1522065c24b82d70d561bcc34081e7061a0c2c00c84530c922a141e682e70bf600ec51389bb03b606f27aec4a109153d6e19b8a169eb30cdc7898a9109ce3ce45534f579ca636b26d3c339066e2a52564c4751de126262858988942f25bc50b84671541285e4b78a89142e3d045648a471eae10d421c830b092a2a840158da70cea0b7c19a839f159e3ce456e4da7832e369a318c1e90c613d5e21b843908ea11cc5574f55803a03e26d3c2d70c6e1aa46d384ed09ce0a4c5368f4515b93d4e11986510cc12aee06a80f895132a2455d831f15412a26192833715113d460178dc301fd3d3e23a8039039e06a2557caaf1be228ca79cc157086a0efc79c4f1387760e1a508c59b0a55282e21b843908ea11cc5058df11421111e346833e887f111c21f8f129e9b10dc21c847508e63d2e5138df115093d260e18ddc9e8f37c417e4a2f886e10e451a8df11561270621b84391be228bc17c803913813d1627a80d5044d2a6e0ef8ddc85cb00f423b82e493fb00cc07f496f93fa2a6a4b5c96f07ca25aa7a1c0450c913d0621b843508720c34185801d1e7f11641c64f3d8b06149279dc5bb0b8e159a79cc59b08513cde27a82269ba3082c6e84f359c4e1622799c437086a3c82798c25305153c4641087f10a12207a748c7c5103610544104d8f81aa3c4269dcd751a7534fe12787f481df363c0774ad78196139c69f49fd93fa0cdc56b4dd18bb612b40c5835b1ba20b2a2b8c5711d2235aa797c5db058937466e8866c9e5b389c2c54f2b83d206a2794c1df1c0d3c9e21b843509ca139c4f980d707193c961f28916870f10dc21a83869e4703546d04dbf89e636fa1c3c0d7070d3c8616e8d7a9e3f08dc10b4629891a18a402d4e3d93d637c44e94c7f98fe38f278ec5e30acd3c6e2338f198aae07342474ef183a63bc2770cee10f713c5e01e81a89e2b197c14b4f1386da00241734f11854a089a787c54f07d1100e2ba84029e1b11540df4edf8a26128c2454e7188a606f26e4c425085a04bc2054ce1848206fa56cc473091d17be31785ee954709041124a058a923382323c2f7008a0bfa318c1a9041a191c31849ff87ee37224f1c23914f5272e06784ed06dd1ac676f86b08c53080c0d442639dd6281415e82bf0442088c27280c71ce22a8c4e886291396278c4ea89d903d20edc016822f057e0b0415d88b904c622ea314ce7113960af415f822309ca3ac44ff8aa313c60edc16989d1032a277c4ea81df092e268c4fc86d708ea18a2551caa308da11a454e4aa3857a))) (q (ReplayFast.packedGroup 6 0x13442658b28964f2c9c2668b2c900b3de44024fe188120dec2164fc9809e3f2423c82d91ae237c46ab8d5901c21bdc74e8021026a01ea6c7cd8f1e453f5e798819b04323a727eacfd510953c260b48f089f17112c7eb4f319e6207827bccf7901da205240bc50b1f16205a7efc81d101208043f14fdd920e259c42588091f7e2582746cf9b1d193f6e404818110953f660ec82529f8313d47e04fcd9f9a23a26d2cda508f20bf20a4cfb31c8a05227eacfd510bd3f5e22684c09fab080441a445b830a3ecc722814288af115c22d4fc98b9a17042e585b91f913f4e14f82b09fa3126c1874fcf9332259410088ee9f8f08044604fa59f8e3e927e6c98d0402256a7e5c4f51b250a6e06e829b04413f266de81c09f8f11ec0f04fc58f8a03b43f84e4d82ce39327e1c3c3079213cc2924fc19cb20f127b1c2dd1ec53efe07381448187025c03580c2828b15b420a812702893ef613488b88b6704142d94fbb87ce25527dcc041022d15c6497896d128a25fc29984330ae121f6074887c9f6f0f944534e8b883e3a2a323c64705f53ed6346866e9f6706141634fb186fe140211dc105143a084411d864c9f5f115422c84c0828b0514311c6231b613eb60a28143065e0c8c7194fab883637b27d4c24f049a04440de4fa786ea0f6a7d2c1c103c11b7e2eb850909461b7c2ac4fa382e2040222dc45b0981361e0928d869f4301ac0f04f9f8dee355a732ce9b024a39927cec27f1df53a2e1bc8a2c8db31b647454f9b85ba0b641eb4e5985ba13fc22f46a784fe39640d686a69f3313cc1ed4f9785ee01341294f9585ee0bf27c9c37507ad3e4622f8f8f86ea355a452c50b0a1222927c6c26d12390f7e205817107bd20ae075882a9f17141c28487ee9f13188c0a24f878a1e24727c2c5090a0e21f27c1ca2f12c13e0632c823c9eff232410888d08477195411d4f7d803a006c04f423b8cba08ec0f482949227045412948539226214c41f491381ce03a4489485381d6214a2d9c5b3146515c615b85709ef70a042b046858d0a3c5a7bcc0e710093dde0c688489eeb1a1c1a082e10cb53dce0828a328db31b4c36c405b80b63c1269acd55022d2dd669a8b7f16e20c745ba4f71822a094278bc4771e2d3dbe6878bb3063e33f27b6c1271cce39ea7b5c0e702451e2e6f88d7903e11de63c587790e520974395477984d209d43bc478b8f16247412d87389ed322d413a88809ecf3d9c48e88fd04d21fca7b3cf6704ea09743fe4f679276096c4114d399a7233142658cc2983309f44054b15809606fa57fcc19162a072457f4c1983a6071c60c4f658dee094a7b1c37700413d867ab89989ebf04e414f4f5b809e06f2792c04b1e493d6632786568c5b11d47a7862d09193ab62ec81891d593d5e40e83e713052626284898897e32fc426884cd17f52fc65f884cb17dd3d362dc85c50acd3d2e17c83dc9e93010c02082529e7737cc0df4f279a9206a2342c6330d0a17ea792c245037d3c7e192833e9d5b3a2475682c69e37055c07e4edb88ea123236fcedb0dbd3c260ba80bc80b736cc02d4efb832235d225fc4bf06c9030e1b080c29de316e42e2855e9607074c5814eef8abe0a4276fc09503e13b6e36384d29da3059c0b980bc9a233404688831f176d1c6e01380391e9e1c6c02d4ebd89d21b52755c18d0179273e06489ce8c5300e433a867d0cee351c30086b50c51184e11786129cd336a40fa4e198316386271ac49b0621087622e821c947f150451f451588ca14520d3c1c9034d386e0c58e1a9b8f3abc6e3460f845a183a717c3ab14c528866f18a209bfb119c7004445845a11126e5c4751e351896105862487eb023c71a412982520fd26d3c18b1c5d35ee2f38d74836304440d84d3f8a823aaa36bc2d30dad01d60cb8074955f0ef475e4aa980e2125c0f14a89875a0b7a531c46d05bd29561fb831081f700cc07d4a3f88ba350c01082f107b9196e2a4865a945f107c5174a338a6608f2517c373145b04bc2034a2b8b8a17042808de0945301240be41b183620942513c18d012605f242ac4750351212621c809702f920ee0c2818b03121c8a402c7c901d621523e1c7c3107624140738804907703b407487ec8f871f0c41d80eb1091288640f83e3131d28761088232943702341ad84ad0681282e03c83ff0621275e2ee855e93a710d473449cf89d2085a4decf5705bd26ae10480b48d9f031c17082fd088611c2325c4f50a49121623781d9034111c651989d3066e289a222c0c909d237f476d438786ae2272079c0f3075a0ebc55340f3872e0e3c6df83ad1521031e06384630889031e2228439086e11c46f8838705a603cc1c780c713561b5c33b86b500b23bc450e4471818e0bf2079c43f01e6031c4d5811d1025111621b8439155d0e1e21b84391e9503ce1c783af072e0e1a063c0f3086e10e46f882f91456031c2688a1c818f10e421b8df1144e10fc1d68467005a0b7c33b86b5018e112c02c8f49091903ce51480c70896076c6ee40c78b76171c7a18a29018e26f407989d7087e110c5178561045e3bea0eec0cb072e3c22063cf431452010c0bb85c7041e031c12781db037d031e7a18a2912fa10fc2218a2f045a28a42218a2f08ca28a427481dd018a1b3c325405988e211d4239805913563d0c063843e81e73d0c07940c788ea11cc02c89ab018e) (q (ReplayFast.packedGroup 6 0x1bdc11986530c9a1a3432e83411d360b845028946828b0584056823b0ca212dc80c868b030e17d435780e707ca10cc2e282a1028a3c444988923014a040c1ed837307ce24ba0a2c18701ce05141f285c10b8a0f9c3c486b1128a251c4a4817106e6101c1ef840d0d1218746e646b1830e039c0a283e507ce1e244a28947056a2522357c4330ba216e425385c511820ae4357827f1aea0a840b486639202093c092856f041e1bdc14b86630d1a05941a0810705c2281448b46af894e23ec08282a10d6117d60c385b90b82243c07383e5028a25c44b986af125a09fc6ba8d590542059c10786f70bea250a357c7890542250a345c187096e21844bb86af06b21a2a357c91d01ce17042dc85c504aa096c6ba89370542059c0b4894d049e083c37b8e65081a105420389948d1712dc4bb84330b72247407381870b8a1a2c13f8d75054205a44a6824f024a15bc052820f0dee0a5c0838e650cc6263c20a868d07be2652345c4b712ee10cc48e80e7126e041405282a11299194625b899d10c6247c4bc82750866194448f80e704ea24e408280a50542253a328c9790866218c2dc891f01ce171413f8d75054205a44a7824f014a1bdc0838d57132108ee05684570f721eec3bf874d04ea039c0c0814507ca1ed43d786510f0e0a8411d46518302039c2dc85c104fe35d46ac82a102ce083c37b87930beb399420684068b5f1bdc50240ad88ae17042d78fef0b82115c0b084b70b5e058c80d8dbb1e6202b44a8835908ae058425b85c10b5e36ec798901b02c602b40c382751096039c1f2895b1fba254480c85c51f763a0c1b98e55056a01341ef81031f4a1a2c02885f4815b09d40c3901903fe407c6c2883511c619ac33783e701ce186434688e5028a23ac1b983df015602b473f845a87bf129c1a0833f05c20c041ef45af9ff61e6c3dc87350f761dfc3a6883b12321424073866b0cde051432886210f6a08cc1078fab1ebe1e4a0b1c96703fe23c20b0c457201e115c2e085b90b8a0584804827f1aea0a84156817f02ce05a4127820f0dee3fac7f68163106a080c42f41639fe6058c48d80e71296266c7328145081a101c7bc41638406401413a80e711e223442848f531d35058622b900905420ab40b185af1fda058449a82031191058625382b704d214cc46287831072219c42385d1042215bc7b986570cb2197c3578161052d20e64a5878981ce041413488388f0720fc4618903124204943c4861b0f05231610188350406231480280e70a1209a44688f7f143a3d647b948c5820a09a446288d701ce20e61088125014a3dcc2d58f150cad16be78185af200624ea2d7c91d1fe2041412d88d5107223d410880e71d36029433085af1f01058e25387790f7238ac39b872b0e461ca4396873b0bae0adc29982110ade3a6c330865f0cb21bc40b18a329c571e1c3dc877904771eec3c9874d0ee608ec3bf47898caa197474481e91c551da63c487689fd320247f48734a03f07fc4744ff78f361dcc3d187bb0efe36141f3866f0f4e1a341fa8ff70f69407630a86baa037241c0ff88c09e6317647985019811a022c4715017924e07fc46450159b761ee20a4c0e70291260620d8413083226027d2c28b1f49404e1ac8974a0233ebc7c58528a01f0aac479500b8406239277fceff2016255a806c18903021d1a805c1ff11cd3d5e0c080e71ead401e8038796a013115c47950078f5208043b74ff7825e107c20447898f12082c7fb50059182080c48d5003840623327f5cd571fd5400613a87269fff0ba432d4ffd81c20e2a7fdcffb1ffa1e7c13a872e9ffb09b413787389ff724743bd827b0e511e267fd89288f07106c0a347698f061da43c44ffb8406231a400c56d0ade20027fcc5090a161eb27fbc1ff11951da610087689feb3fd43b34a319462082c10188ba9feb1e04100877a9fe723bc7f8c203133108ee284823a9fd73b847f648f39fd623cc1058ff09fd73fac3db4fef90123fa60ff87e29b7723bc0ff896491e7258c0ff88ec8eef3fa43bb896903fe23ca3bbc7771b753fa67f487bc9e07208c3f382030e711c9e7f78f030e5e08043934ff1840623727f7c80b0e6e07fc3f24fed8fc6207410187349fd71dcc100879a9fd31ddc3cf4fd786e610aa474c3e511d13f2606b83c09f7f35d40b482509f3b13cc6c94f798f6a264c10188ea87bf17042e283de9eaf08447324f11908223ec49c8f1112653cc62e889668477039c2b7823a88af01ac22b46b1907a230448f890f11f61ac44804f1183023efa65bccd316fa0cdc65b4e818bb60b1a358c181057204942b7853308661ac2693c4cd1a4524662ec82c688af115c17f44db8402239222bc5b90df617141b084571df63f3478483dd03363f240f044578df60d8422b8faf0b7217042e2819b03b23cc415581911f3a0ab41508d931da23c2405e80911d3a3f4459484db0ae20f6c1bb8f571d0115c64cc8fe71039136e21584a70b8a136c1ed83771d02175c7bc83e70ae2246226dc42b1d02136c74888211e22128c69344db87ca25c442c899109b6262a798c6fb08ae17147e6828b0cb6355c08a847905e23cc46b886f701c23f5c0108ed100f53f9e1f2898c9f9b3f3c7ef83e51f993f9623c82f69fc70c7c5f44fe1840223c27bcce9101bd24662158919107a247c20a80de96533f842054b27964e) (ReplayFast.packedGroup 6 0x36fc562405b814e016a7d5c3cd1d99299606580c914c93c9e27484e714cb29947998ac48747032c1d184e706dd20be79381e28c9b18dc0f142318faa20bc073888082bb0974108856f0a12057432682308cab179c26e415d8caa19740ae4fa782d235d27d2c53d07ad3e7e290851908bd3e4e16084bd0b9d0f461f483f1020e0f42099c13702653e2629e85e50acd399e22c852a938b04744e2458b9cce162a7c3c16b1af53e0e1588f7f885a3a7a7bccac707422a7a0a4c26d02913dd63af835d115d1e861ae87a0826704cc0104f5580263d52722ce45058d387e09c8e1e8aef15dc2bd845e9eb7128c54f4f0f886610c44b84699873e3d6c34886991e1d3dce219842f0862262c17489729ee3079c76b4515845e1452787c4311e1d3d967b28a9f066227927b2c32b065228024ffc3bb13fd3d6e217843109ce0da27acc431023a0e5c1f58f590d1e1a5a6c8c433086236427acc42f0862032c1b54f5381ae0082798c55709253cb66ee8f1588963842061c19101853c4615f853f0b9d34b669681c09e0715141ee4eff89fa088a283c5071f0d3af627d84f70b9d3a6e04c81f49d1713c427785ce9cff11bc2954e5d81ea03dc04d4e2f8a7614e422f4de58316379269fc5491a7d38ae29e855e9c2f062c02b82051bcb379405a4213842608f270ac20b0d1537be2f28efa9463147c4eb48978bba1672030c51713ad017e29e83dc80030184000805e8ea71d4c43a876103fe225a45bceff200d0b1625682c4916b11f42e748a5914a22d2436ca311fe91d4e436820b04021d4a436c86d04061d62021c0210136010c0fb48b5923a228c28788b68ec722643b1820b1169378e0c586709b9b062c1644dbb9bca02ca49dc93b19fd24b64968c73191a0edc5e64d858baa3cb46c24db1893a0c2a6d2cf9f1ab134fe08a865b1aae2e147b24d0d98b631941998c6899cb16d42df855e999717042da84dc998b1b3c4b742c58bb6385c1624cb38bc6138202dc03b0996118c0e9805a9963209441782011051300e06580c919411f1613b825f0ff51e263e28788951300945444bf38a823e9a5edc2691ee52f4e2a08f92974b009c7174b9f8aee3a2a5cbc5491ee12e162408f5a9653043c69f461d86ba2e9218bc61d1b490c565cb831506520cc418b8b8496232c44594832906622dc2594cb77066e32c2588ccc519720cac5bf497787ee08ea4a4c5530aae32424a3c3d5071920ee41d83ab075a2f4a222cbd1191e31642228c928633126c1854315862a0c641958ce4862b2e3c18a8b9e928722c445383e50fa51b9e3738def075a0e4c5fb493b9a420e845fe493180563af21c3c387115d24b64968bd307622f1a496c3b5076631e2473c1f9040e239a491c279103d242e04a80bc8f8b1f140fc820711d91a2634489648f131e2444a49038faa1f4410087ca8cc7198c34548f587c6229a475cb0518ce073c60144c195de0734570434988f20d2426046719c16198e338866291af21bc4488201114123565eb8bdf073e2f6a38dc1cf0e35231646283b70742332a462ccbb074632ca41dcc79075e2f1a41cc1fd0fbd1f164b181fd11b91e26457820110e51e0e1a78d708de300b41db86d48dbb13fc7fe45f58bea3f6a358c9651f762022357cbf3073e2f92345c5db05951a264ad83e51011198e2ed84d68cbf19c470546519a1a378c409461d85b20bf22fac189030a1f122d9c0e10789111e2b78125088d115e2278226888f3e242c643f581ae14021efc2b508550de60998b2886830de42164147824a10340a3423b89360d14185415d9466057414b4233883a167206fc90b01be1b7419c833519c9058605682af02c1058e3fa8b7482c302b415584571fd2058470a80ad04760d04155901b02c614247988161046612dc2e084a707be24fc46e856f07ca256c1fa86890da6162c20b84111f0625521fac4b7055625442e083f512c228bc7dd43df8a1240640ff8d8511a2238c33786690ade1a343698db10b120c8419f4341815a0aac22b9014847702b41558161096e115c80a8e150f361dfc2e084a70f761dcc3d18ff71b0a023c18084470cdd08ce15280ad815a0ab422b8fe902c2137c1aa8457096e08ec119901520360d0442581ff10690d0613a8187094e039c1a0893f2032254409287890866020405290170286041c30d8f7512b50d06073827503fe176446881250102116a11dc161096e115c7fd900d202a08cc3bf874d0f36039c2ec8fb30cde1dcc3d187930c421a340928fac84670a9c056414596ee029c58840ad82c212dc22b80ad028a207c39a87c510221f8c80c818308660ae415087f110421f142e085b9094e171440181250ade08cc3fd827f1aea39740b381690dca093c6d886f7081a101c74842338ade174429982110de2197c74d414582c212dc11d814504660d64427423382c2051411d80ad0ca212dc80c868b06b217d20a2c161015a08ec25b90190ca21a2c2dc85c5028a20d415c8233108209fc6ba82a102d2093c37b83e51aae2162119c83d04ea12dc42784330ba2129c29982a1108a15bc10885b2828b0584056823b096e4064328868b030e16e425385c5028a095413a82691aea243c46088fb054205a421982b90cc505160b080ad0476194425b90190d16061c2dc84a70b8a17d435780e70a120f940a2827f1aea0a840b4824f041e)))) (q (q (ReplayFast.packedGroup 6 0xbe45a38c1c97df077c75a4bbd976613345d34a81969607a45aa4a65813607c2230c2f9150229942308ba6977736fc3934ac19ece2e5c2b84a8194ca2eca230ca6506522e320e2c2f9183e07140e48d6d038a072460f82f908c22a045a644618652307a0e2cc1f05f2071461883291851071617c8c2f1582071466181c31bba345c60f846108962eec018804500da2ef45f7802d05be19d431b8ba715a2312a5dec2d9177a035c06980d101aa2ff414682910bd6064442482f6985f307c194832b1765307e17c8c1f039229945c64c1f85f230746118b4786622d1a5fec6bb05ee21240c882870a7e094a5decda11d3a36ba5ddc03103860e3c6ee846f177a2ff46178bbb072a3b0460f4c2f871e07241ca83af19e23b045f34bfd88de352c0e48c24977b0e3c1d58bfd07260eb46178ec117792ff61c781c917fa0e4c07f80d71a412ff61d68bfc98770fdc21548e785b207cc6ca81f1136e17147f283830135236647388d903fa255a608cc1103f607e43cb4c1191b208143b74c03885a10ac5eac3f707892c36742842c86f30de42154a61877e3c6a505c35912a126de22c86e891bf0b641778f908d931b2446f81fb03f21e7246fc775040a237a4bbc3591139257604b8091061d0e0e16c82ef021e0f6c1c1845e928f12e40b0491383ce2e12454cb851a7a36546ac8df08f6312dc7f247618a7a159a360c09503ed1aee29e83da8d6f0d7473c40c589d208ac06245eb8a92244a1b1c3f70db90b8e2be829e821708446b58e9302150036171800d066e0d8c64a81d90bd50d8e19b836318a90d9e23a8f1886c70cdc00686bb0386329423184cb1e610b8e19b8ca5066e00340e1860105c62c3462a80a70f62000460881210d810b8e0068337194a076c35b400d866e0cc464f8367161a0be464d8ca505c632841b18c1108c600342218ca68bd730441b1c3370bd63292171c337194a0cc464f8367161a0be464d847306c60c9c530833919460c9464e83f7068e036c3228ca70a9e1d8403c8a0b061a116419d838b071a0e3c1e582e30d06216e34d83e88ec30cdc1928c9d0672328c530832706c60cc464f83f706ce2c346b4876106220c2c009836100d91d8619b832706c60d9c5868a61064a32741988c9f0672328c1fb834701b60be4652845308b20e3432d8dc10d6f30442f5c7b118a90d9e1b183370662327c1938a610672328c1928c9d00a20d9c65083f7068e036c17e8343061a0c2c03c8459128e05f21b3c337194a36ac19b86b7194e0b5c1b38023194a0cc464f8325193a0d0c61d8761032e01c460881cf007222a42f58c0310b522a62fc805d023a216e7038bd48d6f0b5c1b38337194a118c1988c9f064a327427386b719360d0c61d854f0ec2304423a81cf0b8635423b0c9b71be11ade19b8d8719490d8e19b8c550662327c0b58325193a32943d88c110d6e0d8c1af8da30ec2216c6f88ed703b235623b0cdf3170a06f417e845312ee0c3a35bc33718aa32943d88c110996118c19c8ca30662327c0bf8325193a1d840e1885b05f22c3461d80a70d6e3cc4360c1d919291ade24b807100461acc35c86b70c6e17fc30186c11da6000404184a5023a399242dc1db05f91ec619b84cb08c6072423a848d0d6618dc5688c3a8ec331540b48df30ec20be405d8c9b1c460fdc65083d9079a1ec44548081040a216c0c7895c9c471afc4bbc01300d91d866528c55161a0bf470180a703a60d0c6f88b850ec2355c4bb8dde8c8b0ee469a420d8c7219141064dab9936361e02d8c548d8736cc24746bf8622144c738405b8046016a348c49d07fa0c42289cd9506190d1e03b834706190b9e1fe8db0801b0f3423982d50a9e0e542738691001a002417386830bda1a0436186b30d563d74289469189ce11cc23483cd0a9e0db4348868f0d6a1afa69ac4f307ee0e2a09ec1ad03ed02be09e80ae99d709841008662983310547b645af8b5e35625d8c44d1ccd2b460f48aa8959f0fdc5574ac5886e38da55fc38f01fa24b255bc4191b0d2956105835b0ce1056e1e48a55078902de0178f52816302c40ad80b6955720741ab8810953b02346d58a1a8b4f0a4412842978b4e0a5a54bc3d305f92a5622584550a55069610481a5011612bc0f68e2301692356140853f0acd231646288d49517114c22c82271f51220e7c28882865f0cbc1968b8e95030cac6b64a6594ca0cac19b8d1694cb33f41988cea94bf34d40be4a4f8652085a51dc46b08ce11b469449f784f230624dbcd571a79232e32d8b85172d18ee2f182830acd18be29f824e8bdf378426e41a98bde06a2193c62f04c6297c5278327153a0af42e685bd057e0b0454b84dd0996234c4658211118518be52789d114ca28ec54e8a4f064e2aa431d85ff13a218bc4db8f0700723be2317ca3b153a293c1938aa90c7218bc4e88f171502191454b84cb13ee0832532c1c9152d290611c87dc93ef02ac17c8a8a864f27440f48a3a842f1b8c1958327176106ae0c4818b0e69031623a8239039a123c3598d47018a06ac004821693832b3c4e0833113ed270655f8a65152a10fc016896f00b2119c16982df0cea27046628ad11e4e29042e18ace93832a5421a8439138201bc1868ab7063a2b3a532c43f152a0e3c1d583a1158a2b424e0ca95087e00b453282d3032a17ac4e0803d155536fe12d8768958b) (q (ReplayFast.packedGroup 6 0x39c1458bd8972b160c5c982d91f360b6c16e83d90b7e05c4205838f085604ec60e4b938e2e2fc438c8ac10e3e0f9c37e4b898baa37925c1c2d905ba2e545c98bc1064a2e0c5c44b9585b20b745cc8bfd063e2eb41e68b9497070f345c14bc185b20b6c16e8bc097270cdc18e8b9297330b6416e8cf3079a336a5c9c2d905b60b745c983cd1731307616e8ac108ba114437f8717084614945ab4c179c3e10aa5fec2d905b60b7468583cd1a052fc638b83e30df92f0666f83cd19b12ef616c82dd140a1c325d1c53f04990dc6218842f06e1002e005836e971f0f142cd83c28c7714fc31d4b6d8b7e16d42b14b5782ae0f124d5c1ad034118360c3805713550d6e2eb808d06b612b410484890c192d4612381be969b063c7474b4787ca2472313c105056e189c73e4ad3863a341a568c5e71bf52b0629e8f9a813b02746a94a659e6e1bdc06e810094830a0429f824f02d20b424fcc44b08aa17ba4ccc20b112910062e7840107150f7e1ef842c92af0644168438b9d7a0e2a3cfc79f115d2466569833713f1239e2af8bef0acd1f563ea887a91ab09b412d88848fab220410088688f3f1d7c10188728ef71dec3cf41d783ae0824103872e8f3f24243cf87808ef71f543bd820910f51f56103820b0ea91e5e10387968f8f214c3e380ed0fe50d3e1a787d4916f17742b348758fa622c41f3889e90ab39b47e881f29047113477b47fd8976377a3dec5eb0e4f03846ab46358ffa2664130825b12110d3e39b82051015075e39287d104161f520e2c377034f043c35d40c18ace177429540ab8a2e147422f40458bca2352002c2f909be001403580450156360c5c280c081570114002834f05f2137c055880b034e07e40e287e51c261f1c0c281a300a21fcc221826b0aca208c74389190cd618d40eb854f19760ca466340ab808a00141a782f909be02ac05640c1838a22ba056c2f9162102ae0358ddd08de15947b4827704e2241a022c00500d60d3c17c8d39008a15943de891d015a02ac138826d113102b648e806b00620be416c81911df616dc0608d8301222e1471081c51112096c3eb40ab901a081c3eb4045800a01ac75a4005869e00c417c84df008a21d40ed8005015602b469c88550fea1594237872712ae239c3b4472780620d3c17c80ad1a7202ac43a804503b6001442a87f50aca11bc26f88e70e4d215669c801d09be0b645cb88551c42035423e8bf105ee047c7368726815b21d417c84df015a02ac0ed80050ae222dc2e281f301560be426f88f2916f043c1ed8377116e0b640ce89b7070522de3bb872707ce22da056c0ab10ea076c1a7803105f2011405649998fe6095c405495784b6098448340ad89be159423788e711e502ae43a81db000a0d3c01882f9008a02ac0568b109253246c4cc8935133605744a540ad89be02b448d8ac104b6179446a8934815b137c40e40ab89be0b6469c80ab0aca367c74785e508de063c46a8567055a171423e853d1c5e239c17b849f060a10ac7f680ad04b61e1c1ae86e2815b2304101877e81570ab40ce82bb0556239c05680ab0b6e171c49487bd1d161492494c8ef04061ee2055cd39003a0b647108779040602ac48e87e7119b096c46640ab840634e43de85570a4a192c5de845901560e0c6148ca911d2290243ac03110e91ef669c85571d0e154c2668d188f3f081444047638ec61ef410482070f3d1ef63de820512d1228669e81f6869f011401881df069e01b23d4c7a9114208144ab48fd8412082c448434f869e2fbc0ef82f911fa34f41238d831bbe16e477748fd9dbe0d3e0ef834f1bb90d461bb83c4869f077c018804500da077c17c84df0f1201140ef8b85000a2fbc17c82cf055a064422582a106a20d3c17b86498a7a1524146435186a203040c6819105610d3e15d844b0c92007400a84df05b2157c72388fd06a2274c6c485cf069e0c521a8c351062923f62258649089e113417b8f8b07b6173c1c0858090eb01140364855803a005470e47fd91fa1ff413689288eeb2fac1d38be488c30eb41d58bfe834f01ac3ea4005834e1dd41948004842f11f429e82f6800b118417c8217000a155c2a78c1717de30b2002c21708c2069c265877508ce0be40e28475091a1acc00286371a8e001c2ab854f075a2f046268f29187d085e23081a7099607143ba84670926001417c8393042e0c5419b86e30c8a2e8a10bc77508c2069c26581c508ce124c00283ab0d66351c31b82f9185a001c62640058d7219ec3598d47034e11843ba8467038a0be419b82df1ada00140f48b52834f11843ba8467038a0be40d38c2b08ea215443a8217091d21d62ab854f1a722fbc68d485588c20be40d38c2b08ea1dd423381c5091a085e35c867b08ce2ea4015831f05be342410b838f07260eac6898d351a35069e3ba81a706562d320d3c46109a20b64022803100421dd417c84df038a0cac2338475091a1ae433d86b31a8e0c5410b807716ae07c40f48875000a077c16f8b7f071e0e4c0d38bad06c62db23bacad1188e2b4461181e908c20be467684d109be071416c8031171e02ac532887500d61dd2003c1e9092e215400381e295a311840e28b4705f2011416c80310042132c2318475091a1acc31b8b51170e2b446214b5180de132c2318475091a1acc31b8bfd06622d440f481e297fb125c1988b50968f) (ReplayFast.packedGroup 6 0x123e0bb81d908e207a44b7843f038631342ff8f4e879f10fc4b7801f0b9616ec4d684dd148e132c08e87f282df26ec4f3896f003e172c0bd85bb02de02f452984dd1902029c3c0436f80260c320bbc96f087e38f41b78467135203cc0bb82de86df25bc00f85bb086e171c4dd848b023a24743e6855f039e33120bbce53086e10e40bb8f4708e105de00f858512de016462f8dac81971154294401f803e0dbc06585cb02f6077c54d847103ea3c5200fc0cb06de05dc2dd85c712de157c23880c703b20a34120801e86df0dbc52989db066e296a1b7c1a302f6172c0fb81770b76171c26e855f188e270421b84351f9a08c615582ad0855007e21f8177003e26cc31989dd00b6292a107c3c5145105de0658c471382166c0bb896f00b2331427a843f1e722fbc7e58e7f135215341c7820f137626bc23381c91379083e0b7817b017a25bc0e78aa1194505de00f843f019605ec0b789dd17de26cc52580bd194d04fe4b78c4d00b210dc21f85550ca21b0a065c9c913c229f44e4833714e500d61858b74803f10fc00f896f1392311c4e0822d14fe2a1453c86cf006a29d41cb8c6c806b27244f0802908de1b3c4e48c4713822a1453c859b0b7610dc2e384390ace0e5c292845514e63d0c17b846705be26d453680350cfa073c780401f887e25bc02c822d019206642e5817b003e077c5f78ddd03ea2924553844b14122974519807105a600b47a18a35156207a40e4803d0351007e21f896f041e172c0bd81770b7605bc2e38c9f198a068c05e8253003e0a1c26e82ab019626bc0e78ca2819703944d481c9154208c426589c6803f05bc0bd80bd087e03946628c471382166c542896f00b2070c4d48ca3154226ec4d089bf134e03cc23384ed05be19d433b868f0d6a032c1b7848f099e12341e783e509a2132c26386eb10421cd409f801e954332a42338463154132a665289e7194f029c08e8734994b01643148a88994725bc4d78a530072119c54485698ad21552650c1e90996083264fc22d041e2a9c50483370c6532760088e6a95bb00cc1df8e4a9393172c0bd896f087e08bc64e8cc508e2031c5048a5d03ea2b7402d8a331391327612a85c702ee068c12885bb02de159c69d4a0f805e2aea4d4ca0f005a009c4d44a0f941e00944dd4c6d879a31b47738ec4924f096c4934c9b805e03e2640caa10996294a636c3cd0bf5317e0e481cf135d29b608e811f136927ce50b89f28c6729b41168adc8bff18cc2ff8554989b00e401d80c6989722cc28488b0988f311c550833913cd311e19983351405308e5d68c22858b0d5c162492b802624aa621c1ff040a21ca1b6cb850cb5032e06583a106d930a6614810f07b130fe19c8c768d6f174c25186b6882b049c20a4c2f8bb63792616c4b706be32ca270c4b706be1382615c3e51df90dee1bd80f5078528a63288a21130901360268a288c3f020430f45898ba6142413785891c4e3cba15ac373056a10747d14c2987ae196c2a08224841b0834554436f81960dba4d5c5d3094639ea45ac5c50b721582249c3bb1b71124627a846f1e6e088c00a89aa8877124c21d84908aab009476e44cf899e155424940ab88f222d200bc017015527e600b89f89847005c73749b7802e26da05bc017016d307e00b8f9e8aef005c2bb45ef802e17ba099c0170265010e00b8042983b005c72e4c19802e39025fec0171c5d2fc600b8e209457005c5154be5802e3a9a5ecc0171d512f0600b8e9c977b005c7344bad802e36a25d0c0171ca12e6600b8de08dd3005c3744b95802e357a5c9c0171a812e4600b8d428043005c010445f802e117a14bc66b0cce196432e829696bf144c18c8e9a9587122c48e44fb89f60fe41c64ac1855603e2546c53d1e391ea622787a88c3b174c30e4a4f8baa3732364c3a70d9108ce1aa8a4e842715d411941098212084a09ec4b9027929560c58e149467076c79640618a72018250ecf65151927be7b289ee91fb3d94561409b802e026a3d4c4551f811876101861c829306240a4421d8a8608723cbc2611d591e2e6ca878a882b105473e44a189421aa23a9c1f10b7205ac6ba4721811a379238fc18b14a91c5e13b8e168e1f093412585b71f4d1c360c3805702450a5e14b823c8e17135c2b286ff8a7e0a1a309c02d08da184a077c02d01dd1bf629d84828dd700b406580ef81de0b7a364c3ab072a33ba1c8c3a7074a0e4467a4657830a060c3cd464f8d921d4a202c40b080a15d421645e196be31b419b8c80869f1ea447e87970eb5075e0eb834e8b1b005c28c85211cd115b62f18dfa89af178c2af445d8a7e0942228cd111742339c1928b9085bb353c56c42db8bc23bea16cc18d1215040e138827d1239028e04a813c803f049c2b6842f1832163437686eb02ca1b1c05184d6802f0b6416e86ff07b20b6c0818ac1140a007c00b86fd0e3e1c341f382690e2e0f041e1850301ca114439080f90e160aa438782111466195c3278a1c88a30b6c16e86ff0dfa2b0438f83e70e2e0f0422e84511e7919867c08660970734ac5f2839719dd29562568a548e3b0e445f1471998b6317c18e8c688e230fcc21542db85b61bfe5c1871885b72e4c16c82db05ba28147cd83d915822ef42df85c502e205d438f86fd04d2102c1a9871d0e222e54181872108461bfc37e801f002e0b6c38580f9055a))) (q (ReplayFast.packedGroup 6 0xc325abc04b037909e6135827912392d4679a82c8968f068c0dd81dd93a207721b6c36d0bd52cfe10d8286966f05c403d8b9287130e243734adf857e2e4c01080f301ba094a565c6ff0abd2b261e483c5029e0fec21546af879e1aba562c8ad082620b255ec41b1059248e081892294eb043c53a4ab388562d5c2124ab188a60bda553c2f10041248e49188089543004c1874a91802e3bc2542c15d0ff529fe233846318ed29f608f812115e529e60c3874c9367150c12749a79366269a524ca491235294e12d8936919b09a413a88fa8fcf063c6bd46158c2a1f9c13a88cc8fcf294c3f34a77893e117a53ac37707b128fe51f838316510d061a0842a94e71f8c47488ee937b17444cd4579853e15e44de4a6f8a8e2fe2536c8e50fc60f9c4774a5f891e131c1e247278e4e356252ec579053d292e2df8a4a94b72ff42af463b9e3a172431d4a579bea158429f81c094a709743ee4a4b893e150a524c81d01ce217a2bfc57f1ebd291e2378564922b12cc48a41178032045a51acdf30381285e483850912c910e650b843882db05b40bc80bc946736946f84a27891e364a510c17b01f2327451045698bca15a2510c01d013d28660c68158942f092412181e0941316fc14e82528ac7158c06f49a98b2626a2501c5eb1d2e3e52023c2c103e607d402389e08d9f0064367437986f200824f9c5dd08e127ae2a4894293cf001417d49e183ba06fa4eecd6518510ece1d9839893b70e641db8dda939f038c0104927920e249c40446cf80221b3a4e4cac50a8a117a4e3c7f104d223ea3d6c9550f1f20241f1895a8f0b1eb43be87ab0f0a05743c749c185fa0bfc1af8df0937f377c2dc8efa937b15f422f49bb858202ac6bc49b5814e00024d9cb9b023e2b7a4d7c5771f6126b606d8db6935316640b749a797362b924d0cfe317d9263e59a8b3f063a2cda2a3c3ad075e0ea467d45438a8e150c22f496f9dc21cd2271c14b09c512f625e84bb122b307c778449d893a05ba486c54f023a207a47ac55b0aba05ba08bc01d022d236e5be854f1701214e071809a886f3fe43be4151886e05440a586ae8f8f214c3e3881290e316f42e684dc8fe73d3471840c58aa21194062479983be0bfa3a4c8b51c611d0623f8b508e533b5c17e46eb837e30645c980f28d9f006c02146c3870210a2357c11701e51a4e247845e8ca3005421c463b8bc6367c31d81dd038118ce06a80208c5318a4319872901da1c8a319c0e901d61d02314c7310efa039c3a44615923a3ef43ed46118266101a307c01b071917fe03d80208b97047c2e545fb8ee607e43cd45f197220f6216ac2d505ae31ea2e7c1ff10e110e621c82248b9708e430745c78aee102209ac1fb040a236a098c135026200822ddc3431be1012e025804701e5162e2328d44821b3a5c086838c8b0b11b4700457383a611d431443b187b6043c07f439b805e05ea1ccc57307322fdc1d88be287330e641cd8bea8ae71abc5fc45698a7e3dea2b1c30f061a1274203404d81e630640bd401f803e013228ac01f1c9d02ae00f80aa89fb007c77f4401803e10021c5c01f0715138e00f8a5e899f007c7c944c7803e3af2247c01f1d15122e00f8d2c88e3007c788443f803e289a21cc01f09f910de00f8d7281b7007c06d4435803e2e821e7c01f1ad107be00f81ee8607007c2b941dd803e36f20bec01f1b8d05ee00f84e282ef007c6aa416f803e173a079c01f02f903c6092856f0b15031e0c28e451bd901660fc81fb0f3100963e988f5113d007e0b7801f06560ca4501401f92de01640bb83cd02de009462389c1087e03cc6fe867d0cee185435a801f150a33145f78dcb14f1007e0b7843f01e600b44b7801f0b76171c2af80c715963ccc53780c9168e03c2063c01f1d9d016602c89eb004a0be40028a5680b325bc063816f08ce0094015805905be19dc35a8dcb02f63d0c17c844b153629da0bdc96f018e05bc233802b00b20b7c33b86b51b9629d4012801f0b76171c5f7855f1d9e2ac20bbc17b02ee10dc2dd85c712de077402c8f4112f60c0c2af83c5131e03942a78a1714110c0e4b7816f198a17ec21f85ed0cea37f20eec96f02de311c4e081dd150a331455985fb0bda19d41c98dfd087d07764b785bb086e171c2af8abd0a9e263a0bdc01f086e10e4486405982de311c4e08059072603cc54289f282ef007c21b8435060624520b7c16f0b76171c2af816f154e007c767896e82df00945f7801f0b76171c2c285671239016662389c101e62b245538a1907263c4c5654025804a10dc00f848a804b171c02c85bb004a158c00f891c827f13a411c89cf0d261452012c96f00b210fc09f8a7300b210fc09f816f188e27045428a910d9e073c21f811b189a009402e85fd0c22007c0ee416f80b210fc4dd813f8d9e311c4e08a8502ee05bc23381cf027d05de3678c4713822a141c7816f189a1b5c0e7856882df00b400f89b5137e372c80e81dc80b3007c21b8177038625bc21f805902de00b4233817b071e122c4de417b988e27041e78a8502ee070c21f81d908e205bc651896f02f6172c0fb801f091e26fc1d088bd03d226b2247c467005a32921e7c3cf02ee10fc0e18a5d12de26bc626801f0b7610dc2e3855f1442153c2f88554879f0f3c0bb817b0b9607640fb847112de007c2dd81e9091e13744e384cb1185) (q (ReplayFast.packedGroup 6 0xafc375c1770041010675a88890082339c01f80bb0172019c03183610aca1bac14382ab055a274e2168b5c8dd7339477882bf0a7e27cc2f08b5d061e300c22986eb15bd24c609c893082b70f141e4815b07ee3cfa444c04119ce00fc05d80b900ce018c75a8888917b0afc5c989d301e604ac2154889878a159475c80db004101060208ce7007e0be4444852711460a3416d87f69147196c514488999ce0be4020883b1452196c4ee81a480833ad4020828d19ce00fc05d80b900ce018c1e289491aca247409c8ca300420aec06d443587f60e32020c2bf19ce00fc05d80b9078a036c0338063004100fe63d803f0576010464d818f029610d2020ceb500811ffe15685268efb1274188425984b21ffa0e6c10304b622220d2c28d129224744518cbf02732f14635822d18a50106673883b187e00fc17c8c7b06aa115c0288139102617840188ddd1b9e01b42278855008208940e6805f055600944c18851030206940738bc716620cdc5e841a591f21df40d288bc839b0a3443a81cd1add04e601f8ce718f6115c1e283c9055a0aac7eb8138987f3ad467382f90cb600fc0228a2919ce0be432d8c7b08ae04e61b28cf30bc100fe09c802f00da00fc0208cf118f6326c5238bef050e3bc467284711a662d766838b5d187e31ca683cd0706660cd45b34d0799162d8e19b8b62827333c409c8a469a070cdc5984cf5945a0ac209cccf1050e14fc67382f90cb60afc63d8457006237745f7806d089a113c7788ce5007e3d241b28353044e33cc18881391b6e0f3c2038155032533ce0ad83c508b20c141c64cf185221fde6518d6e84d709c413582590fed33be1d283ad17992f2e1d68393179522ee31482090f8d133e267820703fa22ea675c5dd0ac1291e5238ddc8edf1b9c3b74ce793ce1b325eacbd5079124262958faf091d127624d849c8edf00943b789829187230c496438187021aea352cfd10d49230e1fb8d80805300a4016802b166114063b3850091030aac21544cf921207e446141ef899e3c940f7486993e60a1a3c0c2550ac91d9e06b8c9a8b6703542d947558ece22043aa820310d11d9e3b381fb0412230a3b3c78103fa1d9a48bc3e3122d30562f2853f1829337e1a083c4997f09c4409426784ce1faa658c9df066e29ea617c5a91c5110267b086b1040e21d21bcc133081201ec1bc46a58d4a05ba41bcfd1061e0c342bd88f49067022c6174691906e20cc1038cb08c273f44348816e839b073463a8c91179e184c62b41cd839a30046028bb90c26303246bc0051256075c3b18e8d197d1e3e3c788d699b731a463084c918cd1f163d687c500491e3e1c7878f004a081c662c81d07c6263246cc2091989235e4c18955040e0092426c8d911ad20de41b884c99b30f741eb810f0c89331e5dc8c050742301a04ec09d06c924c65ad8c6b18b624c46294043925631ec021864e998b081c3cd49499292319c2a78c6a8edf07f4104876e998708242b8402996ba00a45e34837996207e441b4833996207f44194cbf9fce3b84104894298f700546e148e78b8a094a38ccb8509021e2a1c4c38f0711169e1488b750da2248c63d445788ae178c75188e688af1bec26f835f05f224ac65f86f90062115c2d38ea31d1a1c6432a8fd112de250c5ba85e103f6185238cc6fb125600c475185a70da200c437d84df12560be4746835f0e320c3c2268ddc8e3325bc4a188910e31169e7518bf088af0a3437d803100da010400d8cbf1d46169c1298ddd0542115a65fc6fb1b9d30561408fbe827f08bc09f4c118312304248ac4b5122926ae20889aa86f7107c1bd4613876e184a4dbc44d136d1ea622c87a8937b175c4de41dd83460772313c1810c4d06a60ca81a8982312bc67549718416378a316c1d51e6114de0e7862c86b30d6429b881107ca25c2537cc4710a1238623a8c148eeb0e9447045478a8e1dd2470c3ab14dd224610281fb11c11d6e608875a90df0f141e4841f07191d6e448875b03fe21ba5d0c4f5174132ce0928e7c9953329c404890704e22252653cca704da09ac3e94ca78fe209dc43f4ca59726093a651c92318bd23863ef88e911c10ece0198d30873b0e741d98cf48d9b328c5b386cd16c1328e6518c6f066e320a651c331065631da64fc30b061a114c640c019037931ee32d894298bf2254458827b0fa5285e50b89668b8f0f944c844938816124c2e34b8f854e1bdc5c74b1784ea2562589c26f04da2052542c7f1103e200c5428820924f249c58987f104ae1fea589c26104da23ea587cc4710c6105c4284a59863a32fa178c94310ea3a341ed82f11ec5037606e80f293b3296419b89d8913313d473f4885962631940e98ccc8ca319440d0487b91322214445889b02ba21ea318c03908ea18c257fcb0f066e2c5a475caff11d531367518566988f106420d8986908b221c459887f11620574446484190c621040ae884497f307a41064b258baa3cd424c4af191e2232447788c102ba23422acc5d10a121562548cb9107b529de5cc8a7693f3177c4fc84dd09662a42574cb2515d20c745784b25866e0c7c59245e18bc22fe24edcddb13b637a41cc4c29885a0fe41e245e18bc20c741928b5c97f3178471c8b668e93177c4388ea313f21d24181801697ef2e640b74bed84f63e324e4c9c902dd2f8e2f189f8974313cc0714b9b80f2) (ReplayFast.packedGroup 6 0x32ba2d3ccb9196a0ce45b845819746069227dc4fb0e49151e22e81a48a2b173c44944fb8fa207fc3e541cd839a019a0ddc57f085506960dd81a4899f25dc3af44c986e60f4c22241a5834a3aea260ca7d11fd05160ee8b56815302a40a28c60876b0ed45eb83af197509ae13589c0839713040ea81cb169511fe1e283c907a60f7a22bcb970bee3e1c368443582de02ac2a544098a8609321fdc46708d6334a1ecc565125a25246e98b04876b0eac1d68bde86b7015c0c3835a84d70bf46ac8d3c84cb19e42a7885a84bf171c4ce425d83121a2a11bc94310fe232c0e6c1cd0fae09743e741cd84ea07320d2c237034906ee13581bb0fda097c3f541bb84ee099447b41b99aae34f41eb83d908fe2c52089c8cb03722e140dd81131e050e76021822684b3040c139825887370d743bf43999a562e0c1d4871c822f1574247811686f33a7c67a42678eea151a119c6e30466099a1acc35d20250cbe3d2873107ca1eaa16dca0b0f3509a61ac896e84cf0cbc67c8331171506de1ab87a0805f00bc0a9814d0a2905560aa81b707c20f9440941b7901a0f8c4ac415592be201c1f38952829f0d5c48741178b0223d206ec155029e03ca01fc03f18cd02ee1e48435078902e62648c8a811f1714525406d889637fa033c91d04ce247443c82690f99018e047866480bf240c03687e503f2202a021c0d901b900fe2648c68800b339c00282bb00ce00fc05c80bb05560e6a01fc00500ce31ec1558c9a800b019c017803f000a115c16d804301fe034402f878e80870b6c6738043017602e401f8067005e0014031836106f215947a68d9f077a3e940db83530dfa307c7648177073601340108117054a14fc54541b780ce0efc1de8ce7008602ec05c802f1d5e05dc1cd804d004228b408b81b7193e037a1bcc04300c6339c16d80bb0172115c01f8067005e3ae4143804d048a1e241a9c4bd0d810b6e01f84570812010c22b803f00ce001467383611bba113416d83fb14ea326c2d3830b1d0616fc51742db9bba112c6518291007e001422b8dc10cb615c44a18207196e12244b2404388ae00fc033802f1ea2193c02185c5097a235a0fec9db07320ed41ce417d8a7e157a036c2071071019e75a835305b6019c673806d017602e401f84570aca33947788287057617942af817d0a7214f436089ad0dce009437081fd11c90d4e16d806700da00fc002845712ae196c3c742db86a60a340368457007e019c20482db054226fc43a8f6103fa2bc21a9c067007e001445140679d6a019a0d2c7cf04ae1f42033c1a500ce159213ec12f06a506de0db87fd183d019e13e8ce700da069405c806700c62fbc15682ab079233942158c0306f10f3e26787d484fb00fc14381a50a7e115c673806d017602e40338a3104fa1e2425e8bd884fb0afc00e80db117a0f0a133c27d04cd0d4e20f8a18834b0694673806d017602e401f845706c20d4c6ee8eb5089611341e283c91b820f3c1fd82bb05b6036c56486ae87f73b7c7e643cf807e00141b9830b0dd6169a1a9cce700da018c03380bb017200fc00282bf0cb6377475a844f078a0f2406d84fb10de0e3420e83f706f1069614882bb051a339c03680bb017200fc002865b006237745f782ad089e0f141e480db09f60e341fd83f710de0f3c1bc4079928615c40fe8a7280db01b4523807900da00fc002845706a61ffc0d28353055a0aac36787791ece082443a46cf86a621d47b082a1117608245ef8bd707561e121a9c1d70ec60f9c1a7407980da291c75a807884630c3c5ba4079807e115c1a9807907920f141b9823086a700fc22b8079007e115c49580050062010c2e28e8c846f09c446a409d931e2684192833717c101b61a9809d046e31ec01f8457006237745f7806d089e3bc43678db70edd1b86662898286a708dc495803f000a14f40188e8c813b3ad467383c5046e0f247788eb918f624ac01f800508ae02742f28e2b14be0e340ad836507f60d4c0b580310a2902766738c7b125600fc00284570c9e0a1c32d815b013908de22b828d007e00140d2c65b00f325bc6618942807f00fc00e8013034a03fc526803f003a069464d80790aca0aac3fb41a580f2339c17c82370f8a3ad441d8565034a277437047c5846e01e467382f90cb63ad4370c565145108de01f82371d6a1b8401f801d19ce0be45e98225071e01e449589490aca0f141e4893106e6328c375c2db11011b86673803f05f2196c11bceb5003a0f141e48ddd089e0e341fb85e080f300fc4958ce700f2007400980ff19360d846ee844d0bc22d74096c41f061501e675a8237057600fc4958ce70176024400e87c5051a17942af85390a7a3ee435786e100f204b41c683c50dd51f16673803f046e24ac17c865b12ae3774156844f1452196c00e83c910de138a11bceb5046d1bae2138c7e888b1274185423785220a1c29f8ce7007e0be432d8237003a115c4eb8ddd089e11144e9853f13ae0f24271cc030bc1111641d82a510de089c22289830083128c4c3403f808200bc673803f017602e403182f91112138c4f987c505761baa3e2cca30aca293407f80d100be1f12526c3bf16b927ce673803f017202ec020806305f22224271802f149a1baa271c02f051a0a1c15d85e502ee0e6c27180ff0a7a3a0c7d28aaf1c55222601f8ce700c6010401780bb0172))))) (q (q (q (ReplayFast.packedGroup 6 0x118c2328d008fcb323c59681c7186118c66128cff164618c462443ff87fe2e6a345c68b064a338a385c42b10a516ce2708b8d17660ccc5d744e189c233f419a8d2289c30ce419b8cf6829f053c48d4483818e2232123c413132507360d58247030e1e6a0cfc8af094622ca09ec1810399043609e810d0bbe120c665859d0776055c4ee870b0516064c64e84e1057e355c6fd84dd144201a418b413d855a0436241810d0b663684088c15707820a9437b410d89be120c088835f033e200c1e089dd05160a4409e810d05f2196c1c684590616037a086cea3021a07642f5413d82222774148828b0906067c1e083730fca04f449d8b5c833f055c0dd411189be0b342f382bb13ba120c1af81110caa37ec4a38b5d0776055c515819f144104464ee828d000a179c17e865513e6091408849f393e637ec1b6413d983a04f2505cc8b16c631ca385c70b0521120e24184de93e73a8c4e08252890727cc24189dd0bbe084c1af8ea310e213742228291128e17824f9c3c913e6107c4388ea31996277424183c506be0a2c1488a0b141e196c1778f8f033a29da507c35f03be0432505c30b068e0c3422980dd0032077c08a86f493e7277424183c5079210ac6018b0d06e60a444b785e108a2251c0cd8a1717b2266a241c2ad13ba2b441e282ab079210ac1b98c0312de29cc2f081fb1286067424142478356202204cc2bf088a0c341238098821b0bf479089c1021a3e5a4eecea309ad0fe652f83f889070aac32a84831731276e5908b19064a2b9a4e7cc011d8a301a4dfc01d06ee2a424ddc1ad1cd91ec65988b69045a2d620a5c14b01f107de4dd81f6822317142f5825302221ec21fcc1cb07920fe41e249ad95c6073c5a149a1916a3a3c2f2816b03ea295a280ca0f0a0106ee0dd82b0933707fc539498f9b2e0ac23a6c74d12ef106c3dd47638b6e1d8a4afc48105f9255e60c89ce8ae7119c2b9462788660494313495383f6237241ccabd11651dc641c886308222172241ccdf0859016602c8770886b05bc241857687f310ac1fc8434927725bc53981ff0d1124c65fe8566925b08dc22e4631838e18c22b9c0270ae5001e0e48006914715144514099813207da1c0c10f070124ae2ba8c28887316dc21c44938aee124a491c44f147d194675886508c63132c318440f881e2142354c4a909561aa2481cf4703c123fe07b80f5004123de30a8f6704061de2475cb971451235e0d68b968137026c5de478d84061e32357c5b70d5d1b263648a6e91ab3b5c0f048cb9ab22b0a0a6ca911722053245eccd10a9e333245dc1b304a11dde80087768087010c1104839883620e2451c2ef07ad222660b82b0910b2aec07c82b101a60b8a144c2bf0511220e00a8aa308aa338214ec243053a05ba2d3c0e710a104ce09985a6829b16dc0a6487994e625bc101857090eb1524514486f83be0012035c06b0009216e16785e890a70f04401838c843f1ba410f81f08e6735fc58341b7836e260a1f0c3e10e6520e6209899690630f9428489908fdb1fb43dc481986fa1e82406c049013d201e1ed8a2890073f241e447ff8f721fb43bf437d8dd20df40f847fb8dd22ca40f8c09b03e11b5e36b8bcc8fdb1eec3c3815d0f251fae00981a08daf2be40538b3a8ae715cc36b47e587920f043ebc0d71b41043622a8f2102191f56483820b12351f467f0899a8f931c643e447cf8fc6015c43947cb80663bb406a47c98dd211543c547c58a861e967918da101a2094a0e0c1c1050606f23d0c1f102e605d4429478f8d623d841008a6c8eeb0bfc1a582fc897b12f40f943f5970a0bf206ac1f30dd207c42e285c1013603541fa476f9a6e35941e1435986b21e8c1ab87b68ec716e4241414d8d5e0f6a079c153029a03ca38ec0131da917fe176834b068617fa1a6c22109fa088c021834d1f5d1bae00d8ce08d93106420b883087230e4436446d18b6e1b42371cd5714511b263648cfb07263472207c863081e2172368c5bf0b8a2722367c08101611afe1118faf09f91abe2df85c50b922722085c7fb1032200c085881a87370e6c48d468b863e0cdc68746658f72193e04088608bef3634590833915cd171e49d8de717ea0e7c5f345a78aee102a22bc8a511062472081c03908ea040a1efc5530aae2ed21ecc5d516a10dbe19b8b1c85e32bfc57242b5814e2fe2137c22d192908de0ba8b36846308dc1378231101109be13a826d12c909ae2d3825984b20cd419b8cce84b32dfc1998b7a846f2474483827b0fe108c6137881e840b08142e3833314b1081665c8ccf063633020e6c1830e69019e0e6825900cd00d60f0803505fa27045c28a8d1bf6179c651803505fe0bf41af8b851a7a12e44e0872717b237ec2ef85e704d62a3437d801305fa34f46f9820510ea395435f8b74840b0bf469e8249022a00cc7e58a33054a072c1ef86b1110a0f641028c470e99040e6da848c806b3a8c78e8103006a250c22b8236806b3a8c26f835f05fa040c78e8ccb10ea250c15a82311afa00cc22682f11b4228bc01a42f1803a03441784231846228bc01a844d03420dbc5ba42b589be0d7c4388ea30bbe0ad42228b748463072c23788230342004c11842738a36148c22f41cb878a0f5423f41039e3a23ac49188eb0df6179c1558fbf0ef2019c08181cb010209cc3e445cf97aa3c822e3ccb50642) (q (ReplayFast.packedGroup 6 0x20bc26e89d103d211d4193846705a60af415f82c1057605b443686630ed2084413189a3138626c478586f284c717342de882f09ba0c9c4e8871b014e098c29b482f92320c9a415c9d113c629a2413cee91d95200e4a386548aab00e42aa854f1005201e75980151e6d200e6d988028107029c0414803839e162a3f2c10d06c90e2e0ec8d3c835311d40d441b18362117a14dc3f704760e2a08dcb7513b6046c04e40d98df6088414d86bf01b22122063c125018e0ce422d47e19a062f1a3e8c00515e51f2e0ed80048d1713d450845c98aba17a2202c405064a0c745c6452b89e60ee429544058d162e72194c4591245086e194840480971724025417982f2086a3e4c015137d1f16141800485eb151417a46e7834627442ef8bf68873171421c41b188aa1b9a010c1b100411ef629d85668f0701841434771812a2ef23b5c5210ac91d066cf8f4d093d1bae5f58bff066e2d022fec00107da1a6c2fe446588ca10ec2468f050aa22382373c541135d1b866f8824c8dbf2a14368c8cd14a51a9680589828d47381c2b24693922a38c229bc9d1057a0afc16082bb0ed221b429b81e9148a28dc52184cb042225040ff8ee28a6f0afc15d82c10ed227443318211136229a45338463099614da331c2bd05820aec469876b119d194e48d86fb0efd18c623787c905f9189e62a8bc7045a31e2208c4111165052e069814a8c1f018414845af8b5e20ac41345af81ce21f22d3c1e7037908de36883d6811f08dc04782508b0b0edc2c2459d95b230ac76645998a7e33aa2c0ccab001a2dba2b9c1df00c10e2e3be801d0715152e5cb8b850b5d138e17e834305fd09ee409827b16262c5a13dc91d04f624120e6c06b1d5502ce0e680b289b726fc55341ab83560b2a268c5170bdd032e065846f0d25126e5b6859c88ff11fc0308acb052111fe15f8eb70515113e227844b0dd62a8a23ccd651d3e39da086c6fb02190b76331866f0c161a3478f80b2838b0b7476640bf80662b040028191017a025c06b8ed10122158c019847908fe00cc0ab80f91e360a340e28005017e327453082cf0d46080223fcd570502250a042c2bb1d2a149c042447987763b0223bc24d09ea117a0f2c49703c910a62c08ca2853b11dc14e432199da33741908ce8880b0ccc56943f9977621b206dc0db0c890bd617a83dc8097012c3a041cb83960bf21d9cb030fc901e637d807880c3018417f413399ca225a030c1331da2018478483f91d56025c048815705df00cc7608562846b0dcc3b84133810a01847688c9d01fa3a541b08ce505fa085c51880c39e463f4a042c0bf1e123b44030808501fa1c7477a818d05560a94424828b03b20ecc50140859e123b4403083f9193a07647918085055a0a2c74b85eb040102160308ed11e120fe40ce87cb1b42035c01981d9193a0e3c1aa80e504aa1bec42d840504fe0a846b080c3010a200c206842b05fa0b84099821b0a5e0bbc5428479046a21042148509088f324c5b4833718f108d637d80a1150a2bc423c8841085214243188235088e194c4ba868d1c59111e28484af09461b7c6198573165d10a64bc89390c4e253a177c6fb123a26f4542891b120220f448f81810946111a099c13308a20bbc561842908f32184542894d133a3d5c49b4429958620c4542440580660a2c44287c487f310fc755809111fd02e626880b8871b11e43c14247848e217a1a8c4d11a4d042e049809715622572031c5a7122101860318ed100c206347848849087e042a13ec9db023a0272085ced114320bf413e8423156602fc75583471e12076412a82a503361bdc5e089f306a2276c04e811d02161fc21c2c22d18690e063e88966853b07a401e882e81c711a42318c9080c3018c03081911d1e09fc1678191017a024c78482fd055a0fe423f831680c3018c1e28ed101c60a0c6728d651fa60f241e280bf14621074030853d0a760e3400d820186c23e52071c063078a0f247848ed103b21bec145859901c60ac40ce819b14120df414f829d02c2138a071c213078a0f2405f8f090402038a129c5491f99038e1b080e305f908062e28b8f04a5038e2c980ab14be26a42a4860f05ed018e03182ab1da2018c784818d1092242c21f8eab03360abc5e0820101c5090e4ee898284033b4450c8eab0df60bf4212838105ee114c4ae87ad0dc2178404e845113b608041d7811d0fc1038e0ec828b0f7a28a2031c1d904aa038c1418ef10d823a540ce8ce5017e3c24768806305623f4c6b286bb0dce3dfc21486fb0f5a1b8426d8b5c80c717d47788ce506aa1bec2ee89d700c2225c52d853d093e0c041c284270dce0c143d686e11d0219bc472896d0d1a018a10dc49d12b9038e0ec8edf0336067405f8f091da21bec1b082fd080a086c0c8827f1ac20b3c150834d01222f0407182431452375c35280de84870f4c23e84f70a95086e0ec819d080a0bf47848ed10df60a2c1218253100e0a9c504821b10b602ac22f816f0936037a403cf090dee201a121c5bf048637647e9440585fa02fc1b08edf1e123b4437d8599084e10b449582ad054e02ac145887504a626a437b8d71080918c63188d0085130aec5f78288818303042b249f38bd63a5c17b49db95d2276a2ccc59910b5277626d89548b83013c01044358816170421a40cb8896032a49dca3b127633fc2348cfc9277) (ReplayFast.packedGroup 6 0x5dc509841f075a25b207dc041000603ec0a041778082000c18f83351569054e020800302830c7c19b8ab881f704bc07d802f159e01040018337000601040158ac714d62b541b883931aee0e5207dc0830082000c01784311a6e3d1407d812f159e392c0098141068628144bd833707262b1a0a0c30f089a1a2a097c04100060cdc19a8acc81f700bc2178431077e0ef474f8d571315020e07d8002809f02043da40238046020a020ca9f000605dc50e812f028206f41af815305d200bc217804f19b214f4020841f0846265c25189928083000c0bb8a1d025e05040de835f02a610bc0c7897f13061084020418f800605dc5068153085e063c4ca83e7103506f60018177143a04bc0a08a0d086610bc4b98a9f0672013c54983f7083e2a3c1cb896c828328340178433085e06f44b9884f02822a4c2cd842d01020dcc3d18a8f00d63d644dc41bd86be00bc21781bd10ba217c54f8339009e128c5498345060a0ff4431859508de18d20dec35f06c200bc0a0808115261edc2cd8f5b0f7504be50e8003086204bc42c8f0f06c202043d7412f943a04bc217843113163c3c210835f13223d6c4c6412f943a05dc0978a92831f0e5c54783f7037904be20680031eca16c4217843113163c3c097833906be0d840ac898d0f5e063c4b8895a82ef05dc0a9ca9302a6000a0deca87064a2a7a0bbca61005d054e19c8a9e8007279419981bd000627a413289cd13de00bc21983bf006603f407f815302ee0d2c4b6436b80663b0a0dec265139a06f4017400384ca27340178003037b0e941c989f513e213cc4ff81bd13d9000e1db85ed0cea1a0c2f98265139a00bc217843100663b0c4f8836906d610f400182de876f36444fd437189da033c1b8439588ce0b7a132c9e5075a279413289a5072a27a44fd83a78fba37f21cac2f913dd09964f28431023a0fac34d8679151211ac500402f84ca0e54017833394020ccc4fa4395805e2792130c6fb04c2079c1214265805e1e0c4f28395139a00b41db826513f50e56017805b13e200bc3c1869913f5016e1dd805a837b0c74500402f805e03ee47e83371439016e06b80fa809f0c9419b8a86805f00bc54f802b0f0611b456a402f805e0cdc54c402f8f0600bc015846c805f1e0c2348431009e26e417c806b150636442a786830bda1a6c35983e915b20e3c1d783a7038600ba027c04f00b62a0a027c7830daa10c42a7804f14e204841f7869f0c0226d4528404f8a9e1b54218804f144a15542c58a0d0d7200cc34e83e9071e0e547608a8e809f1b54240804f03b206f40f38a3d155218e435a843b0996294236ac1d314a1016e02d8a50805f2834549802f1b8911b61d5826588620992220c46d14c61b5433b84411a991f766ad8d9084cb099453147c19886254c44a478395b62a9419b8a068efb06943178ca2869f10147b742c594aa3ed450d4277831636ea0e6c84d069e079c0e64261839a2392089c113038d07366ca81cd000a1df41308783012a3aac40982770df6260c428891112da176c10380e7058a031c15389448f071df404a81cd000a3aac07e8261085a29bc3c18207179a018e03188128f071bec4c14261839a227a12bc2610ff2095c3f741cd91ca07343c1426184da098447c478380d61e0c47287c103b21f7445a8dde8fbb1e0c472877d058612fc04a819d177a13d427887cd9da23f4a3c1c77d11ca1f040d681a30f051f0676f88e48f07204c497879713091df63be88e48ddf174c377477d92aa02540c8806b01790a6e5b58b7916e631b45a2416d82da0a6a38dc16d0f0503660b680d88de705b47bb460f82da183a065c16d019508de0b6823680c305b403040db82da036a21ac16d0869010e0b680428d7f05b435f40f382da03ca1a6c16d069905160b68144899305b4264411782da045a1cec16d073900be0b6802e8d8705b43be40dd82da037224ec16d0939184e0b68612888b05b4222466382da20da31ac16d139117360b68a26887305b421c415182da05422dec16d13c116be0b688f4809b05b4026401f82da007a055c16d015513f60b684fc880305b420044c782da131a247c16d091d122e0b6848a8ae705b4424443f82da10fa181c16d060505ee0b6817a82ef05b40bb416f82da05ba207c981081d08a6114858085bb062c10584ad011a0b7452a4537a036194a0f8c01303e112fe28e85170ee1113e0b6806b0f05073604a81cc879b16342b241f1803a07c21d9c5dd08fd0c9e3e486c307b5086600a8219194907760b68908839f07740f041c7838600140e341c982ba21920e3c1cf038e0c9c19b83b2838f073c0e481d3038e30820e4c1cf163e07245804327864e073c57781c915c10c9e6ce81cf839e2d940e78c8f079a0cdc6cc41cf879a36640e7832718150f365848b0716160c9e19b89ac8637076422781a085a73b5c6ab8df08437086c684831b1a29001e31b8d47000d0b0614282ad1b250afe0b6857303c10af625c84be857716bc40987c101da1f32144c5510dd5098e1e6882682db05b44ec832682db098c37d816d105e0afc15d82890c6a1fd42658ebf1dd6274415f82c10576291441581e9118e22e413687dc8513098c050816d105e27440e48a3913be328453d426382da21c415d8327057e0b041fc8cb082db0c9c0b689d5066e29120b6c16d03be0a220b6c5cd0b7a))) (q (ReplayFast.packedGroup 6 0x83e10784fc865706340b98091012623fc0ac42d78a7a136a137cb27014e01020dac011003206d45f842399a5e234c0ff8794841f0884137804283331ffc5788203125102de002820f00d600c401e81df00ca076c2b2819d05560ab41958f55157602dc2c081990672035443c419983323244635894901c630346438f6706ce11d411c82d709da1acc250893c865700f410781df0aca06740ed86eb06560ce46358949023e207a19cc3391ece2e0419b8cba867301ac01884cb099a335468c88f705f21fea195c03d0ae228a41c7832b099631ac63c8029072a3032107c00503be076c38782ab1e462e5c02282a10dee083a195cbb5066e33fa0e8c47508e6309a01ecd0110de335c6498d2903a20cac68d82f91d0e0ce46828ec703b611cc3598c331a8e00f47958c5086570cac5db43399d0e1594458405f8df6017c34880e7079d0536357814d0f920dd4611431b86360044441432d8836187a191cafb014e2cf215ec9c7123908560c180810a0d082e15e816082df251c71d4137826e0abc1f581370556103409b821511660fbc10588950baa05bc2b585a91c1e28bc1808943064630b42674323912a1d7c2568dcd0cde1a346168dd5113905be4598215041622542ea82b30ebe062c196840708b612b46e6866f0cce182c34681530a5e0ce41ec816f10e6369c1918e33080505be28185e3097233940b743398baa0ce222dc8b3042a0fbc20388950baa0acc3af818b1162317c24c866702a614cc29888871caa229a196c87f112a08543af818b099e0cb46168c4b18be2c92203c8b3026e08541f7820b080e332c517894286730ce470d845a895b15b419a4407880e116e2b68872880f12c4201cc2d1139082e44a85d50ebe062c38187011eea067c457820b10fe3734338866d0b5212a425586c70b120f6426a83878a0a143472d4215826e0aac03586fb115e1f4c0cf8895031208541c3889d095a19c416c8788826f20e4080c40d105a1064562889f055a04043af80810fa622541fe88b119460a9c43f85d9111a039c22d4101855a1f4c0c083fd1162328c20381370b0e040209bc89d0df60e1c45788950bb61f4c09b82c70cde1a342c3840306023f447198ddf10e5101e03583fd11621f4c2ba83610b0e3934203458786e63eda2becd9512a1151e2a38ca286df17dc576836f165515862ab88b083df260c4b68dd112a904fe63a8bc718f2301409f8c548097012c0f745418afa127a1abc2830b310b761ab82dc8653150419443fd8a3e0ff22aac1770c95086600e821884df1bec137442997de18c218cc28513410806035820081330c6404c41ef83de051209ac2550851016609a805888b7049422d4551985e19c210ac06b06c20bfa007ce190162057c04480870cfe0a6474c81e3042a003a287cb3f14b9141e25186ee88cf0eb41db439588ce0e52274c6c301bd02ae6c580aa836306740d844d39306082c4aa44d186c20b4c17e446188c22fa41d78d0086a3178c1b240b986a202e2263c4b9096a12dc6408fd089372f645c2447d8a7e2fc2137c4b9096e3df206cc26f1975025606c8095008511b62b786231bd511a60928e7288833d3437e443d98de320c19b8b6088672d7c6fb44318aa211021cac3671ca60e52217c0fd076d108e29385070dd510866298c6b045a316a20bc6290f86082c3e344118fea0a2c13543fd8bba084a05cc0b919110fbe20888ac87d722cc20b889e832b065472f43d590d20a421e9cdf107a60b4a0adc15b1b6d0ede1db8bdc878307c442a43bb9cb226ca1dbcbd7066e2cca1d4c50f0dd508b6274822d0de10e9e0e18005038e0e9c1d485691c050ea600282a10922290470143a7800a0fd21b8c2550fce0dc411843a584aa066c0ed8bf10fe90e5e6ac82f708fa1b821b8c2550fe50d7e60f88988697163c2ca816e815f015c0c0866b0cde18643058165015e1c321a2c1ed0346305219ac7c10bf61d7a199c333072e0eb458d433395ea0e4c57b426388e6098a192c00505f90c861e084c710a50c7e2b08b6d0a7e2d1a18eccef07522f1a132c06d05ed089e0ec8b84843711bc2f741f786e60f5406e842a831f086c190417782ee063a0dec5f715f1063e27a82a70446165c2c8818f08e2390a0c7c4f5054e089c00e859b14ca38d406f4177854e3d145c7401f803e085a052c9170fe1000e00180a482cb000c0b2415380061ab20a0c5970b2205ba055c0ab05f904be5e38bc9063a2f4207dc6331949020e2ee849a809f37c40fb4041974e132c5d4402f8bc614742684003885e00bc020885d086625cc041800306c2013a020c00302ee02040208337025e00bc07d8431031e05040a987ae831f000c020833701f610cc0c7881100d6271450a418f86c2020a0bbc003008200bc19b8433109e10c442c812f01f6054e0a982e907ee28545568f79074e2b520a0c433109e02043d1402f825e03ec0208003085e05047b98337142a2ab40178423075a25fa017cf73085e10c44c5840d005e140c2d585a5084a265c1c783b91aae3e942c383a71266265436c881a8283054c210841f0282020c1af840d000601041a183f7066e03ec020802f0a063d942d885ab0b4a28545568f79074e260c4c384d30d8a161a0a0c0fb0082000c219842f12e6050419b812f07ee107c4b68f7914290506217843312e603ec0208003063e) (q (ReplayFast.packedGroup 6 0xbf437d8025071a166c06f4025804a018c03c80bb8ab60502051c063097e01e6031802502ee007c035828b052201e405181ad1e12239a03cc06300f2007c0128291051605dc0358161017639242db80ca80f3007c01282910516018c0bb806b00f202ee7848fd880f3007c01280630a46146c3b8828b0df6094a012c0c70176009405f85c50b7e16dc074804f86c201ac17e804f00f103a605d801f018e02fc2e286fb0a92151479d86c10f1102fe05d801f004a328c1578063017e03a41a58be5017903a605d801f004a0396651826a817f02ec00f802519460abc03180bf069603a402f80e5085d03a605d801f004a328c68640bf804a02ec1578063017e031c072c01f1946017c1db83bd1eaa00cc5488078818f02ec012801f0fed02fe37d836120210096031851f017622dc29f853d0a76009479d81c6817702ec45b80bb00c611bc05f845b018e3e6429440c780d6018c23781e106c2146c17e8771054e085a05fc06b06c2240a05dc06309de02ec2378770817701ac03ac1e106c20f4c03582fc80c7018c00f82310f02018a039c30b061a11343f5406380c6007c03583b30c1d018e5ba807301ca018c5ea8073055e007c035823b00ea018405d83d480eb1bec524801f06c20c2c3fe8d6f057a3f541a280e71f8d01ce03182af00e60edc7aa8b7504d610741b0830c80e7018c157801f00d61c6c307853f0bba0ff4039807508e208ec2f0407587fa17742c983c91eaa13a2039c06300d6007c30783fd00c20abc153801f0df61e2403a8073101224fc4258961024a104c73e861b0d4204a42be407381d2217c4a58247132637b430d86a1025236544ba4063855e007c03586fb017a03f40318061054e02fc130846100e601d648380e9123501ce157801f00c601ac05e8061054e02fc13080fd0dd61444039884b0bea24fc55b861b0d0e1bec4b184c50f121c6c1aa8d9512a201d4180809c80eb0cf4170865b0f5901ce00f86fb0f12079c2c1835501d2207442f894b0832031c65981250b3e168c30d865d0d0e0a6424b8d95094a25d435e863703c601d4039833e81d3176c103882d0202120a05fc2af003e0a9c03180fd0df602fc5e889551306251442885db018d02fe1578abf00c6109c461812e817b03f41db806381d2018a05dc3611b61021601382de803f02141508efb0b6e0ab405d801f032201ac7848ed11ac615cc17e821703c209444224085855a007c0c8806b017e0184042806d1b26072c10080930179072e7848bf2817f007c14680bf003e0ab429380bb128604545f98d92817f02ec15580bf055a007c03582950396250a10bca331dad02ee0e381c300d6358c1fa401f9bde06442f28e9505a201ac17e8d3d038e02fc00f855b017a05e413e87d2803f37bc74a819105a201ac17e8d3d038e02fc1b085e50abe192429c8217003e006c05d802488c7197c26a445b80d63c2212fc25f1041115e0c68eab02e60562224c6fb0f1108d611a8b0e88833f2c7e944238902069c6bc81c0882b15dc30843e7806618ca1f0cd4915510f4669c8cda84573f2c0228a22827304e4117822b17850ea633a8c97193230e40038c0e868b212c0738906858f0a0c0d98440857b1bec7ef42bb80663b0211cc239119e1e3411c8940857330f45a7833718810aa65a28c1b066e304a151c0eb0751010e35f809700850a5607e82ba84331d4c0f941ef87c21ce20c7c64b1046063a0e2c3e307ce1eca074cfc501d203ac41e41b7806605ea0d5c6df0579063e20487f482bf20a40fd874682870fdc322801d061904f625785d709b102be1b2818e801f003c157813c801f204c488812712aa1e9c26980af128a261c38987150a9a260c527866d0d8e19a436986670cba19bc305866b0d2a15bc2ed818b06ba26ac25186b709aa0f64338850d0a0a16b425484ab0d52003c22486ab0c5617e434b86b300fe01f42f986810c7a078c14c829502be272c05a860d0b3a0f4209ec9830f4e049c057894510a2134c040891112aa38343378621024a1e9c0c5814301ce204a057c1271222260c3d389550bb6134c409826d035606dc472808b0cde188415981c510a203f407383b7054e261c20a897f0afe07bc09e8283020e02bc44f41ef90a2260c09389550bb61e9c269891104da06ac3378621130e10544bf8d651f0507164c187a7024e25542ed84d31026244413681ab036e239433686c705521adc4c341b79306049c4aa87a7102624441368d9505ba25b209ec81312f63ffc4c1812712aa176c3d384d3035619bc346854d036e07bc4b6871f011a1c8450d84630e2e0712093c2ab102604f43d3842301fa204c4c188511222039c16383b7197e096c44f892f0d4e239435284af068a244407e88511026039c16383b7197e227c12d892f0d4e239404582b90a7e25ec083864302ca0494093894512fe08642b48ed91d3e0a8c2164423855603f43d3881310a2244407382c7076e32fc14b889e858f039c142889f0846015c3e84297850a3e220c2c12504da06140828211052e0b1c2cf85a10cc211a2211c3a70399101e0458b888577115c15d86ea8807160c211413d827a29e21f7c1c711610fae2f28930879f355c110431d99de0c74639418f86b2063a0dec26b023e04840de436795361f14225897c86730ce415582ba867322bc15580050d921bec21686d70ebd) (ReplayFast.packedGroup 6 0x27a0c9c02503250776012873683a700943bf41d1804a1d720e7c0250e79072e0128758838b00943c941c1804a1e420dec0250ead0646012872c831b009439f4179804a1dca0bbc0250e75058e01287b882c300943d54159804a1e720aac0250ebd05160128724827f00943c34135804a1e9a097c0250e6904a6012872a824b009439c4117804a1d92085c0250f7d041601287448203009439140e9804a1d0a072c0250e9d0386012872e81b700943cd40cb804a1d2a063c0250ea1031601287ba815f009405740bf81ce215a055c15513060b744b5880e81470cbc0e281ef0e6102862f185ee812f1d240b7406b929201ac21083b680d720ec09f8097005a01ac3754097838e025c5e78c091922172c62b4097872a10c46064095929215941f740938622037a048c5bb05f9007e00f836480eb257c01a406b97722f3c0628bc280d3095c409892504b62412030c1050a6a054c275823c809f1fcc1b88ea1055e0aac37d8051000a01a40278a29008212e45ec8dfb0a5a0dec2898b7480831a244b78a7303fe0102027c0051d4601a40e184df06e20be475084c30cb63a341eb83dd00de05a40ba8b75196e09ac6b780db07ee24ec15c843306160aa4027849503d21934359404192de1a2412f8269080e29ca003c2ff174e01040ed8b4908ea077c5bb81c3087a2e1c2ab8dad0d662ea40038b52808310f45d3804103a6279c5754041887a137c02088ae80bf076418d404f891a11940e8404398fa0b94605402580d6007c17f40218ab6157411d849d022d007e01085bf004a007c021805f00c201d40278033014101d6051806180c200842e285b7004a1734237853d0a760684008820080bf018401085c50b6e009402f85cd08de14fc328405f80863c8c03080210b8a007c035804f0a7e1c6c0d283b71bbe017c6b7404f8086018402780210b8a009400f829119460edc6ef805f017a31ac62d8c63078e161433a868f0e220e8a021c061004216fc2db806b0df6063416c8ed1028a071c0498091054a01d40214093804217142db80250b9a14ec049409180c2008400f806b01221bfc307409380d63aac04980210b8a16dc01285cd0a7a0802048c18d00c201ac16c80210b6e16fc7688145003e04d437d8eab01260244784804f012a00cc4628d6f078a073204ac95702ae09aa030c0210b7e16dc035809500c20afc0e780ab031a3aac16c8ed1012e122c2a48902815702ac03580210b7e16dc04a8061039e0afc0ce84f9049210e43b88ef2815700842df8025003e01ac3e640a181f2034c7e94095833a013c010802500d613bc04a877109a2078203ac53f13d5013e01085c51bbe00840358a970156007c03a8ca3014201ac30780210b8a16fc2db804f1add01d6050806b003e02ac3078075004102ae05080a380d6008400f853f0e361592050c06b003e009401084f71cfe0ef41dc84571da217142df85b70b9a14fc3b78fd2812b156c6c94063877209aa010c02500420254237852b00d63c2401080951da2018c755809105b211bc05583db0de6107c18680a3003e13440508b74815700942128a95176215dc063840a812b028c012801f0df602542b285e8812b028c03580631d563c2400f8179012a02ac05f877d16e902fe0518fa0815701ac78480a3012a093c0318eab02f20b640c68ed1003e122c6fa8162812b01ac03180a31e12063415280950dee094403582d909a1028e055806b003e028c23f40ab80d6007c0518061089e018c75580911da23c2421f86f305b2008401285b505fa2e144f983e7054a1bdc69f83c502163722051c06b00c63b44784843f0de60084012801f0df611bc2e4806b05b2009437d81dd083e0ee417e82a507b602ac17b406380c617840318021004a10b400f888900d60ee4215837306c20bf46f881c7057e250c1a9844880c7007c0128361004206ec1738c3b085a018c0358f090df61ea41e283db1b2611bc3b882fd09a202841c685af076e35bc481805e81430954481854680c70084012801f1e4606ea010c0df004201ac0318eab0122031a031c0210142112c051819d017e007c01282b106c2031c03980191eaa15fc1e4856519c2018a05fc01f00d6183c07240a388de0282031c26700c502860508455003e009415880a30afe363c74f80e108f200840358f09017e149406582831175032e0d08013018f0d8418740bf9d3e115403580bf0342004c18782f502b502fe03088ba814700841b0830a814300840358ed1004a007c22f898f004201ac7688025003e028415885791cb23c8c1e340a1804203f422f806b1da2009400f80a1056215e472c8f7f03fa103c48880bf01963192050c06b1da2009400f80610a1e0ac2010c06b004a007c37d8453089a116401080df093a17a42ae877100c2359c0d08d7d0022099c0e08063838e227a010c0df00c6028c0cd806b1da20b8c05083091d3e11e407080208143116403180a300d63b441718d8f004a1bec00f849d0bd215340e180a1018e2ec41c783c31e420f2c1b781bd0bf9031e0638b5c819732341178bcc818f0f2405fc01f0dba07f413040a380d63b447848025003e0ac40c68eab0de60564048832b05dd018e2268d7d089a009400f806b08ae0684158801500221164226845300d63b4478482e30ee23984112402580c6009403cc59b16b90096031806b0146)))) (q (q (ReplayFast.packedGroup 6 0x93c0b0410f8282200c0b78ccb1d42002c20285b303b21be4087812d87fe149c22088230259043e20285b3012e043421681570b8e23945408337184207a462240979d420fdc0a1810d084902162d7882280171fcc042816300160cdc202815f03363a8c26f8ea103c231d427082fd1382025c1058c3b05a6043c5ec408586e232da005cb7d06e2058c202815f171a2bbc2d98b65012e10b4349880308d62d54158842b085a06ec61d829307e60e3c7e58bab010a2ed427386750c6e1a3c00581e482c72ecc647809702be2cb466980a7191e0dc41728d23085a1a4c401820082bf3a8c0278f1d028205bc4018cb7069e16cc0ed819d074a063c7aa8c028283323c094cc75066e2d9203ac3971a79009675084df1d463c74401894716ea096471d802503c20bf403a89c100b228d421981f507ee0722012c4df1d423a8c78e8051009e0be43e5842d08561be4741802482430be402c8b84818301dc1a24059868603042dd8d571be60e5c3938549003e04a402c84c90802251c5ae40598686007c26185bb1aae045439383cb0902177c7e5893b04d60dc411a805906de16cc0cd819d0c5a04842e083bb0d720c2434e86dd071e0fb2060c3430b76355c6f9839709fe1524173836307ee0d1c185844d003e1b9c0fb40bd800a0bc201cc2f10072279c62d403985e232e417c8cad16e21f2c61e849700e2304c62d81c7053900de01b8039047d02ee017856481232cd404e839307ee2ce2041c30304e501a6041802f8a3e0abc07e851d017a16440d082ad005e02ec2cd80690a2e02440a08bad018102462e2853d17fa156c24f81e1012208ca05ec0330b3601a418e819b002d02ee05d8f4d0b3602ec28b851d17322eb4034851f055e03f405e80c183fa0c7205ec285000902ee05d802f055e147c07e859b0a2e1474060853f00d20c74156832f08860edc37482ee80d316442ee815f0a3e0ab423880690a3e16440af82af0b5e02f20afc51f0a2e14745cc800e828f1f540e941458f9e05e2094c56d0c7504963578382823f09841294117871e100a01ec03d165d044e0a380da821f043c1934101841e0d3207fc1811ed503862a1847681970a541a840c7840e0e042848fce81570f7c46d4059917a155c2a98d24808f13c45b64003808e000c43f4047800609a4261804703f6194a023c0030636005c48e87db07ca02ac45f400380060aac18d4003808e016400181fb002e29cc055c2a11a7e0a3408940598006011c00b82910226005c448404782f2011c06282ad0635011e00b804702c5012e092858301fa149c1518160808f000c0fc8047009604bc073818107ca016415081c1083611b2025c00300960384150819102ba34fc094404b80960a8418d404b808e160c0c080e7038a0cac2364047800606340fc815f054206340fc815f055a031c00b80e5020a0574074810107ca34fc0654003800603fc02582af054a011a025c825105207fc0e74047802e03fc14c82910156012c2b780171162142409b8d8510f6152c1f2804681ff000c078c2ab1059000e00b88b1000603c415682a10fa621141f2854b114d03c600b88b1057e000c09d82991946039c1f283b7008e00cc3eb8f551d462a42001c01700060a42055c89b10ee07fc08b404b911621ac0ff81bc808f14540e84003802e0a3412a82ad0542011c3ec8117111e039c00181071a7e22aa023c2a1111a005c45885d10a12011c02580e7028a04dc04080f08097005c4588047026e11b2023c1810306051200bc017008e1e241d382be808f365402380ab19ca3bc40f981f506ce05cc0b5804b067a0bfa055c047002e2fbc1a540479b3e02ac2f28045008d02ae2b280ff0a3214845d68005002e075c11281cd04e2069413688af0a7e06d40e580ab134e029c08f832309962bf20e6c01703ae001435183b7023a0bc207fc3250aca005c19481d7044a07340758339076e00cc7618e4b01fa3bd407f82af01a22a543178d3d1cda1aec17b4339802e0ca411281d704e209b444a4329864a17946ba816b1e9a011445040479e9a011a00dc2210446006c78642539332055200bc5e309ba3bc4703825317c6178c26e84b3002e307c2b6835309860ce414c42538bc613742598be3183e005c44c85e3189a2f8c2f184dd0966005c60f8353065215b42618339050e094c1b683e311250d4e2b681c7170a2f8c70882fc81c303840fd87de865315b4161831a85130a241db42eb83e21ba40cd832881f70bac3b140ab80662f6400e80fa814702ac0514351803e10f21a5cd95066907260ba83da8083210c433883f0392211a012c0250081057e012815e8473009411c4345804a2032007c025001d049e0128126841700941054199804a066219ec02506a10cd60128ea4865f009420b432b804a25da18dc02506690c3601287e485eb00947f440b3804a02ca177c02507f10b96012874c80b3009402c42e3804a23da16dc0250eed0b6601287ec85a3009443c42bf804a1e7a15ec02507350aa601286648533009427d40a3804a028a14ac02506b109a6012875484c3009446c425f804a3dd212bc02505b5094e012875a84a300944b7424f804a10da124c0250f09091e0128628847b009432b41d7804a075a112c0250ef5085e0128768840f00944364201804a3fea0fec02511e507be0128ff883c700943bc409f804a) (q (ReplayFast.packedGroup 6 0x2c476404d8016202a024c00b133d006602d80491c0e0dac019886f003203f464e8f5501f20efc06880d300b201b41428193009a1dd42b1405986d6012400c80fd006603e4068806f193a21bc02c805d009901be5f981a71b2501763ba82f680b30dac00c80fd077e00cc64e846f082a3d540248e0700b2208c0494059850a064a024c033003201240bd82ad0325012602c851b005e381c019848510de00640ba804905823c8c145877513e5016607e80198016381c02c80f701ea0efc02d8019015e0bb43cc8c190bfd006602d8e0708de016407b8485077a01742ae855b0a320a0c24e845f00320bcc47f4019803201dc451815080bb002c1578d9310462e7c18881f105560e342f485cc80b721bc17e4059855e149c2ad855d1dea21bc73f8035062e123a01ac03306d60ec2010c071004100b61988b30804f002c48f84a312350096005882109462072011c00b0195007e005900503a5007600581fc802b002c00f40139726092a004c19302f500060008b0b0f96302c0008b0b16ce31dc015886f18d2002463b801307260eac642836b1925004e00980011615004e5e88c77075a2f44016800510de31a40ed8c0b00130e54647400198ee000436685e116ba00246498ba50cea17b4009805b1909004e647800b1f56004a004c00b00122b3c56e8c8518b2033c2768c8f04c6004e63e8343003d00261d5839319262b3c642400180022f4408e8c77075a009c00a82df002619f463e8601191e002402e81c3038e075469e8c6904823164064801c801331dc1d6811d00120076077808116cd00060058bd1023a31dc1d6802703ba005416f867d0cf2180434d8001191e12241f8401594fe323a009c2e1143d002e009800b0bc2000c00b8ad10046004c5ba87f30016005400e81d50ac10076009834e802b004c01289da80273a840058013098e00d432a84dd0bc60a42009c00b006a01cc1e08003003a004c00a80331fa20c3c22c857b00de179c15682ab093a0214324810d1806056c02c406f801600d400e801305220a1c2f1866302f9007601a800b03421134187801d1d660f04001807309be071c18689fd1186227a01ac06f004a002c01a84c70016195426e85e3194501be012800b006a131c71d84dd0bc601bc23781a110462a82037c00b006a131c66586551c7609ac1ff806f02ae030a037c0350016131c26e85e305e20edc037890d196d0166516809c809f119c01c4043811202d2012c00b0009008e148800b8016008c0ec86f88047002c2b68ad11c4a1fd401182f10086002c0f381c309860ae40128cb916e2029c1064025804a010e00586f903b235bc00586f9035a15b456887f48047002c25c804e8043125c56b400b80860164261802301d601e40058a7f0386076404b801900423d540708029071e1a4c086806d1f963e7437a83cb01060b7c5838d7f02063012041c6750cee1a3c35a8edb139d008604b801d00320674075804300463a8402c81d909860bf403c800b14fe137c0e182ab054a020c79b812d0516153471889150142008421d83170e3a13941bf83f30d661ae41e580290d1e19ec0608cc70666040c5e5873281830da416f8c708107016401180eb00f23a8c26b810d0516020c5ae4097833603ac02180231d42016417e80c100f23f4418786551c62208c08680e105162e4c06e8b5c8107025c3714079804601e402180eb1c7612dc7e88019096a177c37a8ea309be08ec041801d0606332c6ae816d054e0f3c0d8405980b203ae01185e08107177c041821280b303ac26f804300b20782075c0430e52078202cc05905f9038601189d2813b2c3c505409186be3f2a037ccbb17020cdc66b40238086137c17e80231006251c070806f03c23b5c0d9819d1b4a04546ab83bb02421502037c02310060384037810d0122010c011880301c201bc1458d57128e38ec00582bb012e027413e8451075e153c40a40918086008c40180e100de0a2c6ab82fd09be037c1a180910d620aec13388e503fe04d2048c30d09bd01be401828b1aae251c71d8f9c8047130c0218ea31996002c0e1854d0bc638c45f18f1d1de227e425b84b3050a086c60f84f308761ae4301869d028210b42128dc90276198c03780190e3a0c5c1e5813305ea0fa419980eb004602420a0c0df06f21112099c4c30a6d010e021804e81c31a244cd8250809f38c432a805103be013c11880250071013e7188655046235ba021cea309be16e425a84b305f2077c0ed819d1e3a013c5cc894701c2010c7a5823717a605a41bf8d7b084e1042021c1db09be3a8c0ef8f1d009e251c51485b9096a12cc018819d1732038417c84b7094e014466580430a023d54761814b14c2158a021c00b14fe139475184df06aa070c2618d6f03c618543fa808b1af60ab40bf81671f860d0405a842b05aa181421a863f0d0e0c040f581ed067e11d476d86b30bda170c02140e19d461e941268b971f7e03841c487a904f635ba096c2830bd60992087c02f0265002e0e184c300163a8426f8ea3021e178c2b68693025a077c0a085b3069e184c0b6871d02c6050c67e8c4f18622fec68f81e902bd058e5c68b3d15022eac0afc3a111c9050e19b8c21163e0ad4622412d85062f8c2b68a34821f043c67e8141100605bc6658ea1001616cc1a78bb3012e347c0ef812d165a043469480a7073e) (ReplayFast.packedGroup 6 0x20f2015c0cf0001008e03781d310fe08240068023121e138c2f0402383a601bc104833b0045003e00680350fe2003c015803980de074c15582a1055a20f44808215123d003e01c800d05e2074c3f8805710fe003c4838b4d1d1e03f40b583cc8073003417881d30fe2015c43f803d120e012401c804511a90126024806f123a00f448381d3118212bc00f87f103da190432c8e8911f60aac79188ca8093074c00682f10fe2015c71f887e807b1fc4161800f005500d61db82f1023a1fc2007c7f1001a074c0378a550cde1a3401a80310072029408e856505c2003c1db8a1b077e243c27182048073003417e403585fa01bc0e982e105d200e2015c907158600d4145802a806b01bc0e98fff0cb6016c487402b923a0f9456181d300de241c52a86670c7e033c0158035023200f447d88d7172e398c460403d83a6015403780cf0192241c52a866d0d8e19bc346860b0cd6196433385db0566061c3848e8917b600f4257808b027a30443128da700c20594243849700e203340ca403d8346070c03781d311821a1473680399436243a01ac90700de033c0e98187006a18243368e0a806b241c0158031124e033c0e98187019219cc3b688c11376243a018c00d05e100ae0e9887f194e015c05e4013871e0122006c051007a2fbc237807b001a004c1c7804f1c922e5401a8a28802700ac009803d0886020c5f7807b00a200e419b80ad053500ae01e8bef00f611bc006802a802700f45f7807b08de00340098cc9005713cc03185288027014401e8bef00f600e45bf802b19a6110c60d808319320fec75a81c3072631b416f8cbd0cee0be435a83d11db5003601e802f0106004c0288bef00f600e423780311d6a110c0328d6f001a367c04a8f4d03e6021404b801e810b3d340f980850259025e10880a1010b0aac1f5874116220964042842a801b2dac0068c98812b04c414f4083807a2fbc04e80131446110c018846f043e01ec00e8d6e802700f45f7807b002613d475a84431cae2e5c04e8083019635ba041c45d02d205d41ce8d8f054a0edc6b7809701de039c17a4013807a2fbc6ac846f00621f2c009407b8146020c2a6803d08de2fbc018844300f61fd415682a10a9a2334542407b972e004e1258409002605c40ba845308b2025403d40a38106153401e846f0aa9020e01e846f01061554051803d1d6a110c5f78f4d03e6367c04e84f508de00c4496847d172e11c404a82c701f60be405b801d087902de06080c304da095a051c03d124e027615682a10455020e01e803101063aca04ac45f060e005432340838106076c01e8095005e08c204ac03d08de2fbc0c78ba3124d023e7e981310561020e04181db007a11bc5f782ad05561c3c04483eb0e82025401f808f010a10ac5ae408f87d6114c14b843d0c8e02e4182808e812b020c2068b5c81132474368881e8107076c01e8bef01060224387821901b902260448e570fe9020e0ed803d08de2fbc5d1808305f208cc18a8095124e0fac14b8453060a191a04ac08f01d626dc73681f10625023e05d8880810700f45f780bb1e9a076c237850305f607cc07582ab07d6179415087410ace14bc01f808501060adc00f825b1d22023c3f4820302ed023e2e988011b361b940a984af0fc50216182801481072324035c203027d00fe037808304b601e201ec08500d600f402887cb000a21bc0ce8565007e365472b82eb0fea0ed4051403f81ee20ec4a4812104f623944ac8161007e20ca042c06b007a0ab415087cb10de08642b288eb021a20ec4a4898480d71f2c01e803110de001478d819d0aca0aec07e839101aa0aac13d809d1add00f6437803d006201ac1e28d65000a1f2c0ce8b970b9e023a035c03d0062044455d403d806221bc01e806b0aca021406380890f960aac3878f550ece037406580ad0be10216035803d10de159448e80310f9602540ce80851ade02dc15087f4816f02dc15686de816f1fd46b74085811e35641268e75002610242db85c51b420c240ab832080d721bc04287cb00d602ae09c8446810b00f4437803100a200140ed819d0aca2064044870f016e037401c83b70b0a08b41d4403d90de00c4028854d010a00f405b81030dd62524055800503b6067440c809701a20cdc06c4103810a02dc028803d0a9a21bc4a480ab018e025c0688132818f00c400281db033a0352042c00510de02140558e871292153401881db033a035409a8103018d04d60ed8031033a035443780510e1e0374099c337007102162a6886f00620f144a4800503b606741be8103018e0a840424103855a0072042c9490a9a031c387810c8087079c06e4037806e010a02dc2e10589012608186eb022e016c04280488083128c000400b80160102063c00b018d028e00580a2825b002c11c41278016049a090c00b1305003e005800e822b002c457410d8016066205bc00b016d040e00587c681ef002c3c740f580160cd2077c00b1fa903ae00582ee81c3002c0cf40dd80160b8a068c00b05b5033e00581468197002c16840c980160af2061c00b15550306005814e816b002c12f40af801627da053c00b069102860058216813b002c12140978016081a049c00b0ae102260058fce810b002c4c44083801624d203cc00b103901de005815880e7002c4b4406f8016246a02ec00b12c5016e005892080b3))) (q (q (ReplayFast.packedGroup 6 0x140e3891305f9005e003801d001200541568047002e149c01180130412091c37581ef0096042a017c03d049200d406240138026048200ec009055a00740048015050a001c0ec800d0002149c22380af16622bcc5e78bb91e9e0f845df401d8012003400e803705f9007600482ad002a001c000852701c6111c45281c700be20ec00e401580120ab4006800905fe0bf401b802f002a208c03a82cf0b990056004800d05fa00dc017809d038e008c13f8007078a35941508015014a000201bc2850502008c1c581c6805f003417e802f03b206740cd809900f600dc028806d00dd014604383c4805f003417e828d005e208c23788df012d00be00680090046071c14682fd059e1c640318e55005d013e097820900f100be04a845104fa3b941a7401d800200a431387b1088e0b7c33a863715520e145df4015850a09fc04f400b8016039c101803c801701e4073800a801302b400a80330012012405d85651b3e37cc761801d13fa2a540d3800d0dea372406f401d815a005400485650a321dac0248df31e9a00cc00682fd09020074028808c803b026c03282d700c10026017801d0012011e03b8798805f002400680a6801302b400a80191de200cc0118005002e0a1c0e382fd048a37cc24d80d7084600240798b5c802b01a400e804f015a017401780151cfe011c44c8069002e066c0248f4d00a9005602780ad001a0bfc034805d0a321dac00a877509c6019408d807280bb02b42b2804f815a013c0348017001a07640cd805d0aba00bc44c8bb11cfe1e6417e84f3091e01d4045405d815a01a400b81d900b901a600680b2809f0134056804f002e0764042404f801a013a02ac05900d20154047812b02ea2e8202ecef1003a0172016c43d005a0002042c01d010902b611880ac8167013c17f40b1888e08bc3f040ad815a00740584049803e0122058c063001a03d2057c8050a12205c28580be815b35bc0068291014f1e64027c04f0bc102963d880a3866e189a03bc1d900ee0052050c0630029000e0f38002813f079c0864037829a00da04ec1e7044d026e74d8036813307c401b4097885200da04ac099006d024604d8036811b079c51a408b8f4200da043c37d006d021625e80368107035401b408183ce040203fc491006d01f62c6803680f726dc01b40779cda00da03ac1e7014d01ce0f382f4803b079c00e40718d4e00da037c78b006d01a65ec803680cb2ef401b40639b2a00da030cd79006d01760f9803680b7079c04f4059835e00da02ac1f5006d00e601c83b680a737cc03a40518aca009c1de8d570de9013e2718014809b003417f4049838e008e01180f1009222cc08a802302aa0854150888c804702d43e980230312012408a813701c222cc08f855080931f4c00382ad055e008c08a85db026e20b40a4808102a901060e182ad0bca0a846ba81c702d205ac02081f508f612ec45a846f1d66004404889b3037d01062f28df9063e201c520403d818a0394074815d020900961568079025e080c0128000807304740184037806e2374150803c806f00dc161801c806f01043f1805911de05e4024883517da0974337860b0cd619640c4835d009e01fc03e804d119200dc01c404d80821f8c0bc805917da0b7402688e2809f01043f1817900b22fb416e88e306ba012441a82c304ba19bc305866b016202cc02a8053010e00e4026c0410fc623bc7ff88e8807301043f1870711de1b6c32c8bed000e00e446482af0a6604243cb88f103521562024c0410fc62fb402c825d0cde182c3108189000e0b0c073817906ba020470280b28083010401c8873005e0d5c15782a711921f8c41a8007030a2342020c54d00b20b0c01c88f1003a05e438387050946062c1ae84630ce216a425484ab07b20e1c003403d807a0ab4478403d855620d44688059042a05e201cc1c300720ab447881c30006010402c403980b2000c00084a311e2000c011817903160d7401c8e0b0cde0abc0018179106a187c206810e80730abc41a802302f2062c2ed800310e609e4165866f0c160d740a286ce8047001c01188951952036c01880571011008e404825501b6008c4a8808d04ae00e411e805d007a005c44a805701ce18341438a9d0c0e0b8430c865b0246041c4ad40238072017406d803d002e01240118966809332a406d88951012015c01882870072001c01e82a7127e3ffc087895b0226041c02440238ba60d74251841b004500e601e884b055e259c01c805c807b00f444a8965009a036c404835b12a101364b2889501b6328c404805707ca00c44ad8fff051d00f60398077112a02bc01e804c8093185c07f403d80ae0a440184039802e010201ac0ed022d00ae1178228804f1d0460f4023865a1b2c3768e08803f00340f0400f885a0e62003c039019e003c067890703a6062c03785db059219bc003825501920abc41e861f081a01a4118400f804e0002003c007001a01bc06481d3002a09bc21e4007800e008c00781d3010220f415781d9004e39b400f8000800f001c41e802b00de074c1508901042a0ab448f4007801e008c3f8806f03a6061c06482af123e18744608035002a001a01ac1d91cd900ae03780c903a6241c06785db007a23040158277011a3654487402b806a00aa01ec02b03a601bc4838a550cde182c0648da7006b074c0138081055e) (ReplayFast.packedGroup 4 0x4019802301f2071c06b81b9009a0bf42dd809304a208242f0400180120aac00680050092001400480070002009400184c10072011412d806b007d000e0028009000200941508003055a001c7e5803904ea13040058d59134e193c128400180020024001819d055a0044747816b00fa019409384f3001d00460008009054201c415681ab000a002403882ad0542001c16c80a10151000e00285650012000c0128005000e269c01c82750551002e0058043076d000e002800100120a840ce82ad000e01c402c80630632000c17e890300260044110822308b20492009c3b50072204a001c005000206740cd800280230b64055802b01120a24191400380c60f14481837706ea0242000c001000a002415682a100460104759806d0022169c03f88a905f90006003800500120a8400980031226000422380ab0252038c05886f700620edc5ad8c5d186e318c01482d5007611cc0cb8020802700241508005000e008c02080150026369451440138012001403182a10025005601182a1055a006c03382d9015600c402b804e80270f1417e86f700a5001600482ab002a002400b8007000a000c142827f05420ab401785270406004a002c009000a0a1413f8001000e005c00a82a1055a0b341678527088e02bc598802d0102028a002c0170046)) (q (ReplayFast.packedGroup 2 0x1d842b28f4d0f7a123c73f8c9d0dea009a002c0450bca00641428ce5004632742de81c68007000400480050006007c1568033033a3c8c6d08c9d01fa3d54069800705fa12047b883971ab208742718d9309261c2a003c0a105fd001600181d9033a000401980091eaa327400c82cd036e020c3ba805a8007) (ReplayFast.packedGroup 0 0x120aac00680010012000c2f282ad000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22864 : (runProg 6 (evenMask 217) (s22864,get4 s22864 0) p22864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h94 h98 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4997 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1191,(R (R Z6095 u70 70) u118 118),Z1191,Z1191⟩,⟨Z2338,(R Z7307 u88 88),Z2338,Z2338⟩,Z3359⟩,⟨⟨(R u38 Z262 38),(R Z5232 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1427,(R Z6534 u98 98),Z1427,Z1427⟩,⟨(R u113 Z2636 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5528 u48 48) u90 90) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1871,(R Z6769 u98 98),Z1871,Z1871⟩,⟨Z2961,(R (R Z7768 u98 98) u118 118),Z2961,Z2961⟩,(R (R Z4237 u48 48) u112 112)⟩,⟨⟨(R u15 Z759 15),Z5846,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2122,(R Z6981 u70 70),Z2122,Z2122⟩,Z3175,(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z5053 u48 48) u76 76) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6248,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2384,(R (R Z7359 u98 98) u116 116),Z2384,Z2384⟩,Z3456⟩,⟨⟨Z353,Z5295,Z353,Z353⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z6564 u98 98) u118 118),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2755,(R Z7591 u98 98),Z2755,Z2755⟩,Z3733⟩,⟨⟨(R u44 Z585 44),(R Z5585 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u38 Z1932 38),(R (R Z6846 u98 98) u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3005,(R Z7841 u116 116),Z3005,Z3005⟩,(R (R Z4720 u48 48) u112 112)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5874,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2145,(R Z7015 u70 70),Z2145,Z2145⟩,(R u63 Z3233 63),Z4876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5123 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,(R Z6336 u85 85),Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R (R Z7432 u85 85) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3539⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z5427 u48 48) u90 90) u112 112),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6642 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2855,(R Z7665 u118 118),Z2855,Z2855⟩,Z3813⟩,⟨⟨Z689,Z5660,Z689,Z689⟩,⟨Z2002,(R Z6900 u70 70),Z2002,Z2002⟩,(R u127 Z3056 127),(R Z4754 u90 90)⟩,⟨⟨(R Z969 u81 81),Z6016,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z7075 u85 85),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,(R u127 Z3254 127),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5188 u48 48) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1400,(R Z6412 u98 98),Z1400,Z1400⟩,⟨Z2541,(R Z7505 u88 88),Z2541,Z2541⟩,Z3593⟩,⟨⟨(R u65 Z452 65),Z5462,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z6715 u70 70),Z1765,Z1765⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7744 u98 98),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3866⟩,⟨⟨(R u15 Z734 15),(R (R Z5743 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z2063 100),(R (R Z6952 u70 70) u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R Z3119 u116 116),Z4781⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6056 u70 70),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u44 Z2245 44),(R Z7129 u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3294 127),(R Z4959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,(R Z6100 u70 70),Z1201,Z1201⟩,⟨Z2345,(R (R Z7317 u88 88) u116 116),Z2345,Z2345⟩,Z3395⟩,⟨⟨(R u15 Z305 15),Z5245,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1442 u90 90),(R Z6540 u98 98),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2665,(R (R Z7561 u88 88) u116 116),Z2665,Z2665⟩,Z3682⟩,⟨⟨(R u15 Z524 15),(R Z5539 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1917,(R (R Z6803 u88 88) u116 116),Z1917,Z1917⟩,⟨Z2978,(R Z7801 u118 118),Z2978,Z2978⟩,(R (R (R Z4407 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z764 15),Z5851,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2133,(R (R Z6995 u70 70) u98 98),Z2133,Z2133⟩,(R Z3199 u30 30),Z4835⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5062,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1291,Z6260,Z1291,Z1291⟩,⟨(R Z2397 u112 112),(R Z7380 u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3463⟩,⟨⟨Z366,Z5300,Z366,Z366⟩,⟨(R u94 Z1536 94),Z6580,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 Z2808 63),(R Z7615 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3765⟩,⟨⟨(R u15 Z634 15),Z5605,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1936 38),(R Z6867 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3015 u90 90),(R (R Z7852 u116 116) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z940,Z5960,Z940,Z940⟩,⟨(R u44 Z2149 44),(R (R Z7020 u70 70) u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3238 63),Z4886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5141,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,(R Z6348 u85 85),Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R (R Z7452 u85 85) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3553⟩,⟨⟨(R u1 Z414 1),(R (R Z5439 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1630 u30 30),(R Z6668 u118 118),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2871,(R Z7676 u118 118),Z2871,Z2871⟩,Z3830⟩,⟨⟨(R Z697 u30 30),(R (R Z5698 u48 48) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2009,(R Z6925 u70 70),Z2009,Z2009⟩,(R u127 Z3063 127),Z4761⟩,⟨⟨Z977,Z6028,Z977,Z977⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z7087 u88 88),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,(R u127 Z3259 127),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5208 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1404,(R Z6442 u118 118),Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615⟩,⟨⟨Z472,(R (R Z5495 u48 48) u112 112),Z472,Z472⟩,⟨(R u100 Z1796 100),(R Z6723 u70 70),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2921 49),(R Z7750 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩,⟨⟨(R u79 Z743 79),Z5750,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2104,(R (R Z6958 u70 70) u88 88),Z2104,Z2104⟩,(R (R Z3123 u108 108) u116 116),Z4800⟩,⟨⟨Z1130,(R Z6067 u70 70),Z1130,Z1130⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z7135 u98 98) u118 118),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R Z3316 u112 112),(R Z4965 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1236,Z6136,Z1236,Z1236⟩,⟨(R u38 Z2356 38),(R Z7322 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3417⟩,⟨⟨(R u79 Z328 79),Z5261,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6548 u98 98),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2672 u36 36),(R (R Z7565 u88 88) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3699⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5568 u48 48) u90 90) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1922 u102 102),Z6822,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2985,(R Z7817 u118 118),Z2985,Z2985⟩,(R (R Z4636 u48 48) u112 112)⟩,⟨⟨(R u79 Z792 79),(R (R Z5859 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z2137 44),(R (R Z7000 u70 70) u98 98),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u94 Z3210 94),Z4843⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5072,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z6286 u118 118),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7395 u116 116) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3501⟩,⟨⟨Z376,(R (R Z5308 u48 48) u112 112),Z376,Z376⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6600,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u63 Z2826 63),(R Z7645 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R u79 Z656 79),(R (R Z5639 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1940 38),(R (R Z6887 u70 70) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u63 Z3024 63),(R Z4744 u76 76)⟩,⟨⟨Z951,Z5978,Z951,Z951⟩,⟨Z2153,(R (R Z7032 u70 70) u118 118),Z2153,Z2153⟩,(R u63 Z3244 63),Z4891⟩⟩,⟨⟨⟨Z141,(R (R Z5174 u48 48) u112 112),Z141,Z141⟩,⟨Z1392,(R (R Z6363 u88 88) u98 98),Z1392,Z1392⟩,⟨(R u113 Z2528 113),(R (R Z7488 u85 85) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3566⟩,⟨⟨(R u65 Z434 65),(R (R Z5450 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1657 u88 88),Z6700,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2878,Z7684,Z2878,Z2878⟩,Z3843⟩,⟨⟨(R u94 Z709 94),(R (R Z5728 u48 48) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2016,(R (R (R Z6936 u70 70) u85 85) u98 98),Z2016,Z2016⟩,Z3086,Z4767⟩,⟨⟨Z988,(R Z6038 u70 70),Z988,Z988⟩,⟨Z2215,(R (R Z7093 u88 88) u118 118),Z2215,Z2215⟩,(R u63 Z3265 63),(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1408,(R Z6455 u98 98),Z1408,Z1408⟩,⟨Z2594,(R (R Z7525 u88 88) u98 98),Z2594,Z2594⟩,Z3619⟩,⟨⟨Z483,(R (R Z5505 u48 48) u112 112),Z483,Z483⟩,⟨(R u100 Z1800 100),(R (R Z6729 u70 70) u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2943 113),(R (R Z7756 u98 98) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R u79 Z747 79),(R (R Z5824 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2109,(R (R Z6972 u70 70) u98 98),Z2109,Z2109⟩,(R u63 Z3140 63),Z4807⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z6079 u70 70),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z7156 u118 118),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,Z3320,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1273,Z6168,Z1273,Z1273⟩,⟨(R u38 Z2366 38),(R Z7340 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3434⟩,⟨⟨(R u79 Z340 79),Z5266,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1471 u30 30),(R (R Z6559 u98 98) u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2719 49),(R Z7576 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3726⟩,⟨⟨(R u44 Z574 44),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u38 Z1928 38),(R Z6840 u98 98),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2994,(R Z7831 u116 116),Z2994,Z2994⟩,(R (R Z4680 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5869 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,(R Z7010 u70 70),Z2141,Z2141⟩,(R u94 Z3219 94),Z4853⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R Z6302 u85 85),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7411 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3519⟩,⟨⟨Z386,(R Z5418 u90 90),Z386,Z386⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2841 127),(R (R Z7650 u98 98) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨(R u79 Z660 79),(R (R Z5649 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1944 38),(R Z6895 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3045 127),(R Z4749 u76 76)⟩,⟨⟨(R Z964 u81 81),(R Z5991 u98 98),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2168,(R Z7054 u88 88),Z2168,Z2168⟩,(R u127 Z3250 127),(R (R Z4899 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5179 u48 48) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1396,(R (R Z6394 u88 88) u118 118),Z1396,Z1396⟩,⟨(R u113 Z2534 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575⟩,⟨⟨(R u65 Z446 65),Z5457,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6710 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2884,(R Z7733 u98 98),Z2884,Z2884⟩,Z3859⟩,⟨⟨(R Z719 u70 70),Z5736,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z2034 38),(R (R Z6946 u70 70) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3093,Z4773⟩,⟨⟨(R u82 Z998 82),(R (R Z6046 u70 70) u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2237 u108 108),Z7110,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3271 63),(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5222 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1412,Z6472,Z1412,Z1412⟩,⟨(R u113 Z2632 113),(R (R Z7530 u88 88) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5514 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u100 Z1851 100),Z6744,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2953 113),(R (R Z7764 u98 98) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3885⟩,⟨⟨(R u79 Z754 79),(R (R Z5834 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2115,(R Z6976 u70 70),Z2115,Z2115⟩,(R u127 Z3163 127),(R Z4813 u90 90)⟩,⟨⟨Z1187,(R (R Z6090 u70 70) u116 116),Z1187,Z1187⟩,⟨Z2327,Z7169,Z2327,Z2327⟩,Z3351,(R Z4984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1192,(R (R Z6096 u70 70) u118 118),Z1192,Z1192⟩,⟨Z2342,(R Z7308 u88 88),Z2342,Z2342⟩,Z3378⟩,⟨⟨(R Z268 u22 22),(R Z5234 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1429,(R Z6535 u98 98),Z1429,Z1429⟩,⟨(R Z2645 u116 116),(R (R Z7550 u88 88) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3647⟩,⟨⟨Z512,(R Z5529 u90 90),Z512,Z512⟩,⟨(R u38 Z1873 38),(R Z6777 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2965,(R Z7774 u118 118),Z2965,Z2965⟩,(R (R Z4239 u48 48) u112 112)⟩,⟨⟨(R u15 Z760 15),(R (R Z5847 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2125,(R (R Z6992 u70 70) u98 98),Z2125,Z2125⟩,Z3177,Z4827⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5054 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6254 u98 98),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2393,(R (R Z7360 u98 98) u118 118),Z2393,Z2393⟩,Z3458⟩,⟨⟨Z356,Z5296,Z356,Z356⟩,⟨(R u94 Z1530 94),(R Z6566 u98 98),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u38 Z2767 38),(R Z7593 u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3739⟩,⟨⟨Z586,(R (R Z5594 u48 48) u112 112),Z586,Z586⟩,⟨(R u38 Z1933 38),(R Z6847 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3008,(R (R Z7849 u116 116) u118 118),Z3008,Z3008⟩,(R Z4733 u76 76)⟩,⟨⟨Z917,(R Z5954 u70 70),Z917,Z917⟩,⟨Z2146,(R Z7016 u70 70),Z2146,Z2146⟩,(R u63 Z3234 63),(R (R Z4879 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5124,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1371,(R (R Z6338 u85 85) u116 116),Z1371,Z1371⟩,⟨(R u49 Z2516 49),(R (R Z7446 u85 85) u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3542⟩,⟨⟨(R Z404 u88 88),(R Z5428 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1606,(R Z6647 u118 118),Z1606,Z1606⟩,⟨Z2859,(R Z7670 u116 116),Z2859,Z2859⟩,Z3823⟩,⟨⟨(R Z692 u30 30),(R (R Z5683 u48 48) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2004,(R (R Z6918 u70 70) u88 88),Z2004,Z2004⟩,(R u127 Z3057 127),Z4755⟩,⟨⟨Z970,(R Z6022 u118 118),Z970,Z970⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z7082 u88 88),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,(R u127 Z3255 127),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5189 u48 48) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1401,Z6416,Z1401,Z1401⟩,⟨(R u49 Z2542 49),(R Z7506 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3595⟩,⟨⟨Z455,(R (R Z5484 u48 48) u112 112),Z455,Z455⟩,⟨(R Z1786 u36 36),(R (R Z6717 u70 70) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z7745 u98 98) u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z3868⟩,⟨⟨(R u15 Z737 15),(R (R Z5747 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z2075 100),(R (R Z6955 u70 70) u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z3120 u108 108),Z4782⟩,⟨⟨(R Z1046 u22 22),(R (R Z6062 u70 70) u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2246 44),(R Z7131 u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3295 127),(R (R (R Z4962 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5009 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1202,Z6108,Z1202,Z1202⟩,⟨Z2347,(R (R Z7318 u88 88) u118 118),Z2347,Z2347⟩,Z3397⟩,⟨⟨(R u15 Z308 15),Z5247,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6542 u98 98),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2668 u36 36),(R (R Z7562 u88 88) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3683⟩,⟨⟨(R u15 Z531 15),(R Z5540 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1918 u102 102),(R (R Z6804 u88 88) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2981,(R Z7806 u118 118),Z2981,Z2981⟩,(R (R (R Z4408 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z766 15),(R (R Z5853 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2134,(R (R Z6997 u70 70) u98 98),Z2134,Z2134⟩,(R Z3200 u30 30),Z4836⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5066,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1292,Z6268,Z1292,Z1292⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7381 u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3465⟩,⟨⟨Z369,Z5302,Z369,Z369⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6588,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u63 Z2811 63),(R Z7632 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3767⟩,⟨⟨(R u79 Z645 79),Z5606,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1937 38),(R Z6879 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R Z3016 u90 90),(R Z4738 u76 76)⟩,⟨⟨Z941,Z5968,Z941,Z941⟩,⟨(R u44 Z2150 44),(R (R Z7024 u70 70) u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3239 63),Z4887⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5144 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R Z6352 u88 88),Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R (R Z7471 u85 85) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3560⟩,⟨⟨(R u1 Z415 1),Z5440,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1631,Z6672,Z1631,Z1631⟩,⟨Z2872,Z7677,Z2872,Z2872⟩,Z3831⟩,⟨⟨(R u94 Z703 94),(R (R Z5702 u48 48) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2010,(R (R Z6929 u70 70) u116 116),Z2010,Z2010⟩,Z3068,Z4762⟩,⟨⟨Z978,(R Z6030 u70 70),Z978,Z978⟩,⟨Z2189,(R Z7089 u88 88),Z2189,Z2189⟩,(R u127 Z3260 127),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5210,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1405,(R Z6443 u118 118),Z1405,Z1405⟩,⟨(R u49 Z2547 49),(R Z7511 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨Z475,(R (R Z5499 u48 48) u112 112),Z475,Z475⟩,⟨(R u100 Z1797 100),(R Z6724 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2930 49),(R (R Z7751 u98 98) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3877⟩,⟨⟨(R u79 Z744 79),Z5817,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2105,(R Z6959 u70 70),Z2105,Z2105⟩,Z3124,Z4801⟩,⟨⟨Z1153,(R Z6068 u70 70),Z1153,Z1153⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7136 u98 98),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,Z3317,(R (R Z4966 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1238,Z6139,Z1238,Z1238⟩,⟨(R u38 Z2357 38),(R Z7333 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3418⟩,⟨⟨(R u79 Z331 79),Z5262,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,(R Z6555 u98 98),Z1447,Z1447⟩,⟨(R Z2673 u36 36),(R (R Z7566 u88 88) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3703⟩,⟨⟨(R u79 Z556 79),(R Z5569 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1923,Z6825,Z1923,Z1923⟩,⟨Z2986,(R Z7821 u118 118),Z2986,Z2986⟩,(R (R Z4657 u48 48) u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5863 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u44 Z2138 44),(R Z7001 u70 70),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u94 Z3213 94),(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5091,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1311 u30 30),(R Z6288 u118 118),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7397 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3505⟩,⟨⟨Z377,(R (R Z5309 u48 48) u112 112),Z377,Z377⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6608,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7646 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩,⟨⟨(R u79 Z657 79),(R (R Z5643 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1941 38),(R Z6889 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u63 Z3025 63),(R Z4745 u76 76)⟩,⟨⟨Z952,Z5980,Z952,Z952⟩,⟨Z2154,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2154,Z2154⟩,(R u63 Z3247 63),Z4892⟩⟩,⟨⟨⟨Z146,Z5175,Z146,Z146⟩,⟨Z1393,(R (R Z6364 u88 88) u98 98),Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z7489 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3569⟩,⟨⟨(R u65 Z437 65),Z5451,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6702 u116 116) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2880,(R (R Z7685 u116 116) u118 118),Z2880,Z2880⟩,Z3847⟩,⟨⟨Z710,Z5732,Z710,Z710⟩,⟨Z2029,(R (R Z6939 u70 70) u85 85),Z2029,Z2029⟩,(R u44 Z3087 44),Z4769⟩,⟨⟨Z989,(R Z6040 u70 70),Z989,Z989⟩,⟨Z2229,(R Z7094 u88 88),Z2229,Z2229⟩,(R u63 Z3266 63),(R (R (R Z4933 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5218 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1409,(R Z6456 u98 98),Z1409,Z1409⟩,⟨(R u49 Z2597 49),(R (R Z7527 u88 88) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨Z484,Z5506,Z484,Z484⟩,⟨(R u100 Z1801 100),(R Z6734 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2946 113),(R (R Z7757 u98 98) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R u79 Z748 79),(R (R Z5828 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2110,(R Z6973 u70 70),Z2110,Z2110⟩,(R u127 Z3152 127),(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z6080 u70 70),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2295,Z7159,Z2295,Z2295⟩,Z3324,(R (R Z4976 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1274,(R Z6236 u85 85),Z1274,Z1274⟩,⟨(R u38 Z2368 38),(R Z7341 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3451⟩,⟨⟨(R u79 Z343 79),Z5267,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1479 94),(R (R Z6560 u98 98) u116 116),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2738 113),(R Z7588 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩,⟨⟨Z579,(R (R (R Z5581 u48 48) u90 90) u112 112),Z579,Z579⟩,⟨(R u38 Z1929 38),(R Z6842 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2997,(R Z7832 u118 118),Z2997,Z2997⟩,Z4685⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z5870 u48 48) u112 112),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2142,(R Z7012 u70 70),Z2142,Z2142⟩,(R u94 Z3222 94),(R (R Z4855 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5104 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1362,(R (R Z6310 u85 85) u98 98),Z1362,Z1362⟩,⟨(R u49 Z2509 49),(R (R Z7413 u85 85) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3524⟩,⟨⟨Z397,(R Z5420 u90 90),Z397,Z397⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2847 127),(R Z7651 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩,⟨⟨Z671,Z5650,Z671,Z671⟩,⟨Z1977,(R Z6897 u70 70),Z1977,Z1977⟩,(R u127 Z3049 127),(R Z4750 u76 76)⟩,⟨⟨(R Z965 u81 81),(R Z5992 u98 98),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2169,(R Z7058 u98 98),Z2169,Z2169⟩,(R u127 Z3251 127),(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5180,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1397,(R (R Z6396 u88 88) u118 118),Z1397,Z1397⟩,⟨(R u113 Z2535 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3579⟩,⟨⟨(R u65 Z447 65),Z5458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6711 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2885,(R (R Z7739 u98 98) u118 118),Z2885,Z2885⟩,Z3860⟩,⟨⟨(R u15 Z728 15),(R (R Z5739 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2040,(R (R Z6947 u70 70) u88 88),Z2040,Z2040⟩,Z3101,Z4777⟩,⟨⟨(R u82 Z999 82),(R (R Z6048 u70 70) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2238 u108 108),Z7112,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3273 63),(R (R Z4952 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5224 u90 90),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1413,(R Z6486 u118 118),Z1413,Z1413⟩,⟨(R u113 Z2633 113),(R Z7533 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5517 u48 48) u90 90) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R Z6745 u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7765 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3886⟩,⟨⟨(R u79 Z755 79),(R (R Z5839 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2116,(R Z6978 u70 70),Z2116,Z2116⟩,(R u127 Z3164 127),(R Z4815 u90 90)⟩,⟨⟨Z1188,(R (R Z6091 u70 70) u116 116),Z1188,Z1188⟩,⟨Z2328,(R (R Z7170 u116 116) u118 118),Z2328,Z2328⟩,Z3352,(R (R (R Z4987 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5005 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1199,(R Z6098 u70 70),Z1199,Z1199⟩,⟨Z2343,(R (R Z7310 u88 88) u98 98),Z2343,Z2343⟩,Z3392⟩,⟨⟨Z300,Z5236,Z300,Z300⟩,⟨Z1438,(R Z6536 u98 98),Z1438,Z1438⟩,⟨Z2656,(R (R Z7555 u88 88) u118 118),Z2656,Z2656⟩,Z3649⟩,⟨⟨(R u15 Z518 15),(R Z5535 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1911,(R Z6794 u88 88),Z1911,Z1911⟩,⟨Z2972,(R Z7796 u118 118),Z2972,Z2972⟩,(R (R Z4353 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),(R (R Z5848 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2130,(R (R Z6993 u70 70) u98 98),Z2130,Z2130⟩,Z3194,Z4831⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5058,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6255 u98 98),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7361 u98 98),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3460⟩,⟨⟨Z359,Z5297,Z359,Z359⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6567 u98 98),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2775 u22 22),(R (R Z7594 u98 98) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3756⟩,⟨⟨(R u15 Z621 15),Z5601,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1934 38),(R Z6861 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3013 u90 90),(R Z7850 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4734 u76 76)⟩,⟨⟨Z922,(R Z5955 u70 70),Z922,Z922⟩,⟨(R u44 Z2147 44),(R Z7018 u70 70),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3235 63),Z4883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5134 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1375,(R (R Z6342 u85 85) u118 118),Z1375,Z1375⟩,⟨(R u49 Z2517 49),(R (R (R Z7450 u85 85) u98 98) u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3546⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5430 u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1628 u30 30),Z6660,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2863,(R Z7671 u118 118),Z2863,Z2863⟩,Z3827⟩,⟨⟨(R Z694 u30 30),(R (R Z5689 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2006,(R Z6920 u70 70),Z2006,Z2006⟩,(R u127 Z3061 127),Z4756⟩,⟨⟨Z975,(R Z6023 u118 118),Z975,Z975⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7083 u88 88),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,(R u127 Z3257 127),(R (R (R Z4917 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5190,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1402,Z6436,Z1402,Z1402⟩,⟨(R u49 Z2543 49),(R Z7508 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613⟩,⟨⟨Z459,(R (R Z5490 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1788 u36 36),(R Z6719 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2912,(R (R Z7746 u98 98) u118 118),Z2912,Z2912⟩,Z3873⟩,⟨⟨(R u15 Z741 15),(R (R Z5748 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R (R Z6956 u70 70) u88 88) u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R (R Z3121 u108 108) u116 116),Z4783⟩,⟨⟨(R Z1048 u22 22),(R (R Z6063 u70 70) u98 98),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2252 44),(R Z7133 u98 98),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3297 127),(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1205 u22 22),(R Z6131 u98 98),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2348,(R Z7319 u88 88),Z2348,Z2348⟩,Z3399⟩,⟨⟨(R u15 Z309 15),(R (R Z5254 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6543 u98 98),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2670 u36 36),(R Z7563 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3686⟩,⟨⟨(R u79 Z550 79),(R Z5560 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1919 u102 102),(R Z6808 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2983,(R Z7813 u118 118),Z2983,Z2983⟩,(R (R Z4456 u48 48) u112 112)⟩,⟨⟨(R u79 Z786 79),(R (R Z5857 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2135,(R (R (R Z6998 u70 70) u98 98) u116 116),Z2135,Z2135⟩,(R Z3201 u30 30),Z4838⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5069 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1298,Z6272,Z1298,Z1298⟩,⟨(R (R Z2400 u102 102) u112 112),Z7382,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3498⟩,⟨⟨Z372,(R (R Z5303 u48 48) u112 112),Z372,Z372⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6595 u118 118),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u63 Z2814 63),(R Z7643 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3771⟩,⟨⟨(R u79 Z646 79),(R (R Z5628 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1938 38),(R (R Z6881 u116 116) u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R Z3017 u90 90),(R Z4739 u76 76)⟩,⟨⟨Z948,(R Z5972 u85 85),Z948,Z948⟩,⟨(R u44 Z2151 44),(R (R Z7025 u70 70) u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3241 63),Z4888⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5145,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,(R Z6354 u88 88),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z7473 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3563⟩,⟨⟨(R u1 Z423 1),Z5441,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 Z1644 94),(R Z6695 u118 118),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2875,(R Z7682 u116 116),Z2875,Z2875⟩,Z3832⟩,⟨⟨Z704,(R (R Z5703 u48 48) u112 112),Z704,Z704⟩,⟨Z2013,(R (R Z6930 u70 70) u118 118),Z2013,Z2013⟩,Z3071,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z979,(R Z6031 u70 70),Z979,Z979⟩,⟨(R u44 Z2191 44),(R Z7091 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3261 127),(R (R Z4923 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5211,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1406,(R Z6444 u118 118),Z1406,Z1406⟩,⟨(R u49 Z2549 49),(R (R Z7523 u88 88) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3617⟩,⟨⟨Z478,(R (R Z5503 u48 48) u112 112),Z478,Z478⟩,⟨(R u100 Z1798 100),(R Z6727 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2932 49),(R (R Z7752 u98 98) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩,⟨⟨(R u79 Z745 79),(R (R Z5819 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2107,(R (R Z6969 u70 70) u118 118),Z2107,Z2107⟩,(R u63 Z3127 63),Z4802⟩,⟨⟨Z1154,(R Z6071 u70 70),Z1154,Z1154⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7150 u118 118),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3318,(R (R Z4968 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5040 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,(R Z6163 u118 118),Z1241,Z1241⟩,⟨Z2358,Z7334,Z2358,Z2358⟩,Z3420⟩,⟨⟨(R u79 Z334 79),(R (R Z5264 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1469 u30 30),(R Z6556 u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2700,(R Z7568 u98 98),Z2700,Z2700⟩,Z3719⟩,⟨⟨(R u79 Z557 79),(R Z5572 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1925 38),(R Z6826 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2989,(R Z7828 u118 118),Z2989,Z2989⟩,(R (R Z4659 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5864 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2139 44),(R (R Z7007 u70 70) u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3215,Z4846⟩⟩,⟨⟨⟨Z88,(R (R Z5098 u48 48) u112 112),Z88,Z88⟩,⟨(R (R Z1314 u18 18) u30 30),Z6292,(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7398 u85 85) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3510⟩,⟨⟨Z378,Z5310,Z378,Z378⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6615,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2837 127),(R Z7648 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩,⟨⟨(R u79 Z658 79),(R (R Z5647 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1942 38),(R (R Z6891 u70 70) u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3031 63),(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨Z960,Z5984,Z960,Z960⟩,⟨Z2155,(R (R Z7035 u70 70) u116 116),Z2155,Z2155⟩,(R u127 Z3248 127),(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨Z152,Z5176,Z152,Z152⟩,⟨Z1394,(R Z6368 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R (R Z7491 u88 88) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572⟩,⟨⟨(R u65 Z440 65),Z5452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6703 u116 116) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2882,(R Z7686 u116 116),Z2882,Z2882⟩,Z3848⟩,⟨⟨(R u94 Z713 94),(R (R Z5734 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2030,(R (R (R Z6943 u70 70) u85 85) u116 116),Z2030,Z2030⟩,(R u44 Z3088 44),(R Z4770 u90 90)⟩,⟨⟨Z990,(R (R Z6042 u70 70) u85 85),Z990,Z990⟩,⟨Z2230,(R Z7097 u98 98),Z2230,Z2230⟩,(R u63 Z3268 63),(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5219,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1410,Z6460,Z1410,Z1410⟩,⟨(R u49 Z2598 49),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨Z492,Z5508,Z492,Z492⟩,⟨Z1808,(R Z6738 u98 98),Z1808,Z1808⟩,⟨(R u113 Z2947 113),(R Z7758 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩,⟨⟨(R u79 Z751 79),(R (R Z5832 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,(R Z6974 u70 70),Z2112,Z2112⟩,(R u127 Z3153 127),Z4810⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z6087 u70 70),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2319,(R Z7160 u116 116),Z2319,Z2319⟩,Z3325,(R (R Z4977 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1277,(R Z6240 u88 88),Z1277,Z1277⟩,⟨Z2380,(R Z7355 u98 98),Z2380,Z2380⟩,Z3452⟩,⟨⟨(R u79 Z346 79),(R (R Z5288 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1480 94),(R (R Z6562 u98 98) u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2743 113),(R Z7589 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3730⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u38 Z1930 38),(R Z6844 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3002,Z7839,Z3002,Z3002⟩,(R (R Z4696 u48 48) u112 112)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5871 u48 48) u112 112),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2143,(R (R Z7013 u70 70) u116 116),Z2143,Z2143⟩,(R Z3224 u118 118),Z4856⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,(R (R Z6311 u85 85) u98 98),Z1364,Z1364⟩,⟨(R u49 Z2511 49),(R (R Z7424 u85 85) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3525⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5424 u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6628,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2850 127),(R Z7658 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩,⟨⟨Z676,Z5652,Z676,Z676⟩,⟨Z1998,(R (R Z6898 u70 70) u116 116),Z1998,Z1998⟩,(R u127 Z3050 127),Z4751⟩,⟨⟨(R Z966 u81 81),Z5996,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2172,Z7067,Z2172,Z2172⟩,(R u127 Z3252 127),Z4901⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5183 u48 48) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1398,(R Z6400 u88 88),Z1398,Z1398⟩,⟨(R u113 Z2537 113),(R Z7503 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3589⟩,⟨⟨(R u65 Z449 65),(R (R Z5460 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6712 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7741 u98 98),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R u15 Z731 15),Z5740,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z2046 38),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3110,Z4778⟩,⟨⟨Z1004,(R Z6052 u70 70),Z1004,Z1004⟩,⟨(R Z2240 u108 108),(R Z7116 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3291 127),(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u38 Z251 38),(R Z5228 u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1414,(R Z6488 u118 118),Z1414,Z1414⟩,⟨(R u113 Z2634 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5518 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R Z6746 u118 118),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2956 113),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z757 79),Z5841,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2119,(R (R Z6979 u70 70) u116 116),Z2119,Z2119⟩,(R u127 Z3165 127),(R Z4819 u90 90)⟩,⟨⟨Z1189,(R (R Z6092 u70 70) u116 116),Z1189,Z1189⟩,⟨Z2329,(R Z7171 u116 116),Z2329,Z2329⟩,Z3355,(R Z4988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5006 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,(R Z6099 u70 70),Z1200,Z1200⟩,⟨Z2344,(R Z7314 u88 88),Z2344,Z2344⟩,Z3394⟩,⟨⟨(R u15 Z302 15),(R (R Z5243 u48 48) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6539 u98 98),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2658,(R Z7556 u88 88),Z2658,Z2658⟩,Z3680⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1913,(R (R Z6796 u88 88) u98 98),Z1913,Z1913⟩,⟨Z2977,Z7799,Z2977,Z2977⟩,(R (R Z4355 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R Z5849 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2131,(R (R Z6994 u70 70) u98 98),Z2131,Z2131⟩,Z3198,(R (R Z4834 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5059 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6256 u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7369,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3462⟩,⟨⟨Z365,(R (R Z5299 u48 48) u112 112),Z365,Z365⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6568 u98 98),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2806,(R Z7596 u98 98),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u15 Z622 15),(R (R Z5604 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1935 38),(R Z6866 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z3014 u90 90),(R Z7851 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4736 u76 76)⟩,⟨⟨Z939,(R Z5956 u70 70),Z939,Z939⟩,⟨(R u44 Z2148 44),(R (R Z7019 u70 70) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3237 63),(R (R Z4885 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5135,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,(R (R Z6344 u85 85) u118 118),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R (R (R Z7451 u85 85) u98 98) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3547⟩,⟨⟨Z406,Z5432,Z406,Z406⟩,⟨(R Z1629 u30 30),(R Z6667 u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2866,Z7672,Z2866,Z2866⟩,Z3829⟩,⟨⟨(R Z695 u30 30),(R (R Z5694 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2007,(R (R Z6922 u70 70) u98 98),Z2007,Z2007⟩,(R u127 Z3062 127),Z4757⟩,⟨⟨Z976,(R Z6024 u118 118),Z976,Z976⟩,⟨(R Z2187 u98 98),(R (R Z7085 u88 88) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3258 127),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5191,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1403,(R Z6438 u116 116),Z1403,Z1403⟩,⟨(R u49 Z2544 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨Z471,Z5491,Z471,Z471⟩,⟨(R Z1789 u36 36),(R (R Z6721 u70 70) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2920 49),(R Z7747 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩,⟨⟨(R u79 Z742 79),(R (R Z5749 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2083,Z2083⟩,(R (R Z3122 u108 108) u116 116),(R Z4799 u90 90)⟩,⟨⟨Z1129,(R (R Z6064 u70 70) u98 98),Z1129,Z1129⟩,⟨(R u44 Z2258 44),(R (R Z7134 u98 98) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3299 127),(R Z4964 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5029 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R Z6132 u98 98),Z1235,Z1235⟩,⟨Z2354,Z7320,Z2354,Z2354⟩,Z3412⟩,⟨⟨(R u15 Z320 15),Z5257,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1445 u76 76),(R Z6547 u98 98),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2671 u36 36),(R (R (R Z7564 u88 88) u116 116) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3697⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1920 u102 102),(R Z6819 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2984,(R (R Z7815 u116 116) u118 118),Z2984,Z2984⟩,(R (R Z4500 u48 48) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z5858 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2136,(R (R (R Z6999 u70 70) u98 98) u118 118),Z2136,Z2136⟩,Z3209,Z4842⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,Z6280,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7387,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3500⟩,⟨⟨Z374,(R (R Z5307 u48 48) u112 112),Z374,Z374⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6596 u118 118),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 Z2815 63),(R Z7644 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u79 Z648 79),(R (R Z5634 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1939 38),(R Z6883 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3018,(R Z4740 u76 76)⟩,⟨⟨Z949,(R Z5976 u88 88),Z949,Z949⟩,⟨(R u44 Z2152 44),(R (R Z7031 u70 70) u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3242 63),(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5168 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R Z6362 u88 88) u98 98),Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R (R (R Z7486 u85 85) u116 116) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3564⟩,⟨⟨(R u1 Z426 1),Z5443,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1645 94),(R Z6696 u118 118),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2877,(R Z7683 u118 118),Z2877,Z2877⟩,Z3842⟩,⟨⟨(R u94 Z707 94),(R (R Z5704 u48 48) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2015,(R (R Z6934 u70 70) u85 85),Z2015,Z2015⟩,(R u44 Z3085 44),Z4766⟩,⟨⟨Z980,(R Z6032 u70 70),Z980,Z980⟩,⟨(R u44 Z2193 44),(R (R Z7092 u88 88) u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3263 127),(R Z4924 u76 76)⟩⟩,⟨⟨⟨Z194,Z5215,Z194,Z194⟩,⟨Z1407,Z6448,Z1407,Z1407⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7524 u88 88) u98 98),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3618⟩,⟨⟨Z481,(R (R Z5504 u48 48) u112 112),Z481,Z481⟩,⟨(R u100 Z1799 100),(R (R Z6728 u70 70) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2940 113),(R Z7755 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩,⟨⟨(R u79 Z746 79),Z5821,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2108,(R Z6970 u70 70),Z2108,Z2108⟩,(R u63 Z3128 63),Z4806⟩,⟨⟨Z1174,(R Z6075 u70 70),Z1174,Z1174⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z7155 u116 116),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,Z3319,(R (R Z4972 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5041 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1259,(R Z6164 u118 118),Z1259,Z1259⟩,⟨(R u38 Z2365 38),Z7336,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3433⟩,⟨⟨(R u79 Z335 79),Z5265,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1470 u30 30),(R (R Z6558 u98 98) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2707 49),(R Z7575 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3725⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5573 u48 48) u90 90) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1927 38),(R Z6827 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2992,(R (R Z7830 u116 116) u118 118),Z2992,Z2992⟩,(R (R Z4660 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2140 44),(R Z7009 u70 70),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u94 Z3216 94),Z4852⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5099,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R Z6298 u85 85),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7399 u85 85) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨Z379,Z5312,Z379,Z379⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6616,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2840 127),(R (R Z7649 u98 98) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3795⟩,⟨⟨(R u79 Z659 79),(R (R Z5648 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1943 38),(R Z6893 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3037 63),(R Z4748 u76 76)⟩,⟨⟨Z961,(R Z5990 u98 98),Z961,Z961⟩,⟨Z2156,(R (R Z7036 u70 70) u118 118),Z2156,Z2156⟩,(R u127 Z3249 127),(R (R Z4898 u48 48) u112 112)⟩⟩,⟨⟨⟨Z158,Z5177,Z158,Z158⟩,⟨Z1395,(R Z6376 u88 88),Z1395,Z1395⟩,⟨(R u113 Z2532 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3574⟩,⟨⟨(R u65 Z441 65),Z5453,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6704 u116 116) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2883,(R Z7687 u118 118),Z2883,Z2883⟩,Z3854⟩,⟨⟨(R u94 Z716 94),Z5735,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z2033 38),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u44 Z3091 44),Z4772⟩,⟨⟨(R Z994 u18 18),(R (R Z6044 u70 70) u85 85),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R Z2236 u108 108),(R Z7108 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3269 63),(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5221,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z6468,Z1411,Z1411⟩,⟨(R u49 Z2610 49),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩,⟨⟨Z503,(R Z5510 u90 90),Z503,Z503⟩,⟨Z1817,Z6742,Z1817,Z1817⟩,⟨(R u113 Z2952 113),(R (R Z7763 u98 98) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3883⟩,⟨⟨(R u79 Z753 79),(R (R Z5833 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2113,(R Z6975 u70 70),Z2113,Z2113⟩,(R u127 Z3162 127),Z4811⟩,⟨⟨(R Z1180 u88 88),(R Z6088 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2326,Z7162,Z2326,Z2326⟩,Z3326,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1280,Z6244,Z1280,Z1280⟩,⟨Z2381,(R Z7356 u98 98),Z2381,Z2381⟩,Z3454⟩,⟨⟨Z349,(R (R Z5294 u48 48) u112 112),Z349,Z349⟩,⟨(R Z1499 u85 85),(R (R Z6563 u98 98) u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7590 u98 98),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3732⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u38 Z1931 38),(R (R Z6845 u98 98) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3003,(R (R Z7840 u116 116) u118 118),Z3003,Z3003⟩,(R (R Z4716 u48 48) u112 112)⟩,⟨⟨(R u82 Z906 82),Z5872,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2144,(R (R Z7014 u70 70) u118 118),Z2144,Z2144⟩,(R u63 Z3232 63),Z4857⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5112 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,(R (R Z6312 u85 85) u98 98),Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z7427 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5425 u90 90),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6640,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2852 127),Z7663,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3811⟩,⟨⟨Z682,(R (R Z5659 u48 48) u112 112),Z682,Z682⟩,⟨Z2001,(R (R Z6899 u70 70) u118 118),Z2001,Z2001⟩,(R u127 Z3051 127),Z4753⟩,⟨⟨(R Z967 u81 81),Z6008,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2181,(R (R Z7068 u85 85) u88 88),Z2181,Z2181⟩,(R u127 Z3253 127),Z4903⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5187 u48 48) u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1399,(R Z6410 u98 98),Z1399,Z1399⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7504 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3591⟩,⟨⟨(R u65 Z450 65),Z5461,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1736 u36 36),(R Z6713 u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7742 u98 98),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3862⟩,⟨⟨(R u15 Z732 15),Z5741,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z2062 100),(R (R Z6951 u70 70) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4780 u48 48) u112 112)⟩,⟨⟨(R u82 Z1010 82),(R Z6054 u70 70),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2241,Z7117,Z2241,Z2241⟩,(R u127 Z3292 127),(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u38 Z260 38),(R (R (R Z5231 u48 48) u90 90) u112 112),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1425,Z6492,Z1425,Z1425⟩,⟨(R u113 Z2635 113),(R Z7542 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5519 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),Z6767,(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4176 u48 48) u112 112)⟩,⟨⟨Z758,(R (R Z5843 u48 48) u112 112),Z758,Z758⟩,⟨Z2121,(R (R Z6980 u70 70) u118 118),Z2121,Z2121⟩,(R u127 Z3166 127),(R (R (R Z4822 u48 48) u90 90) u112 112)⟩,⟨⟨Z1190,(R (R Z6094 u70 70) u118 118),Z1190,Z1190⟩,⟨Z2330,(R Z7172 u118 118),Z2330,Z2330⟩,Z3357,(R Z4989 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22864 ok22864)
