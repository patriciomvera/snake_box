import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297587499024) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 116560715481146) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102157552558725185994768402) (lf 990866690986704904) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153058410180968632)) (node (node (lf 5033271307) (lf 92364077334552) (lf 5033271307) (lf 5033271307)) (node (lf 12349489300) (lf 1008922871206674508) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029675210) (lf 1098959680723877908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847)) (node (node (lf 117108525670547) (lf 954848888547246108) (lf 117108525670547) (lf 117108525670547)) (node (lf 70922862534705) (lf 108864469516300) (lf 70922862534705) (lf 70922862534705)) (node (lf 942181) (lf 882806686598234160) (lf 942181) (lf 942181)) (lf 3260741)) (node (node (lf 270359) (lf 1134999473396187176) (lf 270359) (lf 270359)) (node (lf 99739700883462732043010058) (lf 1004418179181199434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 990906273405468732) (lf 7852679219) (lf 7852679219)) (lf 3441021))) (node (node (node (lf 872488965) (lf 92368640737296) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 12885524544) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 127552476479496) (lf 64327672045651) (lf 64327672045651)) (lf 14020102025499227619420)) (node (node (lf 5301985295) (lf 1116998268757737496) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1135043453861691468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 101158828245028) (lf 68725987057749) (lf 68725987057749)) (lf 3293461)) (node (node (lf 14429642887) (lf 9298113862040845713436) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 107758515421220) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1098986069003108400) (lf 7852564517) (lf 7852564517)) (lf 3244369)) (node (node (lf 1564827) (lf 123156577386536) (lf 1564827) (lf 1564827)) (node (lf 51132727140365) (lf 14967079004) (lf 51132727140365) (lf 51132727140365)) (node (lf 13724936101522781798484) (lf 127556503011396) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 136352529055768))) (node (node (node (lf 2617319431) (lf 7822284257551779889168) (lf 2617319431) (lf 2617319431)) (node (lf 12550791307) (lf 123151745384520) (lf 12550791307) (lf 12550791307)) (node (lf 134705007206597) (lf 107756703318028) (lf 134705007206597) (lf 134705007206597)) (lf 115457138689183988937637950)) (node (node (lf 82209907429028706310520840) (lf 14227767320) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12416639145) (lf 9150566961834990714964) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 127550328635428) (lf 139103053766813) (lf 139103053766813)) (lf 3195173)) (node (node (lf 10537361547) (lf 7084369471799921393704) (lf 10537361547) (lf 10537361547)) (node (lf 56630151028807) (lf 1564720) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 16375513136) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 6509830161) (lf 116559910174766) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297862) (lf 7231790284410349322248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980549845) (lf 120960372670546) (lf 16980549845) (lf 16980549845)) (lf 13087719478))) (node (node (node (lf 22541666230281) (lf 119856431841296) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 1008923970718318664) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 936859778536783884) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105473)) (node (node (lf 10134659219) (lf 9297915703657241051164) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 105012487651336) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 91263492030502) (lf 1827035) (lf 1827035)) (lf 3506487)) (node (node (lf 51131384569869) (lf 864783492264230952) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120453701) (lf 891820484734795844) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425576) (lf 111063023042616) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3482023)) (node (node (lf 1315106069256880132) (lf 9150539923744552026166) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12396644407632502292552) (lf 8560036922513145774088) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2039929) (lf 123158389325900)))) (node (node (node (node (lf 1106053) (lf 9663873040) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 138550948364346) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953392339) (lf 107761266884616) (lf 120410953392339) (lf 120410953392339)) (lf 8389615675)) (node (node (lf 13624369291) (lf 1134999473395925016) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 1008923970718318668) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 114359142055956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211)) (node (node (lf 14295474325) (lf 10469572636) (lf 14295474325) (lf 14295474325)) (node (lf 96718788228421268288176160) (lf 778252) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892581) (lf 107756703416368) (lf 1892581) (lf 1892581)) (lf 3211591)) (node (node (lf 221199) (lf 1116985074618302504) (lf 221199) (lf 221199)) (node (lf 119860593516738) (lf 990902981514461258) (lf 119860593516738) (lf 119860593516738)) (node (lf 16443662547) (lf 16375513148) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 783705505100316688) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 9150512907644345892928) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 81367081844748) (lf 64327135158293) (lf 64327135158293)) (lf 16980599005)) (node (node (lf 13892722831) (lf 123151745351704) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 8265105228598277226574) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 393252) (lf 68725987057693) (lf 68725987057693)) (lf 3424537)) (node (node (lf 84626873552489231146975240) (lf 123155772080156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 122609640030244) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 936859778536783920) (lf 15638241477) (lf 15638241477)) (lf 3277139)) (node (node (lf 1564815) (lf 138549740404776) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 16376127604) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 8560226107782356140102) (lf 16712114419) (lf 16712114419)) (lf 981891931620196380))) (node (node (node (lf 9597689991) (lf 9664266256) (lf 9597689991) (lf 9597689991)) (node (lf 11142112670088899641358) (lf 954876376337989704) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1098999269653364932) (lf 11945787404) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105567)) (node (node (lf 114908697059465) (lf 15033171992) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 138552693194836) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 13153894436) (lf 139103053717661) (lf 139103053717661)) (lf 3326245)) (node (node (lf 14698111123) (lf 7896026211044618059816) (lf 14698111123) (lf 14698111123)) (node (lf 56629748359175) (lf 12819251250) (lf 56629748359175) (lf 56629748359175)) (node (lf 15503777959) (lf 107764085456946) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 15100813469) (lf 138550143057966) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 9002677715489687502856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 134155988795496) (lf 8121147447) (lf 8121147447)) (lf 12885450816))) (node (node (node (lf 79791760533807327459983364) (lf 756690501989793816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 14630469704) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 990906273405468684) (lf 1794139) (lf 1794139)) (lf 8658034785)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 891817738707189768) (lf 532543) (lf 532543)) (node (lf 12986944728738600452128) (lf 7674674288259443916838) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391803)) (node (node (lf 85837127663781805736280076) (lf 8265006128515753967656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453641) (lf 1004418178778546244) (lf 44535120453641) (lf 44535120453641)) (node (lf 2072805) (lf 115461069619256) (lf 2072805) (lf 2072805)) (lf 3252619)) (node (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (node (lf 123159329751184) (lf 936823494652854280) (lf 123159329751184) (lf 123159329751184)) (lf 13872528070710259515448) (lf 13826023502)))) (node (node (node (node (lf 1138823) (lf 7084252365015470014480) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 954868679756546112) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361344659) (lf 108860778528776) (lf 133605361344659) (lf 133605361344659)) (lf 16980598971)) (node (node (lf 9887580933094851559428) (lf 100060658843672) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 1008926169741606988) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 127553281785876) (lf 53332555816989) (lf 53332555816989)) (lf 3293449)) (node (node (lf 1677910023) (lf 963856087936237596) (lf 1677910023) (lf 1677910023)) (node (lf 1153027620231119008) (lf 81370236190740) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 127550328635440) (lf 1892547) (lf 1892547)) (lf 3244363)) (node (node (lf 86441664369572614215221262) (lf 8265096200508301541416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388921925) (lf 14966980688) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846315731) (lf 7674755369545411149892) (lf 16846315731) (lf 16846315731)) (lf 107213658325016))) (node (node (node (lf 4630683653) (lf 7084369458605781860368) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 123158187999296) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 4026826764) (lf 64327135043605) (lf 64327135043605)) (lf 16980549853)) (node (node (lf 1187857) (lf 116553870311448) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 119860592590926) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 97860561813540) (lf 68725718491165) (lf 68725718491165)) (lf 3440925)) (node (node (lf 10330428900450345598984) (lf 6715398561528040243240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681115943859833552900) (lf 122610311200804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 990906273405468720) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 2214830105) (lf 864786790799114286) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967755) (lf 74769206706184) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028069) (lf 8117504252211544850506) (lf 139104933028069) (lf 139104933028069)) (lf 107213658587176))) (node (node (node (lf 11208351879) (lf 8265069165716397735952) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 1117005965339246664) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653250196) (lf 12348489740) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056415)) (node (node (lf 114358941237384) (lf 7084306414808068325404) (lf 114358941237384) (lf 114358941237384)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 13556596772) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178801)) (node (node (lf 8043618171440365453450) (lf 837761894499958824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 12348547128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7305793459875714990136) (lf 66527500509225) (lf 66527500509225)) (lf 3162467)) (node (node (lf 1008911880453062800) (lf 7822284278442500816950) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523155985) (lf 74770817515528) (lf 44535523155985) (lf 44535523155985)) (lf 16712130775) (lf 113262784528456))) (node (node (node (lf 92918464454789) (lf 1008892084880637976) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308920467) (lf 1135030259721961544) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439179) (lf 16375513100) (lf 121510733439179) (lf 121510733439179)) (lf 17249050849)) (node (node (lf 14161436819) (lf 9150422815860589019164) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 12818907144) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 111061815083046) (lf 141302345474257) (lf 141302345474257)) (lf 3408193)) (node (node (lf 121506840682645) (lf 92364077596712) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 990899676537126980) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 909834881834975292) (lf 7449731119) (lf 7449731119)) (lf 3449251)) (node (node (lf 127005875314855) (lf 102259682246714) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 97865662087176) (lf 1728595) (lf 1728595)) (lf 141303956283625) (lf 14362894422)))) (node (node (node (node (lf 1597579) (lf 7084306408210998558736) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 1116998268757803072) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206032956583854226) (lf 8560226073697495678984) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2072701)) (node (node (lf 9887797112474236461060) (lf 105557948629016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 100617327796375) (lf 15033172044) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 936839987327189028) (lf 68725718605901) (lf 68725718605901)) (lf 3326221)) (node (node (lf 5838921751) (lf 1134992876326453276) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 12818186276) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 945863679390810160) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 1564833) (lf 117659019165736) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 14966997074) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 8117504248913009967172) (lf 2007157) (lf 2007157)) (lf 13086851096))) (node (node (node (lf 13221666949) (lf 7084387473004291375120) (lf 13221666949) (lf 13221666949)) (node (lf 127555698237576) (lf 9298276011418640646208) (lf 127555698237576) (lf 127555698237576)) (node (lf 121510330785941) (lf 294924) (lf 121510330785941) (lf 121510330785941)) (lf 1056863)) (node (node (lf 26939175837705) (lf 136347495530520) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023577) (lf 8265105231896812109908) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 1044936275599491108) (lf 139103322218715) (lf 139103322218715)) (lf 3440927)) (node (node (lf 3959660571) (lf 7822203205952626606120) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 14966636582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 990907372917112880) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 2214797329) (lf 11677532206) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 990866690986311688) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114405) (lf 120960238452816) (lf 16712114405) (lf 16712114405)) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 8043744265628499492880) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 1008922871206674504) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248573974) (lf 936856480001851404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023615)) (node (node (lf 1204243) (lf 8043537106642709839900) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 138553498501216) (lf 12550824091) (lf 12550824091)) (node (lf 778331) (lf 14093533220) (lf 778331) (lf 778331)) (lf 3309875)) (node (node (lf 18143888187405) (lf 8264979106917989695528) (lf 18143888187405) (lf 18143888187405)) (node (lf 963883583311200390) (lf 107758515421244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835899561) (lf 8560172056890246201400) (lf 136904835899561) (lf 136904835899561)) (lf 3211625)) (node (node (lf 1315073083908046852) (lf 12214403126) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 53331750395977) (lf 1044909887320260616) (lf 53331750395977) (lf 53331750395977)) (lf 16577781975) (lf 589891))) (node (node (node (lf 92368171745412) (lf 819747494782369816) (lf 92368171745412) (lf 92368171745412)) (node (lf 12416606357) (lf 1008919572671742028) (lf 12416606357) (lf 12416606357)) (node (lf 121510733373595) (lf 882786895388868628) (lf 121510733373595) (lf 121510733373595)) (lf 17248821441)) (node (node (lf 46731190542357) (lf 9150449837458353291292) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 1044909887320743944) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 127554489745446) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3547567)) (node (node (lf 120957017759898) (lf 981877083783888936) (lf 120957017759898) (lf 120957017759898)) (node (lf 50033081294923) (lf 13289119814) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 1098986069003108412) (lf 131407076245678) (lf 131407076245678)) (lf 3219847)) (node (node (lf 819750800968704134) (lf 1116994970222919738) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 63228026200147) (lf 101164197019656) (lf 63228026200147) (lf 63228026200147)) (lf 9445854497302812360888) (lf 16644595832))))) (node (node (node (node (node (lf 90117) (lf 79169937670160) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 7305793433487435923464) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615731)) (node (node (lf 1171595) (lf 954855485616750616) (lf 1171595) (lf 1171595)) (node (lf 16376070322) (lf 14227767372) (lf 16376070322) (lf 16376070322)) (node (lf 8191345281055680184474) (lf 101165002326036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3285391)) (node (node (lf 14295408787) (lf 963856087936204828) (lf 14295408787) (lf 14295408787)) (node (lf 96716463925156082222497824) (lf 108858027065356) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 936849882931986480) (lf 876647) (lf 876647)) (lf 3293509)) (node (node (lf 270351) (lf 927833887450169384) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 13557555274) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7718199347) (lf 14093533244) (lf 7718199347) (lf 7718199347)) (lf 3506557))) (node (node (node (lf 1409359877) (lf 9150341744470226436112) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 1116998268757835840) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995624981) (lf 134149546344456) (lf 51132995624981) (lf 51132995624981)) (lf 114852675792889672658288700)) (node (node (lf 9731956875) (lf 5100863512) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 7896161339924160348238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 4026925092) (lf 53332555767837) (lf 53332555767837)) (lf 3326229)) (node (node (lf 14429905047) (lf 9150548916650155622428) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 122608700391460) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 936857579513495600) (lf 6778560549) (lf 6778560549)) (lf 3162451)) (node (node (lf 1826971) (lf 9150593959243499175976) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 15570821224) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936103172250566740) (lf 134153572876356) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107212853313564))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (node (lf 12483674250) (lf 622664) (lf 12483674250) (lf 12483674250)) (node (lf 121510330671253) (lf 111055640854540) (lf 121510330671253) (lf 121510330671253)) (lf 2105595)) (node (node (lf 82209907429036952849072140) (lf 1117009263874179096) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 123159530176596) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 134148203708452) (lf 139103322218709) (lf 139103322218709)) (lf 3227941)) (node (node (lf 12550643867) (lf 819747495990444072) (lf 12550643867) (lf 12550643867)) (node (lf 43435608825863) (lf 778288) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911015) (lf 1098999263142838320) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 6510092321) (lf 119858445107246) (lf 6510092321) (lf 6510092321)) (node (lf 8191291231262545068174) (lf 7748299118475156291592) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443547861) (lf 134154512400466) (lf 16443547861) (lf 16443547861)) (lf 107214866579514))) (node (node (node (lf 40133852274697) (lf 123154966773776) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920813158002606098) (lf 14362001480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951382) (lf 13556596748) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067577)) (node (node (lf 10403094675) (lf 95667980976156) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 860288693024784392) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 882796790993518630) (lf 1827031) (lf 1827031)) (lf 3522871)) (node (node (lf 85835946946058649289785356) (lf 864783492532666408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 909834883244310596) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093864) (lf 114361557975096) (lf 136355080093864) (lf 136355080093864)) (lf 3277173)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 828737101985349640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 66528440393785) (lf 1597516)))) (node (node (node (node (lf 1138821) (lf 1116971880478343184) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 9298276008120105762874) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 8560172030501967134728) (lf 133605361361107) (lf 133605361361107)) (lf 8255135803)) (node (node (lf 1663115) (lf 11677319192) (lf 1663115) (lf 1663115)) (node (lf 31339772796967) (lf 14362001484) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8117504222524730900500) (lf 1810525) (lf 1810525)) (lf 3449251)) (node (node (lf 14295408773) (lf 1116978477548503068) (lf 14295408773) (lf 14295408773)) (node (lf 96718788228421268019740704) (lf 1826828) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990885) (lf 108856349261872) (lf 1990885) (lf 1990885)) (lf 3424585)) (node (node (lf 778267) (lf 1134999473396219944) (lf 778267) (lf 778267)) (node (lf 981897982089117834) (lf 1004423676739420234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 7674737355146901635140) (lf 16443662515) (lf 16443662515)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 7822203192758487072784) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 116561118134336) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045637) (lf 9932275724) (lf 64327672045637) (lf 64327672045637)) (lf 17249050869)) (node (node (lf 11745222795) (lf 589848) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 117661569302606) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556749) (lf 120952453464100) (lf 68725718556749) (lf 68725718556749)) (lf 3490073)) (node (node (lf 10330320810210796666888) (lf 136349911810076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 46734412161093) (lf 1564708) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007269) (lf 13556596784) (lf 2007269) (lf 2007269)) (lf 3293523)) (node (node (lf 1826959) (lf 9298275998224501112872) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 16375513183) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 120959567364166) (lf 139104664576213) (lf 139104664576213)) (lf 1008913529384468508))) (node (node (node (lf 10134560903) (lf 927820693310636048) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002190) (lf 981897974504865864) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 990909030104334484) (lf 882806686598234124) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105535)) (node (node (lf 114909770817673) (lf 16643981336) (lf 114909770817673) (lf 114909770817673)) (node (lf 16711622825) (lf 8265123247394833252438) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520916) (lf 1044942872669356068) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3162407)) (node (node (lf 12550627467) (lf 100066832859176) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 101161445589048) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 882806686598266936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 12953329809) (lf 102266795671606) (lf 12953329809) (lf 12953329809)) (node (lf 1712209) (lf 747672307484622856) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 13087801408))) (node (node (node (lf 79791760605864921497911300) (lf 819740897712504856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 1117012562409111624) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 14093533196) (lf 51133398278219) (lf 51133398278219)) (lf 8658034753)) (node (node (lf 14161207443) (lf 9150404801462079504412) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 945830694914506760) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 101166210285606) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3506491)) (node (node (lf 85837127663780156267462668) (lf 105564391079976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 13154902084) (lf 57729259986953) (lf 57729259986953)) (node (lf 2064612) (lf 120958627840056) (lf 2064612) (lf 2064612)) (lf 3375481)) (node (node (lf 96218610196615) (lf 864793387868880954) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027440272) (lf 9127198728) (lf 14027440272) (lf 14027440272)) (lf 13872528070710259417144) (lf 981901280086278228)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 963875879145504832) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 8560181037701221892104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315739)) (node (node (lf 9887797105876965343236) (lf 12214255640) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 14630469708) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294605) (lf 134150351650836) (lf 51133398294605) (lf 51133398294605)) (lf 3178765)) (node (node (lf 3691192343) (lf 981870486714155036) (lf 3691192343) (lf 3691192343)) (node (lf 140750441922720) (lf 12819005460) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 891820483057057840) (lf 1990851) (lf 1990851)) (lf 3260747)) (node (node (lf 1319067) (lf 116559507521576) (lf 1319067) (lf 1319067)) (node (lf 51132727140427) (lf 1098992671106433104) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846315699) (lf 111063828348996) (lf 16846315699) (lf 16846315699)) (lf 107214597963800))) (node (node (node (lf 4630814725) (lf 7822239221555506102288) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 9298167925027583557696) (lf 127555698237606) (lf 127555698237606)) (node (lf 12544200348022960848916) (lf 107756703219724) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1153060609606975708)) (node (node (lf 26939175854093) (lf 119852807847960) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279136281) (lf 123159127523406) (lf 66524279136281) (lf 66524279136281)) (node (lf 105180088500219139439820828) (lf 11945787428) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3490077)) (node (node (lf 10330428900450345582600) (lf 7084333443002902364200) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 125358554259650) (lf 127556167467044) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274567) (lf 1044949469739221040) (lf 7047274567) (lf 7047274567)) (lf 3408215)) (node (node (lf 2214830097) (lf 864786791067549742) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 74770817318920) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 120959835799626) (lf 139104933028053) (lf 139104933028053)) (lf 107213658619944))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1135020364117164104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 107756703416332) (lf 1761367) (lf 1761367)) (lf 2056383)) (node (node (lf 114359947894926) (lf 756690504137375772) (lf 114359947894926) (lf 114359947894926)) (node (lf 67624059232307) (lf 138552827412566) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232471708) (lf 1044946171204288548) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3211569)) (node (node (lf 1286173) (lf 837761894768394280) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 12819300408) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282128667113555558440) (lf 7453367412465659838520) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195235)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (node (lf 53331750412361) (lf 936823494652755976) (lf 53331750412361) (lf 53331750412361)) (lf 16712130743) (lf 117660831105096))) (node (node (node (lf 756683911430455428) (lf 10469212184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816619585683) (lf 16643981384) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 81367081975828) (lf 138003542139091) (lf 138003542139091)) (lf 17249050817)) (node (node (lf 1220629) (lf 864776895194464284) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 9127583752) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 8560199068592405823526) (lf 123709890896033) (lf 123709890896033)) (lf 3440961)) (node (node (lf 87971467575444) (lf 927833887450136616) (lf 87971467575444) (lf 87971467575444)) (node (lf 57729796874249) (lf 1044942878508122180) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 936856480001851452) (lf 16040911055) (lf 16040911055)) (lf 3506553)) (node (node (lf 100617059360903) (lf 954865381221662778) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 7231952413996934955016) (lf 50033618231379) (lf 50033618231379)) (lf 136905641238713) (lf 1008926176385433690)))) (node (node (node (node (lf 1597587) (lf 756683907067609104) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 1135012667535720512) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 115457848393736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727732084829)) (node (node (lf 1171471) (lf 105558217064472) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 1117015860944044108) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 11140382756) (lf 51133398229021) (lf 51133398229021)) (lf 3457297)) (node (node (lf 12282159251) (lf 7896134290838605381660) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 122607492284452) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 13153894448) (lf 7047258181) (lf 7047258181)) (lf 3408207)) (node (node (lf 1826977) (lf 8265123222106065813544) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 1098993770618060882) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867123) (lf 8560226106682844512324) (lf 68727597867123) (lf 68727597867123)) (lf 286744))) (node (node (node (lf 107762072748165) (lf 102264245534736) (lf 107762072748165) (lf 107762072748165)) (node (lf 1532079) (lf 116553870311496) (lf 1532079) (lf 1532079)) (node (lf 134704470319301) (lf 127550328438796) (lf 134704470319301) (lf 134704470319301)) (lf 1007735)) (node (node (lf 44531361882121) (lf 963883575726948376) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279021593) (lf 117661971955796) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 107756703416356) (lf 123709890977949) (lf 123709890977949)) (lf 3490079)) (node (node (lf 6107144219) (lf 8264925063722461151272) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276495052932) (lf 111057050353712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 1098993765584617520) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 4362346521) (lf 1116988373153153070) (lf 4362346521) (lf 4362346521)) (node (lf 113813078204559) (lf 1098953083653816328) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114389) (lf 127557308317776) (lf 16712114389) (lf 16712114389)) (lf 107214598111286))) (node (node (node (lf 7305658333200028598407) (lf 8265105194513416765456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416572945) (lf 14227767368) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116164807) (lf 13153894412) (lf 135804116164807) (lf 135804116164807)) (lf 1958111)) (node (node (lf 5570207763) (lf 8264898035527627112476) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 138555109113976) (lf 16845856947) (lf 16845856947)) (node (lf 778327) (lf 14764703780) (lf 778327) (lf 778327)) (lf 3326259)) (node (node (lf 33537050976269) (lf 102265856147496) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 1564732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 108863999754296) (lf 136355080093924) (lf 136355080093924)) (lf 3309929)) (node (node (lf 1315106069458231330) (lf 12214435894) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 44535388905489) (lf 7674593206973476683784) (lf 44535388905489) (lf 44535388905489)) (lf 16577781943) (lf 1597512))) (node (node (node (lf 92368641532038) (lf 837761893560287256) (lf 92368641532038) (lf 92368641532038)) (node (lf 16443187379) (lf 13825065036) (lf 16443187379) (lf 16443187379)) (node (lf 138003407855819) (lf 936830091722620948) (lf 138003407855819) (lf 138003407855819)) (lf 1157563659344150720)) (node (node (lf 10182981044251920580612) (lf 9298023790048298139676) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222010417) (lf 1099000913752653832) (lf 35738222010417) (lf 35738222010417)) (node (lf 9445746397716005126304) (lf 882803388063301680) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178821)) (node (node (lf 120956816408724) (lf 1008898681950765096) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829174317131) (lf 13288333382) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990771) (lf 13288128572) (lf 1990771) (lf 1990771)) (lf 3375485)) (node (node (lf 1035927981531660455) (lf 1135009369000837178) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 50033483997203) (lf 8560117987306438590472) (lf 50033483997203) (lf 50033483997203)) (lf 1153058410315284664) (lf 16913031292))))) (node (node (node (node (node (lf 155655) (lf 954842291477086224) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438020455122562727954) (lf 7674728314962298044424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615723)) (node (node (lf 13624270987) (lf 11274616856) (lf 13624270987) (lf 13624270987)) (node (lf 16376021140) (lf 1135023662652096588) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 9932603412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293443)) (node (node (lf 10537312389) (lf 981870486714122268) (lf 10537312389) (lf 10537312389)) (node (lf 96718788228421268288241712) (lf 114362027737100) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942187) (lf 12348489776) (lf 942187) (lf 942187)) (lf 3342661)) (node (node (lf 778273) (lf 1008898681950797864) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 13556768842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 14764703804) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 9297915697060171284496) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 7896134310629814681664) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 8560280116893024223240) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025499227422780)) (node (node (lf 9731956871) (lf 113254932742168) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 116562057658446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 107756703318052) (lf 68725987057741) (lf 68725987057741)) (lf 3375385)) (node (node (lf 963870385950048390) (lf 119857237147676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 122609103093796) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 13288128560) (lf 1908965) (lf 1908965)) (lf 3195219)) (node (node (lf 1237135) (lf 9298167911833444024360) (lf 1237135) (lf 1237135)) (node (lf 12249052440094493458500) (lf 15570108511) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104933028083) (lf 111063962566726) (lf 139104933028083) (lf 139104933028083)) (lf 927848736091652124))) (node (node (node (lf 4764852231) (lf 9150449830861283524624) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 136347495530568) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 393228) (lf 134705007206549) (lf 134705007206549)) (lf 2105591)) (node (node (lf 82209907429036952849072136) (lf 14362001432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 106115288719529) (lf 9150593983432754987092) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890928797) (lf 909834881834975268) (lf 123709890928797) (lf 123709890928797)) (lf 3260709)) (node (node (lf 14698127515) (lf 819747496258879528) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 1826864) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 101167015591986) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 10805813393) (lf 123156980039726) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297806) (lf 81372987424776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298276040563618513108) (lf 127558113624156) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13087752250))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (node (lf 11289920815357025861650) (lf 1135024762163740744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553853078) (lf 990902974870536204) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067553)) (node (node (lf 12013707411) (lf 9297942725255005323292) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 882810539452432392) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 936839987327270950) (lf 1827023) (lf 1827023)) (lf 3277113)) (node (node (lf 85837127537679366701088780) (lf 7600923341861002149928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 1004413780731969604) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080077480) (lf 8117504242315940200504) (lf 136355080077480) (lf 136355080077480)) (lf 3309941)) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573265) (lf 74770817613832) (lf 123709085573265) (lf 123709085573265)) (lf 70926621122665) (lf 138551552344140)))) (node (node (node (node (lf 1204357) (lf 6715317483540607893520) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 105558217130048) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410819158163) (lf 9002893888271801679880) (lf 120410819158163) (lf 120410819158163)) (lf 16980599027)) (node (node (lf 42333143965709) (lf 864791188308672536) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 1117010363385823308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 115458653700116) (lf 53332555817037) (lf 53332555817037)) (lf 3383707)) (node (node (lf 954848892909928580) (lf 1134992876326420508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272032) (lf 127550328922124) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876163) (lf 491568) (lf 1876163) (lf 1876163)) (lf 3457353)) (node (node (lf 188431) (lf 113260972589096) (lf 188431) (lf 188431)) (node (lf 113263322349706) (lf 945870283775557712) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275)) (lf 13087408144))) (node (node (node (lf 4630618117) (lf 8264925050528321617936) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 9150539929242110165056) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 91262015537164) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719069)) (node (node (lf 11745222791) (lf 136347495497752) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 9298122896727891165262) (lf 66524816023607) (lf 66524816023607)) (node (lf 51132995575837) (lf 127550328537124) (lf 51132995575837) (lf 51132995575837)) (lf 3375389)) (node (node (lf 10330428900450345598996) (lf 138548935098396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681079912863791333380) (lf 778276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876165) (lf 990902974870536240) (lf 1876165) (lf 1876165)) (lf 3342675)) (node (node (lf 8191210140627507527822) (lf 100067235512366) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 16376389748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 127556637229126) (lf 16980549875) (lf 16980549875)) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 1008885487811264528) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 1008919572671742024) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364884) (lf 909828284765110284) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056439)) (node (node (lf 87970662170760) (lf 16912449560) (lf 87970662170760) (lf 87970662170760)) (node (lf 136902151184553) (lf 119861129461846) (lf 136902151184553) (lf 136902151184553)) (node (lf 1008927827197329564) (lf 13288128548) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211559)) (node (node (lf 14698111115) (lf 9150404808059149271080) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 882806688410271800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 12348522552) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 15100813457) (lf 864791188845625398) (lf 15100813457) (lf 15100813457)) (node (lf 44535523156041) (lf 74770012209160) (lf 44535523156041) (lf 44535523156041)) (lf 16712130803) (lf 1116999922857476160))) (node (node (node (lf 79791760605869319544422404) (lf 864776894657298456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550824083) (lf 15033172040) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 14764703756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657838145)) (node (node (lf 12013756563) (lf 837755297430192156) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 1004418174752014344) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 107763280150566) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 9150449844055423057960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874309) (lf 13154115652) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 127005338443943) (lf 105565599039546) (lf 127005338443943) (lf 127005338443943)) (node (lf 123159329751184) (lf 990866690986606600) (lf 123159329751184) (lf 123159329751184)) (lf 136905775554793) (lf 1008922877850550356)))) (node (node (node (node (lf 1597575) (lf 6715371526736136437776) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 1008911876090298432) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043744303020015894674) (lf 111059801817096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846315707)) (node (node (lf 9887797112474236461066) (lf 1116992771199516696) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101717107859607) (lf 1117012562409111628) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 882796790993436708) (lf 68725718605909) (lf 68725718605909)) (lf 3244301)) (node (node (lf 5838675991) (lf 1008892084881031196) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231119008) (lf 9932890132) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 133056343867586) (lf 909834881834975280) (lf 133056343867586) (lf 133056343867586)) (lf 3342667)) (node (node (lf 1319063) (lf 9150539916047970631720) (lf 1319063) (lf 1319063)) (node (lf 44535388921869) (lf 14094426194) (lf 44535388921869) (lf 44535388921869)) (node (lf 16309182643) (lf 8117477227315245695044) (lf 16309182643) (lf 16309182643)) (lf 107215269134360))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 136352327729216) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510330785989) (lf 111055640756236) (lf 121510330785989) (lf 121510330785989)) (lf 1056891)) (node (node (lf 26939175854089) (lf 123151745384472) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953443865) (lf 9150593980134220103758) (lf 35737953443865) (lf 35737953443865)) (node (lf 105181121531399715726983196) (lf 936849882931986468) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3522845)) (node (node (lf 1269787) (lf 783718698971414568) (lf 1269787) (lf 1269787)) (node (lf 116561454579844) (lf 12819152934) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274535) (lf 1098992666072973360) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 4362346525) (lf 7822284274044454305838) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 882780298318807048) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980582645) (lf 127556905664586) (lf 16980582645) (lf 16980582645)) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 7896161305839299887120) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622121) (lf 963886874261880904) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 491532) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2023663)) (node (node (lf 936836693155233928) (lf 756690504405811228) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 123159932829786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 13959299108) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 15944730714125) (lf 7822257249148155150376) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 12348809272) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 7674728341350577111096) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342691)) (node (node (lf 319523) (lf 9150449851752004452406) (lf 319523) (lf 319523)) (node (lf 44535523123217) (lf 9127100424) (lf 44535523123217) (lf 44535523123217)) (lf 16577880279) (lf 123158389325896))) (node (node (node (lf 79174032212100) (lf 1116978477548142616) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213598867) (lf 16912449608) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 9932406804) (lf 121510733439131) (lf 121510733439131)) (lf 17249018081)) (node (node (lf 15944596496403) (lf 8265006121918684200988) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564855) (lf 14966390792) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 114360350015526) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497)) (node (node (lf 990879889489084564) (lf 954855485617012776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101532530700077023240) (lf 1044942872669577284) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911023) (lf 13153894460) (lf 16040911023) (lf 16040911023)) (lf 3539321)) (node (node (lf 127005875364007) (lf 1008908577555415098) (lf 127005875364007) (lf 127005875364007)) (node (lf 63227757764691) (lf 7305739390291907379208) (lf 63227757764691) (lf 63227757764691)) (lf 141303956185273) (lf 14631329882)))) (node (node (node (node (lf 873778601320824964) (lf 756683907336044560) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57728185999397) (lf 954868679756578880) (lf 57728185999397) (lf 57728185999397)) (node (lf 1744981) (lf 9002956938666584981512) (lf 1744981) (lf 1744981)) (lf 68727732084797)) (node (node (lf 3154255887) (lf 1008911876090232856) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 16643981388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1044926379994693668) (lf 68725718605853) (lf 68725718605853)) (lf 3490065)) (node (node (lf 14429642899) (lf 113260167282716) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 6375833636) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 990899676335603760) (lf 7047258149) (lf 7047258149)) (lf 3440975)) (node (node (lf 1269911) (lf 119858042454056) (lf 1269911) (lf 1269911)) (node (lf 51132727140421) (lf 14765514844) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727597867093) (lf 115461874925636) (lf 68727597867093) (lf 68727597867093)) (lf 548888))) (node (node (node (lf 1105927) (lf 864770298124697616) (lf 1105927) (lf 1105927)) (node (lf 1433739) (lf 117653516157000) (lf 1433739) (lf 1433739)) (node (lf 117112149942421) (lf 1044926379994693644) (lf 117112149942421) (lf 117112149942421)) (lf 1007711)) (node (node (lf 44533509398541) (lf 1008919572671741976) (lf 44533509398541) (lf 44533509398541)) (node (lf 11511308769138242404392) (lf 8265123246295321624660) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 139103053766869) (lf 111055640952868) (lf 139103053766869) (lf 139103053766869)) (lf 3522847)) (node (node (lf 6107389979) (lf 95668786282536) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 114362027737136) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 14764703792) (lf 15638257863) (lf 15638257863)) (lf 3178845)) (node (node (lf 6509830169) (lf 11677564974) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717199) (lf 666607514057605128) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461525) (lf 134154378182736) (lf 139104664461525) (lf 139104664461525)) (lf 954870335600754742))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681310224) (lf 1135023662652096584) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 118211661586583) (lf 990899676335603724) (lf 118211661586583) (lf 118211661586583)) (lf 1958079)) (node (node (lf 5570256915) (lf 92369446043676) (lf 5570256915) (lf 5570256915)) (node (lf 16845856923) (lf 74773166129160) (lf 16845856923) (lf 16845856923)) (node (lf 778319) (lf 15570108452) (lf 778319) (lf 778319)) (lf 3359031)) (node (node (lf 51129237020685) (lf 9150422822457658785832) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 778300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 8560181064089500958776) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342697)) (node (node (lf 10773348921001831055364) (lf 1116992771199696950) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750395921) (lf 91268592222216) (lf 53331750395921) (lf 53331750395921)) (lf 16577650871) (lf 136352529055816))) (node (node (node (lf 92368641532036) (lf 864783491727163416) (lf 92368641532036) (lf 92368641532036)) (node (lf 16443138197) (lf 963886874261880908) (lf 16443138197) (lf 16443138197)) (node (lf 120410684874907) (lf 9932505108) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 85767007830044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221944865) (lf 81370235961356) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214564843680) (lf 11945787440) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195205)) (node (node (lf 120957017759892) (lf 11274879016) (lf 120957017759892) (lf 120957017759892)) (node (lf 58829979623499) (lf 14966898758) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255348851) (lf 13556596796) (lf 8255348851) (lf 8255348851)) (lf 3391869)) (node (node (lf 1035923583082487942) (lf 12482871354) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 63227623530515) (lf 882780298319200264) (lf 63227623530515) (lf 63227623530515)) (lf 1121531563521933496) (lf 702640708586242064))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008885487810838544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 136351925076026) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222074355730) (lf 7748515291257270468616) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8389615707)) (node (node (lf 1269899) (lf 1116985074618007576) (lf 1269899) (lf 1269899)) (node (lf 16376070292) (lf 981902372551442508) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956933029609626) (lf 107762072190996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3318163)) (node (node (lf 117108525670533) (lf 1008892084880998428) (lf 117108525670533) (lf 117108525670533)) (node (lf 96718788228421268288241696) (lf 1564684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1044936275599491120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 221207) (lf 11274911784) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 14966931530) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 15570108476) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 783705504831881232) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 113262583201856) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 81366276538380) (lf 46734814781461) (lf 46734814781461)) (lf 16980599029)) (node (node (lf 11745239183) (lf 117653516124184) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 9150539936938691559502) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 114354578391076) (lf 53332555702301) (lf 53332555702301)) (lf 3408153)) (node (node (lf 31337759285257) (lf 9298140883638609985564) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 114362027737124) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1044943972181000240) (lf 16443580645) (lf 16443580645)) (lf 3227987)) (node (node (lf 1564823) (lf 136350717116456) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 15571083368) (lf 1695823) (lf 1695823)) (node (lf 136905641320661) (lf 114362497499206) (lf 136905641320661) (lf 136905641320661)) (lf 954870333855924252))) (node (node (node (lf 4765048839) (lf 79169938063376) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 138546787221576) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 120952453464076) (lf 134704470204565) (lf 134704470204565)) (lf 2105583)) (node (node (lf 82209907429036952849055752) (lf 14630469656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12953526441) (lf 136353669906516) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 936856480001851428) (lf 139103322218653) (lf 139103322218653)) (lf 3309861)) (node (node (lf 12550627475) (lf 7822239234749645635624) (lf 12550627475) (lf 12550627475)) (node (lf 47833655336967) (lf 936853737799548978) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 882803388063383602) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 12953329821) (lf 136351119769646) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125265038) (lf 8117233999950018412552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 134155183489116) (lf 8121147479) (lf 8121147479)) (lf 12885426211))) (node (node (node (lf 40134926082057) (lf 138548129792016) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550856883) (lf 1008926169741606984) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 13959299084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067521)) (node (node (lf 14161191059) (lf 7084369465202851627036) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 882780300131205128) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 11140464678) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 7822284270745919422504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874311) (lf 945863680263340100) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255266891) (lf 8560226100085774745656) (lf 8255266891) (lf 8255266891)) (lf 3342709)) (node (node (lf 88859811120682653817520134) (lf 136351656640566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15034097870) (lf 882780298319101960) (lf 15034097870) (lf 15034097870)) (lf 66528306077753) (lf 1008919579315667022)))) (node (node (node (node (lf 1597573) (lf 6862891436130552741904) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 927847081589669952) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605361377491) (lf 7674737322161552801800) (lf 133605361377491) (lf 133605361377491)) (lf 16980599003)) (node (node (lf 42333143932933) (lf 100060390408216) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104730989123407757334) (lf 1135024762163740748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 120956211920916) (lf 68725987057755) (lf 68725987057755)) (lf 3211529)) (node (node (lf 1237015) (lf 954848888547278876) (lf 1237015) (lf 1237015)) (node (lf 140750441922744) (lf 81370236092436) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990887) (lf 120952453562416) (lf 1990887) (lf 1990887)) (lf 3162443)) (node (node (lf 778263) (lf 8043735271623384268840) (lf 778263) (lf 778263)) (node (lf 119860392116362) (lf 13959422032) (lf 119860392116362) (lf 119860392116362)) (node (lf 16577880243) (lf 8560181070686570725444) (lf 16577880243) (lf 16577880243)) (lf 107212852920344))) (node (node (node (lf 2483200005) (lf 95667175669776) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 119859653066816) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045589) (lf 3221520396) (lf 64327672045589) (lf 64327672045589)) (lf 17249050845)) (node (node (lf 13892968591) (lf 113254932774936) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 8265123242996786741326) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 134148203610148) (lf 68725718556701) (lf 68725718556701)) (lf 3391773)) (node (node (lf 10330428896601853558792) (lf 9298275991627431346204) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115941660810297348) (lf 1826852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 13959299120) (lf 16443547845) (lf 16443547845)) (lf 3391829)) (node (node (lf 1318945) (lf 102266258800686) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 666607512983797768) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662549) (lf 114362765934666) (lf 16443662549) (lf 16443662549)) (lf 878307491728326696))) (node (node (node (lf 13355786375) (lf 9664299024) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 13825065032) (lf 16040452263) (lf 16040452263)) (node (lf 1098995421161226388) (lf 936849882931986444) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056431)) (node (node (lf 936836693155233928) (lf 6862945485923151052828) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1116998273120780456) (lf 123159664394326) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135030266232520860) (lf 936859778536783908) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3359023)) (node (node (lf 14698373275) (lf 7084387486198430908456) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 936853738202202168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1098979471933276216) (lf 66527500738633) (lf 66527500738633)) (lf 3539297)) (node (node (lf 15101075617) (lf 864791189114060854) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412365) (lf 828737101985251336) (lf 53331750412365) (lf 53331750412365)) (lf 16712130791) (lf 13086851144))) (node (node (node (lf 92918464454791) (lf 85766739034136) (lf 92918464454791) (lf 92918464454791)) (node (lf 16308986035) (lf 1117015860944044104) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 15570108428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050873)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 9127321608) (lf 516143) (lf 516143)) (node (lf 12987084341976450596896) (lf 8560172046994641551398) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375425)) (node (node (lf 121506572230805) (lf 9298023796645367906344) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120437257) (lf 14966882372) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 134152767569976) (lf 7449960527) (lf 7449960527)) (lf 3424633)) (node (node (lf 100616656707719) (lf 9150449853951027707962) (lf 100616656707719) (lf 100616656707719)) (node (lf 15034097808) (lf 1044909887320358920) (lf 15034097808) (lf 15034097808)) (lf 136905775456441) (lf 1135023667417153620)))) (node (node (node (node (lf 1204363) (lf 6862945479326081286160) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 12885491776) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929188018558074372242) (lf 114358336749576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846119099)) (node (node (lf 9887797112474035109892) (lf 12482723864) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669479) (lf 1135026961187029068) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 909818389160312868) (lf 51133398294557) (lf 51133398294557)) (lf 3293453)) (node (node (lf 5838659603) (lf 10469605404) (lf 5838659603) (lf 5838659603)) (node (lf 1597507) (lf 14966489108) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 936856480001851440) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 1319055) (lf 9298113868637915480104) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 14093639762) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224480056519836713138) (lf 114362363281476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086818328))) (node (node (node (lf 13221568645) (lf 9297978747454954586128) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 138551351017536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206611) (lf 114354578292748) (lf 134705007206611) (lf 134705007206611)) (lf 1056887)) (node (node (lf 44531361898505) (lf 622616) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524816023593) (lf 136353267253326) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890978005) (lf 12348489764) (lf 123709890978005) (lf 123709890978005)) (lf 3359007)) (node (node (lf 1946378259) (lf 783718699239850024) (lf 1946378259) (lf 1946378259)) (node (lf 125357547602052) (lf 11140849702) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 14093533232) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 6509830173) (lf 105564793733166) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 9126903816) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641205973) (lf 115462680232016) (lf 136905641205973) (lf 136905641205973)) (lf 1116999921246863400))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (node (lf 26941189333009) (lf 981901273039798344) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 909834881834975244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023647)) (node (node (lf 114359947894920) (lf 7822176177757792567324) (lf 114359947894920) (lf 114359947894920)) (node (lf 11585104751533025091610) (lf 136354475212896) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 794719) (lf 1044949469739221028) (lf 794719) (lf 794719)) (lf 3162419)) (node (node (lf 51131384569883) (lf 7896044225443127574568) (lf 51131384569883) (lf 51131384569883)) (node (lf 1035945575865442498) (lf 14966784056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 107764488110136) (lf 136904835915945) (lf 136904835915945)) (lf 3178857)) (node (node (lf 417827) (lf 963870381587365942) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 990866690986508296) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 589859))) (node (node (node (lf 756683911430455428) (lf 783718697226534936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089973376620322962) (lf 981897974504865868) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139083) (lf 81367887380500) (lf 138003542139083) (lf 138003542139083)) (lf 17249018049)) (node (node (lf 46730922074131) (lf 105563585773596) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564847) (lf 990866691188293640) (lf 1564847) (lf 1564847)) (node (lf 1013431976714698912) (lf 8560226090190170095654) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522881)) (node (node (lf 990879889489084564) (lf 963862685005971496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 909835989198389318) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 1044942872669356092) (lf 16040714415) (lf 16040714415)) (lf 3187075)) (node (node (lf 127005875298439) (lf 12482838586) (lf 127005875298439) (lf 127005875298439)) (node (lf 47834460741651) (lf 7674674271766769500168) (lf 47834460741651) (lf 47834460741651)) (lf 1153058410315284712) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 7822176171160722800656) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1008911876090331200) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 120955406614536) (lf 51132995625029) (lf 51132995625029)) (lf 68727329235005)) (node (node (lf 5301739535) (lf 12885426200) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 16912449612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767885) (lf 97859890708516) (lf 53332555767885) (lf 53332555767885)) (lf 3277077)) (node (node (lf 12282159239) (lf 116558702215196) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 107764957872164) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1044942872669356080) (lf 7852564549) (lf 7852564549)) (lf 3539279)) (node (node (lf 1269903) (lf 9298140890235679752232) (lf 1269903) (lf 1269903)) (node (lf 44535388872717) (lf 14764728412) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724918087124272316500) (lf 120959433146436) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1597464))) (node (node (node (lf 1543577607) (lf 864770298393133072) (lf 1543577607) (lf 1543577607)) (node (lf 1532043) (lf 119852807848008) (lf 1532043) (lf 1532043)) (node (lf 134704470319253) (lf 4026925068) (lf 134704470319253) (lf 134704470319253)) (lf 974959)) (node (node (lf 44533509398537) (lf 13825064984) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526455) (lf 119860995244116) (lf 12953526455) (lf 12953526455)) (node (lf 121510733455517) (lf 491556) (lf 121510733455517) (lf 121510733455517)) (lf 3178789)) (node (node (lf 10537361555) (lf 9150368779262130241576) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 115455096930352) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 15570108464) (lf 15638257831) (lf 15638257831)) (lf 3342685)) (node (node (lf 4362346513) (lf 113261375242286) (lf 4362346513) (lf 4362346513)) (node (lf 131405532684431) (lf 666607515668217864) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549861) (lf 8560280156475442823248) (lf 16980549861) (lf 16980549861)) (lf 963877534855512118))) (node (node (node (lf 40133852209159) (lf 8265123208911926280208) (lf 40133852209159) (lf 40133852209159)) (node (lf 1369129474381381648) (lf 981902372551442504) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1108007568553951430) (lf 13288128524) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445859000902036996286)) (node (node (lf 5570453523) (lf 9150341751067296202780) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078618) (lf 105012487553032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 16375513124) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 51131384569877) (lf 9297996775047603634216) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 891820491177246788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 7674755362948341383224) (lf 128108541542568) (lf 128108541542568)) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 116560447045686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750363153) (lf 8117315064743311228936) (lf 53331750363153) (lf 53331750363153)) (lf 9150697582724241866934) (lf 113262784528460))) (node (node (node (lf 1138699) (lf 92363808899096) (lf 1138699) (lf 1138699)) (node (lf 16443187349) (lf 981901273039798348) (lf 16443187349) (lf 16443187349)) (node (lf 138003407855771) (lf 990873288056373268) (lf 138003407855771) (lf 138003407855771)) (lf 3187075)) (node (node (lf 10537312403) (lf 927827290380369948) (lf 10537312403) (lf 10537312403)) (node (lf 70922862567473) (lf 6375637004) (lf 70922862567473) (lf 70922862567473)) (node (lf 876645) (lf 101159096746032) (lf 876645) (lf 876645)) (lf 3227973)) (node (node (lf 270363) (lf 1116985074618269736) (lf 270363) (lf 270363)) (node (lf 58829979607051) (lf 1044943972181205062) (lf 58829979607051) (lf 58829979607051)) (node (lf 7852679251) (lf 13959299132) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 1035927981128999046) (lf 113262180548666) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102158438020456222141603906) (lf 9127297032) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1153058410315186360) (lf 756683904919994384))))))
set_option maxRecDepth 524288 in
private def p25069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc0fd4e47828605e2722c1c501a5094e17b82529c870bc40e3830c8aab146c2aa4e418aea145271fce3f1b420dac6c64e3f86e20d946d64d9587420e7c1ca8d948e071d043814e3d81b600bc2148e0d1c0603ea350c7410d411a8e37686a29bbf15246ef4e3b8a4a14fc672468185e219e43404e398cf2073c1894e37814e034a71ac673062538ce33383069c63072c1894e2599ca19bc32f44fd8cf213f2711c5ef0bea197a36bc23d071d035e3bb86d681a3035c0cb80d089fb137c0e784fc9c4302a40674e1f8a2a16942b5428d85da0a3270cc4550df91a36174868c9c130c8c02980af06bd381e37786cf8f121b3a6b4c7450d5f1dfc3574ce58c1a14525a8c1cb014e03523a5cca719ca08245f4431585e20c52398c1890185102e309840b09091c3e26b81c30d1a13b4383c6f50d1f1d343a5468d83860c2a345c4df098a13e2343c4e105e6185c32f433780720cda340c1cf062905f605381cb019905ee0bd819302f919fe15a82af139d077e28e81de8c03021c2888243028e00722fec209097b077423ec06b08d31b0422ac7790d1d01a6710852d00d103760a984690c321342034c70f17f232dc10f81d301ba145c0ef870f17f2355c1b880dd00d2358418e85170d8e1a1c3818e270659045e30086450bf903760128cb680d301a418c8e1880d33864045850d00d20e3a05bc7310f121a92034c0691ad614ac6b78e1f01161c3c5fc83711c461bec33f870706521434284838d1c4a358c1ce8a3b089211441f8847d081203cc51e80b7007a010c71a40b78e1e14ac6b7808b17f20dc471186fb0cfe1c1c1d386fd0d021a3c28685091bd6356c05b835d022a0164036821319d502de3878bf90a1a14245a98b5716aa356c22a835d07761cc402b80590d1a06b467586a5035e084c096806c80d314ac6b78e1f01161c3c5fc83711c461bf4340868f0df619fc39187070a1a2d445aa8e3108d211c47038d690afe10141ff8005022e03741c68e251ac601a41cf8c5080d3122c51d84bf097a12dc47e8a47148206dc33284eb1c121d1c05b868b00d21aa40964e31811614341c74e1f886210ac2128c831ad635a40738e1e9c47145c286832f08561094711838e9c37087c0ee4d459bda1bea387c52d1aae1c3c70d8d451ad5386e1d18c509a8b145c7198cb71a0a385436386870e061c3c2968d570632351400b80110a5635bc28685091c62358470f8c51065e0e7c1b18e1b1ac538c6387852d1aae389e1cc8c509c3f1434285841d084a387a70ac21903b91c3e28b8d450a5a355c3878e150e061a1c3638cb703a638cc7134e298a1a14241ad4d459a8a38662968d5683b7074c0ed4e1183a638626a2ce110a5635bc2868e290d7e19fc3918d45006a31446418399074610c46b08d6b1c0e0e3a6a2ce290d8e1a1c3818e11196e00cc18c8e310a5635bc28b850d0a1200746a28c8308620cbc1b683631ac6356c1ad83af18a20e646b04d4581b21b1c34387030d7e19fc39183190a5635bc28b80e501ce35146b48581084a100c19784531c6d38a67148cb69c2332dc019831903a614ac6b785171c7200d46418e3b1c2138e665b803303a638c42958d6f0a2e143400e8e391c771c0c34386c71c4d38e618c8e110662320c21280e71ad138de286850906c638d61ae8d5a9c6338c4719c52d196e00cc6ab4e319c6232dc0268ceb03aa145c10581de9c63013c6ad85330d7e19fc01e86c70d0e1c0c383831b0a2e14b46ab8c5106c60d3419683a7073237cc6b04e2f846601ea716c153021938ae29985529c5300cc28b8e289c4f389c0ef4e2983ba389e10c8d049c4b0e9c1d78d5b0a66010c1a64e239ad611c46b44e138bba048c150470f8e1e022c6b0470f9c26145c38787030d0e1b1c712470f8e1e14ac6b7470f8632145c198841d084a35a43878e231ab51c3e00c850b002e106423483190a2e142403f801106b60e9c1c0870f0cfe1afc712ccb703c3074c0f04e2386c638862928d6c9c3f35a423884189c3b2fe405c8d049c37356c1d7835a9c3300ac0f04e178022002c03a4e1586320cb4709c02d18a1384628f803108620cc2707c42901b603f2706c52103c1382e2ee812308c538260db819109d61adc3c487429c0f11a42388d69063e15fc06d84049c0b03f4701c6c50d3f1d7c34f45f18bda17c432f4e018bd637fe355874d0ee537f60cb819504a619541514dfb85da044c2e4828f0bd61b743c4876a80fb183c242407b80fa002403d4df989be13f26f9c3251be537de29f822b1beb0a5402a81fe9be7022c1c640e181c603840d64df189ca15dc1e443c589ca0f126f7c7770e1d37b633f87069bcb1c1c3bb87568e530c846f246838d061ca26f5c53306991d6634087589bd314a46f347098d021c22366c7790d99379e19083369bcb14bc223833a8d971ddc365469b8e921d8434d4de3823a048400e4de1823e046c00e431385e20c4a6efc05903fd0c2617483089bbb01bc038801c9bb7355c20f8d689bb306540ce81789baf192c3248dd582de05c40d64dd386c60dc460841dd83a607726e8c64b0c86050c16f4dcf8f961ee412c878c984f309c6e6ca99109e0f7c5214c2790a22ef653683dd109121461ec83db079a21425d8c05100aa06b2010cbb1177a00840128c26977b2ec45de802b175d2ec60118029005e2ec26e5c1c3060d) (q (ReplayFast.packedGroup 6 0x3b360a281788e371ce438d4ecb89de3b267348132988f311c620839718853b1e2ea865e9d8b0de42b883aa9d87185416f858f8b1e197a760c7590d813afe32382529d7b1bd434784ee9d773aec1d1839b1a293aee68e83991a593ae633e86bf03c13ade173866706111c2e38583749d6b06cc7598e8b85ca3a2a061c09d04b2030a759c4a90cca0d2a758c1391d5f182416b4ead8a5e0cea755c6671d530c2431287498eaa1bc2386c70d0e913a9e39a84589d4b062416b4ea389de39a40984ea180ba078c11a4e9f8d921c1274ec4b909f13a6e305837908dd3a6603880d09d2f0c1c6fecdfd02613a566f082a29d2702841d64e91879613d2747c61709113a3624484870812134a745c60902721d0c37382d68f0b189435ac6b50f093a260538e449d0f01340fe4bc7978e0d2a398c73102d13a1629683329d0704540984e81839237e273fc3cb09f939f60a284869cf715241ae4e79833e033a73bc14f0c2e121a73ac0f902cd39ce32a84649cc31a7437a4e3d898e37ea719c7070695387e30784869c2b073427c4e0d839a37e26fec6ab0de937ee0e484f89bd714a41994dcb8d061c02663c399198d2f1e31287cd8eaa1d123d0c11502591e563a887428f23071c18a478b8092012c0d647898a3e39823c3c52512d91dfe652851f195d1df63328779895239c23bbc52b1c3d17f601285fc89d719a4275470f85d21c3a3b8c2b31bf51da626f8bc68ec71e443d047618f2a1f323afc2e91c651d360e98e3c8daf0c9436b4741833237f239dc31b1bd51be60178e0c89db14840f041df83a6077a1c2c51d1c2907660e981d886170ba4185424b85de092a1a7c31d07090d2e26b84ec851f0c6c1a5426586360d3a0f3c2ed051d07560ea81e684930bbc12441d783ae0992196c2e91b950c1e1748306860b0ba4182430385d20c0a18cc31906590cc618c833088070c7c201434d86360d321a8c31b06a10ffe18f83fe880f0c7c2034401863e1002237c4d908dd0eae26e83aa8d731be435c46f78df21bda371c6f90dc506463a681908d671d3435946ed8e9a1cea34ec74d0d391aae3a686aa800f1bb400346c98dda1b2234cc6ed0d311b6e37686da8d0b1d0434246978e821a5a395c7410e551c363b0870c8e6b1dc439a470b8ee21c2a3aac77f0ef91ce63bf87388e5f1dfc39747178efe1c5a374c77f0dd11d463c487508d131e2434447198f121c62373c7890dcd1b763c486dc8ea71d7c3b146e58ebe1b92390c7690e411c463b487108dab1da436a46958ed21a52369c7790da51af63bb86bc8cfb1ddc33e47238eee1c8a320c78b0c811d463c386408a0f1d4c28346bd8ea2141a35dc7550a0d064635d81908d731af40c846b78d720642344c6b70321001e34480068d0b1a14003467d8cfa001a221c03908860cea16ac2eb05a90b5e17582d688db1364236445789b6115a22cc4db08b10eb626e83ac87030c741c04383863a0e0a202c31f080939c626b84ea89d3135c2744d69838635a219cc321067101f6270807c86230bc41884e4d85e6393272cc3271cb139be336868c8d1707243454e29809e38a219bc321066d102e270840a879313941e4448189c2120219ac32106690cee190833a86670c84199438b864a0e2a1c4c32507110f0e27283c2878313941e043c789ca0f1a14fc2f5053d0a8e17a82a2854b0bd41524413864e104a20dc32708351056193841486bb0c8c1ae446789c6119a232c4e308c9118e2718462853b0bd414e42a185ea0a821afc32306bd0d6e191835a86af0c8c1ab435986460d621c6c32507190e3e192838e88330c9c20c445f89c6117a230c4e308c10c3e178830e861b0bc418644f989be13e2244c4e109111216270848489071384241448789c2121a27bc4df09ed13d626f84f489f7137c27d4e5d86463972729c3271ca539b60e38e349c17138c7054e1385ea384a394c0390e5139ae0968e698e8e1aa63b886a89ccf00c419747378e9a1cda36fc7710dbd399602881ac9cc7050c0b94e618b3e0cbc38187649cbf071c1894e5d80b215241af40ab815a02ac00e432f86320cba72dc511002a07f26b4c4d70cda13aa5e3c4c309f12efe63f8d0f02b6311a5dcc66d094603e43d78d6913a92ebe5d78429084a321a5d7cc8d086236723adcbaf0eb621fc15589428eb70ad43ad4bb38c1e13043194baf913227341578960882f0c9c20b49d5836a0b844a6c13902cd250605181ac8ac314942b046b58df21ad2446c1c3129913be26b84ee867300dc19c48798e8e1dbe3b8876e8f5f135c0db84a309d51e563ca87af10fa0ab443c47af85720acc4a0479585760ac415b888c8f231e543c882b90f5d1e5615d82b70f29225644a89d502be05845d749d5978e056c5dc496d8a7e157244acbbf17660574600488792da237c170895c882f165420b47cd912a221a3dbc14102e5105e07884168f431edc3e682b50f41253626b866d09d61c1c18448a1864a145216fc2f305bd225644a82b50556253244ac96d055e2752443c895110e0aa44504e5981ce1062039c00f002a01ca72bccd9083e3322120c2770482007272ac04d03fd394e27084e30825151e2a385430cbd098e0eb82629ca3109c6044e4f864e039c20b4e4d8c220b7a188c6730621392e19384168eb7223c15488988d231d6c3a086909bab196432b8dd49c93) (ReplayFast.packedGroup 6 0x1b6639586d881bb03747f04fdb87e2122c7ed4fe1806e00e45e240dd81ba3f4a7efc15b1c1d037606e8fd89fbb183c2404fdb890211ac1cd8a7e9fab11ac53f40dd803e074c7ea80dd006e057460f40dd83a6007c37c8521085215fc06d80dc9c0b056c70281e09fb300dc5ea40dd8d7e1b1c36287230d421d4c2028e0f01ba16827ebc1d30df13f56707869f0d8a1be27e9c03718453f46265814509a53ea610f8fa8869b14cc1b5804306993f3e14881fe9e6b177479a4fcd8a120ebc1ad801107193f2601580251769140628081e09f7b08140ee46cd8d9a1b027d7c4711cb13b760da8edc96032c04198477581be1dd27cfc5231ec700cc0f047758b06101236dc66b0bd20c2c37b877483af075c36d86ba9c3319ac1854ba381ae098a574c599050d036606c8ae8973714942ad4b738bce167a5afc23300ed0e0e23583828d23143c100406b80d61a442a94b3585e60bdc1214b3383ba3a7c18c4555966a155417a82f70a7e08040088b1f85e6090a574c0db05e60bd47c982770b162e6a3aec027065e386403545559f5e15543ae851d0a362c7a3aecb730a462cca2aacba31656192c32c875d0aaa17e4572c52b15c716d42b54555966a17847cf82f505ee3ef416581fb0a622b8c2aa821f15e11556019855495c72cd47de8faf1f3e2d7c572821f06d62b8a2aac1dd1ec61b04574875906e21552760c01104852de61438fc705051d7659a8faf0eba2dac7cf8b7896031c1436481e095c72cd47cf8faf16be14cc760475d966a2cac5718b010eba3de636481da95c70bd41788203043a087c7bc82cf15c52c065808fc89f9714ac2b54fc99f5e2daa580cb3516563e7c01981dd0d8e1c0c18c8e2b16013f1e17982f51f8b039413b4fc39bfe04b27e0c2a913c13efe29586310b893eee2e0856a9ec700cc7dd81dc80db010c0364b77805e049c10d8f6296033edc580839916ed3ef61148f789f771b043ac8f8a9f733b5c0ee4ec19d82076a5bcc36316f13ede17982f71f6b022c1214faf8a5a3eba760cec10aa53ece45c8fab9f5627727d8c00d06753ebe17982f71bce3eb600582429f570aac1598a229f5300940ef4fa7874e02c41f54fa58d7e37b439d4fa38e561b1a7d0c3cf10a53e7e17a82f71f3b152402c82009f372d4c5d485e717453e6629483369f2f0ebc6f9428f8a660a3a7cac04f06b93e4e17982f51f2303c42ca82769f1f1a540494f8d946a0acc4e946958d2a1b0a132c36b0a66010c1324e03805e03ec70181dc9f170d8c29985549f13160c06f84029f0f192c32c85fa9f0b07842cf8f838ea61b127c0c0371bcd3dfe2c0859e9efb162472c4f7b8c9619642fb4f7985ea0bdc7bbc04d03f13dd617586090ea13dce36e86ee8b273a7c0ee458f8b26163a7b8c6090c493dbe11e801c9edb00bc0ec4169811a06cc0b44f6b84a607b428a4f6987ca191c6fc4f67833a12227b2c5c7022a11627b1c06d08d311a40ee4f61829e185c2424f5f8cde16cc2fd4f5d8cea17ea7adc0a3014a00727acc4c51eaf19d46fd4e619cc20c2a7aac1390c120b527a9c48d06f20f3c6d84f518b9604640f34f4f83962f8e1668be29e9b04542e384569e971b2435d4f4984c216641424f4783960c327a2c21b195932e61648be38cee0c523c2c2e50f092f3e5e78be31972085c6834be3844a087c6504bcf97c62fec10c8bce9e8713bc79c86e38dc61d3a7a0c2bf06193cfe6f0801d04d20a8279ec26d05bd3cee1e9891c82fb072c0be82c706193cc61598f309e730acc08985c903cd30ae0af816118553cde10e8d3e9e6b048c2334f33837a04c2798c1131e4905f60be8e31014e191c12981cb1d9e0c3415f8e551e5f14242b540eb81de03ac0d64eb192b626a475888dc924f1294253848d124d3cb601b80789e57102422f4f2987920f9a793c10902e5248625284a7093e2482792c6691d4706f47514f23897613ea790c0631da12236250888c9e3f15dc05783c69e0b046478246e98dd21bc2703ce0704953c7656b8a9d079e2ada2b2c4c70392391a2b1c5630a121592398c1b30d3a1acc39846d78aee02bc12986d703d607b41ae83c88d6302b40f9825282c7102423140b582720bac0d980b502c602cc05c81298d6e1aa409440b58d621ab43548689016a04a2784c5771e113c6e03181308cf319e427c4f1982623c5e35586e09e033c040b34f15806a01d2788c4a1037a3c42789c12308c93c4673887cd0c452f1e3328bc69e1f02ac1294f0d8c9a1212785c327064a120a784c0af04a53c1e0a181769e0b172c1464ea79d4e1c7238fc1150d731ae438f4f03833e0f1277bc2c5062a19143238ef69e031acc3754785827218243c281689dff1aa435b4efd8d6a188a77dc2eb0dce1a2416a810f04c20a8277cc19f090d3bde0f48253034a0a8a77ac4091c153bce34c87049de301740f1854d046d37f66fe830a9d870bcc7614eef806a1e2c00e4eed9b1232142188d749dd71f347384ee98d521bcc1854ec9836e03e476487ae9dcf13840a281ac9dcb051425d81789dc7053c16f4ee1839a19c46fc4273847e09ca5edcc1917a6082c5ed4edf81f2059276ec3091db705a476cc6b30de93b5e74f832e9dab065c6fc427384e6007271ec6711c79050609f81411bb93abe09c8eae9da704fc0a0801c9d5f0b947574ed1822604c2767c1cb1c69))) (q (q (ReplayFast.packedGroup 6 0x33741078c9a9efb013402582a49ee719a47b5c1bd09dd1c760898ea28e171c2c38e4f5597aa33241b28ccc9e8b3ce47b983068e1b1c342774e9783763a5a79dc05d02613bce0dd8ef29e4739ac2774f2183863bca789c1a501993c4605485789dff35a4383832c9de719b475e832c9dcb072c18a47959ce2182c3ca4ecb8c8e19542fb4ec59e7613ba04cc3b11be502562e485ea8007026400180949d7709e40b9472b809e1caa75bc14305bd3ace16f80e91bb93a6e1da83e69cf70a4c0d64e798326067c0664e6784f60b7a72ec1c502e5394e027835a9c3707140664e118a1614241488fcf002609da703ce411ed52dce0de8eca916714645b94031806222ca702c02b1c09055633181549b5319947884d9b83723c82428c53910a12b861ef8ae0888f148c2234d8f805607726c5c02d1cf503de28d80f6982700a47ef4c0f805a381a605c0a11d89301609e8e9a818706fc06144eb89ae13aa5c0c5231701300e0198fc8975b0b947aa4ba183923c8a5ccc1b51d6d2e2e0e48ee4970f06dc75947698ce21da2196c66d065910fe21f8f7c970300cc18c4b698326067c0694b658a4610b42234b45979e08541118bd8967311c41c74b318bba3c4a594c5390a76197a592c5291f010a362e4828c964705142424b17839213da580c5110a1a156a57dc05706b12bd657a836f06d2363257acc1106c2302253cc19d032a05d2428c5250a2921362a0835a9097014c0d643d590a2212c42683d514f1212e1ef83d310952bb657683df07b2213a576c86307b62a62570c3dd1485089e11082271e8929de53b8a7f94fe02ec05f8c4494ff2edc05e8bea94ef34bc60b80b918cd2636570898d14fe0dac53b498d95c22634602836718152b865768a7f15c229da576c98d18052b8653f83731b152a5616182cb03f529de53b8d9a94ff0dbc1b883651b5129de1b983691b1d26364c68c1906c6303a4c6c36d06c2304a3c0c55504120814570470f89ca02a40d646fd837604b2376c3230a92339235cc1b5037e06ec3fe46798946323a2fec08b09820e3a2f2c64f0789154e336870e89c3073c33c4455811211e41c7444780662c0218dc66f0bed077e0db816681ef0d8c73340218336068c270854d00423aec5858b9903be03cc22381751742057407b86ed170d03de235839b122500862a686b916de008459185fd0a3600c419786fd0eb217942a98b2f04322d12036c3e717210086010806d16de10c45d6406d80da1074594406d8042109c5b740218a5a107419c841d1646138c270878100423ec420a402180422bb4214844715f5008607980210dda2cbc021836b0636147410f80f700da11543608e1a81ef087c28e81d301ee077435f867d170e02045854781883a26343c08ba1085e2eb24c6cba108462e62459c4271cf51e864d083d313191e0e7c181dc8ebb00cc7dc474d883e0e5c7ea46b983be2c2a2fec36316dd179629a85331645132e02085fc83bf1bb40ef8b17165e00ac5d3851d09961c143648b1a8997110c35c84cb0bc90e1601583848d7310e43c14657838619b4324c30b0e0e35a22f2cb6f170e2eb45cc84251cf5168e7798318888f11043a641df962e111c5d081df170e168c73c86490cae17dc1cd84e1173211ac54a45a39742111c0ef8b87073639e45d384e309c2168c5d685e5173211ac35c875d11662a1c3d084ee916713842728a7707a628fa3d0c4e10eba0a9c3a386a90f4222ca3aec1bd11651ae626f84e11521168e5d685e716ad0fa635c83aa87533bfc09541df96de195c22386490bee2e845d3851b005a29fc70386fb0e0a37b43648bad0b46179c5ab83a9165e082c0ef43a9974e2c8c59c8b87158a2bd41a683a917220fa41128b4487d3010c1b1851b09be13941f480b10eb92c8e27184e5167239745be4ac5806a08a4560c04d00f129fe2158bac8b472eb4016851b09be13842158e070e021d4c53f844915822b1424785a294ff10ac28d84e309c2039c20d857b0b3d194601c8334888f111c58b8729174229fc3288b23164a2ca63c08b98964b107c7ed4b2387361e0432884df0336068c2708b6908d63f6c54884a302f2244a53fc78117022e2c5b283a3083e137c0cd81a309c229fc540849102f2243a223c447162d2c6e28e8e10888f10fc223841d174e394c5918b3116522c9428d802d1c0e11ac37d87230eea09f458d4e53974e10742238b6f005614747298e071741394e28e8e528e9b137c0cd81a309c21ca43a64f63819a0fa279dc8790bd53aee21d878088d311a40364ea989c6139434244cb8c62137c27084450995110e29684429cf70e641984e79887a1e0a729ce9f1ec5383e3b785ea8b2700cc2c983309c0f0e8c1984c4785420a8c13581f10a291a36336868d014215c47034aef8e92188a3c1c4e309c21be23c0c5891ca51d360b984cc8df3039c20a46ed89c213941c44685809e0d62237c6670c0e3aa222ccebb188d0c7e25285e910f239c20acc0591cf5055626b84a10b3a13ac43c85e881bb3cec4844045832639e200fcfd9003e3f8c7e9852101ba10747f08e0503a615fc01b831f0df21d3435f86c70d8a1c8c3508753080a100c70785a10b3e136408a815902aa057433186070b8e18943c087830e6a1bb422c846f01021a140228aef03213f8e01c803701b62f121c1c08107360e0a395c53d06b5) (ReplayFast.packedGroup 6 0x3f9a759c23f1d6543d60e680a907ca034a879c2a104520a92878c087048543be1ec8a9f144240ac48b50eda1a63f945188a2107b23a8a386d0a50af2150c11943758e1a0dd2875c1bd1fe943a6019802f190d439e0768ddca1cb19ac18350d78646435a871c631099a10e414250e181ce0432854c5c10c6540563238e3101a240541f290a8a1bf31546be83991ae9405606890a7079639e48548239046a02a41da81e31c3640542b4864f2162004400a824320de41c280ac2a705824052476c2e311d9437650b89f721b70b8484650158ad6436429690151ba629b4484902b14e910362068488a1b3274c4f488e92056279286bc3252146435605483c2a1a719a43358a309c1f19ac707440d890e103426944bd814a016a208c4110b2d009601284bca0673e344658893055a227a7c6d0331f19434602a909aa19f2a7c25489169b4f369c867837306ce3042867cc2106d236b26d3cc171b4e0dac6dd50cd942e29cc15c88aaa197129c2468924a193242453a8a17205629b24f1c5c70b92278a863c1c3036e06f443650c59b3e307c1b28daaa187361c6ba837117fd3fee38783e695eb2bd47fd8c16a183305c6cb83711b7542fe0938c88a17b149c83950bb8a5241ca85cce1507cd42de51881bd113d42d62a083569e27065478950b38a1215e2858c23504720b0484d50af946e23dc17289ec823323144498119117d275e0da81bb10e523d608a811313ad03560ca80d4913b22740d888f4a12b162c84a50a98af2429485450ad9b5e365c6db874d1b7142ae29c90a98a8608d2853c52520e5429632e864f0cb6191c59485788f9f0f4c1e787ce8fab1f843f383cd0fa9428e2888578a1371974327865b0c8e426a850c0a907cd014e029835aa13f15444b5509d8b12120284dc547040142661338e4d212f067415050959dee113a849c371176d424600b810ca1130acc844508f8cc61294738508d8572129c77f4ef1832a3bc2845c2b903ad1cde39b86f4a113198c0d880f9210f16747e1508589861382841c2bf0d01420679889d29d6f09bc75b4879856621e283fc2c90d0141b629c855e83bf128c07c81b900c60f7c274906d0e8a061c0ef4fed8dee0b841964689842e2f72146c50f0af1075e07c81bb05ce12bc3af86f30dea1aa43598fec826f172408982ef0cc606c436e86890ea23ce4146813703ad3f0e08985c91f8541f60ca84629dc709bc771411f85420a7c08f81fc81ab069406a4ef1834a034a43cc1bd209a21e43348ef0a0f70b2c83cc5b50bf541de0a1907584ce0b7a7f6cfed0259157629c855ca0e714e42ad447d804a11f47d442c5858a3b92838c5730a2941be13782dea0db128c07c84e91cd204aa5f1c65d0cb6038408641cf839e2f8a835c1431c9941a616081e904d60a7a090c46308be04841ad5067864e0c8c22f4ef7864e165428a4741858a3bdc0f487409de33d0c7988ef101294196163830ea0c709ac1505047837a413482387469f0735b410c8cb699f33e0c10c820519f141862e385ea968b2d141108bcea0bf0b8c304859d0c454096232902508bd417638c8c0a980b36ec6cb83631b4d1c6e602871b18151ad6244819d08cd0eb60de81131cd5077e35781de823304641d641678d6a059a82dc1151d2d22be45783cf117d22be45183d3115d41660f18232a0af14ac2fb4eeb9dd63dc2779c3d31305172e15c8ef2875b0cfc2e583ac97c308641028be0a0ab199475141e585ce3f920ebc60503ca075a829c5e71b75414616080689b53085c66e4c9d844a083410b8c9c82ab06f40aa859d0c7636a20b5c0f902d513062608e7c8edb1db42f44fc39f8617a2827c6091df5413633484ee9cd739ac274504b84ce384a824c1230549411e08986a90ede04c41128094a08b018479850439d423cc2820c113022a252281fc1e9046540f633489a6a077013c1e150398d561dcc04a503784ce0a12753c19309090eb675383aca06b0fcc22b503385720aac4f35031872e3162817c1c50e1d40b61308e4c816f02dc098502b89520b9c77f502989861142813c2ad0129409608e8418a04707a4810c2c10465407e1338e4ca03b099c80e8e4c98333064112821917a540760ce82a4a037044c1465019890e12040a48e4a9833335c10b8c18a02f129c54e4e338cda38cc1965015946a227c51890138cd23d0a3b6c7550ed93d0e0de8f42a023044c096500f8972121a806c0f3201709841424dd39c7e374a804c2c71dc9401e1e98f20a00b0384092500387ca3832800c5c9056617aa7ffc66d1d453da60e68f689ffb03b40d64ffb9b4e0d946cb4ff98a6e0d427fbc0251f520dac021847c9feb19a47f9c1311bfe17a27f8c12305453fbe0098074966700cc5994fc9836a0b9c3af417f819a3f24068416d8056000c34a81dc82d705ac0bf816c83030f2c6fc413389161382097c133030204ba7f6c18702cd3fae5ec80590aee2132788ce371e213fa650b89d9055622aa7f3c1471bb93f963358e969fc70aec44f4fe1910a25ac155894a9fbf1d840344f119e22034a7edc4b709c13f6601b807497b301640fe4bcb9796083c5ec47a18f4225f27eacbd5041a326a700c5c91c02366a7a2c66b03763d127e9c1150226278a7e7c5c902a9374e6108dd318113f260e683e69c1f0c1c70786f29f73191c32a85fe9f63002c00880789f07)) (q (ReplayFast.packedGroup 6 0x1b748268f33025a406c05f80f304c21e74449c5ad05091f3e3e7883484df193c32385ad0c661954771826f21c6165a0c7c66b031d203e17182e7101d1dc60898771012a078c3b9889304692ade7a28ea11fc9280e5018a2a9467193c32384c32151289e160902103e214544ebc26b13ad281e0dd81b11021281651b82591391280e12c89c093ff358c8298dbc93cf3d4445349d785020a0c2d7810c938715a428a4795847208cc026909a863f122c3ca8860858b06f433484d710ce213c84784a5063e1d0c1628efe8f9f1f3c4e949258cd2410c7a148c79ffa0072462c65d0cb643447328200917f03c420c48bd8c9e1954457c267212e0b7a449c6ab1e751c367c683e90e1a09643358e01135921ae0238ff890630ae415988308fab065c1e147d18cd6210a3cec79d10851f3e12c89ac8e1b28dc38689d28f3b219c81588128f370f74397c9bd04b22882386cd9b0cc640e2368c13b13851ade4318a3104b2271235ac865146a09644e3461b913e202412c888a8c17039c224457d97fe02e462a4567982e42fc6b144c190920fa64dc8259142d0eae07f8172866b1f543e787d107b21f7a17ec64f0caa1ad2177c69701250bae45788a9117a0f3445a42d390da0ab443542c58c3a1d420c7c663146504be6ad8d6d06c6355a094cd631aae0d846ad4119a14e04642b390150252191c0978e5f119643d4464866909ae02a472283b1079604640e2865d0c9e15b4445879f113e0bbc0a081c30e1e13bc08781230e8e1d0c46287350b8e115c759875107e2225c244860b118d046609781c50252405403782c5109a428c85983e90282063c14686471cbe232c327856d0caa232426b86691156222c44988bf113e0bbc2e480a107a6070c803811909de1d1c3a181790ede1c643a885e9075618741bb88cd0982132481242c5a02a04a4323812f1cbe232c87a88c90cd2135c0548e4507960714037909b214e01c4327856d04660a9c75d90f1112e3c9c0bc81731156224c44f88b705d60cd4460848b04f23c842e482fd09d60cac3a18d4905a61d42097d0a7025e0b147b485678af2150c81044338c623852162c12f202a43d42bc90a3051a01bc42681cd00e2193c3238655058a091c3008df31d66403c12180171c2a04942619024858b43d40ab412f82524054853807100de191c32a812f058a232446590c70cd221cc455879f113e10cc15382fb1e7e08fc11988971dd623342b4870d0cba195483890630b5a065487f4433913e21cc81588cd116e0f6479082e10582426444b412f8252405405882030ada04bc2bc853107d221cc46588ab0f3a222c3cd8893119222fc17785c909ae19a40db80a107a63b14277854f0e8e1d0c3b787190ea217a41d5857d0ace1af4368825f20563c8446682e1112e0f9c0f243e9854e1c32097d01500de426c09490a710e62324119864720120a9c455879f113e40ac466856920e222dc1ec8f2105c2225c0a5826f1c9904a680a812f039a04a487a90a3216605040c7c56b098e05e2094c12f21ea04a4160870c825304bc80a806f21ea429c84d8233054e04a4037807121ea15e485990a30c8e40240e6805d0c9e15b412386011d66043c7788fb5079615ac35b900f07d206c40c781311fca1a944db8a2720ba28ba1f4c92511c623dc477891d09b204f41bc82ef13ae02841f4418f836204c43528719031e0b844db8a27181628ba0c7c9af1406302c4ff4129a166428c02e864f0c8e24ac4e389e7156e06c4177811309ba02840c7812901f22b1c2198e14831f04d409c818f140d10ce261856a848f01c4037864f128218040c7d0fb05bd055e859856a825f055c0e290a70cba193c097907705822504121870d0466440c6ec412f82ae191c72f81c5202a429c037805d0c9e195484d8f8d04663aec4a090f10486043c7788dd91e4e05cc00b83cb07ce0ed424580f3024a3f9c097845f1e4a1a9c1f88a6d15862a64397832b0865055e323900915b64054853807100de017432a81570e1a08cc2b9909b031e15a484c8243003243e428a418fa1a619540c782b911ee1f2c51b8a31216e3cfc11f89ed215e3baa0c7d0d30caa432412387f7146224a456c8f3f13ae0b9c3af823f1fca1bbc502818d030e063c82742478caa4414150826720c6090c00c90710a5643bc14380f316e5055e56d901500ba15b415382c102ae091c53687f7146224a44f289d7022604c487686a505c21b74502901b029640b2123c56d202a017456d82a70582055c86982470c361adc1ec90dd12111ade510891713fa276c17090fc8c3706f48268f310e9e23a44e98fed1395091e02e910503ca0f2c1f383b51d4639cc7e941e5a1ae2da487d8e4c82af434c86c811302ae28c449481e515b1055e08985c905da135c0de8f331fea1a9435486dd0ea21d1c79c8e710c3628dc49689c91fca091c0ab86b695b7191c804901514e624ac56b807100de017451a91070cda06f43fc90a70caa1c34119909b1e7e08fc5038bb905c22b1c7758adb0ad2170487b90709dd712a4775510795ae28d433682a7153a0b041ec871d13cd44160878ef107963a8a881d0ff220318c47e54ebb82863aec16f50ff8506021c14c870ea1fb044c7f250fb847e09b46ee50f98b5a43de13582829ffb197432d80e91ff93f9e56b8fff1469250632e865b048643c44a0414b8296) (ReplayFast.packedGroup 6 0x24a23a6d0c711391806075841485a70ae416944c78caa150409090b4886706ec0da886e83cb272c155889682371704224403d807a046c2bb8e3d0ad9046e01e86470caa093c11e81e505824084151811b046241e42634335988a346c6958ca9073209c62918b3283cb00f411d8575047a15dc053817f00e201bc1388513003609dc19385691f0237cc327843307ce0cd45b4848903ca365c6d78c6719aa10741cc84468867191c0e68a3317c610cc14244cd855a0ae444842478b6a0a1a0f2c4cd2159046669e8d1b1a561d3469b40bf86ce0db4689403d8c8e195483d8247017e15a40e2815303ca080c058864f023200f40378f812136429c1198ebb04863ed43db827f1a7e350468d8ca91a56311428c839902d9091e323865520f615a40f283cb0c8e402408c803d00ba091c05f8601107502fe05f87730032090a300c625214e1e5415388c90cda11f675e8e6e848f07942b4803d019601c4037864f0caa0f94519828d214615e44268df30ee6091c3008eb3201e090c00b9025024900f608c8203016242ac2bc83b5214e42c4004803d1bce2fac71f847c8c93341469f85e71a8107963248e45014603440f282428c93191c32a907b0c911f26072810c8c93435c3b98e990ad219243239009214e379c429805d10e220ea324ce990ad2046486b86472012429c6f3885300ba21c432487730f29192631290a704060a9c16088c90c4a0a9c73787c90c9234fc68d8ca91a5e146c1b6839d1665232656b89e51192434c0898dfc90e3073477881e51281214e08c8203016242c411a803d00b226345f5847d995211f469f46498cd6192241dca351462227c41c90808cf303e433c48399442285c1ec8a30906318cc13f817a8c77191c32a85b50bf10b5e31d82d690230b04623480f82a206b23e8cd890bce361a3e4c7c915ae405c49547c98dea1a3c6b48ad68f8f2b0c2568a988f371b7c3a8c8eb1e0a248a312d0c7037606d443841678c1204e40b386248e2f23ac15588748c433ff413b461d84ee0a122f1c5750b5a270a2b6c3e71d1109c63278655003a270c2d68271050a039c2cb45658e2e1d122a7ce8b170d131e5808ddc881b058c267432d8292103218fc31f05c60b9c478431f925e0b84505426f8732357a0aac3b10711038e02381d4817f0b0445e40958232191c0718e5f0d6a186c0aa80bf098e06e43238e5f0f3641343a3876f0cd2191c72f8dcf0ee61f3c15989250a9a025205fc0e3017e072408c86471cbe373c2a7826f048600442b585251c2e42c205fc64701c6397c0aa81190d6a186c35b8a050372193c2b680bf21e23ed418f82b913da0cb4245848f090e28ba196c6090cd2135c73887430e8a3dd43aa85e30c410c7e08c864701c6397c35a861b02aa06e435b8a05017e43c47da831f0f9e41442b5431f8cd2193c2b68fcf063e39c4245848f02f6121c0848abe863f1724176866909ae1d1c3a1874f0ede1d447ba86f70bd227b430e832c817f038c08c86471cbe186c35a81550372373c32781431d6e41dc16f88510f9e40cc1308113124a406c05f8f1882ab046432380e31cbe186c6e786b502aa15a43b987cf063e131e35b81c90aca131c87881788ee71974327865b0c8e0b0487c89c310a2151c810431f837a135c3e88dcf0c9e191c2b682ed0b92213c3b985ad1d6e2ecc319831f10751dce42890711f4224920aac0e30232191c72f861b1b9e1ad443381550d6e07242a787cf04de210c41d81bb05c61e722a7c1c90cba193c32d82c120ee090c8788083035a15ac7e5852505060a64810426f8c9e3aec75b88510f2905563238e5f10ce193c1379077108620ec15c82e302aa3bfc42b848b07d304240bd42c58a1615aa137c56d0f9e20c417685c9058a210a071c64720ca038c08c8dcf0a9e046430d826f01c6046435a82c1117a28141f490af11ee1dcc4f64779895e39d23b9ceaf0dd61acc3b984b114411dce09c816914411c36331877887d30b0445e81b90572096447189af05ce0fa2368c6e71d5d09be08c8dcf01c609bc2a7c2c1117a15a4121800b002e289c4eb885084df046430d80e310ce046450386b5058222f41378843102620ec15c83e98ebe1ba4757426f901e20441728838826f065427c4135898618ca071c26f023238e435a861b0f9e038c0dc81130566193c09b8a3307d2096447b8a211456023425680f9025a1a9435386dd0d5e406c76f8261026a04e416f89ec87d306e408982b30c9e191c4db88e3137a2704335808d095a03e437e8fc30d4e166435786331dbe12e4368413784de046471c86b50c361f3c07181b9140a214c12c88f704b21f1c3e4809d140a198c2e482b30c9e15b41f4870d1b36153c35286ab0dba1b9c3b9901b1d5e17a4130858113da04dc16f84d9029e28ba429c9b711c60b9c3ce40e38232204c1378e391086186c50386b50fa21f3c08982b30c9e1e7417382e110ce20ec519885701f21bf47e186a50d56166436e877320363ce4813826103c61534071479d8b920acc707854d0f39038e14282df046a00d4071810c8f3b044c1598ab684df191c8328adb0f2a0a9c08c86b50d6e186c3e789250f361adc6e788430f3a204c2b4884f211a0f3c1708853107609bc8384adb8232191c2a685390a4a419435a8dcf0d6e186c86386690a2a1f3c1598113012a1dcc3b5868f0d56)))) (q (q (ReplayFast.packedGroup 6 0xc22732c6550545397e1188e5b8a7e156a71fc50f0ab531fe28780528f731ee468e8d43086231fa710c2870502162c13b4e0f832e067c72e83ab020a3d6a5d3c6430c9a17da23ec1c308f900860108ba69c0719d46fc4e018a46109c06d8e029bfb14f42af48cf85c6233a6eccfd11cba134a63bc15d02c231da6b3c52d0ad529ee1918a7a9a27254446982e112c133de0458fb51e7a00725f1c8d112de0b944a7492d85c624b24bbc24f12ed2f663328a3695b32b5456c849d125128c651889a0979710c45e1418f8cd2063a503c1b9140d28ce307900e917b19cc832463b8bae418a2b8c5d720d10f4e159901a82a315c474941298bba3fc2050c54917b100f601e80a102a22f2c32381290192032c1e98e151c7a28cc5f18ce087a70f9c74d85770ad23e047d889410c76090c45e87611a0a04bc61a4129807a02840a88bcb128218ec2b48f810c8e383432a8cf707a601e4026804f1a261d840948cf912f90f4e2b48f811282003c01a82870b5a178c8388c35197a0f4a693c5431fd533de32a8d050ec2344c0268079006e33da689cef1054533de2a18feb0e9a25f479b8ca899eb0ed44264ce18c620a1a66bc2b5056e230a5c3cced040e332253dc5410a29288e5c38cd714f6288a66bc2b70576226a618cd9f18da0e646d94a7b856a22e244bc00d002601e2418c39d0726345232dcd1b1a5e0d8469244c78a7214a42af429385262352219ca2113fa0b8448b429392a60b844b14151807a02840a8857712ee3b3c32a8941112e3ec4167901d048505462b480a11f023b3c01e8941054e32f40a88e3d07ce20c4744848b07ce0f4c61a84331a5d05460508cbd0ad23e047678655007a250444b864705260f4c0e68a331c1a385406486310972197432d82cf17c60a140a88e7a87a70f9c60283cd98620f341e98a7a82a30a1404382d901da0542149cecf0caa00f44a088970142197432d86471f620b3c26381cd1466383470a80c90c6212e45f1828504d20a4a263c03d01423b3c2634c0b9b2e1ede1d18c66898f0a9c32a8941112e15a44be82cf197a3e042638cf9158a0a44026889300f2150c60544c787ce131c68d8d2f19521edc536839d0946111a65ec04f1099327666a8cf5041636ea64ccc671b5e0e646cb4c81995234fc1058ce6986f3ffc4b54c3592fa26e412a8a1698630f3454c4c0d84aa26f25f1c03517c5302e00789c2879b0f641e68ab297b714b47c04a278a820ee47294977809a289a4b9c19d090925a61cb8c608f6f1edc4844959986e0e4461a494797b630c238fc71f1a211ee63dc8c81085631e23dcc42f085a34823b1c25513811c7e651820b19c1131e05f88eb086720e432b8a6c851b0ab44a340a18ec61ee432381cd0ee60a34859803d20da0284851865d0c9e196c4e18547179102863b181cd0ee61ee414690b314663b3c01e86470caa383470a8e3d20da0ccc1e584b9098e40946e9897112c224d443f897311a625e44bb82e90866028426e8c0b02761c7a3dcc1cd07ca38823b9c0a701991d8e606803d12821dcc06883e7168a195444b8ecf007a1ee43b18d048f7315a401e89590aee19545138c4720e2015483147738caa00f44a088971d9e0b3c3b980d11cf23c4c1f3901f0aee15cc3dc89c304d60a947608a268ee700f47678941054e193c32387730b8218cc24580d107963a6c4b488ea8ee700f476786551282225c16782a70ad230343278647066603441e58e9b07ce374c5988577076223ac24586330b5a1dcc72d9070988f150c0fd4bd78d9207846544a31946209544e247738c9e20c480c8bd70ee61e56865879497af336c5eb821f1b892f265e48958984b25844bf82b910fd30760688e791e263fea606c03d1d9e30344a0863b0f6a15a405880d11d360f9c83890f90ec235b465b8bf91fee356a606c03d128215a4767865501a239e41f38e9b112e15dc167901f0486002c4be8de71ba5301e492896a97ef22044b182ab12892fbe6b18bf906e635b2418c64f0c8e20c22bcc541076a15e25f0c1bd1cd52f7e2a88ac6899714842654bdb99760e6465e4bd797be2f5c1058c249797072c1884bc9993a2f845e54bc39f3e148c0198ed6978307cc1674a2f945e0b3a5c3c88113120ae44b14b338ec2341256dcf9f1d3e2e0255bc2870f920a0a527c287145f0a441424a278a8607f23c4c0270f111dfe3bf85210a463482505ca0b17822f0c2128bc89417282c21884271839282e6068429180d279668d8d41086231f24ebcbef043a2f322d0c57f0b41272e5f58ce704130824654498d9a4a346c1b28bea92d334945f5836b1a7d0f3e4b88973079e25ea4accbeb1a7e084c67349418a7224be292855e924b256c17088dc8f731ed43e582550f71203e4078be91a660dc468b480f901e0db41b98be6901f2fbc1b78d1e8527099c149880e92472fac654821f1a7d24765fc8cb7041233aa478c96911b60b844ac48eb942e154c536485390a62f6a464cd5517ee0dc46b348bf879e293a44ec3d9130d225e2da831a90e3154454e485390a6084c10f8c9890a7335c1048cf69077191c32a9078898f21342638013083116562ca88be8f8f0cd43a6cd251a360d8c69f40bf8e9a02fc68f83611a4d1d3668b8d2306c634ca312c6250e991ede48b83cd12391c5e1598fc285a70b4c38b47959506128c48b47738f8e) (q (ReplayFast.packedGroup 6 0xc661dd8318914f161c2c48b2286330c6452a43c1829e185c16f43bb8632107408e83bb151a0f2c5d0811d0b3218f40c581850c72136c27e84f509720f045098903114e299442cc2e715a50f0680b900f0e790eee18c84d909b60f2c52f8e0d10b20c6426c84db150d0c6626b84d90776060453383bb0632060426c84d71e05060618c819703010efe5738af916e90eee18c81a909aa04741df8b570796119c1dd83c1064a0e0480a4b6190aa047223dcb9f07422c221ddc64d08b60eea233c1a9034a13541e5865f08ce0c8c1a983810c25119e233847b07810efe18c81a50caa0efc2324ae786da0dcc5734ad3895e3bf43bc4ad18a5e1452549c57306a60f1a430cb7f06da0d9c5b0431986322182546c52f06652156192833b8a56145218cc33b07020c622f2cb570b12215218cc3cb078e0d4c1e28325023a13542f28515063221562c281a708c5179619285890a290cee1c0811d07960cec2c4865520ce41c21c0c52b02390cee32a900708c60ee41aa43198c26402432f411d823a0f2c2f283cb1fe2047419d864510aa0e04338867506322eac26e8a8d154a3fb45d290170e560e1a546c3cb1fe2047419d86451d1e215625b8163032a13da1c0c3cb07020cec322906710ba047433a885490bb143c1a9901490ab156c549433b823a136c19d88550cea2b4242ac11d079617967f884f509720e042b5433b823a3fc41c08bab09ba136c1e5885510ba16742f284f51bf212e40cb8aad06760f122f2cbab10ba047426d867115a50cee19d85e490bb04747f884db07962a3425b84f7039a2a2c26d885d07b6298a42ec4db10b92a3626d8aba90ab178408e8ff11756136c1e5864709ea383425c84b7151a2154569c59d15a50cee20e833b0072372c5cf8471162a10a45cb4149829200722f2cb6d084a10ac5cb8471173d04761c084dd09ae047452685e5202e3e045bd836915e5048620781208bcb3d9c2f241218baa04827b3c3191ecd179626b84dd023a29341c0835b1ca6179208ec4d7023a29b280ad071078e06947ba8514823b04747f88a5508120e0480a8333202f2db41b08b7aa02b04747f88a55081e0c9c1c083530a29403e29e8f95070d047608e8a549ecf14f45d245e58012379c1c3cb6d06de2bca1aac19d034a1794244411d9fe20f2c803811d0caa193c1dc8f6708c5047618c8ba50796401c8078ff1034a0f141c3811d06aa0d4c19184d7003a29b41c083cb0abe3a64576500f8796401c1a983230702118c804c5d50a290eee0cf83bb0911401e230845f034a19541e34ffda0e62e92566c4db09b22b32543c3db150d3fee70185d120f93fe676c83069cc319c47304ff19fe23fe443086470cea0e0426e84d907962a4c2ad853d078e2ac2549c319174921867f883cb09b23834534886107b62a4a7fcc4dd09b22ac45348a9301520f6c4304ff59f0203427f8c4d709b22b52781c0a910be0f6c5484ef987820f0c3278ef889071204241864f1e053a3e1c08332951f053c7474a8d951a2a3c2ce8a7c9fdb29442ce8a5285fb0bf41e046138c2614527d7c5210842187c2d04b7f96fe0d845ba4fa381520f1a7a1c0390675295626d84d7159d215652a83db10a92e06044838e965b19541dc846695f30dbc57c4b118016424218cc31916110f8633a84f486330c641f083811f010f8618c8381066e2e0418c8bab16223d0c20e8af3173e2cb421a8fa907c22e5a7a1ce8506312c4624583a116223a126e5c42f16292c4622684d909b62c421f0cfa307fd0c665c08b6d06320e7c5844319863200cc0168afe86332eac28c84dd09ae0f8418c4b8187020db41b98b6d1f022bca1c0c52d07012cfe33884f49677004c0864b11947a102451f46fb89762c5a1c0cb6d07021bec1ce8b9e8df72e047a18b2c87032cb45d5838116110f8e7f683188703145c5c080331b96142c1cf831907c61bec38280bd1bde1b241c08b3b1fae2cfc7d78b108703137426c83809fdb1c143648f9e9fd710ac5cf4439887239627d7c4391f5d372e212832f1b960ffe26c84db0afe0ffa5c0c5250e7b2db41b68ba4851f137426d828e870302041c044b382ba12ca200c4d909b6036c20046ff870237bc39e40e781ce00721f1c4dd09ae2e0437f83e29e87137426b8f4284c7160c1314fe78ce60c3a7e9c41f088d3ef62918fbc9fa30ebc67c4e33838638ca7d0c5a50b6241c27c6c08b071d33e602c8cf897632ec41004f8598b6317c1b18c6e99f315241ad4c8199f232027bac5d908c93c062908f848b2304e47808eae8b1b16442c6865e9ed3175432f859108cd3d462968de69e8b10d47424f4397020f8637f83e09e7b14fc0ff4f3b836206cc40147219146211c03089708dff1c8437f4b578b0e161432f40ab81fe04140554b5396ae2d4c0d64f378b9e173428a418d8616063437986a91e093c960df82ab1dd2366a78dc67705921e42062c1bf0189398626184f4818b39840624f19822a171c335830b0de61aa439a876f0dfa3d3421485e89dcb19dc7724f0583723c6a771c5b3063539be15c8e6e9dbf02a47224ed78b4a0c6a762c45d00ae0d72760c5d108c93af65f58d3f06e2346a75bc93d104209644b54eb39406215a750c5450cbd3a7e594855a9d37397c2b14e938a7e08c2744c15904a615dc85a4e7b8cea13e273ac01d015601341294e6b837e) (ReplayFast.packedGroup 6 0x32541078cca90b308641028cee90ab215410c820519e52156669820f192d1fce1078c3a8f6f1fcc3db482984b609544144807832e094a3f9c25704aa210a3dbc82f04b626da3ccc271196d1e163cc878489ab0e743db40bd8a3602f426a479987220e6463347859b5e0e7c631475d8a461d7205bc115016e3d923c1c6750ba217fa3b2c0a704a5121e2ee9048886f10dc2434085810a0ecc1c547498a1e142c2ad447788ee0e2234fc035009a08b403c458b9f9a0ebc6f3800b0719121e2c48471083110fe30b907487ab12c43c2415f85563b4206cc21f1fed00a62aa81a7035206640d083d516923e4c5ca8029173a2d6c06c8b1304f209f45958b531752081c7d7852101cf3de43b340d996560f545a48f93172a00a45ce842316b6057c06d8555034e06a40cc81a1005e03f434f86a10d8a1d947d78ba904f62d4c1038f6c80532d6c0738ba907aa2d247c98b9501b22dac5838443162600a4609869f0d8a13b459540e787aa2d2406c8b6b05e60bd42c58277001a039a1eacb2b07aa00ac58343d585ee0bcc7da8b8316b6098406c8b6b0aaa2c1c1218b41001608140ec86c70d2e0f545ce844301ce0a121eac08102c20e6c04b40d981b22cac01985230aaa078c17982f716b610fc58381e10d8e1a5c7da82431706002c03f801116820e641ea8093162602c405c8af104fe192c5af443f81b218c45838b9d1656036432981a107463f4c5b28b95162610fc7db848681b32cac06c8ba9160e0a1401984ed0d8e1c0c29187491b163edc5c14749806613b4363869705e60bdc20e8fb504862e0c03f8399012e054c588464b8a4a15aa06ccf93172a03645d4857f084a00cc32586590e923f1c13c850f0bf63c045cd8f9a8e933e4c5ca80d91752109458385231626036c3a440d99f262e5458385230b3209f458980d9084e1d267028b5a804300845ab473d89c63b1a39cc58f04ed1cce2288b39089d039e2208eac818f00d407340c18182060c06346fb8aaa2b7c1068b18833b067416f46958cce04ec24e8edc859b19dc166830e8c7b19dc164830e8c73084410985ea8c6f18548374635839632e2316c5b5022d17962e985fe8b871e6400e45b783763ba2131c0df04c5169e2d38cc7199d169e1ca839f1989168e0dd8f188b0f155c2ac85148b0b40140d6426f84de312c6278391189909be1378d55072a354a137c39f04dd13f65108c0d130d13de2ca843f050513561b6839f09a9024601581e10d2a024226ac5a30005120e15b8fe288f7232c15a8a3488db14342b544678ba60a8222bced302e50f56014815b012d0efe0dd81bf100d0eee63b8c2902be30fa1c3c90f150a12a454043818a421e0c2d04209841a082217ec145039212ec0bb418b832a0c520c2c6370c6a0fcc22b846d0e721cca0c0c5b70b4e14520a4c2f70aea197a090c1c502f104767078e44808b011408e83cb024205240c083bd0a5e13dc27a81930cea0bf42c4843b0b890606090811d008a052425b8a8c829b110454641218302137426c83870242292a0a4c4dd03021364558412187020f2c02286fb070e060408e863d09ba062c0c2863909b60484287814911fe0f2c02283bd09fa060408e85990c7a13740c581850c7205342048a4914a6283c42c88a4829b060426e84db155504861e580450df60ef427e8181023a18f426e818b030a18e426d83bf0b0e16240908a251236053425b83ba829b2ab45518599029904860c08120877f0f2c26d8639030a062c26e863d023a06040228149064e14521dec671097213d20a6c859117505260a481c9032613f42cc814d05fa12dc2e28ffb1546289455688bb10b2246a17ec4850c8613d20a6c4b900f905266fc84f71c0618b425b85c481ab05340a4404589ae13740c08a4d070e0ef426b818109ba293417e84db15521364557811d0796102422083d51f0203540228f0d02c50e1e0c083870e7a1cac80b43bd951a047217ec11d0a4e14bc284818109ba135c52688611ca60efa0c0c18108ce0ef426b8a6c83030604322847b20ce0f2c17e87f288f7136c26b8acf077b04740c086711f950ee60e684f685fb06041de867505fa0474285850f0ab60ee423d8a8d0e7911ee26c8a68877b135c17e84d9030204742c484db1596299c54883db10be19141e58ef108c50bf617e847b077a0604321811d0b120bf4242819d0c8a136c26b846315110ef60c083cb0c8604742c482fd077712140c984f6877316bc08e43558e920c2218cc08d1db90bf60c0811d0c5a0b120c0c11d07960c640c083bb077a0bf42c485850772120c1aa84628907047428584d909aa135c55e8a670882169c2f2873d0a9a3ff21dcc11d05fa16241dd84d5079617941dc900685fb047417e846703020c6426b85c314b10bf61e583bb09061fcc193832506460bf23f9c85d0a29120e1de83bb03020c6408e84d909ae0f2c3f98abd086e401c1a98a6708ce14521dec18109b2135c1de8ad488cf04742978854877b0eec0c08319023a135c1e583bd09063be419385890812116c1a98a591426119c1e24a13823a29ec56888558a4e1cf21dec3bb023a135442a81a9077a2d5c23385d916c121561dd811d07962a4c42a858716c1215626a811d0776284c1e58a9310a9284e2c48485033a06845968b56877729540c0ce9103020eec25b8acc8777136c18c81811575))) (q (q (ReplayFast.packedGroup 6 0x2f52104c20919510fd61cc8c4484132fac1908323131a08241018d1b004e349402183271a6e148c3c68d0504622ddc63e846905123cd43e983f51a8210943ae43f58642346c29183271a6e1d740ee827d07ea0fdc35f8ba319f911a600a85110f76080400c82ab08d11e361908d1b0a462fac191898d0412080c6928043064e34dc15382cb05820b1c012875d0fba1eec3e58797084a109c33581bf1f85082600a850d0a221ec46548209043e086c6738d3f1a0a07fc161896c8d133f5410286888e83148c0ee45379a3609c465443d18cde41e21bcc08d1889038e29b80e286270c84193811b975e368c64984271b8501ce0f48230803300640be87ca80331f2c00c80730f3e1eb43c68f1b126a38e472182c70fee0f443da90450ff101ce00c87cb0f1a01cc49a8323064e1f0479a8741057e1eb43da87f11e361e4403081150ff21a0433082bb0fee0f4475140738f2600643c785c30f9500663e5878d00321fec49a87e9023638e403987f6823708ec3e240198f9600643398313032638e43c68935064a0c9c1f687e302360234630862909121fa41bc87f4862b064c18a45c3838e3d0200cc78d0f96170c00c4311838e0c422e1ce6d08d9006600c87ca87a30f5c3f44019926a0c84192801908da0e1471c83ed02361e940468c61206231a21c2c325064e3f7208dc3dd07a21f9a00cc9350fbe1e8c00c87e5047638e43e187e100e7182417283d7070900663d187a90f66006c00a80190642003c19380730b86018444a811b02191ea645e846c8f4b0c943d287a30f563d4c3d447a78f4e12bc25487ec8f4f1e9c25087aa9277099c14149358aee0c8c19280af079124ce2e89066926337046cf84251b8d22760a28f0a90ef02bc6f8485584ce119a38ec65102e91b8e0de870d0dc60f4a19ec33d13091ba63748fc8816f02dc027832300f601e405380351d1220fc2a48ddf149e1c74705484d95da25f241fcf09109a094a414c62f0c52197a206c40d09a51c762c4833a8e3316e408b40b7816e01ea2e5ce3907dd0f3e1d7838c86eb20a44d98257107d0d7e1cf884684df163420c415192c2096449a4111946e207205bc0a100ba04441af8151016e072c1ba80a901a60f2c64089a70cd20c3415f826e86eb02dc7678aa284df0a9c4a5871d110902de0a8804f00f200dc7d881110142017438c80b70d0a294c094876104de22144d38f31129509be27383cb071a0f3c1378ef2867b2354815898a816f054408887191f62028402e833d186a22144d381bd0cd221541e583751e62172c84f894b05f6083c61b80b7021e266452982a290ab05440888719134e19a444281bd186a028402e833d1dbe3bc444e83751e62172c84f894b124a083c3f9c2670549172e33481bd06ea172c84f420f8a8a17747ca4151809e01e401a8fb10222028402e81510e32083c3428a5302521d8444289a7129625ac08985c9037619ac542420fa1ea28c20a8ce39134202840888e3910ee013c03c803706be017419e820f0fe62b5c5368ab30aa20f340a847f38fe6072c05480d3075e215454c487790ee38e44e248558732215243bc04f00f200d47d881110142017438c893b127e21dc49990f50cd60ae40dd868514a604a449885c902262a165748ff294a70b3c2438a3584ce090a385cd971b7a10c464441518e16054238cc35f15091b361718f7086bf044429e856083ab3a3426741118e560d7c0ea8110870b12a40db8bc683ab032c65c411183aa0a9c0888a85070a013c7968a3509fa2c1c1cc8b6a870b0d7c1e5805d110a19d45188661054e294c75141d5950a2a4c1af83cb0142017419e8ee5110a075434281291296044c2ff86610cea28c40de8c370e3213ba088c1111dca2a140888a9306be0f2c050805d110a0754342812912960e1451886750bfd0756542888506be0f2c050805d07ca28c40ea812912960e160898fe1186d0756549804f06ba1424504856a822307540888c6303ab0d7c1d78a8682232a146da82a706be0f2c050805d1f622c7c51a86770cea22145188cf1186e14d4089811119a207543668384946b3ec4549835f0192032c0278cf507963aa402e865f04860c4c16e8a35110a06b40878c3714620f94551ce290ad52a4e2a285d11f292a1e7d8838c950b02846404a65841e21541cc87f394ca08143f94a65987a08646164a5587460e645c44965894a127c4cb47198e860aac38c893302a22592529c1130586252a1afc63506be1cae2928dfc86bf013c1af8079006a071461a8a53014228c427e83d9193a23746338c8902b635fa1afcea9009e034c054872b06be0d6c4268509035215ac337831b0c4e197a529c1cd1c05292e13b828089ab135460583a118b5292608982b31e6528de4b18259126d28d630883231d86197c2a289c2944b16241424807900e0c4a509c5ad1f95283e433825b146d246e48d8884941319bc2ff492d9b0e086465f48efa15e24b447782e7141124b6170892c936f096c42748139026096447149b581fe0a1248dc80904b6227a2d8c5a50b621452465c64508c522ee0e680d290c3215c4308992914b3c246f9486184b628aa397c72f109d217e635842518e10d7e2a285d106bd02f601680bc8ec71d8c515482b9056095c12a8840905726d412d882a90bb134c2678471089d0cb619684ce90b30204049420f90b2) (ReplayFast.packedGroup 6 0x540078323004e32dc017822f00f1009e003802d0036006400a800f064a01d403c80d70162080c11787411ac21b1c1cc808105dd006e0038019002a003c191807500f202c4101801b004e333401987410d8e1a5c04b8c5e804f024c018801b802a003c00c8075054e0c9469580270035024e06b82a70a22311462a829d173500c600c800f002a01e406b822d040601d4058800702da0c9c01683990102024c34986990d2e1b2c38286c70e82336464d850d0062038c6c58c75051610942d040d78032003c3ed801500f2080c03a80b1000e0c841918325005e148c01981dd0d8e1a5c06b83631b6a3e14104885881af001c19187db005e00cc0588321064a36947c2809787322162023cc0506c20db46d6402f999a0d8c66e401b864a35f2003c16d0fb6006c18b8321001e0c8c19283271b1a364c6ce8cc9005e1074023800707e60fe41fd8c5b0056020406f81e101ae1b1c1be8697012d037e00c8513064214742908da11b4609f47df827f1a921a7c49985ed1aae33b414f828b0f7d035e01581d3070a07841a48f4a800f011c1908cc9005e10741938d9d064a364c1918d8d0036003c06b831318b600ac00384ff0a0614140f086bf0d8e37b43918697080e00141a8837b012f38b404b400786423324017804718b600ac06b81d3064e36741928d93064636343ed8317000e037c1fe8d4904fa368c29081e10d7e37bc35e8341069d0c4e06b8321199200bc1938d9d064a364c1918d8d0fb60c5c1a383f706261e44003431386420c946c9831709fe1012023c16d005e11b4189400783a6011c1a1833f000e19f439686bf0689011e0e9834f008e1c5438983470d921a0c1a2c501080d035e190832501ae364a023c0070e2a0d3a017c321005e368c1c18261199205b43ed80190a26011c28e8da1068a111434f8fbf19da09fc2f68d57053e0a2c3de43458642074c00c8015001e43a464383450d7e3db41018078868b0c9c1908d9d01be160c1928d930646363418b872308060d1c33e80d78102316a023c327064236741c180df0b0633240e983251b260c8c6c687db062e011c87481e10d7e1c8c3ba8403068a0d1c1bf86bc808f0c840178da3064e36741c180df199205b42898445008e355c6ba8d1b053a3efa017c327064236741c180df19920c946c983231b1a1f6c00c83170a4200bc64380471aae035c0ed821d170e1a7c6d040d7864e0c846ce858300321afc36280d70ea6098c459828b1b421a7c676404786420c946c983231b1a006418b8ac519da011c202cc5b070b074c202438386420c5c3ed83231b1a0c946c983271b3a33246a483831b4600bc1c28c86880b00ac0408eb8870b0c9c1908d9d0afe148413c8d57070a167c3b386c90dca076a1c2c3210bc2179c5808da0805f15fc29081d3005e3f5c06d86bf0d921c8c2018405068a0d1c35d837f86fe19f21c1c27b064235d46ab8019002a003c381807482db003c00a801902da01d20ecc5230b2505b633b8321064a0c9c058816d1992334466c8e570f1a30e4016808101261a4c34c8def0e0a0e0c607416d8cee006400a8321001e0c941938079040605b46c98d9d08d61e3c1c28449089609f46a487750e5a1b240ec87918056316a1c2c325064e1fac1c28f0b113a12043f781930c8613e43d3478f864e0c846ce84210846368c643827f1bb635d4381cd1b004f3d1c013416d8032003c00a8079040602c400d83270a4600cc0ee86c70e061e34198841d083e10b4646810d02a605b4635478d86420c9415e46e5842a346a33bc321064a336c6cf8db3006619dc05882bd18da020404986970d8e3e7a33bc019002a003c03a451f8f0a32646c9839518b50af661882bd1b260e6c62d438389fe0e0c66d850d8a3e143466f45a1996609f466f450d8a363374318864a88db18c423642099b6a0e6463741cf80320054007807880330c8c19087db1ba62bd4104850d0a22157c580801907de0fac0e789351b9d0066286851106460c843ed8dd30abe2c0400c8f4f0f9608246ba82fb0596355a234ccd1073230e215ec3970746318a00cc0190fb50a7617d87cb01fb19dc187402785f61f2a00cc29d06420c8c6e9850d0a220064115855e80330c841918f550a46009c00c8dd30412143428880fd17f208540ee86c50dca0af42f0855a857b08243c782bc81fb0c841918f550a46009c00c8dd304120d9410b8d5b03ba2c0436285e10dca11a415e401985120c8c1908dd304120054288801906ca0a743c681fe80330c841918f550a46009c07e82891ba6082400a851117e216840ff8201045600645fc878f85f62ffa2d0c3271836037c1928c15064630440e98209062e1a245ee81dd008e1afc33e8081176d03f619083231eaa1e3c1b2832718360c8c1908dd30a2200cc07e827b04f2308c505857f1e0217845cd40fd8066148c193878f06ca306c19183211ba608245fc821503ba1b143a980fd04fa308c21285a10c32192a07ec0330a4608243c7836517f208540ee86c70e061a841928c15064e306c144801b0a2609dc547832106462f147288e0101b60cc415580fd072e1f2c0a990c50d023384267478f85120c8c1908dd3041200542868511053a157c3c6c22b0402356c00c846985f635ea14ec3230642374c28685110abe2c041658230833b099c14f829d0c9a0672013c0270066)) (q (ReplayFast.packedGroup 6 0x22e454d905515410e463d9839f0722310a3dac6831c351c6e4fc89bb14d61c6c52844cd9f661ed4266889a8f6b1ed47d549c3834a37dc12949b788b6137a4a6c94d046126ce01484de92a7072c1788c1c929b14fc38b493f8caa191c2fd49358c2a161a499c53d1ee9249e32c81a708c92436081801c8cf321fc4bd88d30cf225d2476c6fb0bed23561c88c64918f173c100489580522252462c58d1c9506a60cc81a9019922ce0678ad8913b151c38b48958bae137a42cc2c30b3e17e23f6c0110fd921562e982c31411214646a854f12a521062a381fe9067113474248059082201415588329097193482b883d8c2a14423f6c0090fd9176639e85d90a2120c622e81ac90530bdc3b38e088f6b1ed415989ce904f28ac46082ab13bd20463b3835a900f0eb44e645d78bb6175c28847bd9e72279a043c0870f791fee66e8cc906c63332029c0531ba51fe637d85f88fef31bc8498c5a8feb0c3418781971d7d1f463e88d4c8fe339e472e47ef833e065c0558172824f35345ff812719091fb600987128b1f1e2c2c782848fd700d41434125824a06b23f4c2f7049e14fc3f247e784ea14423f2c55b0fc71bec27247e18ce6201a3efc62b0f151f761148e868a6b0b047ce406b808214d403547db8a8e08023e9c0e500391f3665584471a391f2e024903a8f8b035424246bb807a1392309c1990352034a240c6130901021e04386ba8f8703a409247c1853a0a8c29d855a8f7f145423047bd81d206b23ddc02b10b106060c083608f6f209c41e8255103511fe23f8014887710ec54647b585560ae44ee47b39882345c1ca8d148e0f14b47fa43df87be0bba1d4cf730e0e39ba176c2ed02260ea20c5c26703151ec629685108f5b19c474e447588b611cc23a84df00ae33d22d7c5af06751eae33490011bfe29223d4c087035901b671f85c480af01b402b476780da1d9a137c06d04dd1e9e03688288b0b01b42c2473980da1ce20a4c06d0291180603686008f4b01b47b447a380da3a7a2c6c06d0b191e2e0368b568e2f01b45d8465f80da2ca22c7c06d0b1d03ae03680ea8bdb01b42f645f180da3b0a2d0c06d0f15151e03685468a4701b471144e580da1682271c06d0be1038603680e089bf01b432f41ad80da06b2113c2a7044e2d144eb448f81f21c5a1f1c1b505c23fe44ea43618df617ea067c927091d01b659787a30a4601b4585839f005a0f8c3d1806d019e138c27283610d0a2df2036c4df09ca01b23d1cb6f17b6033a0d5cf8f1635066e287850b0abd033e3d184df09ca2e4461381ab0336033a3d1c1ab09be066c2728f628f3f14fc2af479d80563c0218ac31512191e5e15b8fc08f270454071448f8f26246424789128f2712442548a968f2306ec3ce478f8b3e17ea18ac8ed11e5062e15f8315115e0a84321818a8f1b129471947818b52144221ec43d0ca11cc62e885fa887f1024230405780ae212a1c2c08d0e6108760a7843e81f7053c30b8f61082e0b7a073d07704ce146c1c240058a42087407388b28003000400280fa80b714fc29e805b00391de632a86470bf11dde25b84f9032a058a3b8c53f045a157a3b3c5411d41001e0038cf68677001c19d45b1800e16c23a0c0071e1d178e00385e2818f001c0634587800e161a0c0c00703011c5600389c28c27001c30940d5800e035222bc00708ad1c4e0038e748e1b001c7694703800e383a37dc0071e6d02ae00380aa8dcb001c74a46cd800e3e82365c007118d1b16003881084e7001c139414b800e052a0a0c00702811aee00390e68d3f001c8384695800e2142349c0071edd1a0e0038f5a8cef001c7034605800e3cfa301c0071c8117b60038eee8483001c12045e9800e38ea2d0c0071c49167e00387768b07001c672451b800e378228ac0071bc5144e0038ddc803b001c00e4511800e1452286c1151ffd141e2c08f00802b068400a41a38cce068a222c1b70889101e2858406880b19a4202437f837e0dfa1bdc66706f5140e173869480431554010450180663ef2276c2c310a913ae3c086fa88fb00ac27643bf83860efa236c5cd1dad11ae3368bd8808b01145c7444b85661dc20b3c2e502cd11163328eea880f143c84a44058566411a201c3cd14d90b4e17c82d287fb06c43bc43fb8cce417a1fcc2b91fc90fde0d8870c8757150c462413f827e0eaa1ddc66b204d0e1632682a4870702a41e2437f84b20c2a1becf7305660d1c3a341c7838e3b32108c21119350dee1718e6a86071abc37883028693183c31943158c9a191418a82de823b001c08e43478b92044c35486df0ede04b41e985e901e63d221a2c2c71c850d0e5388907093a299a1a0c5230a3632b219fc5cf0a9501de01b8076860b199c5778304864f0c9c4188d2d07223472193cd291a620e5c68b432587762efa191c7b71d6d0c8651089b7130d0c5e1b58d508627127c2a942ef8cda11f2156cbf506c62fea14fc36506e2357214ec5d3054509fe3328e7084131814301850683bb172415685e8839f193431941a38d9a1f346b4416d807a1d92071c1bd1e45037e73484ea81af07143b940978caa0f22049c267050100c6172894c805f02a41e440278ba617ea00dc6070cce188a00cc5d31eb900560d1865e801f217c62d40078fb6006c00381cf0032003c1178c50801f0c841918f84800f006c00387db0032) (ReplayFast.packedGroup 6 0x1d4c0018f7f02b6327c13c8c72935700dc1618897158a39547bb850f047609dc5728284930b0b9c4f542a985522fda4a2cd411a3610ac69e4939807a15aa1c5c66f071524ae0788f91047e00723adc5b5063715a418d43758eb60dd22f1cde51f1506ae2f18d1e806f06ac03d80371e8d15466e28d9f06c636aa01bc563035601ec0be82bf1eee00dc05b8e390aa20f2c02e893891a3367c56d8cda8aa306ac03d817d1eee38c432386431c72072c767805d16d204740698fa30146090c16f8261128a261478e427b9256154446e4037835601ec71886431c7205f415f8f770396017401b83cb127100de5b480d30146090c16f827b04f209b4341803711a1219643289a69347219c12b89c892bb237c4d189ab0a9e2572432c9c704ae219250ecd9715b633524dec41b089126c63018252932b00b4617498b8c22090a4c2c917116e2a644ed86e3153d251664e8944926f095c4de451b912e146c5608e650e2522c615c89a68fe724dc61247b78f420b9c4e4825513511e8646e825511c51c7e48b8a21153240ac54f468d84ce0b7c32687f28bc7338c1058ca48a1b07d419d43b98f4e0ee20d5c56317b606aa134c1f50a2106ae0d58a23196e34146ab8f83016e04bc13841ab8ac62f6c03d82cf04d243d47d8838d112e02c40d584fd130e320414881f504263f2c152c5ad0675084e1428035158a084c15241ab9a7e311468d8d2b195200b404081aa897f114422784b7083509a616782f5054e09a429585d70a563f2c31586270b5a137c01e85e312ee1a7c1908c810d190cf62eb8fb1112e0cf401a82791efa007219ec5d7149e0a14133826b048614442ba854a84d309a416785690bae0bd403d803d0f4e3e0419e84fd014e094c5628a4e867b350469e8d1b08562aaa134c2cf054e01742b5850b0a5a1c7c05b84fd166208f4134803504f2084c44b8ac5054b1c4c32a82a484d3293c1428c811e1209a42d3833d0f4212fc286471f8ad614b469f871f1a360db44388a0a8e3f359c3db45938e3e164a2d3c41d0b4d143650e8a8114fa14344584469978611a249ccc8112890fd669583f51a35123e0d8848e90a30ae482d45918cc616421c9c3cb0725077633581dc8efb06dc3be48458cd21eba2a3c1e30a8d16461599086870f0b942c84367870e0d9c4d2482b9a3631141cf8d2e86eb2a44650411186ea04423f3c2bb10891ede6548adb1a351e5e00e8147828e1f9a3bac0d5000d0ac63cb89d1056228b212cc82b04b112fe2278451097e106a12cc967103e096449c46d98f6e095c12d89b083b307646cb467f90a22612154c67f0551098e3ba86d904c5257e10b8c168f0b146c15045659b5230821d2c3a50aca0d2a1c8cc9907420e443c282191b4123561c98db118d20e646cc439387262352468c9e51555226e10a8bea8f670ae446843f9932a259c15c8882831f1ecc0c7889b116a0fe450f489b9e42226a470cd3d188a0e6c695489b9d46226a146c995051a259a448c7e30b623e1a076c0ed035912a6254897b1c662582428c85113150aa644d82a91121233e469898105ce2582454c8cf1151168672a850f112e2b0401a85a0919f2f8c17382e112bd22a647088cf11a1075e53888a914b228540eb890693eb241c5378a1513ea2b4633583e28dd329c44838a150dd22b42569cd87197e2ffc06c8d7a8297052c8784ad1920e3abc4fa44d589aa31b46dc839f1b3d2b3e6ef8dd28fcf1f9c16f4acd847e0b7c13a851293bb27747da49fb9b8a336c6d580d9183d248617089fa923306f444d438789ce24841c348e5893e239247dc0eb04dd0e1e1c388e58942128c48c42ef894a23ec25388e505de2382565cf9105092af66f982bc91f7129425388fa95671c0c70d49898052148a46ac9891b2a2352524cf391e2e2922558c0cb019206b22ecc5d909bd1116172844491db1bec77142ef84aa0bba18dc6fb06350e2e37d88ed0c4e137a044c08907152a5e54b8d049397307c66d82171a791a2634489ca955f32fc2238d74955b328c2238d089557346c2238ca89553089410c8bd49543135469e4a9b93ca32a45e18d1a952f2fe410b8cb695232b6c6804a8785ce3c82271c02909c52a1607f810500391f0e3e185850509292e01a88970219081e10d820717b9266e0f181fb0a8f15542a34937926e226415b88ac80d7146403549899b32365462e44a9930225ec25488d28e1b05e40bd80350e1923663868584891b123425388d886cf12941b34959850a169e20b811a81ab03545c045a1859e292a1d0c5a712b230ca1cec2851cc609da1c9c3a107260e7462b41258b4204923cac79515222a0424b891491b7266c24d88da844f089c5e745a38572168a1b3c4b111b5011e60280471b1a0d9c6d047a58f4a3dd428849598b4e25624b1c11507f10cf619e8962928b262444089451e622612464c8c9150a0dcc1b78d58950b2fcc1b68bfa94d70384075844e8427146c167406b842601aa529c5090a1e1712528c2bb056a23e24c1c279054924de15d82b514311a364b1898513061a3449b4a37802207e22ddc5bb1519121e2438cf91661282e440898513120ea44b149f999522fac69f80d91a49279e09185dd0fe5277631b88a093af34fc1b68d1a8b27328c2c98d08939f09b428949bb81960504793434385b61ce2067c0cf068522e63c28d1a8f67))))) (q (q (q (ReplayFast.packedGroup 6 0x1514151436da1820dbc610836d18110dbe1b9836f1b4102ee05d881a8bcb1ffc41182b910311716227845108b610322d3c4df0ece177a08fc11f1c91086e085890c84232fac10d8ca8840f081c10845a191362f52108c21117a9164e1628276897f12fc4f782e514710e4e5098392841733b4664820b1b410a765238a451146283451e829d0a87291c50682e711f9033e06788d08a37284452e82e7120111b64fe8a2105c62a7a1c9c52b0c0611fc2e242d98726235423682d88a1b1d8c2a0838a872b35c46b9839518a512fe18f88f884d709ac449447f8c56189c44a446d874625a21ecc3d913410956442888b04aa227a076c01d01d303a407644158cea17921d2c47f11f50e465218871130d0dde651875d1a110d9e2a1838a867f1b3476540e781ce335219ec66f0bf10c6e2d98fca85b331641cd8d9084bf0f3452142139a2e329c69a8bcb18f5083e2d98116839711b4301838a829f0af43ca88d082873b3c2b540e784e2365a06ec415023501e673987a480573a046eb8b1680072f6c001807b01ba01e401580b70ef2039c415833f022e1d8c7e541258ad21fe2015c07b014e037400187790056094a06ec07b00063d1c2b18079016e3ec406e8c3501ce090c0ce8761025d039e001807b15823ddc01a8593050d037600188971f6201ec06e8765007a24e411d8fcb0a160a0c1438277006a146a06ecac1006a01ec0018f4704760a1c2c985a0800703741618fb100f62b94001803d0cde039c18d8b350486184429140e7912e3ec403d82f70e261d9401a81430509000e00180dd058601e47d8807b024a073487a8675071a039c7bb864b14ca090c2b585090592212c75d896b0f6e437a073cae50586039a092c00301ba2b9416480791f6201ec0928c3514620f6423582430c96072c7c6837703aa053c72e83310c4a129c1d2832b0e66111a0e5c2c9186a02dc03d80471d960324794412581ba2b94161807b01cf029c2b5864b0a123954765825281bb158c03c80b7112e3ec403d800301ba0e3487a80e7057e05f40e58ecf1eee15ac7e581d50a160e74640873310ba19e41b3855081cf3ec406e838d059e039c0ea850c81bb01e405b807b05b2032406e82bf1c7204941f386470791037606e80e7841e01ea06ec00300f601e405b82cf01ba158c7d888d714ca30d4058824304ce0cf414285170ad200d407387fb21be076c36186d50f6e097a06ec079016e0b3c598800300f63ec416c80c90ac6225c43b820f07ce0e445328253007a24e411d850b042609e42d384bf01ba437a1c8c07b07220b3a46bc07b07232b141078a4e85b301e405b80030ac6011c1c8897c80f301e416c882b0e331c645718116905714943b8c8b10c950b6603d80791e8e0b642b1874d0fe6341216cc82b1f62000c1e783f480f30b6441588d71f6201e457281d50ee23ec439989aa8ee30e341d8838f0bde17d429287710d0e229412149ab93ca1d3452d42d98ac6235c03d807903aa083c3a68a9a841f3f2c31585930249075613c8ac50685049671882ce80f3013c03c8035105633d403d80cb0192225c7d880030e560f3c22c820f05862a4c5728ddf0eca075418d812483ab19d42fb412584860a1459a82d91cc60b6c0ea8124841f013c03c8035105601ec06580c9112e3ec40018459041e0bc415f817d1d9e38e41218fcb050a37641f382d9089e1c3c4cac45d0249083e03d82cf05ea083c302899521ea2a8a4cac04f00f200d47d883e71f9614323bcc941007a3f2c3bc49778cde18ca415c82b000525560cb83c8924f249c2ec48d787ea000a003cdf31f463c7c3278006916316d4428c66f06c11e8637d8a08868722941a1477f84860f047c6476388da1c523a9c56907151c06192891e8d3331b40ad8c8e8cb7175c302c03d0f4d164e17a852b1f9618ac31385d7007a137a286ca4f050a3c2451a44838ba61812019c033132911ee23d8885116225aa23dc48308f511f64eb8d2e8863368464884311b91111e3b1899286eb0f9c1e483439f1a0f047da43318f4223da16ec5c9022643aa14ec66310a100de20f8dc2800700dc14e80fd000601ec01584fd0eca25043bc85750b3d00ae44b8fb1158200d414082870b5200aa14ec03715ca00dc1648003112e3ec414e803505ba1494836871309f90b7614e807b158a00dc00182c909fa3b2c3b2429d806e0b0c44b8fb1050a2cd414e85250bea41b41a18522853b0a1401b82c90006225c14e823b09f90a7616182770a160c6c2b5414392ee3ddc11d87388007000c5728036805700ac7bb823b04ed00ae133850d0485000e01b800301fa00ac01a828302862b0403c804b053a013c44b8fb100f60dd459a82dd0a4a157c287827705b22ac432d42dd966a1de405f8713156206ae16c824282872c9408b402b850e000e01b8ae50056000c2968338800700ac4d5807b112e3ec401b80030a4a157c2fa906d0eca2cd4121865f05b60b741428a4b038a17b206ec95512ce0b8c4cb40039f6200dc03d889713562cd476587650486000c0e28e63028617b2001c03700f626ac015877f0162178452589e50b26000c0d58c4118f2056c46b402b97b600aa016c0dd125100ae20e807b01623ec401b85e10efe2ab40018d21194a310423e802b0d8e141c34b8cfb0f7609e43998d148007111c6178caf005a0cc438287010d32) (q (ReplayFast.packedGroup 6 0x226a080c1e30aaa38f433882c108aa296c08084c11cf238540e68629113904060f18555128a279431487fd0fb5025e01986710ad208d40f684550e2a208c25c858305ee093c126873d0dae05fc1f5889280670bac0d78961029e040420e809701a20f2c1538c350952087c0198341065e2f5c38242eb835e25840a78101012e03447898c350ad20f2c47682cf0752175c17f865b13060c920d7c2a712c2053c0808097035e03441e58931047608f415382d1079612a47e5856b0397384420e81cb11ae178446d8506839738444b741af847a03441f38f090ad223b41678455052225ba0a7c14f012e258406882a7035e072c8508e1a839730d41e58fcb09a6251418941af986a03441e583e705d60e9c0548367123a386c1d488eb02c231120a7c23b12c2035c04b80d10796053c15882d1125a34320a7c23b12c2035c04b80d103520a9c2b481cb07ce0b3c784865b0726293c079878d08b6344c521849f1395025e4b081af02020b2c04b41019cf2040472e4097829e25840d78407046a14d4160823501a23c4c0588f2f07ce0804054801104860d7c21f8465071e025a1afc2351e5e080400982c50cf6177c1af8ad30d0e150c04a809907e9101e11a81ed03af07a40f5823d0b5d06be16582a712c203441e58235029e06bc05883e70152386c0eb831309a6239429a89fa835f080c06b823b03d20b443748cbf1aea3c843ae88191435053e11a896101a2053c1f380a9035e0bfe1f380a908aa14d401e83c906ea022c13c8732835f15a411e81eb080e19da0a7c23506ce258406882351e2639e40a783e7015215a422a8535007a0f2452d837513ba09e47ba8958829f258406883e7015239e478981a90e1e06bc70d8569046a0f2c05882a7047607b412786770b060bfc4bc85d508c611942078f97029d0bfe3ef81e903c6056436b8ad305fe121420b828501e61e344fd849f1482128c47e449f895a127c48342ff891618bc2c780f3109627d440384e905fe1d1c44c86df115a1ef444749798c0a18bc32c490d874e24324b7c2851782086a4b4c21b0b1d25861f7889394ee2122203c4070436224a4a3c94702f5087e6528d1f043e2f9a4a8c92b050916be2d7821b00760a14495844e905700dc415494f90ea1ff24a3c0ff12870414349425f880622fc12f478d94762964508890113e619b425383e2862728ec52e8a591422146c3c642eb846a2f2461a897512e22584189897a805b100c4fb825f1e3a0bac86d802c926308d45e484a88b4f11fc2d344558c4e18ac2d684548a6b14d4050436783c615542b483668ec72f244be436786ce1d8a19fc33f012924860ac8e0b1f3924760508c35121b328c6888be51a163ea4485c0431f4923d64b78f71129d226647a80e2900f2854403889891f7096c50b45978e2a160c2cb48f989820c9455088fc91e713240bd4173833e065c0b947b583c61552083c4c11535040608081070f69239e79787168f5330646538d33043e2fa21afc2c51f96133c4de431594ee311468d835f1a5d0b4618a87a9130a0b4417283148b03285c53a82e71211141e5e88cc31962160428348db9786087c5fe48d799822f0c6bb47898e562bd2283c7891976351c601850691ab02840fc8c4700a20f22468c9471806251c5e18d790a0e351a462c13f0739228e43983d311d1226e26186710ed240a4224813510460654081860f0c1a106c7ba8353112d101e13c840681d303a439c448d891a236a0e7c645039d225e85c83ea88ab151c38a43b388aa0eca43fc65908c521d60b8816f0359205e1ed882088e714ec3d34439887211cc4db881690e3148c3d145a78bb2169a1d0c3db10ad0e561d0875d0729196e17a85690cb521be2c98284860b0b8c182484b93ea195c44c8839100d211e1c68c9890632e4c2128b8c90570af4541480b9b7236f42158d9688b7202c6c243a5874a195422d88c4874b15e446283a51061208e2b485830c65206644c88f3143242244e648178b1a393a39bc7371ec917e64a1898111a617e443f4037806e24c23d4c921143500de01b842b0f5100de01b8da2901736242158d748ffb002459d40c1811a0302234ca5b07d6011a105c11b08d233246d1820b1b3a43a41c047f982b609ea3f3c7670e29196632686550cb217623dbcc3919920e6466847a9884236723d2cc991439153e2ca8a2508310b6e04582db04850ade15b887482230cac08842b192f625444c0854f11a50a36158828c8953233c25445f18be214423ccca0d148a23f456889f08ef3020c3d44317908e228c5068a3f037211ba156ce1d18a10a7e18b829f055917963bc85e48db327841558a2c8d370acc15c89d087670ecc0d645c5904a2064171881686fb06f41be42d385a6239c43682b311f10c5e6ac831717e50ea643788f3120e0ea448545bd8d3613a20e0c1c1036e1ff22a9c5ab0b7a144222ec44f08ba1712248c97b12c2234c4bc84910aa5054636c815088bf14f429d8933204a117c493819508e613e21fcc3f919ae230415d8a2c8f2b163420947798ef20ad43f3477990020adc40546d5866e0a1a361c2831f8a0a1a0a8c151103515f62be8d0c897f1e646ab431f863e12fa33cc52d066d17e6844897e86af33e41ab45a18a7a0f22110cf3d040d084654b85a1152e08841084207840e24721b7c5d705450d5e094835715f6) (ReplayFast.packedGroup 6 0x1fdc746815b20822f82254c8a91e4223d2242c27100660b0c16583e7159e3c2217fc75b04e301641388e3912a509c6138848500b200cc17f82cf156639e478990c311de1a340508dd285ff09c417f848580b2035c242803284e300cc6e984a904e23e5c02c84fd059e196c15e44a98066430c014856900b2035c0568f97047625e415e843288bf08ac3cf405980b200cc22f878905960164019845f093f14942ad853d15e9124635a90d305820dda22fc05907de00cc22f85250e56250471c879f043e0c8c4c644878892101c20d445f88be192c02c445f80660fbc14b80591c721494165855b0a7a2634292855b0a76143c853867108d200a420787a71136117c20980371d6509c629a823480b301641388e390066121c1918ebc890f016417fc2ff00650d7e502886686b300a43a942ff846a14d46e9405980b202be1b68032815b3a2405680af06b10a5e17b85690ce20fac7848577015e07b433b85830fbe18cc2ec84b90dad0166138848703920a5c22d82f71e5e0b141f58f09047637d4288833b05fe384402c8159050a0d7c4a3445b8eb6127a14bc1c9058208d40f581ed08b60b1419d8296890f00cc13884910eb6121a248c03304e21244243849f9c7215a433883eb02da15dc16782690c1a2252248c271006608d422d84879c72121611d88ef2185116e0f682f70ad219c422a858310460fac25c86d70aee17621a0cebb04850cbe171895a84e300cc1f7836c806709c4325803284e309c433880330a4a0cbc2af89410a76116c01982710a4a0cbc3cf85631c7206bc2af85f30a76250439584850a7619c41a0865f0f4e184427a8083112d121621c894488d319c43d6860f0332197a22dce15087300a43d3432f806609c4338832f039a06a40eb90f5019a028c2928243214a1844438432f80660cbc2f98631081e2dac7db8b0714aa290a20bc67105ee26c43d3837d832e13ea197c03304e219c4292837d09ea37e43148199065d0df6019822b04e238e41f58f0909820df444d8a5a86fb251425c8f8d06f90ece0cb84f8873b0b845004271806609c4325436792663b045cd420d8e8e1dbc4f185ea840b08341028bd286bf08f43f7835e84e300cc13883670592158a1b3c2c704e10bce7da808b0f2d09c61798271006614940d483670c220e742fa8562873b197c2af436784e2034417980330a4a1cac4a0879f01060f9a179c3b305e600cc115827101a23c4c73c8e4d047e0f9c0548367073a429c5cd840f0a1e14f425e83c91f1a3d8407889331c96086c399440f8a4a189c31587a2880f182c22843b386ce00cc115827101a20f9c1c9839d8be617d42ab88228727429c5cd853d01050d9e01982710a4a18a431781a9065f0b2c3d1427180660cbc1c982f30c2209c41b3906b05e614942b0855d0a761e9c13c817a84e30e4c197823b04060fbc18984c11a2e329c1388aa10bfa22e21c9c03307de0c4c1c981af1a5d0e4e115831706260fbc3d2437d8d120cd2041cf0904860c5c04143778d6e1ad430d837d0f9d0d7e082851510e90cbe019832f05e618441af856306cf2504291435f859600cc101832f0c220bcc29283ef06261e8c317823b0982345c6538d311786127c138432f80661494153832f0ac6157c3cf83ef062606bc2fa8b3d0cbe183c3a5849086832dac275875d16310cbe18983ef006608ac3d28317914a3ed2041c083079100ce0198e390066254c4b0427384e6090a189cbbd1b990bfe0578ee7029d0a5608288d88523238c12b88dc83fb095c4e241fb83f623f451d8497147d07ee0fd8a57093624020fdc493095a24120e5ce4d0485025e2c684388067025c0198762820309e41e04097846a00ce14a81cb0066025c61a8f2f03f607f41488a4300221dfc1fa40338396078c2aa809700660b0408081cd1cf2239a080c033012e072c10184c102020bfc0e481791c8e43c217fc94506ee146c1688451047e09e42a1877f08b1040616081cb03c6155404b80330202072409f8f2f058a1c5c0b7839c8203122c26082c10406078c2aa8f2f14ea0804008805504860bfc1898279020227943998377062b22e42a143138efe0f0445c8543062d0bfe26083eb09e60ecc19a41cb83960a5604b8fca83af07343b941cb83ae00cc04b81cb052a19d416183e11eae38546ef823b05a206bc4868896852b072c0eb8097059e0a440f9823d062625bc22d8a5a8397075c01981e30aaa025c14a85e10cea0b0c5d385f71d96151c42085cd1bea0044009805104761ce42888285129e375420e84b705a23e3446881cb12e10a56019809703ae0b3c14a8a4f0522078c2aa823b049a21d416882ff090e43d40d78d0c85ff05642be8ad283af07b404b803303ae0b2c0f481eb054e296c7e582ff08b60c4e11d894705a10bfe162823b047a0bfc24582d11dda03cc3cc8d751b12437c2128b391b050bfe0e4829685d7346469084211a390a5e462813f1285087e784876507d506be4be88fb109105b6784816d07d5053e7c68876812f025c3b18033012e0d9c22a814f059e0a5c14881af186a34fc1c882eb0cb6087c18a42eb928a296a10fc1e30aaa12e43d3815507e906be0a784550ce215a40fa85831046165c44a84b90cb6349c2bb846916620fac37c870b14fe21220bfc4f50c62040626089e514b5025e0198097046a04040a7ce6108aa))) (q (q (ReplayFast.packedGroup 6 0xcc00182c700a6013c01682a71e5e0d6c08e80a90706075445d885d09aa1c7a02cc053006603240658003058e0b0416582290eca013c0168f2f058a0d6c1ae83e5075e19ec02c88c508ba134c01482bd1506046c07583a480b300cc0278053005a3cbc1ae845306b60ebc1f2800304521d9416382cb054e09e42b5851700b2052c0278f2f06b60f9406480cb0796017401480e11562144c087823f08da063a02cc67b009e0164084821b047e021e47790de80b303240658071040602c401482bd0f6e038404b808703b6144c0a986bf00fe1c8c0488c5b189231ac42f8f8880a700cc00182cb0066000c1148053009e00b416082c71c2e01d400680351f96016405e841d0e66039c45c8aaa81cf147c39740bd817a279452d8d2f07422a0a05ec61b0d6a1f3c1af8eb30cc61674247870b0862368c05e8c7080b320fc7848c7f00b1021e58890e109a22a3c121408391de2aba02cc23b0c39014e019800304520fbc10f8033009e00b4797835d00ea00d40068e1700060b047e58e39079e014c228817b048639dc2a7811b1d661c02029ce39079e0b1479784f109e60fac1db88c5050a2cd402981ab089e3b140d6405389a2014c4f283f51505014e759811b005211d2016c02d007a0162016c059005a19c470a85690c52225431880331dc203240e68003045201bc0b6814b05fe249c01487c3156100b602c802d00a6011c014808680a700a402986270c561f7c3f34053806615a4041802900a6000c02c82290eca01bc0388ecf01ce10742288449080e031c3418e45047e03ec16c8433155d039e0198569005a020c014805300b200cc00182290eca01bc03882ef01ce0f341c180fb8eea18447da40e790162a0a041c0830c4e18ac2d6871501bb00a43b3408387ce0ebc02c80330192032c001806f00e2020c160800304521d942b4814b0052014c53581ad132a1122041c033000615a40148053057a0b0454180370e1a43844a84079931618ca02cc033000608a40168e170ad201e43388059010637e40238193032e013c53d883f0c6e090a041c3eb076a15dc19f874c80b300b40198003045201e43388e170ad2020c14b8059048618c431384f90326399a041c45f008d016670b8b351c7219c42b483eb052e090c30885d90c6604d425c8059071e1d341e48eb30092039c03a40798ad20fbc5768029008e013c2868075006a01e41388d2e80f3014c03c86270c561f7c2d3407988a2202c26a8a82805b00b4019805b8596000a016c083007a00cc2b4805b0106191c32e802d00f2385c06e83bd1bf20e3c3ea40dd8066000c101805b010600b406e85690c8e197471c807909820ec419a40dd8cba191c2b480330aee00f403cc3eb077a13d46fc8e610c6206540cb807914b6039c03a8013129e0372073c00d006a0372016c083006600b40018095007a02ba016c033000615dc1f385690c06193c0198203045203ec7678b69114a15b456680e7005a20e207dc313040615dc1f38df301cf326407340f18a3a3812041c0f10ce2016c2b486190066020c0e68ee1200638543d6876901920e243188629124e225400182290eca01bc0148a4302961614300820a810738e43388033034e020c70b846b1485020e1f580330ce238e40d380031c2e08a40bf80290ce215a404186110bb2290c1fa838f097203ea0d3c1af098208a4129821f1da905fe2e0889a81e3016c0788a430052021c7d1817f1be632620bfc8bf0805021e01983e7019603241e4800300de01c411480d50106184411f82df010e144a078c3ef062634bc02d831307de00cc03d8e17040608a407380f1098238d40cb83c7108d03c64528c9880b700cc00182cb00b60df40bf8033034e00f407841a782fe069c019417f9c7200cc0bf8393000505fe338804f197a33d42bb8075006a39840bf4393806615a41c9845e88d722e455084b9071d117e33884f51bf20664029439384060e4c1f5437d8066000c1be803d06fa00cc101805b08be15a43098053154214da22fc20300b60f9c1c9c3af06690df602d80af87de0c4c697405b806615a405b822900b638e413880af05ff03c40d3c1a7034207342b490f50c262cd472986851f2e005c2878a330ce21da420c887e81e319c42b480531c2902be33880f10982014c10f837d04a5016e01980b70452016c13880af14860bbe2b4861300a61352057c033016e08a40578271816e32f47848094815f02bc078c2f105ee1302057c31300b600cc05b8229040615a407380af117a1302057c253114a0b64314862f0bb220a202dc03307ce290c1d7856900520af402cc04f19ea014e314862f0bb21d9c7ca403380a600cc4c680590a7a03c45cd405980a63af401940538066014c02c87890596014c019849f00b302bc029c0530c96014c02d80f10bde17d402c852508be06a416589410f4e148c44b8611010503c6165872a80b7014c02c852508be429c292855b0a7606a43d3805b0ce2385202dc5250ab614ec85381a90f4e103c73c8f130eca14f428783e701520e4c1e48375047e3e3403e80f108ca016c725810b0e65014e02c82710c6a016401982ff05de07341f280cd1e5e014a177c27100b22acc31283cb059639e417f848504aa00cc518846b09de1d143aa833105860a9c79783e709fa2a541778bc90952374c1e583af21860a9c15e84cf0c2e) (ReplayFast.packedGroup 6 0x1f6c0b18ad3034e1984615892909de1d1c36f88a30ea10bd6142852d046a07b477b883285df07340098f511d0a1dcc00582431ace184409a406b804601aa168c5630a4a250432586fb0f4d0af63418874853b1d9c1ae425f84be261a146c563053a0a342238d06824b18c4092429d93262f7c52d4297929a08e213cc58312ed09de056814e816f11f405b8046811311e4044425184a20342138c92315521592135c33109fa129c518425f87b225f2128d0a10199048679d8121122909360f48f088427151c10942298856107c69d42138b1e1442105c17f097d076e35c886c834f069c4fd41d980521e2a0eac1a50c7507462a38200828f005c0a38242834f069c69e41c18d221b0a0d5c63b04d1069e60f80b918d9067e69c84251a85063e31e802c81b7036c6bf417f9ad631441d18d56824b18bc0924173879a097a0b6c2c3090504d6338813482af0acc1a3413f8ba62162036c52700d90166405805882530acc4424121837a070208dc67109720d22086c1e90251041e35881f30caa1b92078c6450cb103a6113896d040d039e2eb86c481b732246db80db19aa319c0788dba81c30b8448f40cf8a5a02fe19b88f280f30f141e1857306b900b6009800d019e192c2fa82c3005a14b407080bf1bce002c03c40e18c52003406782cb12822622067c00d1ef63b2c3a980c79ace004a05fc52d066602fc2264077809a01da05fc23b1595012e6ef887711a9003602585630026012c016852d1bce0ccc00680bf0ab614ec29e850f0c96429c1158e61017a00a43d3844d018e124469740c7936222944e1819f1c3e0d9c20d40bf8096192c009852d1bce002c853833304560fbc10f84c30ce201e2025c0130a5a15ac02582cf05ea000c043802d002614b42eb80c71bce40dc527826b11e6002c5e48715048615d405f8f09082e1e9c4be8c27064a09ec69940c7802614b402582cf0bae0bd40018087005a0c8c190823b017e06bc527826b11e62f2430189b1062e205c20b87a7033e387c2468d8118d2322c3fc8dbe817f116c1f7404b8096031c009404b817e08a416080130a5a379c0058009005a3e74025909b04023cbc06780790cc219c41f780bd06ee2fa46918d33064a0dac1d440cf83c61554314862f0f4e151c2c785d90bbd02fe00980bf03d2031a05fc013017e031e5ed8234817f07ac0f680bf010e004c29682f7047a093c2b585110ce225a205fc1eb03da004c2968087005a012c0e882f7050a08ec126824f0ad63bdc074862f089902f65768312812f283c4d4404b802605ec6b386290c5e012a043ce850025014e6478dc708523702025c1e30aaa1f6c2a38715049e163a024c651002500ce0f58692805b19e4009402b8052197a009c033000e08bc00140078066000c0168fcb000e00ac32782c10066016c1148053005a004c08e8e17009602540ab80bf010e01240734087823a08a401a827900ea0d0c3e5404b823a01fc162865d0c9e229411d804b10dd01fe0068fee8097047401a8109015601d4025894f1cfa39644154013805a0b14003802b0c9e0b040198087002601fc0e288c4802715dc00983eb038a04fa043c0330132016c07f8013012a080c02987c680ff00cc70b83ef009307241a040138aee0fac11e8512800f0124019802b058208a4029802d00fe0a140098157010e01c40378b69000e4352043c05b012a02fc16382c111f2290c07388b91f1a12dc05e4013858a193c452823b04a23e44310859303260034009848900ea22ec19682bd008e033a03fc02d005615ac79780490066193c32a82c700b608a4101805300ba09e41a1808700de2da477890d51e220b7c85981cd047a025c06384d3006e01fa043c0350caa017403a804b0ffa1f2c20e90b3047601fe023846505a20e5414e4049806600ac16382c100b6014c01682a7058a0124142807f00e201bc06580c90d9608fc310407f87d615dc03f404981320b1c02d8035010e01bc06580c90091021e04c820307d6020e2bb80950f8d00ae0158033010601c40378087038a115a043c033010601bc038802d00560b1c160820300a6021c023828516d2001c495811b089e146c1ca8a3a810f00cc11480830eca00b401582c100a60324065806f00e20a14495814b0236113c541891f14b62b24258808707ca37cc55e84d109e21224547865301d1021e2698550810700b401582c7058200cc02d822900a60a9c0418047058a0a1408387ed047601d4006827681070b141f7821f00fe0724462407f80ba041c3a687cf0c361ad40898a0702621aac370900b07a500ae13c8033058e016c1148053005a00ac037807f008e3e8c08e8083043608fc1a180e0810700d402e8b1121c20e343df851f053901fe0378765016200d41e580cb01920d0c0a58375079215ac28b804902a626ec09084bb136a122c289807f047e020c3fd80911f09020e52d8a4314ea1c6c2ce8c710122337a024c049083a086c11f80870105038616880afa1be290a024c10d16222cd4070402b84f200cc01a82c70452014c0168e1700ea1fb4025804902da011c1e384c1071a02bc686802b062905b602483eb06860f22087c17304a5039e189821280a7014c2a08033197a15dc3ee802d0006080c513804f1f963b2c138847d117214da04bc23d0435013e0278cf480b3076466a405380a600b47e5405380b2)) (q (ReplayFast.packedGroup 6 0x197c29e87a70c1e225c7c6802e804b000c73c8ecf0ad2008401280e9002604441058243001637a41384025800639e40038ecf0ad21864010824f004a004c16781110416196c121826b09fa0cc46368dc719b60bd4588808f087a10741c08dc0804b15a40018f13049e051c0d480071d9e0f2c010802504d628c412a803f050e0dbc07987610f260eb46b58979129100fe05880a10f0e27ec314862f0cb6266a012c24f00063c4c7678569048a029c11d825303561e1c6a68147000606a40038ecf0ad20f2c01080b1052623c414380f3004a0bc443e825d16e61b4c65b8d6d0d823ea2012c14710d235bc5fc8cb71ada038c290827b007e0092178c4a707c621ec3c98d6b12f2255a127c0031e26001c76785690042093c17880a70476094c3c381ab0c92221c67f42f19666000c058836f01421e1c4fc424f9d9e0f2c50580031cf215a40108013059e044432d820b1f6a2382105c2cf014e08f412986b1145e086c7a141ab83561d8208cc23f139d0086295856b0416000c0378071003a14ac31886270c560bc428885530b62162419c87c505ee078c010824f012a0bcc08c42f7841614ac17885530672007414a42f18c56189c105801d0a8e2f6c14a420b84160bc4313862b0352197c2d8840e85e3192c105429d8ac63a4c5cd420b84563d1c14e820b1f950bae1da857903ae0f9a105c52b066618ac3138631048208e478981a90b5a11542da851106de1d9c3b0829f04150a762958fba852b004c136428b8406000a137ca210cce2a7a128ce2f046d072e205851082ab11c459c8155002e1064137850b0c5e15aa0e2c525214e156c2398f2e83430c9c3e64199a0e616842ad41798f66237a0bbc01d15621ed41364171809a09b20b7c7f11cf23c4c0e54149809208e20a0c029009103b67db808b01d902ee1b980ba824b15a445840ff8ed22ada067c217004902fe2388f8c802b176414e40079c7a15a405f80ff000e0f9c1f780a9038a0504037870d1cba00a432d89790529001e08e80ff017e033c00a80070466013422a80758fd601d2085c3cb02e63b7c05e40ff800602fe00a80cf000e08e471e80bf019e0054003856901fe1e841f780bd09aa0e446dd40ff9c7a02fc1f780bd019e00540038311024a358c1b687f2817f38f40e2825080770efc1854015817e38f42b4803b0c6218ac313810b07de02f40678013062201645cd90a70f4614ec0a4847f002a06642aa8b4f02ee09f459e8b4705161f3a02cc5a50b0d00ee01d801d156500ee067805901fe00ea067c0cf1d0903fe05f8059006a08bc14340599c7a02f41f78569017e37a400980590bc219bc2ab85870df62ecc13c857b09920a1c07f90f909ee05c40b781790f4e0bac0d08e170bd90bae2b487e907550686009823082f32dac5828b2710621e745c94059973614ec3a490a71bd2004c71e80bd07de02fc1018b790f4e135402c4111a03e0b3a05fc525017e13241f440bf817e158a085c01d021502fe05f8e3d002605e483683ef017a0bc45b58111167905e637d80bf002619bc0e285fb0cde18c4313859f02f2068432f40bf9bd614a405f422980c620720cfc2eb0452067a136c233000509061018003044d0416361828304da090201dc10500750b660f1824884eb067445781f10c8604fe49a813e845b161c42a41c3822a3c120c6c1bb0b8e0ae436d40c58372018c33582b9031a03120a3d03d1341037e0de80df0259050e01c801281f703ec50f81bb116903ee0e18918803b000c07d85590aae08bc00e8511058a1974448401d8006051c0a183e701f61564117801d0ad61b3449f401d800601c4037822d01f6155c2ac8143028e0f9c00e8a9305b10076017859f0116228418b8f8d003a1bec30a827508210b6627282c50a21050e00180fb0c2615642ab85110b9a1aec16240fb800608b40a3814307ce01bc0388f090a4a2e6c853856b0a7a03ec0174143964a1d240a38003045a08bc05885251736429c2b5853b0a7a3e8c0b982f7028644045bc87a68287000c10181431f4637cc16c41439f4605cc2b58143099a11fc32d805885ef340c5a78ce91aaa32d43d385011be635943638d5f0d2e0e5c3dd8c4e828f0bdc0a383e50a4a2e6c853856b0a7619c421c889685ef000c11785570ab21bec2cf8f5c828f000c17b8613039a38dc87a80170a4a429412181470a760ee47974147907a051a17bc0710d0622ea178c5630ad2157c29d866f09be189c2fd42ef8a4a1f9215ec0eb086d054625b84090eee13e43268ea682230bdc178811102a109665ed8012834f069c115c22b002504460888258845714ac7dd8a8c841b053c51b838e834f172c016410b838a39e40bc4049834e01240d3810b0426379c00941cb838a05e407f81050579069e16581a70a4a03441e58f130fe208ac2a682a705de004c6f490bb1ace050c5cd800b0eca072c312853b0a7a090c13087a70c2218cc232866105ea24a427782c10e8e08343cd42f585ea30ac34c42f5990a31540ae8d8485b735046548beb0996339a0d3c1a701a10a163838012842714b400941cf942e2424534850314e9072e7a88e790016072a0d3c0130a5a08d449c80c7034e18a43178212834f0bbc11a82c105960b1c06380130a5a24e414282a7039e0bd429a817b0c4a09841e580b107ce3d44742802f1e260024005838f05b6) (ReplayFast.packedGroup 6 0x13fc05f8b0f042e363a05fcc131fae2c72002c04516862c2400280a507322e140098b5516ba05bc5a182fb174a2eac08f800502de004c5a182230bce05cc5bd83af0712045c26e84d7154e2ad47ed8a28800b2eac5a18b0900262d340b78b75023e137426c8b5902c22dc4590815f000a1afc282857f1bde2d9c05f8b6301020d3a0b0c4d909ae187c0b081630e7e12d20b7cb43161205f4052811902de2db20bec525002621442b5417787322e12078c0f11e5505ce1b185e3051d05be1d18b9e823f2eac5a1811f16d9058e3648b2102bf148410a8d8e823f3fac5848425008a10740528399170a047c5cb41559a8a0a3a0a5c11b0ad5052633a8730828f1e0449f412f802a2182090c2c91fcd022e07982868107153464040538106014c6498421191900a6014808a823f00a40aa411d8052103a08cc0290389044601482ee821700a415e410580520b4207fc0290f2903ee01485d881df00a440840ed80521f7a074c0290fc5015e014805681cb00a430040e38052139206bc163081225ca065c1bb02bd029e0d89010814b03a406b80a7014a039400a88b7153a032c16089db1e721b743b580ed03b9032e05280cb01ae039416089db01de2a7433588b70376038c22540ef8a9a078c05280a701ae039400a88b7153a19ac0dd82a7058208d402e89db022617247f980ed8b320032075c26107a5035e05282cb01c9035637986ef0dbe1b9c16b81e68197005405280d50582276c05380cb047610cc07480a501aa22dc16580d681d32884053c0cb02fa032c05282c7014d039600a80d581aa029406580a7917a1fd40f581ed014e0b1419d807481ab032c05280d5000e038c11981eb047a2a147e5828681c7001c32540d5819608ec42788b70866288407189db05560352071c0a50196408c0f4810d0ae208c4545805d0b0e258c54e40d5922e22dc0dc80cb1442276c08980d50dea3f2454f823b086627f45a590e5016a2a74079824681ab1aac06a8a4281af1e4454e40d59b3622da069c5ff0ab20602053c64b0471029600180cb014e08ec05240a7814e032c06b8e430641029606a83cb0006029405380d31fce084433f40d58006032c0698b51014e3f9c11d8e43014a0844426867e814b029c34080a50bc2158c1c88a231ad9029e05380d3802a0c82053c987019605f415f89db000638e405381e31e12309c1f68204814f029442788b71532018452440a5814a0c8431e8a9c814b032c0be80d5153e034c00e80cb014e386c48b826f153a02940eb8f13079603ec54c80e306961d0c3a786e70dee28841738307054e0aa423384ed04c22eb44fe40e3a19e2a6206ac01506422a7406980cb01aa15d449740d580523f9c29185e90fc1034e4c380cd800609c2065c0cb002a213c49b8987019a2a7c31e90651c720b1c1a28a9d0cc219143218121116e2a6448b83f70e8e3a2c0ab89fd115e276a066c015109e24dc4c388bd0197005439740c98596028a057c19b13620c8a054c5291bf9029600e80d08147174c13a40998be642f204ac0950d36230204ac6d91185024e2db86fc8043008450381da811f14fc08f408b8cbe17fa033c2030e420194033880280df01bc41a840510c501be0fe825700dd020e029842f0846370a03ec25b124901e60da8e1880e31e24407406f927a26b4027cf730e8e1dbc33490130b9218e4798403f85f200fa012c4a1004901261018290807f0054260403d9cbe08e2019c6750bfe1054463402f8582024a012c1bd04fd00860d881b3036a200200ac021005e15ac10982870042009400a802f0ad6084c3258227047243d40e680cd014a3cbc1ad8d670ee606a47898779048638e4381821b022e24ec3b0828d025e17e2017c025002a07343b981a91e261de412180cd014a034473c90f51c72008405885690ce21da4308889710220ccc00989390c0a407c2f8853b0fb60a5c6e98c3505b5009600a81cd0042000c0388bdb0026009471e80fe804b00745ed8295002600540e680211e5e0b1401280c9003a000c0378071005e40fc082402f83c61554037814b040206b414c8282804b000c0378071039a383471b80d31de2191410080a304e643ca00ac021002a009400e8bdb050a0a5477880031d3200cc017801d022e3d1c01e89ff1276047418f8d7e807b0074001903f1d32013408b810b02e602a449d8283156e3ed414d841d070601e404a840d1dea22cc0d0403380063bc42b480e700063a64017c04d050e0a0c08c80e500660702012c0d1002b00841e580150ad6192c10981171e8e00940d481491fbe06a40a48f47048205bc08b802f0fa224ec4ae402f927622a2012c025002a15ac10980210c96359c162800300e201bc14a83e7011600bc0ac80490bba04147ce402580420054325856b0426045c1208d6701320094001804f01060f9a012c0990cba00542b582131e8e008432582411ace3c4c73c814907ce0bac8178dd3119e02ba00ac03d0ad20084012803f003a01bc7c0825907ce0a540f1855500fa022c01786ed0029022e06480cb00de01c4076828280fb078c2aa80c9019601bc03886450c5e01241e4808b1f1a035428980eb00f901260f18555019601c40ac804902ee1de4231814b01de1c4a024c515024608f47ce403f804200940d48149009208c429f82ee804b15a400181a9004a19bc1c587e30df6)))) (q (q (ReplayFast.packedGroup 6 0x62c11d893b033a0c8c22a8239019201b204dce9b0f3e1f0431e80ce800b002401a8143017618f4054823b0002002401a8143017618f40058a850042086c07980d1000a0c04059825b1fc2209c11c85570ab2034c06c82ab11d2026c4f440d990e6026c46640b3860218f440288090c7a008415582b5102a203411c85570ab2034c41b809b895e059a002c0bb0c7a210c07980350012002c10d8a85028602ec31e80a901a2008401c8827142e227c47b89d300c604e415780051fc202cc11c855901362ed2069c5b5005609e204dc11302561a9c3578139000a026c059867702ca16a42158bba81a318f40f289ec8177050c004800b043600d401c80bb053a08e205dc5630176034406981af01521d8478483eb1191034e3fa8001129604a443240d183fe377c0fc850f01a23f9c11d8a530d8503462b181af0ec20a7a067c1a5015d02ee1108b4481530c8c11c82310a7e0802050c5f30ac5024671c8081802a0fba034c3d10a761c5200dc66706aa006a033c6630eda188a02ec0a1188e0f1a02cc41d0f7239640cf402b80ba005431786290c620a1c01580ef00b208ca015c6290c5e00ac08c883b0221017600a863100ba149408f826d03de01d202ec0150c5e18a444a90f90d2a14440f8825080030054069800117f201a402e8f811aad017602e8069065231440bf839f0732358c6b084f30ad61eb47c6405d87de0502020c53f125d007e00f87490b4a0b12000c0411ada017414e80151a0a01046b6805d01fa019c2ab8001035d019e034814700d222442b5404198a201046b1854d00ba34140688225047202ea020c54d00ba0104628823900cd01066ab83710a9a01741138cb7008233ac7d484bf0d7e37b47138d611fa2356c06c8fa7069901060f1854d00ba08dc0008cb700ba3414020851d055a033a033cd6d00022fe40348de700ce002c65b8d61079e0e347d48d5b074e242a033c06901a60e6c6b5814d0da900065fc814b0002053c6b183690152356a000c14b002a31445fc8d6d17de0dac6ad858b1ac20c7404080671ade146433c8e8504e20ab465b8c83083a1ffc00080f50121019e0a5801518a22fbc5fc8d6d06d6356c2c58d61029a35ac1cd8066829f00340a5cbf91aae01a41b283711ab637f46b64141817a358a09ac2b91181047656180d787ba2a0a04cc4b701ad019e39080670452220202fc02b0ab500362948333023a3e046b3809900be158c0a0800c80bf14a46f3805f0d2a002c33785ef1312038c21c86110c1e14f444b814f048502662948333023a1b5202fc529066604742878749058a18340748099026a0fba006c5cb0019008e4b289a509562642000c1d30046078435f86c70cfa1a8402f8000823f149411c411d803e16ac162410b857e3f9a07bc95f19a9012e106804a81e3045481a40d3814a341204cc0f10132034c26340f1803a131c85d86470caa05042fd40d38a72191c32a90bb01a637aa077c233047201340e84005800a0bb205ac005016903b60028efa817f00140c84089800a1902042c7d30f0901660f5811e80af149c0ec8510808b047431384e2803f1a5400f853b1e5e03b431389b2803f149c2884005800a007c044805716f6011458a8427080203dc3928ba50e1203c402c8b36808b001402280bf029603bc2798085172d015e02280ef017e0ebc02b814a810b11c4042810a8297022458a8b9f01de00140768dfb0296007c58484d909b60e8c0ae890f1226035c488414b803e052c2168b9e8297022458a40ef81de02245848b1502b62d72077c0ef09ae24a2077c08901de05ea08fcf150471022604480bf803e2c240bb80be81af054432280d6811302240028fcb0b820012044c005011203b6295862b0ad5022600f8045000a37cc1d880ed011214ac08f862701f5022626d84d70111047e7e5800481db0014295811f1f9619c431380ed0a22151c1a140efa2020012044c14b14c1015e044847709e613c402b80ee8297136c26b8a8906562ae208fc27d0009007e0a58b6d023e2c2402280050a5e0ccc220841d1f021ca458a8af3173e2e9400f836b170a162c5bd414b800a2db429783331ace0c6c08e40598a7e24bc5cd80590c95035e32180d6823f2db4022814b000a137426c84db09ae14bc08f81550916057c0b08a67149a298445381450a221a7c0ba835312a9058608f8a79039205d40a280050a5e136426d8a5f066610ec465868a82bf047c2458a79000a136426d858b02be07240ba814514be10ec230415f8b16047c2458a79000a14bc26c84db09ae0ccc533843f14c10556002814d173d047e58480050a5e0534199843b023e2c540ae8b9e823f00140a6852f09ba136426d84d711fe241c4818905023e0d4c2c58480829700143948b6c81ef0d8c0aa80f6823f3cac322815081e3137426d886a803f020426e84d907361bfc00f40bf814a2d0a00fc4d909ae0e6c259400597562d0c0028045003e162c7a8800b071e3a1405f852d1f020054078814b09b6135c42d80b915e502fe022852d1f022b742c58b030086137426d8f510cf2002c57e8aff071a3f5c1d886bf1bda09941a88b0d0a620444325401f96122e140028bab16863a147a880a50a5a3e041cd80bf003e2bac21a8af6817f02941cd86791d0a107405f8b97086a2e7a05fc08109ba13641ff872d0e4e1a8c3648711069e) (q (ReplayFast.packedGroup 6 0xadc434401d804a08bc00e85250a72051c839401d8066007c012822f0a4a0074325867102220d84234811909f213d47c6819703320faa019c025045e00cc2ac8770806702e40198b2502321352012cb2500260092019c01d017a029405c8d2e804b158c034864a803300ec44280fd1326016446e80250032252c01989a70b3a172403882b3133a041c30380668067221400c894b0226009402c88dd1e3625ac7f0803b110a005433380731d2d0066012803b01fa264c00c89a1094201f44b58eff08f603f44c9803b00322684250802500b2237400a8f1b12d62234191823b0346256a00cc02500b2237401d8015104222140dc908312d6199c019895b0c12041c00c82a708f6174c7ae85990c461dec3738ea501da04f45c5899c803300ec304908312d6199c00a8821110a06e407e89930ebe1bc43aa862307f616644d382c3003100ce841896b004a016446e803b002a208444281b901fa264c11d821d0646267424a801b0066167467f82c3134d009602c88dd0076221407e8993002a2084059896b0cce0b8c4ad80b50476087449e8323133a027424a802500660dfc37986ef0e6a1b3c12582490c7e078c07889e7133100ce83b864d04ce08ec153847b033a0a8402a808f0065009600a8821013a00ec44280fd1326268401286570e860a9c36782d9033902d6442894b016600ec4b582e312b6199c00a882112fa042479240b380b2237401d8015104222140dc80fd13263c6c4d3807d12960acc7e7812280fb01642e188dc80e300ec00a8821110a06e407e89930b220acc7e780f305fa268202cc03b110a03f44c9805905ce0b944b5895b0316252c844863d134d016607e8993110a005441080591c7226840ef897c80b3221407e899301f2321401d801512d601c44ad810900b204ec4ce821d02023f8467f40718076221407e899312d6422c4d3866702a62c443fe84af01f204e41f180591fc200140b6403b81be25ac4d4800711ba221407e8993002a208403889a1177200ec4ad82a7008a3f82038c9a9024216d407e8993002a046c4ce8071029226641f9801100e601ec2098c1a80e326a400388dd01fa264c09080df12d6221407c801510420a9c161894b022601c4191810900fa02d44ad4071935204842da800711ba03f44c9811b133a125c00182a70cde221407c80150252184431981a7016601c44be412981be25ac44280fd132626a400388dd01f2005441081b912b6301c18189d48243048407e80868243037c23d800081bf26a43398121134e0c3c15389a9000e237407e89931c722684251888501f2037c08982bf1295042611d832281fb03f400a884d00f601cc1f78c1681fb041c00a80fd00e6042207ec4c5098603f2084c003021103f607e88dc821313844b5812911ba072471e89a902123c1c1978c008253138400a8bed064625ac600807d82a60054410823b00f903f671c80fd133a12dc09489a881fb0054410898712d626a41738153027603f40b486ad0dce08ec7584129802a261c71c896b05ce2084094895b04760c8c6874129811a199c0d983d4824738e44d04069833601a2083c023130d04160dd87371c3103f6058832312d6261c33380230631038e22a8f0880231734285850f0cde0cf4071882300562502004c009002207cc37240f5902623da077c525039503a653982b9142d03660ce826720ee07c46e8813e81a3182418240c589620e12035c2b902260eec0ee80cb1e7201ac37e4097893234f2011c0d1000e0344245801501b2008c07480f5018a12ac04b8889104a05140e4871d130201ec19580ee818b03d406880d900460054245888312ce207c7ab89a701fa25d41ed80c481fb03d406c812e81eb0364099802281df018c5f340e981b203a44cb8493133d03a62558499131d03664d484a5134226a424c80d102120bf44ce40d381e60bf2068c8dd01a212c44d440d181a2268446e84ad1326237424d899d0b82046a068c4a711b9033e2588fc905ce3b6a029c761059e000201bc0370ca2014a05dc2b305b902e600e83ee816f002408340298b9e00a2059c44318f902b605b836c813715a407440918ffe0234434403b8cda1ebc3a786f701f2128c0db84e71d9200ec05c87470e8a1aa4357812d030e0592039c8851042018c4be406d850e002c55b405997320b9c76c83fc808b43e484c85db0e2901061f78d2e806b0294192817b122d003e046800e8017050c0368525006a01cc02280090016086c0368005006a00e42b18041040e066c00f81050c9625d44bb860f00b101160368525006a0114039c2311d3614fc069864a808b002c0368005006a00e42b181050c962504292804512ee1e7c0388611043e090a036c00900162a1401c8035000a089c11c8073185e01b44698971002a023440d407380e600e401a80051d7a00d411380050012002c542823915b6234c00a8379103501ce01c80051a3501b66528bcd06e232b2002c015028600240058a85043600d401c80f3000a01b404d8fad06ae02b40398f09024617741a9863b04d215a449780a5168a00843408091081a1352010c021025e02cc04b409b806a0024005821b028600145428039013502ce4ad88dd095e0e1a04dc06d048601cc05985090bb607d42ba809b0a9502ce4978b45015202cc340884d1ba60ac2059cdd3035d02a687c871480db) (ReplayFast.packedGroup 6 0x340218a74801b19d41f08029002616cc1078f5f0e6200342e68486805301ac25b807d14ea183c33880731cf616cc0098193022e00a4077407380e64334047407d80d6026453184b700fa3d6404381c7142d021e4558a730cc6045401f82b901a6024a03ec8ab00e6010c50b40739fb601ae03b8a6d15c202c40394043807e242402181bb0cce186417c858106121bd400a8849018a290a021c1bb0cce00fc30c82f90b020c2437a86b30d1e242403e806b000e010c3be8a6c80d712bc0b54043921200fc03e850305f218640e783cb0376199c2c083090dde1b9c379876f0dbe1cd435486f70fae1f6420e8099096e298c1f08a7301d2258c0218f4d00c20fc40358f6104c62eb44fb407d9212290c0468077802a2122012c02514a205e2039c03f008101c604a800080db0f2c6b380bd1cc23a12034c1711fb100fe00a803f142e019e034897d0c7a158c066403f85f206bc01f88ab002600047f4806701d101a61a288bd058e1a0431e9065061a19143218193115629d44848a6d088a27dc45782df04c229cc37189d880cb004c14e405d8472089c00c40599902006202acd97007a1ca400980551f32013a02ac0130e5200e402a872900ba269c02c8239009a018e00a8fd880bb17844ff80598a52396a02acde9022d013e08b89ff0466269a022c567123500f669780f71b2e33546978b25043236ea016c00b0fa5001e4608007008a006404e8e391455001e00a804500320274515885700c2013c01e8ac9005a2b1c003891f1586029c2cc80ba809f00f4564802d158e011400c8007123e005442b89df1182027451582bf0316280417281390c12013c55d8e1304c20b54375868f07ee1a04561404f857601840d98e830da21a9201ec02d008a0064460809d145600f44ef80b3008a006404e8a2b158e013c050403d857e00f2016ca8314b6001c48f80551586129c00a885707ba011400c802d036601942de80c080ab011400c88c1013a41fc5154045808a28ac02a88bd1591015602a8ac7008a28ac0598007123e005442b88c1058e38e456188791d6a277c0c58a0080ab01141668a2a808b011403982a705f2001c48f801510ae230441380870ba601a40648a0300b228042ab82e1027201c456485b500221c52022c04501462b1a022c8c1008a2aec1748007123e005433580550de61bd436f876f00c64184036854d00fa2b22022c01510ae001c48f81b31182017456380550de61b7c0448077008a2a0a044c05d158e015437986df0dea23041748ac900da018e00a8857000e247c0d980770582018a036c8c1002a215c003891f036601dc01e806393be044c04480be80bb174402e8ac90cde41ea02ec2cb0c3201740638ac280bb2b24003891f014a2a1a02ac66b05f2005442b8007123e06cc03c8307013e3aca003c8c1000e2b2402a8a2b0cce005442b8a5b00da018c04e8019016a2b0c7b587470d52032c4ef82c100ba000205ac01500aa28ac04e801914b6215c03180071592199c05c82cb019e2aec08a80b501b22804171805d1d2d02d608a8a5b002a0154515885700c6001c564866713be209c7928e971d660b8c05a40cf80aa28ac04e801901720b2c063c6750ba21e0c2ab878e817301545158ac70572023a02ac0a1000e2b2403686651c863c6c4608ac71ed601543a340a19c722b0a02ac01510ae06e415f80a080870414741804300a901b600a806d10ad029e4608ac7158611141fb8a010e8e062c35489df0dc60acc80680a6816b08ec50040b39cfe005408e8856814b005406b885681470b2c00040a182ae277a04fc23b0739027615a808f80260002036ca5b07b62a0a022c08d019d00f603688c1024a2b1c15c803d008a2802036cfe7145500f6003891f007a001c0708cfe807b0be409782c102a601b42da85bf003e1154136803c8113215c04e89c1013e2a9478481e3047628040c481830112247c0478a2b058e1a047f38ac3088a2b22047c1830312215c04e89c1013e2a9411d8a011e12078c044891f0aee008c14482f905c2209c06a875f21ca2b2404d8ac6811301740038345159228ac33382e301aa0c1a03ec6f30dbe1bd41738857037e0ba417c807700fa277c04380bf022a2aec086904b0bba3acc0388a00810f027404f89c1049a2a9203ec6f30dbe416479c4077827204ec5008abf043a0f0407589de80b30b34515807705f23acc42b81bf0c5a2b24333830b0de61aa44608a5b038601643c18aba80ef215c4e0809d05f23acc0df82a700ba01cc48f862d15920b9c5cc88270dde174c0648a010c1204e40764073826a2b1a038c1bf0c120dec07686ee80bb0a9c721882700ba0a9c7218a2b118201a615a82b900322b1c033d0230ae2161a02ec2a71c8628ac00a8857037e001c5648eb311820ad400c805d140218241718e851a122ab461f83a31d55017615382f9104e230405182b9158d016656183df14b5015633382e920c23d940c685c70a3238ac299859b0eae1d646f686bd04121cec2b78088805b18f4097402383da3c22009c22b002a00b416380150026031c043822b210a00b2009c01500b2004c03b805500a20fbc3d48d2f04263a1419b80a5083a008c7a280da80b300541f7825900a20154429801880ab00542b180a1031d014600a80bc8047097c0118db8807707e4028805c80670b4c000402590da))) (q (q (ReplayFast.packedGroup 5 0x6c4458061001201bc4d683cb07ae1eac4df803b0105002600c80390012000c00d8019111601845ff8039057e062c72189af05ca0122004c10b00b50016002863d007100160098003000a2d1400b85d30012002c00284150c7a010431680030476049c034808114ed005e00280171bbe016200bc005000601b42dd8117000b001400b827d047a08ec01680b703361b0a00bc287047618f429385a90b6a180c3cf8003021e23bc0938040800b0a0400285b50505001611d863d000a03cc29289410f3e01e43a08003040e02ac08180208017002c3498017010901f61a9887680db374c01f4015802a01b2022c015008901ee00a8090804300540104079802a02ba037c01500dd01de00a8f1480eb005403a4073802a01fa034c0150b89019e00a85e480b700544d14043802a2192020c015123500e600a8322806b005470b4031802a2022013c0151059006e00a882e8023004c00a801d00360004270801100f6009c81f9032804f0054136804d1e2a05ec17a80f48037007400a806904da013478a8e17000e1d341e784590069004600e801100b63ee2008c3591f95003600a83ea800f004453a801300d61a0450b88ab00620034003803f148612ac02181c9004e16642d485b9003603444fb85110df600e400c804113b2067411f81f7150a398a020c8ab008201aa01cc03100d619d400985870bfd006e01385991156004c0358681142e004453a8043037600c47f482b5003203644fb82e30035009e455801300d61a0450b801114ea199c0188675007e052453181150072009c7f440398116024a008c8ab00d600c4009800d000e00fc71e890901f2019c50b85b50292298c08a8011023629a40fd813b030a024c7f482b5045a0062018ca730062285c33580731212004c0068007007e22ac86680f90b46024c6418a63022627648258e1313ee1f2413e82e107c600e46a5842b1a9d00c671c808f00e62424539800d000e29b425181b7108a1d1435788ab01f20aec159801913b2062c4fb8031117a29d2039c013011e390c8664041822638f453a88ab037600fc333830b0de61aa400a884900c204c200dc00d000e00fc5c58e3d14d229d424a801a8053005405e8040801b00340408077001a29b401f8ae11a5d00360398a75098601cc53a8671148613d40068e39142e00a4534807d1212126c539803f219a01e437a869d0d6604ec1e58015109205a404682e1018627dc11d89b880e738e450b807d121200a4534803f093a01ca03ec03f1c7a29d4262802914d2025c521400d805229a401f8f591212003424584c314ea01cc71c8a1680e706d4173846e801b3d6427088ab142e) (ReplayFast.packedGroup 4 0x208a004c015001a15a4307811b00120ec484e869e801319c400f811b0c1e00840138e850ad2004c00589b3112a076407d85df0a8a1154003c23300121d34003400b802a002c08d80e30019002e00a800b002600347848f8d04ee004403e80a88017004c00a8671001a008c2bb882300ae002a013c5c1004e226c00a40278ad2004c36a4015803e004c00a8b3f011e005c23d40218a4e017a00fc5b50cde1d6c009852506c1006e20e8036802f004c01540158d02000a008cddf0095002e0088238800b38e4001c003001600142ab8013003e24fc04d864a8017004c38c80038026002c001852b0a4a047c119804d00e9000e00980031fce15aa001c003002640cc000400b8052158c0018013007e014c7f380811e5e0b143d880ac8007005c00980030a5614b4120805100520204027803f015a0db40f481ef00ee002a001c01700d6005400d80030102369a00dc013002a01ac00b823303de020402380631b4d0056035801700260054119903f03e2056400d8e12802b004c001808106da0ca400a805518ce00f469780450ace390c03d88b680373bdc4904017803a0192005c013047200bc01a8242800b001401440098026002400582570031002e00c8005008600c415d80008013006401c8e39001207f40134009807238e400280430032)) (q (ReplayFast.packedGroup 3 0xa2c00c8073006a09b40268005005e08ec7978200800b090c8118e208003001c00a8001097213cc0138e3d0026023c31880050cf2007c00b8a230ec20fe403380250012003a003c013000d00262ca8e1301ca07542094007850e18c4000c01f004e19c471e8013000a15a40048007071e13e4588819500020bd401980e70049001e003800b0c4e193400a800d00221c541a98021004e00243388569002a0034008869f01fe0014009801f003601c2010c0110e2a15240098671026e0a8a005c569002a0034008869f0ce20ecc1e4400780221c540138e850026002c00f86710c6600842a380dd000d0046338850f054a) (ReplayFast.packedGroup 0 0xc000864b002601745ed8005003a01dc0268294800b004c0018001003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25069 : (runProg 6 (evenMask 217) (s25069,get4 s25069 0) p25069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h44 h56 h70 h76 h82 h86 h88 h90 h94 h100 h102 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88) u94 94)
  have u118 := (R (R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88) u94 94)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u117 := (R u118 (R u113 (R u85 Z2733 85) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s25069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4740 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z969 u81 81),(R (R Z5690 u56 56) u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2105,(R Z6835 u94 94),Z2105,Z2105⟩,(R Z3123 u108 108)⟩,⟨⟨(R u1 Z201 1),(R (R Z4928 u76 76) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5798 u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2342,(R Z7094 u88 88),Z2342,Z2342⟩,Z3320⟩,⟨⟨Z492,(R Z5150 u100 100),Z492,Z492⟩,⟨Z1624,(R Z6066 u70 70),Z1624,Z1624⟩,⟨(R u49 Z2511 49),(R Z7502 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3637⟩,⟨⟨(R u15 Z727 15),(R Z5276 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1893,Z6608,Z1893,Z1893⟩,⟨(R u49 Z2921 49),(R Z7714 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4781 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,(R (R (R Z5722 u56 56) u102 102) u120 120),Z987,Z987⟩,⟨Z2142,(R (R Z6875 u44 44) u108 108),Z2142,Z2142⟩,(R Z3198 u54 54)⟩,⟨⟨(R u15 Z320 15),(R Z5010 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R Z5816 u102 102),Z1390,Z1390⟩,⟨Z2360,(R (R Z7203 u82 82) u88 88),Z2360,Z2360⟩,Z3418⟩,⟨⟨(R u79 Z556 79),Z5177,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7530 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3691⟩,⟨⟨(R u79 Z749 79),(R (R Z5307 u56 56) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1939,(R (R Z6676 u44 44) u108 108),Z1939,Z1939⟩,⟨(R Z2990 u26 26),(R (R Z7760 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4852,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1063 85),(R (R Z5757 u100 100) u102 102),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z2179,(R (R Z6949 u70 70) u88 88),Z2179,Z2179⟩,(R u63 Z3247 63)⟩,⟨⟨Z376,(R (R (R Z5039 u56 56) u76 76) u120 120),Z376,Z376⟩,⟨(R u90 Z1422 90),Z5845,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2384,(R (R Z7245 u82 82) u94 94),Z2384,Z2384⟩,Z3489⟩,⟨⟨(R u79 Z646 79),Z5236,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1771,(R (R (R Z6382 u44 44) u88 88) u108 108),Z1771,Z1771⟩,⟨(R u113 Z2632 113),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨(R u15 Z767 15),(R (R Z5491 u56 56) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2024,Z6738,Z2024,Z2024⟩,⟨(R u90 Z3010 90),(R (R Z7833 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R Z4895 u56 56) u120 120),Z158,Z158⟩,⟨Z1235,(R Z5775 u100 100),Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R Z7009 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3264⟩,⟨⟨(R u65 Z434 65),Z5072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R Z5974 u88 88),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7309 u88 88) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3578⟩,⟨⟨Z691,(R Z5258 u100 100),Z691,Z691⟩,⟨Z1819,Z6535,Z1819,Z1819⟩,⟨(R Z2697 u100 100),(R (R Z7662 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3830⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5636,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2051 u56 56),Z6776,(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z3071,(R Z4608 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R (R Z5706 u56 56) u120 120),Z973,Z973⟩,⟨Z2110,(R (R Z6843 u44 44) u108 108),Z2110,Z2110⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z238 65),(R Z4936 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R Z5803 u102 102),Z1341,Z1341⟩,⟨Z2347,(R (R Z7153 u44 44) u108 108),Z2347,Z2347⟩,Z3327⟩,⟨⟨(R u90 Z504 90),(R (R (R Z5154 u56 56) u100 100) u120 120),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1630,(R (R (R Z6083 u44 44) u70 70) u108 108),Z1630,Z1630⟩,⟨(R u113 Z2525 113),(R (R Z7512 u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3644⟩,⟨⟨(R u15 Z732 15),(R Z5283 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1918 u102 102) u117 117),Z6614,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u113 Z2946 113),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4804 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z5730,Z1004,Z1004⟩,⟨Z2146,(R (R Z6887 u70 70) u88 88),Z2146,Z2146⟩,(R u118 Z3211 118)⟩,⟨⟨(R u79 Z335 79),(R (R Z5017 u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,Z5824,Z1399,Z1399⟩,⟨Z2364,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2364,Z2364⟩,Z3434⟩,⟨⟨Z586,(R (R Z5187 u56 56) u120 120),Z586,Z586⟩,⟨Z1712,(R Z6212 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z7539 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3703⟩,⟨⟨(R u79 Z754 79),(R (R Z5311 u56 56) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,(R (R Z6686 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u90 Z2995 90),Z7779,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4865 u56 56) u100 100) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u21 21),(R Z5761 u100 100),(R Z1150 u21 21),(R Z1150 u21 21)⟩,⟨(R Z2183 u108 108),(R (R (R Z6966 u44 44) u70 70) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨Z386,(R (R (R Z5051 u56 56) u76 76) u120 120),Z386,Z386⟩,⟨(R u90 Z1433 90),(R (R Z5851 u56 56) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2393,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2393,Z2393⟩,Z3496⟩,⟨⟨(R u79 Z657 79),Z5241,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1775,(R (R Z6430 u44 44) u108 108),Z1775,Z1775⟩,⟨(R u113 Z2636 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩,⟨⟨(R u79 Z788 79),(R (R Z5507 u56 56) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z6747,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R (R Z7847 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4904 u76 76),Z163,Z163⟩,⟨(R u90 Z1264 90),(R (R (R Z5780 u56 56) u100 100) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,(R Z7018 u70 70),Z2295,Z2295⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5124 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5994,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u44 44),Z7336,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3591⟩,⟨⟨Z695,Z5264,Z695,Z695⟩,⟨Z1825,Z6548,Z1825,Z1825⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z7673 u44 44) u108 108),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3854⟩,⟨⟨Z948,(R (R Z5651 u56 56) u120 120),Z948,Z948⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6799 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R Z3094 u44 44),(R (R Z4640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R Z5710 u100 100),Z978,Z978⟩,⟨Z2128,(R (R Z6851 u44 44) u108 108),Z2128,Z2128⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z4982 u76 76) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1369,(R Z5807 u102 102),Z1369,Z1369⟩,⟨Z2352,(R (R Z7164 u44 44) u108 108),Z2352,Z2352⟩,Z3357⟩,⟨⟨(R u15 Z517 15),(R Z5159 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1655 u94 94),(R Z6115 u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z7519 u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3665⟩,⟨⟨(R u15 Z741 15),Z5294,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1925,(R (R Z6636 u44 44) u108 108),Z1925,Z1925⟩,⟨(R u113 Z2955 113),Z7741,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5747 u56 56) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2156,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2156,Z2156⟩,(R u118 Z3220 118)⟩,⟨⟨Z353,(R (R Z5022 u76 76) u102 102),Z353,Z353⟩,⟨Z1403,(R (R Z5829 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2368,(R (R Z7216 u82 82) u94 94),Z2368,Z2368⟩,Z3454⟩,⟨⟨(R Z590 u44 44),Z5209,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1737,(R Z6220 u82 82),Z1737,Z1737⟩,⟨Z2594,(R Z7548 u88 88),Z2594,Z2594⟩,Z3716⟩,⟨⟨(R u15 Z759 15),(R Z5454 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2006,(R (R Z6714 u70 70) u82 82),Z2006,Z2006⟩,⟨Z3002,Z7799,Z3002,Z3002⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1171 85),(R Z5766 u100 100),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z2188 u108 108),(R (R (R Z6977 u44 44) u70 70) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z5062,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1447,(R (R Z5860 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2399 u102 102),(R (R (R Z7267 u44 44) u82 82) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3545⟩,⟨⟨Z669,(R Z5248 u100 100),Z669,Z669⟩,⟨Z1791,(R (R Z6473 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2667,Z7643,Z2667,Z2667⟩,Z3765⟩,⟨⟨(R Z810 u76 76),Z5601,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2034,(R (R Z6753 u82 82) u94 94),Z2034,Z2034⟩,(R u127 Z3050 127),(R Z4560 u100 100)⟩⟩,⟨⟨⟨Z179,(R Z4917 u76 76),Z179,Z179⟩,⟨(R u90 Z1271 90),(R Z5785 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2326,(R (R (R Z7030 u44 44) u70 70) u108 108),Z2326,Z2326⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z452 65),Z5136,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6010 u44 44) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2494,(R (R Z7372 u44 44) u108 108),Z2494,Z2494⟩,Z3615⟩,⟨⟨Z710,(R (R Z5268 u100 100) u102 102),Z710,Z710⟩,⟨Z1834,Z6555,Z1834,Z1834⟩,⟨(R u63 Z2826 63),(R Z7689 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩,⟨⟨Z952,(R (R Z5663 u100 100) u102 102),Z952,Z952⟩,⟨Z2083,(R (R Z6813 u44 44) u108 108),Z2083,Z2083⟩,Z3108,(R (R Z4684 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,(R Z5715 u100 100),Z983,Z983⟩,⟨Z2134,Z6866,Z2134,Z2134⟩,Z3177⟩,⟨⟨(R Z273 u22 22),(R (R Z5002 u76 76) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1381,(R (R (R Z5811 u56 56) u102 102) u120 120),Z1381,Z1381⟩,⟨Z2356,(R Z7181 u82 82),Z2356,Z2356⟩,Z3380⟩,⟨⟨(R u15 Z531 15),(R Z5164 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z7525 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3680⟩,⟨⟨(R u79 Z745 79),(R (R Z5300 u56 56) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,(R (R Z6656 u44 44) u108 108),Z1931,Z1931⟩,⟨Z2965,Z7750,Z2965,Z2965⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4838,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5752,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2169,(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),Z2169,Z2169⟩,(R u63 Z3235 63)⟩,⟨⟨Z365,(R (R Z5027 u76 76) u102 102),Z365,Z365⟩,⟨Z1413,Z5839,Z1413,Z1413⟩,⟨Z2377,(R Z7235 u82 82),Z2377,Z2377⟩,Z3463⟩,⟨⟨(R u15 Z621 15),Z5215,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u100 100),(R (R Z6276 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2621 113),(R Z7553 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3735⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5470 u56 56) u100 100) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,(R Z6727 u70 70),Z2015,Z2015⟩,⟨(R u90 Z3006 90),(R (R Z7823 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4889,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R Z5770 u100 100),Z1190,Z1190⟩,⟨(R Z2214 u44 44),(R Z6994 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3259 127)⟩,⟨⟨Z406,Z5068,Z406,Z406⟩,⟨(R u85 Z1490 85),(R (R Z5870 u56 56) u120 120),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3560⟩,⟨⟨Z682,Z5254,Z682,Z682⟩,⟨(R Z1813 u100 100),(R Z6495 u94 94),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2688,Z7649,Z2688,Z2688⟩,Z3794⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5614 u56 56) u100 100) u120 120),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2041,(R Z6761 u82 82),Z2041,Z2041⟩,(R u127 Z3061 127),(R (R (R Z4579 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4924 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1317 90),(R Z5792 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2330,(R Z7085 u88 88),Z2330,Z2330⟩,(R u127 Z3300 127)⟩,⟨⟨Z472,Z5146,Z472,Z472⟩,⟨Z1606,Z6019,Z1606,Z1606⟩,⟨(R Z2503 u108 108),(R (R Z7389 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3620⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5272 u100 100),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1873,(R (R Z6582 u44 44) u108 108),Z1873,Z1873⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7696 u94 94),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z3868⟩,⟨⟨(R Z964 u81 81),(R Z5670 u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2089,(R (R Z6824 u44 44) u108 108),Z2089,Z2089⟩,Z3119,(R (R Z4724 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4742 u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R Z5699 u56 56) u120 120),Z970,Z970⟩,⟨Z2107,Z6839,Z2107,Z2107⟩,(R u63 Z3125 63)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R Z4930 u76 76),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R (R Z5799 u56 56) u102 102) u120 120),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2343,(R (R Z7113 u44 44) u108 108),Z2343,Z2343⟩,Z3324⟩,⟨⟨(R u90 Z495 90),(R Z5151 u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1627,(R Z6067 u70 70),Z1627,Z1627⟩,⟨(R u49 Z2514 49),(R Z7505 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3639⟩,⟨⟨(R u15 Z728 15),(R Z5277 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R (R Z6610 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u49 Z2932 49),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R Z5723 u102 102),Z988,Z988⟩,⟨Z2143,(R (R Z6877 u44 44) u108 108),Z2143,Z2143⟩,Z3200⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,Z5817,Z1392,Z1392⟩,⟨Z2361,(R (R (R Z7204 u82 82) u88 88) u94 94),Z2361,Z2361⟩,Z3420⟩,⟨⟨(R u79 Z557 79),Z5181,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6196 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7532 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3697⟩,⟨⟨(R u79 Z750 79),Z5308,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R (R Z6678 u44 44) u108 108),Z1942,Z1942⟩,⟨(R Z2991 u26 26),(R (R Z7762 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4856 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R (R (R Z5758 u56 56) u100 100) u102 102) u120 120),(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R u85 (R Z1075 u81 81) 85) u117 117)⟩,⟨Z2180,(R (R Z6951 u70 70) u88 88),Z2180,Z2180⟩,(R u127 Z3248 127)⟩,⟨⟨Z377,(R Z5040 u76 76),Z377,Z377⟩,⟨(R u90 Z1424 90),(R (R Z5847 u56 56) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2386,(R (R Z7247 u82 82) u94 94),Z2386,Z2386⟩,Z3491⟩,⟨⟨(R u79 Z647 79),(R Z5237 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1772,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1772,Z1772⟩,⟨(R u113 Z2633 113),(R Z7563 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩,⟨⟨(R u15 Z768 15),(R (R Z5500 u56 56) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2025,Z6742,Z2025,Z2025⟩,⟨(R u90 Z3011 90),(R (R Z7836 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R Z4480 u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z4898 u56 56) u120 120),Z159,Z159⟩,⟨(R Z1259 u26 26),(R (R (R Z5776 u56 56) u100 100) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2238 u108 108),(R (R (R Z7011 u44 44) u70 70) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5099 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z5982,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7310 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3579⟩,⟨⟨Z692,(R Z5259 u102 102),Z692,Z692⟩,⟨Z1821,Z6539,Z1821,Z1821⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7668 u44 44) u108 108),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3847⟩,⟨⟨Z917,(R (R Z5640 u56 56) u120 120),Z917,Z917⟩,⟨Z2052,(R Z6794 u88 88),Z2052,Z2052⟩,Z3075,(R (R (R Z4612 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4749 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,Z5707,Z974,Z974⟩,⟨Z2115,Z6845,Z2115,Z2115⟩,(R u63 Z3140 63)⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R (R (R Z4963 u56 56) u76 76) u120 120),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1343,(R (R (R Z5804 u56 56) u102 102) u120 120),Z1343,Z1343⟩,⟨Z2348,Z7154,Z2348,Z2348⟩,Z3333⟩,⟨⟨(R u90 Z505 90),(R Z5155 u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1631,(R (R (R Z6084 u44 44) u70 70) u108 108),Z1631,Z1631⟩,⟨(R u113 Z2527 113),(R (R Z7513 u88 88) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3654⟩,⟨⟨(R u15 Z734 15),(R Z5284 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1919 u102 102),Z6616,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),Z7734,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z5735 u56 56) u120 120),Z1005,Z1005⟩,⟨Z2153,(R (R (R Z6896 u44 44) u70 70) u108 108),Z2153,Z2153⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5018 u56 56) u76 76) u100 100) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R (R Z5825 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2365,(R (R Z7211 u82 82) u88 88),Z2365,Z2365⟩,Z3437⟩,⟨⟨(R Z587 u44 44),(R (R Z5190 u56 56) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1723,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1723,Z1723⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3704⟩,⟨⟨(R u79 Z755 79),Z5312,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,(R (R Z6687 u44 44) u108 108),Z2001,Z2001⟩,⟨Z2997,(R (R Z7787 u44 44) u108 108),Z2997,Z2997⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4868 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u21 21),(R Z5763 u100 100),(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨(R Z2184 u108 108),(R Z6972 u70 70),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨Z397,(R (R (R Z5054 u56 56) u76 76) u120 120),Z397,Z397⟩,⟨(R u90 Z1435 90),Z5853,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2395 u102 102),(R Z7254 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3498⟩,⟨⟨(R u79 Z658 79),(R (R Z5244 u56 56) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R Z6451 u94 94),Z1786,Z1786⟩,⟨Z2645,(R Z7633 u94 94),Z2645,Z2645⟩,Z3762⟩,⟨⟨(R u79 Z792 79),(R (R Z5595 u56 56) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2030,(R Z6748 u82 82),Z2030,Z2030⟩,(R u63 Z3037 63),(R (R Z4544 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4908 u76 76),Z164,Z164⟩,⟨(R u90 Z1265 90),(R Z5781 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,(R (R (R Z7022 u44 44) u70 70) u108 108),Z2300,Z2300⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z447 65),Z5125,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6007,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2477 u44 44),(R (R Z7338 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3595⟩,⟨⟨Z696,(R (R Z5265 u56 56) u120 120),Z696,Z696⟩,⟨Z1828,(R (R Z6550 u44 44) u108 108),Z1828,Z1828⟩,⟨(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R Z7678 u44 44) u108 108),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120)⟩,Z3858⟩,⟨⟨Z949,(R Z5653 u100 100),Z949,Z949⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R Z3096 u44 44),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4765 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5711 u100 100),Z980,Z980⟩,⟨Z2130,Z6853,Z2130,Z2130⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4988 u56 56) u76 76) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1370,(R (R (R Z5808 u56 56) u102 102) u120 120),Z1370,Z1370⟩,⟨Z2353,(R (R Z7166 u44 44) u108 108),Z2353,Z2353⟩,Z3372⟩,⟨⟨(R u15 Z518 15),(R Z5160 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6150 u44 44) u108 108),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2537 113),(R Z7522 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3666⟩,⟨⟨(R u79 Z742 79),(R (R Z5295 u56 56) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1926,Z6650,Z1926,Z1926⟩,⟨(R u113 Z2956 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5749,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2158 u44 44),(R (R Z6907 u70 70) u82 82),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3226 u94 94)⟩,⟨⟨Z356,(R (R Z5024 u76 76) u102 102),Z356,Z356⟩,⟨Z1404,(R (R Z5832 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2370,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2370,Z2370⟩,Z3456⟩,⟨⟨(R Z591 u44 44),Z5211,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6222 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z7549 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3718⟩,⟨⟨(R u15 Z760 15),(R Z5455 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,(R (R Z6720 u70 70) u94 94),Z2007,Z2007⟩,⟨Z3003,(R (R Z7808 u44 44) u108 108),Z3003,Z3003⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4880 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R Z5767 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R (R Z6982 u70 70) u94 94),Z2189,Z2189⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5063 u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1454,(R (R Z5861 u56 56) u120 120),Z1454,Z1454⟩,⟨(R Z2400 u102 102),(R Z7269 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3546⟩,⟨⟨Z671,(R Z5249 u102 102),Z671,Z671⟩,⟨Z1808,(R (R Z6474 u44 44) u108 108),Z1808,Z1808⟩,⟨(R Z2670 u56 56),Z7644,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5605 u56 56) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2035,(R Z6757 u82 82),Z2035,Z2035⟩,(R u127 Z3051 127),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4918 u56 56) u76 76) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1273,(R (R (R Z5786 u56 56) u100 100) u120 120),Z1273,Z1273⟩,⟨Z2327,(R (R Z7039 u82 82) u88 88),Z2327,Z2327⟩,(R u127 Z3294 127)⟩,⟨⟨Z459,(R Z5138 u100 100),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6011 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2495,Z7374,Z2495,Z2495⟩,Z3616⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5269 u100 100),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1837,Z6558,Z1837,Z1837⟩,⟨(R u127 Z2849 127),(R Z7690 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3863⟩,⟨⟨Z960,(R Z5665 u100 100),Z960,Z960⟩,⟨Z2084,Z6819,Z2084,Z2084⟩,Z3112,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4774 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R Z5716 u100 100),Z984,Z984⟩,⟨Z2135,(R (R Z6869 u44 44) u108 108),Z2135,Z2135⟩,Z3183⟩,⟨⟨Z300,(R (R Z5003 u76 76) u102 102),Z300,Z300⟩,⟨Z1382,(R Z5812 u102 102),Z1382,Z1382⟩,⟨Z2357,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2357,Z2357⟩,Z3395⟩,⟨⟨(R u79 Z550 79),Z5166,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6184 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3682⟩,⟨⟨(R u79 Z746 79),Z5303,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z6670,Z1933,Z1933⟩,⟨Z2966,Z7751,Z2966,Z2966⟩,(R (R (R Z4109 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4846 u56 56) u120 120),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u86 (R u85 Z1051 85) 86),(R (R Z5754 u100 100) u102 102),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨Z2170,(R (R Z6914 u70 70) u82 82),Z2170,Z2170⟩,(R u63 Z3237 63)⟩,⟨⟨Z366,(R Z5030 u76 76),Z366,Z366⟩,⟨Z1414,(R (R Z5840 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2378,(R (R Z7238 u82 82) u94 94),Z2378,Z2378⟩,Z3465⟩,⟨⟨(R u15 Z622 15),Z5218,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u102 102),(R Z6371 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),(R Z7556 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3739⟩,⟨⟨(R u15 Z764 15),(R Z5471 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2016,(R Z6730 u70 70),Z2016,Z2016⟩,⟨(R u90 Z3007 90),(R (R Z7824 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨Z139,Z4890,Z139,Z139⟩,⟨Z1199,(R (R (R Z5771 u56 56) u100 100) u120 120),Z1199,Z1199⟩,⟨Z2229,(R (R (R Z6996 u44 44) u70 70) u108 108),Z2229,Z2229⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z415 1),Z5069,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1491 85),(R (R Z5872 u56 56) u120 120),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3561⟩,⟨⟨Z688,(R (R Z5255 u56 56) u120 120),Z688,Z688⟩,⟨(R Z1814 u100 100),(R (R (R Z6514 u44 44) u94 94) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7655 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3799⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5622 u56 56) u102 102) u120 120),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2043,Z6772,Z2043,Z2043⟩,(R u127 Z3062 127),(R (R (R Z4580 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4925 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1318 90),(R (R (R Z5793 u56 56) u102 102) u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2338,(R Z7088 u88 88),Z2338,Z2338⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z483 u26 26),Z5147,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1617,Z6028,Z1617,Z1617⟩,⟨Z2504,(R Z7491 u88 88),Z2504,Z2504⟩,Z3632⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5273 u100 100),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1874,(R (R Z6583 u44 44) u108 108),Z1874,Z1874⟩,⟨Z2912,(R (R (R Z7700 u44 44) u94 94) u108 108),Z2912,Z2912⟩,Z3873⟩,⟨⟨(R Z965 u81 81),(R Z5671 u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2090,Z6826,Z2090,Z2090⟩,(R Z3120 u108 108),(R (R Z4728 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4744 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R (R Z5702 u56 56) u120 120),Z971,Z971⟩,⟨Z2108,Z6841,Z2108,Z2108⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4934 u56 56) u76 76) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5801 u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2344,(R (R (R Z7123 u44 44) u94 94) u108 108),Z2344,Z2344⟩,Z3325⟩,⟨⟨(R u90 Z502 90),(R Z5152 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1628,(R Z6074 u70 70),Z1628,Z1628⟩,⟨(R u49 Z2518 49),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3641⟩,⟨⟨(R u15 Z730 15),(R Z5281 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R (R Z6611 u44 44) u108 108),Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5726,Z989,Z989⟩,⟨Z2144,Z6878,Z2144,Z2144⟩,(R Z3201 u54 54)⟩,⟨⟨(R u79 Z331 79),(R (R Z5013 u76 76) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R (R Z5820 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2362,(R (R Z7205 u82 82) u88 88),Z2362,Z2362⟩,Z3432⟩,⟨⟨(R Z562 u76 76),(R (R Z5184 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3699⟩,⟨⟨(R u79 Z751 79),Z5309,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1945 u54 54),(R (R Z6679 u44 44) u108 108),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2992,(R (R Z7771 u44 44) u108 108),Z2992,Z2992⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4857,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,(R (R Z5759 u100 100) u102 102),Z1129,Z1129⟩,⟨Z2181,(R (R (R (R Z6954 u44 44) u70 70) u88 88) u108 108),Z2181,Z2181⟩,(R u127 Z3249 127)⟩,⟨⟨Z378,(R (R (R Z5044 u56 56) u76 76) u120 120),Z378,Z378⟩,⟨Z1425,Z5848,Z1425,Z1425⟩,⟨Z2387,(R Z7249 u82 82),Z2387,Z2387⟩,Z3493⟩,⟨⟨(R u79 Z648 79),(R Z5238 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1773,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1773,Z1773⟩,⟨(R u113 Z2634 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩,⟨⟨(R u79 Z786 79),(R (R Z5503 u56 56) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2027,(R (R Z6743 u44 44) u108 108),Z2027,Z2027⟩,⟨Z3012,(R (R Z7843 u44 44) u108 108),Z3012,Z3012⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z4901 u56 56) u120 120),Z160,Z160⟩,⟨(R Z1260 u26 26),(R Z5778 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2240 u108 108),(R Z7012 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z440 65),Z5101,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z5990,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7313 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3585⟩,⟨⟨Z693,Z5260,Z693,Z693⟩,⟨Z1822,Z6540,Z1822,Z1822⟩,⟨(R (R Z2699 u100 100) u120 120),Z7669,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3848⟩,⟨⟨Z935,(R (R Z5647 u56 56) u120 120),Z935,Z935⟩,⟨Z2065,(R (R Z6795 u88 88) u94 94),Z2065,Z2065⟩,Z3082,(R Z4620 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4755,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R Z5708 u100 100) u102 102),Z976,Z976⟩,⟨Z2116,Z6847,Z2116,Z2116⟩,(R u127 Z3151 127)⟩,⟨⟨Z262,(R Z4980 u76 76),Z262,Z262⟩,⟨Z1364,(R Z5805 u102 102),Z1364,Z1364⟩,⟨Z2350,(R (R Z7158 u44 44) u108 108),Z2350,Z2350⟩,Z3341⟩,⟨⟨(R Z507 u76 76),(R Z5156 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6091 u70 70),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3656⟩,⟨⟨(R u15 Z735 15),(R (R Z5289 u56 56) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6630,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u113 Z2952 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4040 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z5736,Z1006,Z1006⟩,⟨Z2154,(R (R Z6901 u70 70) u82 82),Z2154,Z2154⟩,Z3215⟩,⟨⟨(R u79 Z343 79),(R (R Z5019 u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,Z5827,Z1401,Z1401⟩,⟨Z2366,(R (R Z7212 u82 82) u88 88),Z2366,Z2366⟩,Z3451⟩,⟨⟨(R Z588 u44 44),(R (R Z5191 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1735,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1735,Z1735⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7542 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3706⟩,⟨⟨(R u79 Z757 79),(R (R Z5440 u56 56) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,(R (R Z6688 u44 44) u108 108),Z2002,Z2002⟩,⟨(R u90 Z2998 90),(R (R Z7788 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z4180 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4872 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1167 85),(R Z5764 u100 100),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R Z2185 u108 108),(R Z6974 u70 70),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R Z5055 u56 56) u76 76) u120 120),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1438,(R (R Z5854 u56 56) u120 120),Z1438,Z1438⟩,⟨(R Z2396 u102 102),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3500⟩,⟨⟨(R u79 Z659 79),Z5245,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z6455,Z1788,Z1788⟩,⟨Z2647,(R (R (R Z7638 u44 44) u94 94) u108 108),Z2647,Z2647⟩,Z3763⟩,⟨⟨(R u79 Z793 79),(R Z5598 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2031,(R (R Z6750 u82 82) u88 88),Z2031,Z2031⟩,(R u127 Z3045 127),Z4548⟩⟩,⟨⟨⟨Z165,(R Z4910 u76 76),Z165,Z165⟩,⟨(R u90 Z1267 90),(R (R (R Z5783 u56 56) u100 100) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,(R (R (R Z7027 u44 44) u70 70) u108 108),Z2318,Z2318⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z449 65),(R Z5128 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6008,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R (R Z7357 u44 44) u108 108),Z2478,Z2478⟩,Z3613⟩,⟨⟨Z697,Z5266,Z697,Z697⟩,⟨Z1830,(R (R Z6551 u44 44) u108 108),Z1830,Z1830⟩,⟨Z2806,(R (R Z7679 u44 44) u108 108),Z2806,Z2806⟩,Z3859⟩,⟨⟨Z950,(R (R Z5660 u56 56) u120 120),Z950,Z950⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6802 u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3099,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R Z5713 u100 100),Z981,Z981⟩,⟨Z2131,(R (R Z6858 u44 44) u108 108),Z2131,Z2131⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z271 u22 22),(R Z4989 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1375,(R Z5809 u102 102),Z1375,Z1375⟩,⟨Z2354,(R Z7178 u82 82),Z2354,Z2354⟩,Z3375⟩,⟨⟨(R u15 Z519 15),(R Z5161 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1657 u88 88),(R (R Z6151 u44 44) u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u117 117),(R Z7523 u88 88),(R (R u113 (R Z2540 u81 81) 113) u117 117),(R (R u113 (R Z2540 u81 81) 113) u117 117)⟩,Z3670⟩,⟨⟨(R u79 Z743 79),Z5296,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1928,(R (R Z6654 u44 44) u108 108),Z1928,Z1928⟩,⟨(R u113 Z2958 113),Z7744,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4835 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5750 u56 56) u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2167,(R (R Z6909 u70 70) u82 82),Z2167,Z2167⟩,(R u63 Z3232 63)⟩,⟨⟨Z359,(R (R Z5025 u76 76) u102 102),Z359,Z359⟩,⟨Z1411,Z5833,Z1411,Z1411⟩,⟨Z2371,(R Z7231 u82 82),Z2371,Z2371⟩,Z3458⟩,⟨⟨Z618,(R Z5212 u100 100),Z618,Z618⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6274 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),(R Z7551 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3719⟩,⟨⟨(R u15 Z761 15),Z5457,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R Z6721 u70 70),Z2009,Z2009⟩,⟨(R u90 Z3004 90),(R (R Z7809 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R Z5768 u100 100),Z1187,Z1187⟩,⟨(R Z2211 u44 44),(R (R (R (R Z6987 u44 44) u70 70) u94 94) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z404 u88 88),(R Z5064 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1470,(R (R Z5863 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2401,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2401,Z2401⟩,Z3547⟩,⟨⟨Z676,Z5251,Z676,Z676⟩,⟨Z1809,(R (R Z6475 u44 44) u108 108),Z1809,Z1809⟩,⟨Z2671,Z7645,Z2671,Z2671⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5606,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2037,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2037,Z2037⟩,(R u127 Z3056 127),(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4919 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1280,(R (R (R Z5787 u56 56) u100 100) u120 120),Z1280,Z1280⟩,⟨Z2328,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2328,Z2328⟩,(R u127 Z3296 127)⟩,⟨⟨Z460,Z5144,Z460,Z460⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6012 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2501 u108 108),(R (R Z7378 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3618⟩,⟨⟨(R Z719 u70 70),(R Z5270 u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1843 u44 44),Z6559,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 Z2850 127),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3864⟩,⟨⟨Z961,(R Z5668 u100 100),Z961,Z961⟩,⟨Z2086,Z6820,Z2086,Z2086⟩,Z3115,(R (R Z4700 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4775 u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z985,(R Z5718 u102 102),Z985,Z985⟩,⟨Z2136,Z6873,Z2136,Z2136⟩,Z3184⟩,⟨⟨(R u15 Z308 15),(R Z5008 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R (R (R Z5814 u56 56) u102 102) u120 120),Z1388,Z1388⟩,⟨Z2358,(R Z7185 u82 82),Z2358,Z2358⟩,Z3397⟩,⟨⟨(R u79 Z551 79),(R (R Z5169 u56 56) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6191 u82 82) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z7527 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3683⟩,⟨⟨(R u79 Z747 79),(R (R Z5304 u56 56) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1935,(R (R Z6674 u44 44) u108 108),Z1935,Z1935⟩,⟨Z2977,(R (R Z7754 u44 44) u108 108),Z2977,Z2977⟩,(R (R (R Z4111 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4849 u100 100),Z88,Z88⟩,⟨(R u86 (R u85 Z1052 85) 86),(R (R Z5755 u100 100) u102 102),(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,⟨Z2171,(R Z6929 u70 70),Z2171,Z2171⟩,(R u63 Z3239 63)⟩,⟨⟨Z369,(R Z5032 u76 76),Z369,Z369⟩,⟨(R Z1416 u26 26),Z5843,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2380,(R (R Z7240 u82 82) u94 94),Z2380,Z2380⟩,Z3467⟩,⟨⟨(R u15 Z634 15),(R (R Z5219 u56 56) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z6374 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3742⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5478 u56 56) u102 102) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2019,(R Z6731 u82 82),Z2019,Z2019⟩,⟨Z3008,(R (R Z7826 u44 44) u108 108),Z3008,Z3008⟩,Z4444⟩⟩,⟨⟨⟨Z141,(R (R Z4891 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1203 u22 22),(R Z5773 u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2230,(R Z6997 u70 70),Z2230,Z2230⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5070 u56 56) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1493 85),(R Z5955 u70 70),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3572⟩,⟨⟨Z689,Z5256,Z689,Z689⟩,⟨(R Z1815 u100 100),(R (R (R Z6515 u44 44) u94 94) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2695 u120 120),Z7657,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3800⟩,⟨⟨(R Z887 u22 22),(R Z5623 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2045,(R (R Z6774 u44 44) u108 108),Z2045,Z2045⟩,(R u127 Z3063 127),(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4926 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1324 90),(R Z5796 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2339,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2339,Z2339⟩,Z3317⟩,⟨⟨(R Z484 u26 26),(R (R Z5148 u100 100) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1620,(R Z6031 u70 70),Z1620,Z1620⟩,⟨(R Z2505 u108 108),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3633⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z5274 u56 56) u100 100) u120 120),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1879,(R (R Z6584 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u49 Z2917 49),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3874⟩,⟨⟨(R Z966 u81 81),(R (R (R Z5677 u56 56) u102 102) u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2093,(R Z6829 u94 94),Z2093,Z2093⟩,(R Z3121 u108 108),(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4747 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R (R Z5705 u56 56) u120 120),Z972,Z972⟩,⟨Z2109,Z6842,Z2109,Z2109⟩,(R u63 Z3127 63)⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R Z4935 u76 76),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5802 u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2345,(R (R Z7132 u44 44) u108 108),Z2345,Z2345⟩,Z3326⟩,⟨⟨Z503,(R Z5153 u100 100),Z503,Z503⟩,⟨Z1629,(R (R (R Z6082 u44 44) u70 70) u108 108),Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z7509 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5282 u56 56) u102 102) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R (R Z6612 u44 44) u108 108),Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4803 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R Z5729 u56 56) u120 120),Z990,Z990⟩,⟨Z2145,(R (R Z6884 u70 70) u82 82),Z2145,Z2145⟩,(R u118 Z3208 118)⟩,⟨⟨(R u79 Z334 79),(R (R Z5015 u76 76) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,Z5821,Z1394,Z1394⟩,⟨Z2363,(R (R Z7208 u82 82) u88 88),Z2363,Z2363⟩,Z3433⟩,⟨⟨Z579,Z5186,Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6206 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z7536 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3701⟩,⟨⟨(R u79 Z752 79),(R (R Z5310 u56 56) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R Z6680 u44 44) u108 108),Z1977,Z1977⟩,⟨Z2994,(R (R Z7777 u44 44) u108 108),Z2994,Z2994⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4859 u100 100) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,(R (R Z5760 u100 100) u102 102),Z1135,Z1135⟩,⟨Z2182,(R (R Z6955 u70 70) u88 88),Z2182,Z2182⟩,(R u127 Z3250 127)⟩,⟨⟨Z379,(R (R (R Z5048 u56 56) u76 76) u120 120),Z379,Z379⟩,⟨(R u90 Z1431 90),(R (R Z5850 u56 56) u120 120),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2390,(R Z7250 u82 82),Z2390,Z2390⟩,Z3495⟩,⟨⟨(R u79 Z656 79),Z5240,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1774,Z6422,Z1774,Z1774⟩,⟨(R u113 Z2635 113),(R Z7578 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩,⟨⟨(R u79 Z787 79),(R (R Z5506 u56 56) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2028,Z6744,Z2028,Z2028⟩,⟨(R u63 Z3024 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z4902 u56 56) u120 120),Z161,Z161⟩,⟨(R u90 Z1262 90),(R Z5779 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2241,Z2241⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z441 65),Z5116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,Z5991,Z1516,Z1516⟩,⟨Z2454,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2454,Z2454⟩,Z3589⟩,⟨⟨Z694,Z5261,Z694,Z694⟩,⟨Z1824,Z6547,Z1824,Z1824⟩,⟨(R u49 Z2717 49),Z7670,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3849⟩,⟨⟨Z941,(R (R Z5650 u56 56) u120 120),Z941,Z941⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6796 u88 88),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z3086,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R Z5709 u100 100),Z977,Z977⟩,⟨Z2121,Z6849,Z2121,Z2121⟩,(R u127 Z3153 127)⟩,⟨⟨Z265,(R (R Z4981 u76 76) u100 100),Z265,Z265⟩,⟨Z1366,(R Z5806 u102 102),Z1366,Z1366⟩,⟨Z2351,(R (R Z7163 u44 44) u108 108),Z2351,Z2351⟩,Z3352⟩,⟨⟨Z512,(R Z5158 u102 102),Z512,Z512⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6103 u82 82),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z7518 u88 88) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3661⟩,⟨⟨(R u15 Z737 15),Z5293,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z6635 u44 44) u108 108),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u113 Z2953 113),Z7738,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4810 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R (R Z5744 u56 56) u120 120),Z1016,Z1016⟩,⟨Z2155,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2155,Z2155⟩,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z346 79),(R (R Z5021 u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,Z5828,Z1402,Z1402⟩,⟨Z2367,(R (R Z7214 u82 82) u88 88),Z2367,Z2367⟩,Z3452⟩,⟨⟨(R Z589 u44 44),Z5192,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1736,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3708⟩,⟨⟨Z758,(R (R Z5451 u56 56) u120 120),Z758,Z758⟩,⟨Z2004,(R Z6713 u70 70),Z2004,Z2004⟩,⟨(R u90 Z3001 90),(R (R Z7798 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4873 u56 56) u102 102) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1168 85),(R (R (R Z5765 u56 56) u100 100) u120 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R Z2186 u108 108),(R Z6975 u70 70),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z401 u70 70),Z5061,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1445 u76 76),(R (R Z5857 u56 56) u120 120),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2398 u102 102),(R Z7265 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),Z5247,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,Z6466,Z1789,Z1789⟩,⟨Z2661,(R Z7642 u94 94),Z2661,Z2661⟩,Z3764⟩,⟨⟨(R u79 Z794 79),(R Z5599 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2032,(R Z6752 u82 82),Z2032,Z2032⟩,(R u127 Z3049 127),(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨Z173,(R (R Z4911 u76 76) u100 100),Z173,Z173⟩,⟨(R u90 Z1268 90),(R Z5784 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,(R (R (R Z7028 u44 44) u70 70) u108 108),Z2319,Z2319⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5135 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6009 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2479 u44 44),Z7359,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3614⟩,⟨⟨Z704,Z5267,Z704,Z704⟩,⟨Z1831,(R (R Z6552 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u63 Z2820 63),(R (R Z7681 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3860⟩,⟨⟨Z951,Z5661,Z951,Z951⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6803 u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3106,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4772,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R (R Z5714 u56 56) u100 100) u120 120),Z982,Z982⟩,⟨Z2133,(R (R Z6864 u44 44) u108 108),Z2133,Z2133⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4999 u56 56) u76 76) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1376,(R Z5810 u102 102),Z1376,Z1376⟩,⟨Z2355,(R Z7180 u82 82),Z2355,Z2355⟩,Z3378⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5162 u56 56) u102 102) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1659,(R (R Z6152 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2541,(R Z7524 u88 88),Z2541,Z2541⟩,Z3672⟩,⟨⟨(R u79 Z744 79),Z5297,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,(R (R Z6655 u44 44) u108 108),Z1929,Z1929⟩,⟨Z2961,(R (R Z7749 u44 44) u108 108),Z2961,Z2961⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R (R Z5751 u56 56) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2168,(R (R Z6910 u70 70) u82 82),Z2168,Z2168⟩,(R u63 Z3233 63)⟩,⟨⟨Z360,(R (R (R (R Z5026 u56 56) u76 76) u102 102) u120 120),Z360,Z360⟩,⟨Z1412,(R (R Z5835 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2375,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2375,Z2375⟩,Z3460⟩,⟨⟨(R u15 Z619 15),(R Z5213 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6275 u44 44) u108 108),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3722⟩,⟨⟨(R u15 Z762 15),(R (R Z5461 u56 56) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,(R (R (R Z6726 u44 44) u70 70) u108 108),Z2010,Z2010⟩,⟨Z3005,(R (R Z7818 u44 44) u108 108),Z3005,Z3005⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4886 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1188,(R Z5769 u100 100),Z1188,Z1188⟩,⟨(R Z2212 u44 44),(R Z6993 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5066,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1471 u21 21),(R (R Z5869 u56 56) u120 120),(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7275 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3553⟩,⟨⟨Z681,Z5252,Z681,Z681⟩,⟨(R Z1812 u100 100),(R (R Z6476 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R (R Z7647 u44 44) u108 108),Z2682,Z2682⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5611 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,(R Z6760 u82 82),Z2039,Z2039⟩,(R u127 Z3057 127),(R (R (R Z4577 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4922 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1287 u81 81),(R Z5791 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2329,(R (R Z7084 u88 88) u94 94),Z2329,Z2329⟩,(R u127 Z3297 127)⟩,⟨⟨Z463,(R (R Z5145 u56 56) u120 120),Z463,Z463⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6015,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2502 u108 108),Z7380,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3619⟩,⟨⟨(R Z720 u94 94),(R Z5271 u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z7694 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩,⟨⟨Z963,(R (R (R Z5669 u56 56) u100 100) u120 120),Z963,Z963⟩,⟨Z2087,Z6822,Z2087,Z2087⟩,(R Z3118 u108 108),(R (R Z4712 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4777,Z35,Z35⟩,⟨Z986,(R Z5721 u102 102),Z986,Z986⟩,⟨Z2141,(R (R Z6874 u44 44) u108 108),Z2141,Z2141⟩,Z3196⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5009 u56 56) u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,(R (R (R Z5815 u56 56) u102 102) u120 120),Z1389,Z1389⟩,⟨Z2359,(R (R Z7202 u82 82) u88 88),Z2359,Z2359⟩,Z3417⟩,⟨⟨(R u79 Z555 79),(R (R Z5175 u56 56) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z7528 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3688⟩,⟨⟨(R u79 Z748 79),Z5306,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1937,(R (R Z6675 u44 44) u108 108),Z1937,Z1937⟩,⟨(R Z2989 u26 26),(R (R Z7759 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R (R Z4112 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4850 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 (R u85 Z1057 85) 86),(R (R Z5756 u100 100) u102 102),(R u86 (R u85 Z1057 85) 86),(R u86 (R u85 Z1057 85) 86)⟩,⟨Z2172,(R (R (R Z6948 u70 70) u88 88) u94 94),Z2172,Z2172⟩,(R u63 Z3241 63)⟩,⟨⟨Z372,(R (R (R Z5033 u56 56) u76 76) u120 120),Z372,Z372⟩,⟨(R u90 Z1421 90),(R (R Z5844 u56 56) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2381,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z2381,Z2381⟩,Z3488⟩,⟨⟨(R u79 Z645 79),Z5220,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,(R Z6379 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2624 113),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3749⟩,⟨⟨(R u15 Z766 15),(R (R Z5485 u56 56) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2022,(R Z6737 u94 94),Z2022,Z2022⟩,⟨(R u90 Z3009 90),Z7827,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4448⟩⟩,⟨⟨⟨Z150,Z4894,Z150,Z150⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5774 u100 100),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R Z2236 u108 108),(R (R (R Z7004 u44 44) u70 70) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z426 1),Z5071,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1496 u94 94),(R Z5962 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3575⟩,⟨⟨Z690,Z5257,Z690,Z690⟩,⟨Z1817,Z6534,Z1817,Z1817⟩,⟨(R (R Z2696 u100 100) u120 120),Z7660,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3823⟩,⟨⟨(R Z888 u26 26),(R (R Z5635 u56 56) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2048,Z6775,Z2048,Z2048⟩,Z3068,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z4927 u76 76) u100 100),Z194,Z194⟩,⟨(R u90 Z1330 90),(R Z5797 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2340,(R Z7091 u88 88),Z2340,Z2340⟩,Z3318⟩,⟨⟨(R u90 Z491 90),(R Z5149 u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1621,(R (R Z6035 u70 70) u82 82),Z1621,Z1621⟩,⟨(R u49 Z2510 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3635⟩,⟨⟨(R u15 Z726 15),(R Z5275 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1891,Z6591,Z1891,Z1891⟩,⟨(R u49 Z2920 49),(R (R (R Z7713 u44 44) u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨(R Z967 u81 81),(R (R Z5684 u56 56) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2104,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2104,Z2104⟩,(R Z3122 u108 108),(R Z4734 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25069 ok25069)
