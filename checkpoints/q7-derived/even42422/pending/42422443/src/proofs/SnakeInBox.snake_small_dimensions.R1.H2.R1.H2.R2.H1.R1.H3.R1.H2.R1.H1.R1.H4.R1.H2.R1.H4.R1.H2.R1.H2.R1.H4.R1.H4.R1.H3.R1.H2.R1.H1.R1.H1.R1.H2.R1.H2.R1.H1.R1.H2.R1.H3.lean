import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8560036922513145774088) (lf 57349)) (node (lf 778267) (lf 16107462768) (lf 1044938474622779440) (lf 778267)) (node (lf 16980091067) (lf 864783491727261736) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 860285394489851912) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098951421956) (lf 3490127) (lf 7453313345080875483148) (lf 9740061028098951421956)) (node (lf 26940786663461) (lf 819734300642934800) (lf 7305793462074738245692) (lf 26940786663461)) (node (lf 58829174317131) (lf 116559910174766) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960495) (lf 891794096455729172) (lf 7449960495) (lf 7449960495))) (node (node (lf 44533509398537) (lf 3506559) (lf 7231952420594004721684) (lf 44533509398537)) (node (lf 62125695688745) (lf 783712100156669976) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605361377491) (lf 954863182198439990) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 111057050353712) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 864783498371137576) (lf 909830483788398628) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 783712100559470620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 16912449612) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 936857580520210502) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3195187) (lf 9002812823478508863496) (lf 1204363)) (node (lf 1318945) (lf 117660831383638) (lf 990906273405468720) (lf 1318945)) (node (lf 35738222010417) (lf 113260972589096) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 1044909887320743944) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3293529) (lf 7674755338759085572108) (lf 13624254603)) (node (lf 31339370061833) (lf 837748700628860944) (lf 7674755369545411149892) (lf 31339370061833)) (node (lf 51132458688525) (lf 1135002771931463726) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323209264) (lf 105015306240036) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 936836693155233928) (lf 13087408144) (lf 7674728321559367811092) (lf 936836693155233928)) (node (lf 63225878470707) (lf 1080959575597105176) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820693) (lf 119859250413626) (lf 6241820693) (lf 6241820693)) (node (lf 8255135803) (lf 936846585403932722) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 828753594659766310) (lf 10537361555)) (node (lf 66524816023605) (lf 954848888547082268) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 131956025983066) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105585) (lf 1044949469739343952) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630814725) (lf 3326269) (lf 8560235080896750436360) (lf 4630814725)) (node (lf 417827) (lf 1080943082922508304) (lf 9002902918560800620594) (lf 417827)) (node (lf 614467) (lf 8855392010868080934952) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 828739303625916428) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9887797112474035109892) (lf 3178857) (lf 882786895388770324) (lf 9887797112474035109892)) (node (lf 58827831894059) (lf 113259361976336) (lf 9003002014245277368400) (lf 58827831894059)) (node (lf 131405666967695) (lf 954868679756480564) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 120952655151140) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 107214866432024) (lf 1044926379994693668) (lf 12013756563)) (node (lf 64325255864371) (lf 102259682131992) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 113262583201856) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020102025499227422780) (lf 1044940129259290680) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51131384569869) (lf 138551552344116) (lf 9002857875967457067046) (lf 51131384569869)) (node (lf 33539064487979) (lf 8855301932278463594524) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1080983764853276748) (lf 778331) (lf 778331)) (node (lf 3260681) (lf 6789032397843495747592) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1098955282677268492) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 756683905725431824) (lf 8560172056890246201400) (lf 88859811120685952419553314)) (node (lf 1026937276495052932) (lf 819750797746552878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 1098983321835044876) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3408249) (lf 882786895388868628) (lf 9731956871)) (node (lf 12617859212) (lf 927820696129224720) (lf 12617859212) (lf 12617859212)) (node (lf 1513271052884099088) (lf 963883575726948404) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 112434676557187077582389332) (lf 936842187357421610) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670547) (lf 138551552344088) (lf 882803388063301668) (lf 117108525670547)) (node (lf 64324987297813) (lf 116553870311448) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885333) (lf 8855392024062220468288) (lf 8120885333) (lf 8120885333)) (node (lf 1056891) (lf 1098981670956818492) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 927847087293972544) (lf 936846584397054000) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 85769960652828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1080981566367072342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 765686706262540296) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 9002776794681489833992) (lf 155659)) (node (lf 86441664369572614215221262) (lf 16913031292) (lf 936856480001851440) (lf 86441664369572614215221262)) (node (lf 16980091037) (lf 954855485616848936) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 882810539452432392) (lf 7852564549) (lf 7852564549))) (node (node (lf 79174032212100) (lf 3244369) (lf 9002839847275296391180) (lf 79174032212100)) (node (lf 31339370061863) (lf 79169937899536) (lf 8560172059089269456956) (lf 31339370061863)) (node (lf 99740291233317385788735498) (lf 11677925422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 936830092729516052) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072136) (lf 734172510832263184) (lf 7748461254658811691028) (lf 82209907429036952849072136)) (node (lf 35737416572945) (lf 963856087935844376) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 100063611813942) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 120952655151152) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 92369916100648) (lf 909834881834975268) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 95667980976156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820241098) (lf 131955220676686) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1958079) (lf 1044943978019749958) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8560117987306438590472) (lf 1597587)) (node (lf 2214797329) (lf 138551552344184) (lf 1099005860212703280) (lf 2214797329)) (node (lf 96718788228421268288176160) (lf 131952670539816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638257831) (lf 860268902083624972) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3473755) (lf 9002920912068589207564) (lf 13624369291)) (node (lf 101716168335497) (lf 8855274904083629555728) (lf 8560226106682844512324) (lf 101716168335497)) (node (lf 51132458639373) (lf 100060658843700) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194321) (lf 105015977410596) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812111379) (lf 954852740864573456) (lf 9002902902068126203924) (lf 1812111379)) (node (lf 102816619585683) (lf 105557411659800) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 963872580610654266) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 1044932977064927282) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 100066497314868) (lf 936839987327270950) (lf 12550627475)) (node (lf 66524816023593) (lf 819740899189112860) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043740) (lf 138554572243056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3187075) (lf 1044950569250971730) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 666609713080860684) (lf 10000375941)) (node (lf 10773132748219717271556) (lf 702640710196887568) (lf 9003001997752602951730) (lf 10773132748219717271556)) (node (lf 1663171) (lf 1134999473396580392) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 882782499154460684) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720901) (lf 3285391) (lf 1098959680723779604) (lf 86321394720901)) (node (lf 90068884532267569981440010) (lf 131951059927056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071971074416656582) (lf 13825065012) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577880275) (lf 134148203995172) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 5100560408) (lf 1098971775351734308) (lf 1220629)) (node (lf 29140480991253) (lf 105558217064472) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 131954281152576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067245757) (lf 882810542942093372) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 100066497855542) (lf 1098971775351783466) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 113260167282716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832771233) (lf 138546787582028) (lf 14832771233) (lf 14832771233)) (node (lf 3244301) (lf 6124985639985762959368) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 846753699786522636) (lf 13355835527)) (node (lf 96218610196615) (lf 7895963147455695224848) (lf 7674755362948341383224) (lf 96218610196615)) (node (lf 12027736546106338197510) (lf 8043618181331607306286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 747678908379611156) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3219847) (lf 990873288056373268) (lf 13892706443)) (node (lf 91277957943850287122169870) (lf 954842293893496848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 1135023662652096564) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 1098983323848310826) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558702747794) (lf 864780749122306076) (lf 990889780730806308) (lf 116558702747794)) (node (lf 31339772796967) (lf 8053686296) (lf 31339772796967) (lf 31339772796967)) (node (lf 189124053745748) (lf 8855419045659984740416) (lf 189124053745748) (lf 189124053745748)) (node (lf 1007735) (lf 909834883244310596) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730837) (lf 107215269593152) (lf 891813885987192880) (lf 121508719730837)) (node (lf 68723839311931) (lf 8043708243428550230044) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 12818571300) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 846751500763168776) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 882780298319101960) (lf 1138821)) (node (lf 1564833) (lf 116561319460940) (lf 1098986069003108400) (lf 1564833)) (node (lf 516155) (lf 7600896320263237877800) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 909832137216704520) (lf 16443580645) (lf 16443580645))) (node (node (lf 92368641532036) (lf 3195219) (lf 7748479264659274694668) (lf 92368641532036)) (node (lf 57728185999399) (lf 1134986279256490000) (lf 7674755365147364638780) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 95665565302830) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 1044940126843371540) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 89619861766160) (lf 7231970434992514236436) (lf 114908697059465)) (node (lf 11215908654132681310224) (lf 11274616856) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852433491) (lf 1080963974181027894) (lf 7852433491) (lf 7852433491)) (node (lf 8121131065) (lf 134148203995184) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410057) (lf 864786796906020910) (lf 1098987168514752548) (lf 3825410057)) (node (lf 66524279136309) (lf 8855220867485170778140) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 119860995244116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067569) (lf 936859779543466058) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 9002857859474782650376) (lf 1409359877)) (node (lf 12953329821) (lf 79168327057424) (lf 7674674294856513683506) (lf 12953329821)) (node (lf 869299194305118368) (lf 981877083783921704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 747674510333100044) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3244381) (lf 9002956940865608237068) (lf 15944059559947)) (node (lf 101166412513416) (lf 864770298393133072) (lf 9003002007648207601732) (lf 101166412513416)) (node (lf 44535523139655) (lf 864793387331960884) (lf 44535523139655) (lf 44535523139655)) (node (lf 17248952529) (lf 108864469516324) (lf 17248952529) (lf 17248952529))) (node (node (lf 5570256915) (lf 107212048367632) (lf 9002956945263654748180) (lf 5570256915)) (node (lf 837769598262853778) (lf 131948911951896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 7896134307331279798330) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 882810542673657912) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 1335348) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 106115288719529) (lf 102265050841116) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053766869) (lf 113257751363660) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 1044956066809110620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3547567) (lf 9002677717688710758412) (lf 1105927)) (node (lf 10773348927598900822020) (lf 85771570872336) (lf 7674692312553558081592) (lf 10773348927598900822020)) (node (lf 11953868503918561476612) (lf 11677368366) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131957033582760) (lf 909804096918732812) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1171471) (lf 3482023) (lf 6936723450620822208532) (lf 1171471)) (node (lf 12550758539) (lf 963849490866470928) (lf 12550758539) (lf 12550758539)) (node (lf 1071970524325265550) (lf 16107044916) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16309182643) (lf 1098969576328912934) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 113260637044760) (lf 107756703318052) (lf 46732801155093)) (node (lf 33538930286613) (lf 13825064984) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839151175) (lf 963875879145537600) (lf 5839151175) (lf 5839151175)) (node (lf 141304224719069) (lf 909830485197799484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186389) (lf 13087752250) (lf 7231970447087142141994) (lf 103914386186389)) (node (lf 138001394393267) (lf 131951865233436) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752254009504) (lf 8043744299713359953998) (lf 140752254009504) (lf 140752254009504)) (node (lf 3457297) (lf 6789068426640514777096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3260747) (lf 990868890009862156) (lf 1122313)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 7748569360841078079544) (lf 100617059360903)) (node (lf 127008023044231) (lf 864786791067549742) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980517093) (lf 860285395295158292) (lf 16980517093) (lf 16980517093))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 6936777493816350752788) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 963849493148254224) (lf 131403384971407) (lf 131403384971407)) (node (lf 102157552558725185994768402) (lf 864791189114060854) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908754132) (lf 105015708942384) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1237015) (lf 954870333855924252) (lf 882806686598234148) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1080980466318344216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 9298239982621621616704) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 990899682979577924) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939732) (lf 13825761358) (lf 990893079265738800) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 1080949680529866780) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 630578720997998600) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 936823494652755976) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1044909887320358920) (lf 1138823)) (node (lf 1237135) (lf 963883580894396494) (lf 990902974870536240) (lf 1237135)) (node (lf 1564859) (lf 7822284270745919422504) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 945830694914506760) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3342675) (lf 7674728317161321299980) (lf 5033517067)) (node (lf 57727649128485) (lf 8043600150440423374864) (lf 8560226102284798001212) (lf 57727649128485)) (node (lf 51132727140427) (lf 8855401021365870575662) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974385) (lf 105014769303588) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817673) (lf 837759150552727568) (lf 7748479269057321205780) (lf 114909770817673)) (node (lf 11216124835161333628944) (lf 837765192095219736) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 46734814781461) (lf 8855301948771138011194) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615723) (lf 882803389875388466) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378251) (lf 107214061273134) (lf 1098992666072973348) (lf 1946378251)) (node (lf 31339772715033) (lf 837755296490618908) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 119861129461846) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 1098989372571549770) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 8560199052099731406856) (lf 2483134469)) (node (lf 1581217) (lf 9663873040) (lf 7674692309255023198258) (lf 1581217)) (node (lf 1153027620231119008) (lf 7822347321140702724136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 76972189679628) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3514795) (lf 81367081975828) (lf 42333143965709)) (node (lf 1044936279962468488) (lf 8855301925681393827856) (lf 9002947967751213940810) (lf 1044936279962468488)) (node (lf 131405666967755) (lf 1080966172666970164) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 114355585286180) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 107212852920344) (lf 801731996492808228) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 100060658843672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 981886981401952314) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329235005) (lf 909828286174543928) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143888187405) (lf 13086851124) (lf 7231970444888118886438) (lf 18143888187405)) (node (lf 12416630952) (lf 9297996768450533867548) (lf 12416630952) (lf 12416630952)) (node (lf 14832803997) (lf 1135023662652096588) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1099005860212703327) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 846753699786424332) (lf 4764803079)) (node (lf 30239724199943) (lf 8855139796094808195088) (lf 7453367412465659838520) (lf 30239724199943)) (node (lf 125358554259650) (lf 1135002771930906670) (lf 125358554259650) (lf 125358554259650)) (node (lf 1958123) (lf 990896930777956364) (lf 1958123) (lf 1958123))) (node (node (lf 3154239495) (lf 3277173) (lf 9002776801278559600660) (lf 3154239495)) (node (lf 12684976269) (lf 1134986279256686608) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434513) (lf 116553870311476) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 882798991828877354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371656237074) (lf 131954482479128) (lf 127550328537124) (lf 83418980840616371656237074)) (node (lf 64325255864341) (lf 16107044888) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211594469526) (lf 1135012667535753280) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980549821) (lf 990896933999181884) (lf 16980549821) (lf 16980549821))) (node (node (lf 121508719730843) (lf 12885426211) (lf 9003056036550084984874) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 954848888547278876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 981897976518230094) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 7674512142180183867400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 9002812825677532119052) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 7895990169053459496976) (lf 8560235107285029503032) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 8855301942174068244526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554573144292) (lf 860290892853379092) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 44533509398543) (lf 3359103) (lf 7748434233061047418900) (lf 44533509398543)) (node (lf 1071961176664260750) (lf 9298140877041540218896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 117659958689846) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 107764957872176) (lf 2023543) (lf 2023543))) (node (node (lf 3691175943) (lf 783718705078321192) (lf 990893079265738788) (lf 3691175943)) (node (lf 135802102669491) (lf 92369446043676) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 14362001484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 1098986074036666436) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 14362632278) (lf 891816085010481200) (lf 270363)) (node (lf 11658900736126696718364) (lf 95668786282536) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925283) (lf 105012487553032) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 747672308155727880) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 9002758780282980319240) (lf 155653)) (node (lf 188431) (lf 1335416) (lf 1098981670956531760) (lf 188431)) (node (lf 12953559197) (lf 11274715176) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 801715506838388744) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454791) (lf 3539279) (lf 7674674273965792755724) (lf 92918464454791)) (node (lf 31338833174565) (lf 837748699420852240) (lf 7453367414664683094076) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 117659421818926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 909832138022010900) (lf 7449731119) (lf 7449731119))) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 7305739396888977145876) (lf 82208726765350394861289480)) (node (lf 35737416622097) (lf 864776894657298456) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056162730178) (lf 963870381587398710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 114354578513968) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 878307491728326696) (lf 936852081955274788) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 6715398554930970476572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 116562057658446) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 945864779774967878) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3309875) (lf 6936804508817045258248) (lf 1335435)) (node (lf 2214830105) (lf 1135026965952036954) (lf 1044949469739221040) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 116559507521576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040927463) (lf 1098953083654234120) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3342681) (lf 7748542315054057996300) (lf 11476787339)) (node (lf 57728186064937) (lf 7822257235954015617040) (lf 8117477227315245695044) (lf 57728186064937)) (node (lf 51132727140421) (lf 837769590141796404) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323012656) (lf 97862910623780) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 936836693155217544) (lf 89619861962768) (lf 7748515297854340235284) (lf 936836693155217544)) (node (lf 92484965266054652776169490) (lf 95665565057048) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852433477) (lf 131953878499386) (lf 7852433477) (lf 7852433477)) (node (lf 16980599027) (lf 945860937054306354) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 95668451344430) (lf 846767993437683750) (lf 10537361547)) (node (lf 31339638497305) (lf 1080949679992504348) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718491165) (lf 14630715482) (lf 68725718491165) (lf 68725718491165)) (node (lf 17248952513) (lf 1098992666073096272) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9002956938666584981512) (lf 9463472261)) (node (lf 1368227) (lf 79172890460176) (lf 9002920932959310135346) (lf 1368227)) (node (lf 680003) (lf 954855488033030184) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 860290892316508172) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 86321394720907) (lf 3211625) (lf 891794094777729044) (lf 86321394720907)) (node (lf 10994520702000933650442) (lf 116557896908816) (lf 9003056057440805912656) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 1080969471201902644) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 127556167467044) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 107215269134360) (lf 1098969576328445988) (lf 14161240211)) (node (lf 33538661834789) (lf 1080966172666970136) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364932) (lf 116561118134336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050675216444) (lf 1044936275599810616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85835946946058649289785356) (lf 878307492667850806) (lf 7674728331454972461094) (lf 85835946946058649289785356)) (node (lf 32439015923739) (lf 864776898415689756) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1135026961187029068) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 6936606350433440595976) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 6789149493632830849036) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 9002893914660080746552) (lf 88859811084653856798556166)) (node (lf 56630687883271) (lf 9297978763947629002798) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 1098955282677751820) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3449251) (lf 891794094777827348) (lf 11745239183)) (node (lf 1433647) (lf 7896161305839299887120) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 981897974504865844) (lf 16174948559) (lf 16174948559)) (node (lf 112434676557187077582389300) (lf 945860936517435434) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 117108525670533) (lf 756694358065217564) (lf 891810587452260388) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 117653516156952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167513) (lf 954868682172563520) (lf 5839167513) (lf 5839167513)) (node (lf 1056887) (lf 891820491177246788) (lf 1056887) (lf 1056887))) (node (node (lf 121508719763613) (lf 1080969474624847936) (lf 1098976173398310960) (lf 121508719763613)) (node (lf 1548349) (lf 1134992876326453276) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 9298239994716249522262) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 74770012209160) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 801715503818473480) (lf 286739)) (node (lf 1319067) (lf 113260637044812) (lf 945863679390810160) (lf 1319067)) (node (lf 1135012671898730652) (lf 1080956277062271016) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 882780300131205128) (lf 7852564517) (lf 7852564517))) (node (node (lf 756683911430455428) (lf 3293521) (lf 7231970430594467725324) (lf 756683911430455428)) (node (lf 26940786663433) (lf 954842291477315600) (lf 9002893916859104002108) (lf 26940786663433)) (node (lf 129207314800843) (lf 138550143057966) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 945860935041040404) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849055752) (lf 756694357259911184) (lf 8117396136133673811988) (lf 82209907429036952849055752)) (node (lf 62126769446953) (lf 1080949679992307736) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1135007169977614390) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 127556167467056) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677893641) (lf 1080956280485314600) (lf 936856480001851428) (lf 1677893641)) (node (lf 1515577) (lf 783712102170083356) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 13825409102) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058960071049406) (lf 1044943972181205062) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 9002839845076273135624) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 702640708586242064) (lf 6936804531906789441586) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 11275272232) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911047) (lf 666609717040283660) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3490139) (lf 8117504218126684389388) (lf 13624500363)) (node (lf 128105521160359) (lf 837748703581650960) (lf 9002947964452679057476) (lf 128105521160359)) (node (lf 12249052440094493458500) (lf 954863182198259764) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507192074449) (lf 103360468844580) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 954870333050617872) (lf 9002920916466635718676) (lf 3422724115)) (node (lf 133603213631667) (lf 426008) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 1080966172667117626) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 1098983324385181746) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 102265520603188) (lf 1044926379994775590) (lf 14698111123)) (node (lf 66524816023577) (lf 8855256896282189807644) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853205) (lf 16912449656) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 1098993770618060882) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 666609713886167052) (lf 13221601413)) (node (lf 10773348927599102173218) (lf 6715317483540607893520) (lf 9003056040948131495986) (lf 10773348927599102173218)) (node (lf 1728707) (lf 819750793317351470) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 891817738975625228) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940485) (lf 3375473) (lf 747678905225494548) (lf 9731940485)) (node (lf 12550791339) (lf 9664659472) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 14227767348) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880243) (lf 860288695038050342) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 10939367448) (lf 97859890708516) (lf 29139004465171)) (node (lf 64324987412517) (lf 1080969471201902616) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 12885884992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599005) (lf 882808887433527356) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663780156267462668) (lf 107214598504502) (lf 6936777505910978658346) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 116558702215196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181671632) (lf 7896161339924160348238) (lf 17181671632) (lf 17181671632)) (node (lf 3293453) (lf 6272559592575707807752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 882782497342357516) (lf 11208417415)) (node (lf 127005338443943) (lf 8855193839290336739344) (lf 8117477220718175928376) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 837765196256067630) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517099) (lf 860280997248581652) (lf 16980517099) (lf 16980517099))) (node (node (lf 11745222791) (lf 3375485) (lf 1044916484390125588) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 9298113855443775946768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131955422773392) (lf 1135039055815114804) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104664461525) (lf 1098971775352168490) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558232961156) (lf 10940022812) (lf 1044932977064558628) (lf 116558232961156)) (node (lf 65424633258007) (lf 138546787221528) (lf 65424633258007) (lf 65424633258007)) (node (lf 189121772027928) (lf 981890279936835648) (lf 189121772027928) (lf 189121772027928)) (node (lf 1007727) (lf 936856481008582724) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 1135012670153392192) (lf 909828284765110320) (lf 121508719730829)) (node (lf 33539064504349) (lf 954848890963263516) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 127556167467103) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 882780298319003656) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 891787497708060680) (lf 1204357)) (node (lf 1269911) (lf 119859854393420) (lf 936857579513495600) (lf 1269911)) (node (lf 516151) (lf 837761897721184296) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 909801897895477256) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3227987) (lf 8560136003903971360780) (lf 1138699)) (node (lf 57727112241161) (lf 100065222246416) (lf 7748542341442337062972) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 8043708253324154880046) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 1044916484390510612) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417976457) (lf 107212047810576) (lf 7305757411287486660628) (lf 88520417976457)) (node (lf 11216124835161333678120) (lf 92364077334552) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704933397) (lf 9298239977124063477814) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 860288695843356722) (lf 8121032761) (lf 8121032761))) (node (node (lf 84626873552489231146975240) (lf 878307492130979886) (lf 936859778536783908) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 783712105122873372) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 131955623329876) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 990902981514461258) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 7674728314962298044424) (lf 2483101701)) (node (lf 1319069) (lf 819734300642705424) (lf 8117396152626348228658) (lf 1319069)) (node (lf 1153027620231151800) (lf 1080956277062467624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 860280996711710732) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626571) (lf 3277149) (lf 9003056020057410568204) (lf 42332338626571)) (node (lf 127555698237606) (lf 7822284257551779889168) (lf 9003056050843736145988) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 12482723892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 108858027065380) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 9003001981259928535060) (lf 5570453523)) (node (lf 1089973376620322978) (lf 8053489688) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 8855392020763685584954) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 882806688410271800) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 548916) (lf 7231952430489609371686) (lf 8043618171440365453450)) (node (lf 105565532897448) (lf 837755297698627612) (lf 105565532897448) (lf 105565532897448)) (node (lf 121510733455517) (lf 963886874261880908) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 1098999268176199772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 76969035464716) (lf 1006706695)) (node (lf 1368103) (lf 702640711807500304) (lf 8560136028093227171896) (lf 1368103)) (node (lf 11953940561512599404548) (lf 95662612316206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033566376) (lf 936825694683004940) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 3154255887) (lf 3539313) (lf 9002758786880050085908) (lf 3154255887)) (node (lf 15772115115) (lf 981863889644388368) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 983092) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 93464864096298) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 113262784528408) (lf 108856349163556) (lf 46732801187861)) (node (lf 64325524332597) (lf 14227767320) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 981890277923455040) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050845) (lf 936852082962071612) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506572230805) (lf 102265520750650) (lf 7305757423382114566186) (lf 121506572230805)) (node (lf 138001394393243) (lf 10469965852) (lf 138001394393243) (lf 138001394393243)) (node (lf 17181573280) (lf 8855401038958056620110) (lf 17181573280) (lf 17181573280)) (node (lf 3490065) (lf 6936642379230459625480) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 1044912086343614476) (lf 13745036271623)) (node (lf 127005875364007) (lf 95667175669776) (lf 8117504242315940200504) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 7822284274044454305838) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974501) (lf 801722103908155412) (lf 1974501) (lf 1974501))) (node (node (lf 1187857) (lf 3473789) (lf 7231925398996240449556) (lf 1187857)) (node (lf 131403384938639) (lf 9298122862643030704144) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 864791192066850870) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706416615636) (lf 101161445556272) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1677910023) (lf 1080953531236483100) (lf 891813885987192868) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 117655797940248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1135012667536113728) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 990899676537126980) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615939724) (lf 13826023502) (lf 1044936275599491120) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 9298239962830412316700) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 666607515869544456) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 990866690986508296) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1098953083654111240) (lf 1204359)) (node (lf 1564823) (lf 1135020366734786638) (lf 1044946171204288560) (lf 1564823)) (node (lf 1564855) (lf 8855301938875533361192) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 990896930509520904) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3178841) (lf 8117450174931155845132) (lf 9597722763)) (node (lf 31338833158153) (lf 819734305072136208) (lf 9002947960054632546364) (lf 31338833158153)) (node (lf 44535388921869) (lf 8855419035764380090414) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 93464864047140) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 720655664502898824) (lf 864780748316999696) (lf 8117414150532183326740) (lf 720655664502898824)) (node (lf 1466419) (lf 864786790262095896) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 864793391090106426) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 891817741525762098) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 1098993765584617508) (lf 3959660571)) (node (lf 66524279136281) (lf 864776894657495068) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 131955757547606) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 1098989367538212938) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 9002920909869565952008) (lf 4630618117)) (node (lf 303139) (lf 79169937670160) (lf 8560136024794692288562) (lf 303139)) (node (lf 1597507) (lf 8043708250025619996712) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 860285394758287372) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143932933) (lf 3162467) (lf 801722100888141844) (lf 42333143932933)) (node (lf 127555698237576) (lf 864770301345923088) (lf 9002956974950468698186) (lf 127555698237576)) (node (lf 114912858300559) (lf 1135009369000722484) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 115461539381284) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 10939170840) (lf 828753594659684388) (lf 14161191059)) (node (lf 33538930286643) (lf 1080963973643681816) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206597) (lf 1080966173204283450) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025499227619420) (lf 936849883938816056) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 33537050976269) (lf 116559171977268) (lf 7305757421183091310630) (lf 33537050976269)) (node (lf 105565532897448) (lf 105563585773596) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353181) (lf 1080981565829988428) (lf 16980353181) (lf 16980353181)) (node (lf 3424519) (lf 5460866824533992112136) (lf 3424519) (lf 3424519)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 882782497342259212) (lf 4765048839)) (node (lf 56628540203047) (lf 702640714760290320) (lf 7674728341350577111096) (lf 56628540203047)) (node (lf 116561454579844) (lf 6863008546213539004462) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056427) (lf 990868890211549196) (lf 2056427) (lf 2056427))) (node (node (lf 5301723143) (lf 3309941) (lf 801722100888240148) (lf 5301723143)) (node (lf 1548459) (lf 7822347307946563190800) (lf 1548459) (lf 1548459)) (node (lf 62127843418129) (lf 117653516156980) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528306044981) (lf 891817740988891178) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 83418980840614172431630340) (lf 10939727896) (lf 134148203610148) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 983064) (lf 33538661720085) (lf 33538661720085)) (node (lf 135254360342678) (lf 7896134310629814681664) (lf 135254360342678) (lf 135254360342678)) (node (lf 139104664395965) (lf 990895278490615868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 12886237248) (lf 828760191729549360) (lf 88521223348365)) (node (lf 9224227824150620029098) (lf 963856087936237596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 9298140911126400680014) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 8559955857719852957704) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061023700435124228) (lf 3359055) (lf 6936804511016068513804) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 8855220860888101011472) (lf 9002956965054864048184) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 864786794020339758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 882810540257738772) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 3383707) (lf 8560090972305744085012) (lf 26939175837705)) (node (lf 1071961176664227982) (lf 1080943083460100112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 131953610063926) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 107758515421232) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 878297596123529256) (lf 1044936275599491108) (lf 5838921751)) (node (lf 101717107859607) (lf 756690504405811228) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 14630469708) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 1098986069003329604) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 14362894422) (lf 909830483788398640) (lf 778273)) (node (lf 12953559227) (lf 783718699239850024) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 74773166325768) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 6789149491433807593480) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 765686706665242632) (lf 90119)) (node (lf 778263) (lf 1597560) (lf 891820483057057840) (lf 778263)) (node (lf 16980123837) (lf 92364077432872) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 860288693024784392) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3178833) (lf 8117396131735627300876) (lf 92918464454789)) (node (lf 22542605918217) (lf 864770297587728400) (lf 7674728343549600366652) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 119858445107246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 909808494965243924) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 89619861536784) (lf 7453313349478921994260) (lf 82209907356971112272592904)) (node (lf 62126769446959) (lf 10469212184) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 981884780365316150) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 114355585286192) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 11275624488) (lf 1044938474622779428) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 6862972507520915324956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 117661569302606) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 990900782491205702) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7231952413996934955016) (lf 1597579)) (node (lf 2214830097) (lf 131952335061104) (lf 1098992666072973360) (lf 2214830097)) (node (lf 96718788228421268288241712) (lf 117659019165736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577798375) (lf 1098983321566609416) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3359067) (lf 8117477196528920117260) (lf 13624270987)) (node (lf 57727649128457) (lf 7896044212248988041232) (lf 8560199085085080240196) (lf 57727649128457)) (node (lf 44535388872717) (lf 864791188308672564) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991730552880) (lf 105015708942372) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1204243) (lf 927831143100301328) (lf 8117450179329202356244) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 1135002771930857496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704818709) (lf 12483231802) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 990896933328093234) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 107214061633582) (lf 882796790993518630) (lf 12550643867)) (node (lf 66524279119897) (lf 1134992876326256668) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492372788973043788) (lf 138553095848026) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105537) (lf 990907373118521426) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 9003001974662858768392) (lf 10000343173)) (node (lf 1400995) (lf 1134986279256260624) (lf 9002947954557074407474) (lf 1400995)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 846753702135431180) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731940491) (lf 3309929) (lf 936830091722522644) (lf 9731940491)) (node (lf 10994736874783047434250) (lf 117657408552976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 105561169854516) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 127550328922148) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 1335320) (lf 801734195516096548) (lf 14161436819)) (node (lf 33538661834773) (lf 102262634922008) (lf 33538661834773) (lf 33538661834773)) (node (lf 990909030104334484) (lf 117660629778496) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025498824769596) (lf 1098983324787834936) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127537679366701088780) (lf 12215148598) (lf 828755793683021866) (lf 85837127537679366701088780)) (node (lf 94902964506261946789871642) (lf 9298023790048298139676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 131949449314380) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 8559919828922833928200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 801717702841729036) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 92368640737296) (lf 7674737348549831868472) (lf 88859811120682653817520134)) (node (lf 12027736550504854511682) (lf 7084387489496965791790) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 105013292859412) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3473785) (lf 909808493555744788) (lf 13892722831)) (node (lf 26941189349415) (lf 8043735258429244735504) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448465) (lf 981901273039798324) (lf 14027448465) (lf 14027448465)) (node (lf 112434528969722038816768052) (lf 1044940128319766570) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771907383428) (lf 89620667072540) (lf 936846584397053988) (lf 85771907383428)) (node (lf 93091568025198314593337364) (lf 119852807847960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120885273) (lf 8855401031261475225664) (lf 8120885273) (lf 8120885273)) (node (lf 1056879) (lf 891820484734795844) (lf 1056879) (lf 1056879))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 846777889042399280) (lf 103914386137229)) (node (lf 35738222026805) (lf 7822347314543632957468) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 1135039055815180400) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 801715503818375176) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 828737101985349640) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 113262784528460) (lf 990899676335603760) (lf 1319063)) (node (lf 1564735) (lf 100066832859176) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 891817738707189768) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368171745412) (lf 3342673) (lf 7305757406889440149516) (lf 92368171745412)) (node (lf 57727649128487) (lf 963849490866274320) (lf 7453376421863937851452) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 981880382318805038) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 945837291984273428) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 783715955024183312) (lf 8560117993903508357140) (lf 79724190736521)) (node (lf 62125695639569) (lf 85769960259608) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820755) (lf 8855392018564662329398) (lf 6241820755) (lf 6241820755)) (node (lf 8121131113) (lf 127550328922160) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825410069) (lf 1080971124227833896) (lf 1044942872669356068) (lf 3825410069)) (node (lf 35737953558581) (lf 7822203199355556839452) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 138552290541646) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105473) (lf 1098987173548294214) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3408183) (lf 7674692286165279014920) (lf 1089541)) (node (lf 4362346513) (lf 756683904919994384) (lf 7231952437086679138354) (lf 4362346513)) (node (lf 106115557171361) (lf 138549740404776) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 105012755988492) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 8560226075896518934540) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 9297996761853464100880) (lf 8117513256112264724548) (lf 128104447402121)) (node (lf 12249052440094493458444) (lf 1080963973643681844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17248952553) (lf 107764957872164) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 9002947938064399990804) (lf 5570207763)) (node (lf 133602945163411) (lf 5100699672) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 102262635069498) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1098976173398679602) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 105564055535668) (lf 6936777503711955402790) (lf 12550627467)) (node (lf 66524279021593) (lf 819740902141902876) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 963883575726948428) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 1098993765584724050) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 6789068428839538032652) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 6862891436130552741904) (lf 7231970454783723536440) (lf 10773348921001831055364)) (node (lf 1613893) (lf 837765192095268910) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 891789698409218060) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537279629) (lf 3408241) (lf 6567788569145960087572) (lf 10537279629)) (node (lf 11745452171) (lf 138548129792016) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416656526) (lf 14362001460) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846315731) (lf 882796792805621798) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 5100822552) (lf 101158828245028) (lf 29139004497941)) (node (lf 64324987412501) (lf 105561169854488) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 138551351017536) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980598973) (lf 891817742196850748) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736230924) (lf 864793393975787578) (lf 9002812842170206535722) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 117658213859356) (lf 103916399648939) (lf 103916399648939)) (node (lf 14765654176) (lf 8043735292514105196622) (lf 14765654176) (lf 14765654176)) (node (lf 3326221) (lf 666607514862911496) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 909804095509233676) (lf 13355901063)) (node (lf 100616656707719) (lf 756683910288834576) (lf 8560199078488010473528) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 9297996778346138517550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974507) (lf 105013292957716) (lf 1974507) (lf 1974507))) (node (node (lf 13892706439) (lf 3391869) (lf 1098959680723877908) (lf 13892706439)) (node (lf 96218744414351) (lf 8043744265628499492880) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 837769591349788726) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 105015306240048) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 13087506460) (lf 1098976173398310948) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 963883575726948376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248285167640) (lf 9298140903429819285568) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1007711) (lf 945863686705791044) (lf 1007711) (lf 1007711))) (node (node (lf 6936696433977169445004) (lf 1335372) (lf 936849882931986480) (lf 6936696433977169445004)) (node (lf 68723570860085) (lf 9298113862040845713436) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 134153237332063) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 891787497707962376) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 909801896485978120) (lf 1335429)) (node (lf 1269903) (lf 13087211596) (lf 1098987168514752560) (lf 1269903)) (node (lf 516143) (lf 105564391079976) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 936823495659749384) (lf 2007269) (lf 2007269))) (node (node (lf 2885787659) (lf 3277139) (lf 9002857861673805905932) (lf 2885787659)) (node (lf 31339370061861) (lf 819734302119346192) (lf 8560199080687033729084) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 8855392014166615818286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1098983322371915796) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697043081) (lf 819744752043212816) (lf 7453331363877431509012) (lf 114908697043081)) (node (lf 11216124826914795094032) (lf 95661001654296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995625029) (lf 105565599039546) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 860290894866645042) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 11678277678) (lf 1098989367538040868) (lf 1269787)) (node (lf 35737953558553) (lf 9297942725255005323292) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 14228062292) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 990902975072010314) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 8560172030501967134728) (lf 4630585349)) (node (lf 12953329809) (lf 837748699420622864) (lf 9002839868166017318962) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 92367030419496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 765688908842614796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 3293533) (lf 747678904554389524) (lf 42333143932939)) (node (lf 127554691580040) (lf 7896071233846752313360) (lf 8117504252211544850506) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 102259682132020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731804368) (lf 111063492804644) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 9003056024455457079316) (lf 10134659219)) (node (lf 1089971177395601554) (lf 864791188308672536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 954865383637680186) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298289549712696230074) (lf 891817741928415288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 1597492) (lf 7674674288259443916838) (lf 1286173)) (node (lf 105565532897448) (lf 8855274910680699322396) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053766813) (lf 1080980466318344268) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 1098999263142862940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 801717702841630732) (lf 1543577607)) (node (lf 30239724216359) (lf 7822122127965194256400) (lf 9002857885863061717048) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 954858784151732270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 945860934504169484) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3178869) (lf 6567806583544469602324) (lf 5301739535)) (node (lf 102816082649227) (lf 1080943082922934288) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 16912449588) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 860290894329774122) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 116561319460888) (lf 111055640854564) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 14362001432) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1080969471202000960) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050813) (lf 945860937725395004) (lf 17249050813) (lf 17249050813))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 7748479281151949111338) (lf 103914386186381)) (node (lf 138001260109995) (lf 138548935098396) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 963883578008715342) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 7305577260705321746440) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3342667) (lf 1098955282677366796) (lf 22541129293831)) (node (lf 6715398561535624495238) (lf 783705505100316688) (lf 8560226100085774745656) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 7896071250339426730030) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2072817) (lf 860288693830090772) (lf 2072817) (lf 2072817))) (node (node (lf 26939175854093) (lf 3506557) (lf 7305712375291212873748) (lf 26939175854093)) (node (lf 855780147877691534) (lf 8855419019271705673744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 12214435894) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980628) (lf 105015977410608) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691192343) (lf 89620667629596) (lf 909828284765110308) (lf 3691192343)) (node (lf 101717107957927) (lf 131949449314328) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 13825065036) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 1044942878508122180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 14228414548) (lf 1098979471933243440) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 783718697629237288) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 860268901815189512) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 1044909887320260616) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 6789203534629336137736) (lf 1335431)) (node (lf 1564815) (lf 1135020368882270286) (lf 1098989367538040880) (lf 1564815)) (node (lf 1564847) (lf 864783495485456424) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 990866691188293640) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3211609) (lf 8560172032700990390284) (lf 10403029131)) (node (lf 57728185999397) (lf 9297978747454954586128) (lf 9003056046445689634876) (lf 57728185999397)) (node (lf 51132458688581) (lf 1080959576134516782) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454063665) (lf 12818186276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936828446616682632) (lf 878307490117713936) (lf 8560136008302017871892) (lf 936828446616682632)) (node (lf 32439284441139) (lf 11677319192) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820741) (lf 12482871354) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 891810589130145842) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 1098999263142838308) (lf 6107144219)) (node (lf 35737953542185) (lf 10469408796) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556749) (lf 14362280022) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105597) (lf 945870277333106768) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 8560226073697495678984) (lf 2483200005)) (node (lf 319523) (lf 954842291477086224) (lf 9002857882564526833714) (lf 319523)) (node (lf 565315) (lf 9298086847040151207976) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 801717705861644300) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 828743699055018004) (lf 9887580933094851559428)) (node (lf 1400875) (lf 9298023783451228373008) (lf 9003056054142271029322) (lf 1400875)) (node (lf 131405666967751) (lf 12885426228) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255332435) (lf 115455096930340) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 100066497314840) (lf 846767993437601828) (lf 12013723795)) (node (lf 31339638579237) (lf 100063611633688) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 9298239979323086733370) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025499227619388) (lf 945860937456959544) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51129237020685) (lf 119857706909748) (lf 7674692302657953431590) (lf 51129237020685)) (node (lf 12886417576) (lf 864776895462899740) (lf 12886417576) (lf 12886417576)) (node (lf 139103053717661) (lf 117655797940300) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178761) (lf 630578717038575624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 909804095509135372) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 9297861653864642740240) (lf 7748515317645549535288) (lf 56628003266567)) (node (lf 125357547602052) (lf 7822239238048180518958) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925323) (lf 1044940126306500620) (lf 1925323) (lf 1925323))) (node (node (lf 5301985295) (lf 3342709) (lf 828743699055116308) (lf 5301985295)) (node (lf 1400973) (lf 7896134284241535614992) (lf 1400973) (lf 1400973)) (node (lf 1513271052884099148) (lf 131948912148532) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 66528305913909) (lf 891806191083634730) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371454885892) (lf 13087211544) (lf 828760191729549348) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 16912449560) (lf 64325524299813) (lf 64325524299813)) (node (lf 135254360244374) (lf 8043708263219759530048) (lf 135254360244374) (lf 135254360244374)) (node (lf 16980353213) (lf 1044940129527726140) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914654638229) (lf 13087801408) (lf 846774590507466800) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 981870486714155036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 8855401042256591503444) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 9002677715489687502856) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098481635332) (lf 3408207) (lf 7231952416195958210572) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 783705508053106704) (lf 8560280143281303289912) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 882786897200971796) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3408255) (lf 9002812830075578630164) (lf 44531361882121)) (node (lf 35737416622121) (lf 9298239956233342550032) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211795902611) (lf 12214796342) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 108864469516336) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 819747502097350696) (lf 1098979471933243428) (lf 12282159251)) (node (lf 135802102669479) (lf 7600815248872875294748) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 16107044940) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 909835989198389318) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 14631067738) (lf 936852081955274800) (lf 221207)) (node (lf 106115557187741) (lf 7822203205952626606120) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 105012487651336) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 6936723444023752441864) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 8560054936911655288840) (lf 155655)) (node (lf 778255) (lf 16912769148) (lf 909834881834975280) (lf 778255)) (node (lf 139101174472861) (lf 927833887449972776) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 860290892048072712) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 3211601) (lf 8560117989505461846028) (lf 756683911430455428)) (node (lf 57727112241189) (lf 9664102416) (lf 7748515319844572790844) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 131953073193006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 936853735786283028) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072140) (lf 107212047581200) (lf 7674674278363839266836) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 85767007469592) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206032956583854226) (lf 1080963973643862070) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 115455096930352) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 13087604776) (lf 1098981670956531748) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 7084333436405832597532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 119860592590926) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 990900776048754758) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3391797) (lf 7674674271766769500168) (lf 1335443)) (node (lf 4362346525) (lf 131954482544752) (lf 1098999263142838320) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 119858042454056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 1098953083654496264) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3391835) (lf 8560199054298754662412) (lf 11476885643)) (node (lf 57728185999369) (lf 8043618164838932889616) (lf 8117504248913009967172) (lf 57728185999369)) (node (lf 51132727140365) (lf 12214255668) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194345) (lf 101161445556260) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 927848735286345744) (lf 9002893894868871446548) (lf 1543675923)) (node (lf 92487031319405306755432466) (lf 100059182432280) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433429) (lf 138550948364346) (lf 7852433429) (lf 7852433429)) (node (lf 16980599003) (lf 1044940128856637490) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 1135014320159031342) (lf 909818389160394790) (lf 14698127515)) (node (lf 35737953443865) (lf 100066027552796) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839352759550854397980) (lf 16107110512) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3162371) (lf 1044950575089516626) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 9003056017858387312648) (lf 13221568645)) (node (lf 1466531) (lf 6420169578360718196752) (lf 9002956961756329164850) (lf 1466531)) (node (lf 1630403) (lf 1080956277599633448) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 882810539720867852) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 3342697) (lf 1044916484390027284) (lf 10537246859)) (node (lf 10994736881380117200906) (lf 119856431841296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 622644) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 134153237332004) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 1597464) (lf 846770192460890148) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 12885426200) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 119859653066816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599029) (lf 1098979471933562936) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127663781805736280084) (lf 13087719478) (lf 846770192460939306) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 10469605404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248788689) (lf 1135039055815114828) (lf 17248788689) (lf 17248788689)) (node (lf 3178765) (lf 666607514057605128) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 828739301008605196) (lf 11208351879)) (node (lf 100617059377319) (lf 756683907336044560) (lf 8117459206319666413624) (lf 100617059377319)) (node (lf 12027664488512300269574) (lf 7822257252446690033710) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 81370236092436) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3187075) (lf 936830091722620948) (lf 11745222795)) (node (lf 61026049810471) (lf 8855391997673941401616) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595473) (lf 1080980466318344244) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434676543674628493180980) (lf 1044928579018416170) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 945853783786012708) (lf 954848892909928580)) (node (lf 1499191) (lf 131948912148504) (lf 1499191) (lf 1499191)) (node (lf 8120868889) (lf 963875881427320896) (lf 8120868889) (lf 8120868889)) (node (lf 1056863) (lf 909834889686761540) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 105564055994432) (lf 882806686598234160) (lf 121506572181645)) (node (lf 35738222026781) (lf 7896134290838605381660) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 105013293342740) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 828737101985251336) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 846751500763267080) (lf 1106053)) (node (lf 1319055) (lf 116559171977292) (lf 1044942872669356080) (lf 1319055)) (node (lf 532543) (lf 102265856147496) (lf 532543) (lf 532543)) (node (lf 1908965) (lf 891787499385962504) (lf 1908965) (lf 1908965))) (node (node (lf 92368641532038) (lf 3162451) (lf 7674692288364302270476) (lf 92368641532038)) (node (lf 31338833174537) (lf 1080943082922737680) (lf 7674737350748855124028) (lf 31338833174537)) (node (lf 981897982089117834) (lf 1080959575597350958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 990873288258060308) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 878297594512916496) (lf 9002839851673342902292) (lf 114908697059469)) (node (lf 62126769446929) (lf 92362466721816) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933445) (lf 8855419040162426601526) (lf 5704933445) (lf 5704933445)) (node (lf 66528306077753) (lf 134153237332016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214797321) (lf 1134999476013858856) (lf 1098986069003108388) (lf 2214797321)) (node (lf 31339772813337) (lf 8043564128240474112028) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820175514) (lf 117661971955796) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067577) (lf 1098987168514957382) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3424567) (lf 8560136001704948105224) (lf 872488965)) (node (lf 10805813393) (lf 783705503086870544) (lf 7305739413381651562546) (lf 10805813393)) (node (lf 141300197728441) (lf 954855485617045544) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 76972189581324) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3178845) (lf 9002947933666353479692) (lf 1155085)) (node (lf 128105521160329) (lf 105562780467216) (lf 9002956971651933814852) (lf 128105521160329)) (node (lf 1695823) (lf 100063611633716) (lf 1695823) (lf 1695823)) (node (lf 16175145169) (lf 107758515421220) (lf 16175145169) (lf 16175145169))) (node (node (lf 5570224147) (lf 1080971122617221136) (lf 8117513229723985657876) (lf 5570224147)) (node (lf 133603213598867) (lf 113254932578328) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 1135009369000869946) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 860290895269298232) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 426019) (lf 9002812839971183280166) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 7084387479601361141788) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853149) (lf 981897974504865868) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 1044956072647655516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 882786900221427845) (lf 3522881) (lf 6936642381429482881036) (lf 882786900221427845)) (node (lf 88255274414891845003001860) (lf 7084252365015470014480) (lf 7453331383668640809016) (lf 88255274414891845003001860)) (node (lf 11953940565911115702338) (lf 864786790262145070) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 128108541542568) (lf 909832137485139980) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 702640716170477700) (lf 3457393) (lf 6789149498030877360148) (lf 702640716170477700)) (node (lf 15772016811) (lf 927820693310636048) (lf 15772016811) (lf 15772016811)) (node (lf 1071971074416623758) (lf 14630469684) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846315699) (lf 1044926379995160614) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 13086851096) (lf 103358119936036) (lf 46731190542357)) (node (lf 33538930286629) (lf 622616) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 927847081589702720) (lf 1761367) (lf 1761367)) (node (lf 17249050869) (lf 891816086688284732) (lf 17249050869) (lf 17249050869))) (node (node (lf 86322065875085) (lf 12483584058) (lf 6936804527508742930474) (lf 86322065875085)) (node (lf 103916399648923) (lf 119857237147676) (lf 103916399648923) (lf 103916399648923)) (node (lf 17181671584) (lf 954876378753957966) (lf 17181671584) (lf 17181671584)) (node (lf 3408145) (lf 6567707497755597504520) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 936825693676109836) (lf 13356032135)) (node (lf 127005875314855) (lf 783705503489703952) (lf 9002920936257845018680) (lf 127005875314855)) (node (lf 127008023109831) (lf 105564793733166) (lf 127008023109831) (lf 127008023109831)) (node (lf 2072811) (lf 81370236190740) (lf 2072811) (lf 2072811))) (node (node (lf 13892968591) (lf 3416479) (lf 6789203541226405904404) (lf 13892968591)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222141603906) (lf 105565330604086) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754148) (lf 97862910623792) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 116558702747780) (lf 927831143905607708) (lf 846777889042399268) (lf 116558702747780)) (node (lf 93696104730989123407855654) (lf 981897974504865816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248285167640) (lf 1080969471739166784) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 974959) (lf 945863680263340100) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 1597516) (lf 945857082320945200) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 981870488727535644) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 860264503768612872) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 909801896485879816) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 936823494652854280) (lf 1597573)) (node (lf 1564827) (lf 954876381639639118) (lf 936859778536783920) (lf 1564827)) (node (lf 1581247) (lf 864783492532666408) (lf 1581247) (lf 1581247)) (node (lf 1876165) (lf 945860934235734024) (lf 1876165) (lf 1876165))) (node (node (lf 5033271307) (lf 3293523) (lf 7453367388276404027404) (lf 5033271307)) (node (lf 26940786647049) (lf 7822239221555506102288) (lf 9002920938456868274236) (lf 26940786647049)) (node (lf 44535388921925) (lf 954858786567913518) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 1098959680724262932) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817677) (lf 878301992559493136) (lf 7674692292762348781588) (lf 114909770817677)) (node (lf 11216124835161333678096) (lf 819750793317302296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327135158341) (lf 864793388137316410) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 882810542271004722) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 13087653934) (lf 1044949469739221028) (lf 1946378259)) (node (lf 66524816023607) (lf 819740897712701468) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 138552693194836) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 1044946171204460618) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 9002902895471056437256) (lf 1409392645)) (node (lf 1319057) (lf 864770297587499024) (lf 7231970451485188653106) (lf 1319057)) (node (lf 1153027620231151776) (lf 1134999473396219944) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1908841) (lf 105012756086796) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 3318163) (lf 765693303332306964) (lf 15944059559941)) (node (lf 1044936279962468488) (lf 8043645186436697161744) (lf 8560226109981379395658) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 954865381221548084) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 111057050353700) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 89620666875928) (lf 91262686642212) (lf 10403094675)) (node (lf 1089973376418857106) (lf 12214255640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 8855419042361449857082) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 891813887665029176) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 10939367476) (lf 8560118003799113007142) (lf 15944730714125)) (node (lf 12886417590) (lf 837755300651417628) (lf 12886417590) (lf 12886417590)) (node (lf 16980353237) (lf 116556286296140) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 1099005865245966440) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 828739301008506892) (lf 2617319431)) (node (lf 56627600613383) (lf 8043483056850111528976) (lf 7305793459875714990136) (lf 56627600613383)) (node (lf 97926681115943859833552900) (lf 1080959575597154350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 945832893937762316) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3195253) (lf 6936741465019331723284) (lf 5301723147)) (node (lf 8633913991695749628042) (lf 79172890886160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 113254932774964) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867093) (lf 882810541734133802) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 119859854393368) (lf 114354578391076) (lf 83418980732527781374738436)) (node (lf 64325255864357) (lf 14630469656) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254360342726) (lf 105561169952832) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980549853) (lf 945859282216828988) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506572230797) (lf 1135014320964337722) (lf 9002857878166480322602) (lf 121506572230797)) (node (lf 138001260109979) (lf 927827290380402716) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 9298122896727891165262) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 7453151213295266594824) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 6789203536828359393292) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 7822203192758487072784) (lf 9002947957855609290808) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 8043645202929371578414) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2072805) (lf 828743701672427540) (lf 2072805) (lf 2072805))) (node (node (lf 26939175854089) (lf 3539325) (lf 7674647256766074994708) (lf 26939175854089)) (node (lf 1071961176664260774) (lf 981863891657768976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 116560447045686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908639444) (lf 103360468844592) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 936849882931986468) (lf 5838675991)) (node (lf 101717107957911) (lf 1135039055815114776) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 14227767372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 1044942872669577284) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 882808885621522480) (lf 8117414157133615890572)) (node (lf 68723570810909) (lf 7084333443002902364200) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 666607518017028104) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1098953083654012936) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 8560090965708674318344) (lf 1597575)) (node (lf 855771900466610318) (lf 116561319755860) (lf 945870276460675120) (lf 855771900466610318)) (node (lf 1581121) (lf 11274911784) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1044940126038065160) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3277145) (lf 9002893890470824935436) (lf 11476770955)) (node (lf 57727112224777) (lf 102264245534736) (lf 7674737355146901635140) (lf 57727112224777)) (node (lf 42336231399437) (lf 9298239972726016966702) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323209296) (lf 6375735332) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155233932) (lf 10939924496) (lf 9002857866071852417044) (lf 936836693155233932)) (node (lf 32439284424723) (lf 95662612267032) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852499029) (lf 116560715481146) (lf 7852499029) (lf 7852499029)) (node (lf 8255332411) (lf 909832140035276850) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 1080959579020197934) (lf 1099005860212703268) (lf 6107389979)) (node (lf 35737953542169) (lf 85767007666204) (lf 35737953542169) (lf 35737953542169)) (node (lf 51132995575837) (lf 138552827412566) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050817) (lf 990906273606893648) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 9002947931467330224136) (lf 4630683653)) (node (lf 352291) (lf 981863889643962384) (lf 9002893911361545863218) (lf 352291)) (node (lf 581699) (lf 8043735271623384268840) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 860288693293219852) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 846758097832935444) (lf 9887797105876965343236)) (node (lf 32438747488267) (lf 9664299024) (lf 8117513262709334491216) (lf 32438747488267)) (node (lf 114912858267791) (lf 105558217064500) (lf 114912858267791) (lf 114912858267791)) (node (lf 7718199347) (lf 120959097602084) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 107214597963800) (lf 936839987327189028) (lf 14161207443)) (node (lf 31339638579221) (lf 12482723864) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 12885524544) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 990896933730746424) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 138549404860468) (lf 7748479278952925855782) (lf 51131384569877)) (node (lf 1531963) (lf 8043645193033766928412) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 1135024762163740748) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3211529) (lf 630578717843881992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 936825693676011532) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 6420223621556246741008) (lf 8117450199120411656248) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 8043600166933097791534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925291) (lf 1044912086343999500) (lf 1925291) (lf 1925291))) (node (node (lf 9731956875) (lf 3252619) (lf 846758097833033748) (lf 9731956875)) (node (lf 1548429) (lf 8043708236831480463376) (lf 1548429) (lf 1548429)) (node (lf 1513254010252525584) (lf 138546787221556) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727329169461) (lf 909832139498405930) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371656237060) (lf 138549404860440) (lf 846774590507466788) (lf 83418980840616371656237060)) (node (lf 64325524299797) (lf 113254932774936) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108003719927611542) (lf 927847084408291392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345000124) (lf 1098983325056270396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 105564055633984) (lf 882803388063301680) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 1080949679992700956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 1080980466855444564) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 747672307484622856) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098951421958) (lf 3457359) (lf 7305739392490930634764) (lf 9740061028098951421958)) (node (lf 1384489) (lf 9297942718657935556624) (lf 9003002001051137835064) (lf 1384489)) (node (lf 50033081294923) (lf 11677564974) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 891817739512496148) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398541) (lf 3441023) (lf 6936804515414115024916) (lf 44533509398541)) (node (lf 26941189333009) (lf 1134986279257047056) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361361107) (lf 138550679928886) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 108858027065392) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 837761900606865448) (lf 882808885621522468) (lf 14429642899)) (node (lf 100617327796375) (lf 756690507358601244) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 983116) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 909835982755938374) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 14631329882) (lf 990895278289027120) (lf 221199)) (node (lf 12685107357) (lf 8855220874082240544808) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 74773166424072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7674593206973476683784) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p35713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11da239c44708e511d622384748923112424844938892124a283c44b0a0d10ce20b8432886b105c21a4431882e10c223dc44708f54d161239344a63f106c98f53ef80964bba44ac04d11294fb630886eea7d71a2c35a53e98242019c13c47e191c61f8217cc27504f618b417c53e7827605b23f9c7f304114f9601f8454a7c717bc377482f91c620ba9f0c067043d4f7e0d281eca7bb04ac9c253db846210da9ecc7dd11b54f5e03393d104f14f560d78168a7a71e2c179821e88f701bc319847aa7a303ac073802a88ab10f422a51ff8b6e173a874d0e923fe06ec83853a78a22149c291912287330e649d393cf96220e5460653a7874e4e9a1cccb4719de0e6460a53cd844e0f9c9e5c19b038d4f26307864e8fdf21443f753c78e520f6a22fc04708bd4f16314864ea7871a1c34285fea78318a432552afa24e144c9575385887a00fc0ad938508a94efe22584450a914ef60d180c703d94eee6158b5b00ee2b2a9dccb690172290a1eec41907b920564218814a76f04ec28353b5a7624ece031827aa76318c4316878aa75f0b2c1ed432584820c929d6c30718f51416225813b0a094eae39483dca753112c28253a7966e0e4c5a353a58c3a016431f807d274723143e1c8b70f854e86121862904ed0bae06982ea87bf10641ef539f88321ca41ef539d8f1e1b6439f539b845e033408f42fb883a0bea9ccc417046210c29cbc6050c7d4e5617b93938d261a3c2ff456f8aa215ba163c23f012a0b1a21cc7a508714e463028454a547129c252849b25454e3e2b2938d9912352c1818aca998b331480680fd20cd331607f81011f8132be86e818b20192c9e59a8b27166632941d58cae96670e541cd8cc4964f2cd45998b27072e2ca2978c4410cae4bc49c5c23f01320b1a42dc8b710b54e26096803d06c2146c987930902b51f7645b87dca70f18543ac86eea70b21743efc8430fbd4e0e2f685ef0e694b9631992e4a703054c0e3537f89ca4df607284cca6f7105c3d2823908694de63d28239086d0ba633f8415060e034c17448cd91da23bc466537781c6047a9bac79f086d4dce3c98426a6e308d421b52c9819a031c964806700554dbe40787faa6db048c3eb536b8f4a4daa40fc0990589048e473881e823b048c107811c94e30c041858a70a6d708e42e9437188260dc29b4c7bf10a94d9e01a8452a6cb0dd4972432d80564b9c1968384a6c7211440bc8fb102d1f9e47787e69197232c43d47258e4a1c8c2ff5361846a4d7e0718120a6bb455c8d48285202d09e61218278a6b7028424852e584864b929acc66509221234011872b0bfd4d5e20b8438a6ab18443255353833a15e297cc0ef25f14d460508492a69f1cac27f858ca69b1c840cf83c8a697106439886850f154d262dc85ce88bb013422e5347847210e29a2c6d1028a0cd29a1c0e3046a046a0fbc6c10de507d60fa820b03ed4d06303824ea67f188402d846aa67b0a1499dc24d267301ec99bc7fd0f7f23a43df5335822a022a999c04902c94cc608a80cea65f01240f28164a65b0a7c126532b8f52214a994c29904994c9e11d803904a14c9611d835d04a14c8e159808ea643010c98b531f8e1206141c2486b90d6239c429531d8d3213aa98dc0190022022298cc01900224c5e08a8088a62b1ab4353878aa6271b3c3998336a623146c096815ca61f182c1b08250a61b1c240c2855aa6170574984c8010fb723243ed53078412229c47787f2a60b21ac47387c6a607012c22e5301841e083417d8785070d05be34582fa82d31c9c2c6409182de004c0b4408f8122003c04747b588921ed297fd2fd02c91ed633480ab09211eb630187bf0f861eb43da88d7118a1b942ee863ea5fb04dc09a821ea5f7111430b845ca5f31a5426652f7883a0be297ac69509a14b260e781db018e087c09a8243019e00ac0e781db25914b86036802a901b091c97047b98f722032433c8b710cd232e47d88ca90bf239c43547a98f52217a976c85f11ce230243cc8d110f1225622292ec901f239c407486d904221b23d8c7b111294bce30e846891871eb446148618c7e177437048218f5a2182404c80911d22082978c48510e721cc40952ed8c324bb2977c4450c261172976c54108bd0bd620e82f4a5d7111422e48738f6a21ca403c8e7100d1f4646887d0a5d305fc0c1802aa5cf06040be802a886f105c21b52e580de09ea971c83711f623aa214c40f085133ce09c8334967b020c042802a8def1df43bd82cd05f11bc637b85e70de12cd659e8cf3074a0e4459a4cf3967a33cc1c78b4c967b0e841c6839f16794b8609c86c7066949ae970925f093e49aa970c4a10952496296fc243003e17c413e52dd841e08540f952db86ea0eda126c23b04994b3e12185ef065609f2966d2d3259e4b348c3833d24794b4e969835306760d3c8b652d1a5a20d4c1a7915aa5b31df43bb81a507b94b361a0835722bd24be49789e5123a0c1c4c9492fa59a2684181892ea5af453c1a591dca59f4b4c96752d5827200ac2fd8336a5a74b4c1a3835d22b94b4e8be834324694b468a6835d23e94b3e8b7922b06964952966c305061e243a965c067259301ac10f4a7d860a0c3c53e52c780961182962c04902d944be287851d225d114621e852508a13eee9628fbb005e00cc8244fbba58a3f1c01c8fbaa58b00c401b803d1f79) (ReplayFast.packedGroup 6 0x174aa49c2d12925529621494a3839252863f6884ca93f515c22a549d8cfa03543ea542b8f3a50aaa4dc7a10ba5526610785d2a92f51cc16584370416083ca3754958f025102a49c329005552463d19370a81b1e74a06548f8342068c59e546b833651aaa46c1a1034600aaa35c3ef28d54dd611a937490fb229c43e41078f260fa40835071a0e241ac24e906ca9171e742e7548985960b82a43c7010f15521623f94838d0612caa40c6cb0f1551fe3d18436a8fb18fca3dc8c30ff951c60d29470a433486425484a1240d4866906849f243151e6069867f0fa951de1659441042a4e7aa3ac19b07ce0722a39c2cb0eee1dec1ef8215288151c6165946fa88251b63c083dea8d71c741e554698f421742a33c79328c551963d186b4a8c710a4a30c74128bf2364423545d84ce0e1c10c816ea82f03949cd40d181a207fca0b545b8096116aa2cc2390b9d515e402885ca8ab16b42e745798e4211fc2bc5453810a032c08e5451a5ce0e1a25ac0dd0969513e26985ca832f065c0e3544d85be0472a25c6730bfd512606580c50055511e1338b26a81719f4a0554458606034c08354118092033a083c4292822041aa1fc67f060a50faa21c0e328830b2c97b543fa82a50f6a0186a2a8771e442d1819d0e3611fc3a0941d0af150e645287e48fe71f9c3f954378e821fbe3f788f6a86b067c39083caa867038c9cd543180c609e2a17c62904f150b630b8458a85708cc2dd85d0a853189c26454278466174aa12c4d326d5508e0d3858ea84318cc23c541f8e3615e2a0ec84311e9506e0a781c6a8331e142ae541787960af497b5415844e504e3cc8428a8231f4c426540f81c64bdaa06c5bb27f9502e06a84b2a813233c3525407a41a129483854058e4e163aa01c84f11a5500611b85cea7ff08dc2e947e38fc621329fec2330b9d4fee34592f6a7f31a5497b53f78c4e193a9fac61308b14fce3e887eaa7af1ec442c53d38e3615da9dac67d0d3d4ebe24f918aa72b0a4c8ac5391882e10e29c4c5930b9d4dce42d87f4a6cf20543fb535980be018410f47d5820e1a8c3ea88d2a6a7006404353478e3623b29a0c0e705e94cf634582f6a66b05143688336a653003c00d816ca64b23643a252c980924b22987c41d27a50cb620d832c90c3180c43042f984860be2980c41d27294bce12193b4a5e300cc99e52d584864f5a957d3a7255d2cce12392d494e300d49c8490381324bc2175c41505d5240620e93ae91ff0e3c59948fd861a29c247dc40f26e523e611d938891df10f49b3481f8cae207a476c5c126a523a6108930091cf1e849a348e3887e4bca46fc03d261d23463059324917308ec9a048b788924d62455c04326692146303932886470904191424984760922215c40f08550b2611f82c8858b08fc162448988821222232c43f08c911ae21f846a86e7104c1b94265847a0992130c23d04c1098e11e826284bf08f412f4485888212121b7c41306dd0db6209836c878f10441e3424f8476093a125c23b04950b0e11f82c284a308ec128432784820c9a213c40f084d109620784248847103c2114453887a114a228c03f08a1113e21e844e88af10f422b44f3888613ca233c43f08cd11a621f846888db10fc23644ef888613ba27bc44309ed13c622184f08aeb17042ba45798b8215e2259c5c509651fc642887f0909f2144427483390a220ca3eac8510fa9082645c82088fdb22e43f6488191722202421c8b911551f4e45c87d28fc722e43f1400d90860032420c8431081201642188048f9b210c3e647c590861f123d9c8b70f6522d645b88b4914322dc450488b916e222a3e5c8b70f95225e45b8896919f2344467487f91a221fa02ec8e300b920a6471882891b323bc47648a791de229a41cc8ef1071209e47788268ff323ec3fc47b791f61eda452c8fb114921ee47d887a906f23ec41b482b91f620aa464c8c911b122ce46488b2913f232444f483f919220fa41ac8c9106922c646f88b09113237c444486f91be21ba40dc8df10351f2646f87c8913b23a444e488791d2221a40cc8e91031178647385e08f4f239c3d3488f91ce223a3bac9030ee922fe47e8774917b24043ba48bb91fe1dd23fcc8f90ee9178645d85e08fef22fc2f047f5917a1782104c7f704111fc63fc82088f771fd410447b78fe2082202ec7bb00b900363db800c8f671ecc00647af8f5e00323d5c7ab00191e9e3d3800ca7e3013429e8460878b10441e243c988220f221e5c411079515de2e08576896b171425a44838882120a243c441090d13d622184f4a25f149489753c788324f1a22fc44508bd10e611c8438a767090c9d952c7888a4b1a9d5c41927554ede22593b6a6cb18cc9b2538b8cae4e2a9a8c44926a14d261199348a627091c989534d88224d329adc44926b54cfe21f933e88bb111422e5303888a4c0a0b7c41d02dd0bde20e82f688b7111422d4461888a118222cc44508b112562248494891f1124247448d88921232679c24719e50e0e20d8382870f106c1c3438988360e22281c44b0a050f8620c83e087b710641ed43d988320f6213dc24304f509de121827684fb090c13e4331848e0cc219ac24706691426225850884eb090c13a4479888e11e21c0c41b07010e1620d83848def039c37b4339848e0ce2199c24706650cde123833685af091416b4477888e)) (q (ReplayFast.packedGroup 6 0x10fc12083490256016404c88b92b531ecc40155a789a656963be95a38422174aad0c783042e14d429d858cab3f106c20e959d8c6601bc13e559bab361c4c3888fb6ab373d043868f44ab33006413e55978cba4d42acac61308b9564e04495918032033aac7c19100f9563630993f0ab17025c40187cb0181562625b87b4ab0f527c12855858c3a1192ac1c57b26a156060328478aaff026432b8486aafb1c3429386e4aaf31864abc46e390022324371557b8d8a1bb2abcc53b258d55de20c841b028a1b4419c55758cba19e2ab9c6132a7555c639b8678a7b3056c9ec86e4aadf330c1818c56aadb1b1c1994cbb87ce32eaab5c095018155a629f956783ce0242ab2c02102d51f263e487fea7eb142c9fa55638c221bcaab0c1e72589557e3ab86f0974b1b145cdc7570de92e665cd8b9907d22e92aaec70d19a5556e0ad93091171556620b955788360edaaaac61d00b211aaaa9c03d02b64c2412755518c3a4e5aaa7c62708f1553635f813309e5552e628830519a1552620d8417164d551e29c9545827605aaaa1c52502b53b2e20d8417076e2c9c765554184a254fe372953d91922002a9dc04725d554e630c845eaa6f1aec37255358c26117aa99c6c5276d54c620d8417076554be20d841d2a5b018c13a549b89c6526aa95c3f311f51fe6208871d0ff154a6a948cbd07d232caa94c3ed07e63452a93c82b108954965ce8cd507de32caa91c041089e5486a2b824caa3f091412182f6a9031b3ca40551d8dfa0c741c8836eaa371c743a054c180564f44a605519807a09220e4c0b9044a0722a8bc6192605545637486eb2725544e97b82fb059e09ac2ff551189ca543e3bd85d2aa1b08dc274949aaa17083c26655098cbe19e2a41c0dd2905541e03e9505a66e093a970c21f027e4b82a81c1b10e661632a80c0df01c200aa0ccc0b503320722a7fc19b0e3a0f22a7ec401273d53ee3838388a9f313ac2e954f7880610da37fc6ff02f60dcaa7ac82f107553ce41c88bea9e320143fb54ef85364562a76c60d08a953aea7594ed22f60a5c8f954ed854a0a7c8a654eba01a40a414c8fe6a98b0fbca6254d7a5d21572a6ac39b02ea1bf41b954d388221c7433e87f8828706142af413f828604fc10f54bf89f2155aa4ec17502ee340aa12c22b07e61e4c1cf842691cf106c1d888e6a7e71e4c38d859728c54ee620c81a5043d4e262d785d0a69b06941ef4d6b9596369c26c8d8a9a771a5407784ce9a7305eca694d35a9be4b32623c3cb183b20e442348178a821bca174c22d05d21e6440b88450855304e0ce859527012fbe1128791017251e2328c6510bc6194a5f5c17b0dfe08244188370976f03ac13882fa8f6f13e42ad40f58336104411287b7038603d407d8bad8f761f840c947b78fd21f943f087b701ee064a068c0d1095a352a5bfc6150ddd2d1602b826490ef1a54a6b47d384320e22347c7a50b9d12b6201937881a3334c0688d57157635bc5e184db0172168c3c88225298a346c3e983070d1e31ec16593f91abe035433e943b1ad61ccc0d883e1268a164423e84ad096621ec43b47d395762f0c1128d6f0f22355c05c84db28f231ec16593f9293a357a347cd5701721e442d18225298a346c1868307183a31ec1658267297a4fe417b82f50716357c3c0868f042a039c5a6943b07c212440a68d6b0636163c0e685ab0fd2358c41486df06c903466698c4701a2296c56b87d329d22aaa3e9c5a30f221c740cd874111ea1fb45218439829a088c0e340d1a9d20342085c71b0e81034662387a501a24e243d285cf082e334c21c838b0f221cdc0858bb7175a1c7418e874111e223ac4148837269a2fbc2d586f117d61b7ca5f410b8f22089408580b9298a2d140a681cd0fda23d43a087451a721b7c2d58d3482172da46848d2d029a0c7438e819b07920426a6381c681a3311c3d29389082e334c21c83b116fe03441868d2d176e2d1426d80b9044a053403b810b27e60732068c30d0f221c746098be1161a136c11480770e8223d447588f30fa620dc46781090d46034c33d80d11725304e186841708720e2c3c88cd3044a066ca128c1327725312609c225029a01dc0e387e90fd61f843e894d503252dfe3c88c3516fe304c11280b92989311e6698afb17e237146238d3b29d30fec9bc4c478b4602e4112841703361c740e487e90fca1fac3f088370fa20f2418e8d1108720e2c1d88b75188e053403b819304064dac2698104a9cf011404454e582fa0e020d0c1a102c207baa71c31d2699538618e83c8a9bf04e41984833830a15723bac37110661dd2a6ec2fb04d209c41dc54dba7a20beaa6cc67b01a1535e07782faa9ab080c08454d38dfe0dc2a5fcbeb19a62c34048815121da0d94186830716fe2e4ca5f9497175a0c745db54d18112533e00d816491071fc444154cd8356087aa65c7770ef6163c10a84cc9a731c7438d8d38a97f0ec49ab87790ef652faa64c7ef0391531e3f6883ca98b066c38e94370391530e3f7873ea9830b3497b54bd84ce0bdc17a8785297952fe13382fb297b08641c354bb89f24c32a4bc3fb292d52e616593f981de4fe20cbc7cd10b9052e0a58196a96f230c42a54b58d160b7497b5469846651a2a59c04526b200aaa58c215024152be023845aa95b069c2d781f2a95704e40b554a983620f72a53c2370f3a) (q (ReplayFast.packedGroup 6 0x107470f952f00c609fc13e824f0bde200c42d84550a1614ac37a87571f5d3846095818b0a4a4e12658c0bd2b3e55ac6588e111c963a4410d87870aba33342a88cdb1f4d3b6e07d807a9c97010421e86150836105c14f8f1b2b4e1d5c538850b076e1bcc59386c51e7e145479e4e1180e21b547918041087a185405e959f08323e2473f829f049e200c42d845314e2142c7088edb1dca0e2cae78e4b1f193b9630a959f0836107472e8f4d0eb21bd415d85ef04ed397620c8e4b878232ca708c2dd1c2e392c24f8f7c99631b54ab58f230c2a567c20c84171cba38447068f271f663bf479a87590eae3d347c28421196232fc1e084a91db60b747254e5d8c2a106420b8e1f1e4e3ecc7858f410eb21d5c7ae8faf084232c465f83c109523b9416e8e5c9c2355ac240829d1e491206ade8041087a185411d8783042e106c20e824f0ff6200c3d4885b08aa114c28586f10de61d5c2f786b70bea1b1413e85e10b1a014400c806308d2124c2408e10aad7106c20b8b27076e3cc27d9c41b083a018c9f1827c9e37187430a829f049e1ff4461863d0d3219e40cbc5f50ddd02f6acf8419082e571c05e8f631d5a3c5cae6843f04760d0c1a4833d1ef23d247928e7b1e6218543ac8f271f66102c704853903ca0b6c01980591eda391cad48ed6817b571c20d8417017a3a840cb8e07876e3a9266dc6c5027614e49d441978832105c1a0833f06763b1c7328ea90eb2102c0da81e903ca0b6c75f8e2d1d3212a401d8453032e55aa05ec41b083a010478d8f2306860d2419e8f2519b618547c68e0705b60b7c12688030f96216c05e95d100c609f42f79386aba3573c6fa40bd8832105c20581b52b9e38a47358e6d01f6025405e55cf9f66568628584549f67106c20e86f50bde09f4797c00f003605aa703c0411e5e3c9c70395a708aa142c28786f50d8a3d527c6c0410eb21d5c7978f590a3a1154ad38e071e4f0aa4a974cdb9e4a0104acf8419082e3e347db8f5f1d2a3d1430e95310552389402c8cdb08aa114c793840b0eba14747d94f2783d207947d984a91cc13c9613f952f04fe106c20b95a105320a7c6fe4f23ab8e3cac7938f2304fe0a7ca978e009e47010412686151006216c22a850b0de61bc436287571e4614547924f1b8082571cacf834b06ae3c4c78d8f272a6209fc12688030ffa216c46184550dba5542ae6cead06963c5aae5c7fd11865542ae4d49f049d571e20c841b083a571619983310bde006c13e55c38832106c7bc956d1e2d570604f82d6ab7f025405f55bdab3e106c20e861b0c3a09f40318e0cab77200c42d8452aa43548422955a78066548270bc419083a37be33480ab05ad336e20d841710ba21543e28805118601f445c863f074a0edc7a247d980660d2c45c40b58c2e02d22b7d47b0c7902d6765959f04361e1c05a8cdb0aba569c70b845d26064bac0238e0d1bea37bc3ec856e9c2f1e1cacf821b0aba106c20e8461001e004c026804704fa37d470685ef2752385c2a885131b65569e765841b083a569a743c6570909336e05a8ecb1d0e336aadcc30f060e31c2adbcb692b5f56bc6844e87ab3e106420d841d08ba4bac22c800f002600b4285827504fa09fc2f78629067256dc7438f88ab6f08443be8551169e062c745852f0b9d56d63d387fb049d56ce5588a75060a2b52ad8c5ed092156be1ca95ad8736355aad3c62904fa003c9754cdb816a1e1c765959f043615745b184190836107466d818f0322569c230800f002609f42f7833899b7106c05a87871d96567c10d855d1a0610646948b63031e062c0c895a708c2013466d55a78f0e3b2cacf821b0aba2d8cad38dbc99b7336c18e8e70ab4f106c3c38ecb2b3e086c2ae8d03082e35443be82110f2e5354415884523fe4d242138dbf07ea2f6a05acecb2b4e116405a92ea9dbf106420d956c9c37180c1a68ede88d711ac2ee84f296e71ec44324b0d81f64cea584d33704991f660c695591c0915be70f8037015e15bc0de8e1b0a7614bc7128e170e1a15445b9456f9c3e084410b856f1c2e14bc29a81ef161a38922b7c50b0422085c2a8812d1612055c0f787d90a762274712870d0add56ae2e280dd04112c363868b0cab430ecc7a0555b8f864c760c5807c9e3f04ac1a4955a816b142cacf8419083610740078011002600b40268047009609d413e827f0bda17bc30d8629067256ac05a8f891c1a3a1e73f8eb11e36181c0958349049a200c3ee818b02b502d605a8e911d0e37d4732860700b209343fd88030ffa1ea43e188c308d201ec31e84af01e64c7205ac41908360ce428580b51bf2387c700860702560d24124880310021f74464815d037a386c29d8e251dbf1aecabe40b5887e106420d8339083a0b5c02c80b509263b7c25080972b4208ec02c843f0832106c19c8f1f0f521e9c235812d0256153c2848f22ab433b0c75f853b2b5902d628595a12b5e02d476195adab5a3b1aad7cf271e5656b60c5870d16b502d611d8349025602d445c824f0c163eda05ac7fb10061e9c3ee80b502b956ae20c841d05ae39747148e4b1c7637bc71695ab0692016424888b9095e238e3fd87a911c556a604a81332b52093278fc7fb2a3209341a486071e4d3b7e7418f7d1dbe384475a8f1f087e08fc04a8059069204acad49518ab5739747148e4b1c76393c6f78e2d1c66) (ReplayFast.packedGroup 6 0xecc7784fb39f5e55dc18d80b51eda39ec01e93a11f66550c1278ef985023be2aa1c6b90a3604b49eec7fb1006200444787dd119213cc0ad85650dc94e861b095c2a66f1b9496fc56509e53ece18d95c29f5f106420d94de8583096c16085e09f33093c7c4c28105063bc27bac4211ecf0b941894f6388321074ae04f3f816a094c1584eed8562193a76dc4190836537c76d4ee38e1e1b9276dcedb2aee3b8c745850f0082115442e880510a239b2774d49f11713b8e76d8041016a0a1c77488b91006216c7ba841908363b8cab68e609dc7010405a82871172200c42d8eed1dc6106420d841d013e0b5c2fa83329dc755dc771851908a93bb602080b5050e22e4abb841908363bb4ab68faa9ddb02d430f8419083604b428c83330d6e1b1c7764ee99db6010405a861f2aee106420d841d06c20cc4199812500421adc2fa86c705ae39847748fab0a323bb44288f0e9ddb10f405a823d0ff6223c2f084f50cae15c4acb8f989db70c6c20c841b1db6537cae183611cf53b6eabb8f6d0886391c05a861f050e0c6c11e84190836107419894df0666570c09280211cf61adc2fa803d0a360b5c45c8ed70ff6223c2f084f50cae15c4acb8f669d973b5c75fc2e51df13ad620c841d0cbe5702758c80504953a8634e863c9c9f06340ad4e099c66385c7274e018c3a18f258dc7c710be1212436c86d09092c36183830f1635210699b95188f83106420e8f12817b56ec12740b59d96106c20e80b5017a4e841568edb10821f047048b0d008200d46fc4b0d88361074314827d0036006400793a1055a105c5868e9d1d8e18444068ea11c023aa419d84211d623afc07980cf03ce3ad469f4ebf883610749d082ad0c5209f4007801b1c023aa44068ea10832105c7768ebf1a2e0f0416e8e989d7f106c20e86110c5209f400d800f019a3ad429f81669d6b106c20e92df04861e0c10b8ebf093a3ad4acb865d0b1a1b142ff4eed882e2a12758ce9d084237e410e8211082e046c9ee8aae9c03106c4068ea11bf2106410e821102ca07940f4811b27ba38b475f84a915122a8418e8a94961b106c20e862904fa006c028800f274209fc156860d1d620d3c19e95c71e2a3804776816503ca2c3471d4eb18c1a106c20e93a104fe093c401885b08361074314827d0036003cad0816a9c131f044208edb083610749d0827f055a567c7b18ead1c123de4019880d1e2e0cf472582488f83210476d841b083a18a413e8051274209fc15687c11d5a382473d803303120d5403e8e7f8f7e1ff412447db825a1f6a3e0c41b083a4e84156862904fa006c028827f2b3e1f0430680411d6237d473f8f3f049e392e40187c30322392a79fc33d2b8e39c2758c0410c1a0d5412788030fba1f0c292818d02b604ac09687db00fa38023edc419083655dc19c86c71f551f0620d841d27420ab413f959f1d6237e473280350312392c3e087db1e7e550c19f95c71d413cfe095812d1d4255dc75d48419db6106c20e862904fa0064028800f274209fc156959f10823cfc3048f891d6237e47328035031214b4725936908a93e267c48191031a37d27c4c60900820d5c127880310b61f0c03e8df51eeb14b422a4f3f9d5a382477c8e7b0c160d5c0198189049e200c3ee87c300f203cc07d8e47019e06d447c81551eda04acabb8f1690833b6c20d841d0c5209f400c8051001e4e8413f82ad10823ab47048ef90c160d5c019824f10061f0c7ba8f3f01e603ec72381e7019d3dd63058e0900660d5c1278801107e200c3e18ef9003201440078f711eea064403c80f3019e06d40f28faf1e913dd63058e0900660d5c12788030f863be40288e4701f63cfe0c880789083106c20e862904fa006c00c8051001e4e8413f82ab055a3e2479f86091eea00d422a8f8510ba03cc40288411f664f741ab824ea7bb3a7407d8e2c9f671b5420c841b019e06d40f2824d1a6a3aa474e8ebf1f5f108439c83f89eeb18247ba8df89f13182420d841d0c5209f400d801900a2003c9d0827f055a3cfc7c481e7019e03cc7c28df91f1b0104a4f824c9f0b00d47c24f898c123df474e8df91c5a00d407d8f8588aa4da403d4f7d8c123dd61ab8f5d8082572279fc50b02d53c4e170865f05ad3b6e20d841d0c5209f400c8051001e4e8413f82ab055a567c7528f311c0a1834020824d10061f0c03d8edb01e6033c20d841d27420aac1568e051d4a010413f959f0c1a093440187c310b6115476d8f1303ce147479f4f4d8d5e1922789c41b083a4e8415582ad1c0a3a94020860d0c5209f4028827f1cea556c401824f0692571c7894f358cae4d9c9c54edb9e6a3bc471f80591db53b0e3e18e4a817b02d405e8ec30c0e18147564ec39eea183476140bd816a02f47654f278bda19e2792c1e902cd3c8e30a86ed1e3717d433c4e1f861e0c1c6394e078cba4d6a5cdc615173502f605e84818836105c5938e06817b02f42408e1e9dfb14b49ee4e1faab2387a772c0412b96093a725c05900f9387eacd8cd29c1b552c65e4cb18e1e334a240d56b196200f405e959f087a12047c48e0d053e093c401885b0a4a29c2706c03d0c2a567c20d841d1c1a54bc0318f2704fe3bf413e8f35049e17bc400883f0dde1cdc3ac87571e9a3e140df8e1188420fe2240c6d51e46384470f848104fe0a74a9795311c09387e01e86150836)))) (q (q (ReplayFast.packedGroup 6 0x1fec401880f10be1f2c06080bf036a06f407990450eba0b6c8048657058e207c2428487077e0b8c25785710662102c0d980f106ee10b410f4653869240847128e83049a411c13f86530d4e1ab4a40901b1bce0a048014ed58c52189c801805b206d3b2e31384769d7f3afc0ae4ec78cae203c3d385e104ba207a75fc4f5111e1f5a75dc4af096211dc7f64eb588f23f52756c2990add3aa638685689d330d7c0dd93109ce323e473888de9d2356fc745c0ff20353a0e3038251049a0d241aa827f050e4084815900306ea379c73dc5ef04f539e61ad81bb2616094273ac65d092139c63fd8801111e232499b4e618cd2124a72cd47b049939561e683369c87201446f4e3f8c3a38ee02c84689c6f0dd413d4b458c3e2d12719c61d0c7d38a627284769c1311e481b4de786aa0cd41ba902a99cb0dd419a41438e12050a655c5e50bc612dc23b832780321242168c04104a10b0616881ad07b109860998343064e098412842599c7609641a18e4319560b0472c4beb8c1a010412642c18c1a0104160860d008202d471b832185020932160c51d293d096619082591c8632ac72c8beb1c1214741604beb9cb21e0c10b847d0b1e54cc72a851517d532ae20c841703d2339212cc60d008209443fd88030246216c12c8e650a3a143c72c8ba51ca91f6e2bd93b684b70104a7642598a1614e429f84571caa396435f8133093a0c9c1e08e0882af120407b825904b6055c3ed832106860d2473c47db8c1a01042858e711bce3c52190c60d0082142cac3415784b6096424080f72ab2183402082df02ad097e30680411f3202d20abc50b016a38ec7148e3f02560d24141824f02ae200a12dc259090203dc7238f17016a39ec12d83692ab23cc212dc0b51df204ac1a4803d10123de412d8f49049204ac28587fb1006048c3ee832502ba1afc0df8f6d0a623dc212dc03d069204ac05a832104bd096624087db04b2096a404c60b0d76093c192826182461fea12fc25f0ff6093c2ec85d5064a2024130425f900e048c12f432185b23b2a12dce4701ee3c5c73d8349083a096c62a82d91dae3afc05a425b9cf6149c2908f791cc23dc212cc7db09020b7c714852501ee38ec12c8e3302560d243068041087a02d420c841b083a32ac65b8c550642095412787fb100a096a12cc12b0692149405a8419083610746558cb704b23152735c2272949399630682bf8082561a12cc2bf0c1a010421e823d04aa0964ada42c18c1a010421e82c08fef04cc3fb42c184a20b043fd4e618832105c0f58ce58eb6102a3fbc6bf09e91f6e24080f70fb63d243fb8e42917b56ac45e47f78082183478a8e7906921fdc3fd843d1d6a3b5416085190a5614b47aa8f59174a3d7a652c6150de90b0605a823d0832106c20e8cab196e315419082c08fef02d412782811de91f6e24080f70422085c6528e471c7638a40f680410c1a0d0c12887fb100a1f6a12dc0b5047a106420e825a8fb704ac21e87db19ca39841e087f71c65398621e80b5047a106420e8c4d04b21e9c04987c08fef02d411e8419083a105c19083e7189e096e12d82590fee1e9c32a809305ad33962928ba0994b120407b8ca501ee3c5c1a180b50832107475a8ed707823afc6264ca58832329472e8e71068632dc1e08ce49cbb18340208de786b6561a652cca50a4a39c2652cca50a4a33925d2c6151749339675a8e6a994b0d0c72e4ca3909e10aa5f5c57319c92e5e2f285f50dd91f6e20c841b082e328c65283e7172d041e116810684bf09842ee832481ef03dc71695770832106c19894df0666008436382df083217d420e82d71d323b1c75d8ead1cca146405a8ea906be097c1728e9c84bf106420e841718aa3134627854b07d20f9c62c85bd1701055e3ee8e4e8263201c13140f7863603dc306860b2b8503de76d8faf1f664e8407b8e611f663ebc76d93a101ee38a4abb8e550082550c05a82811c6d03deabb80b501ee04c47d3815704be0a04785425f8082550a0abcedf1f6d04c6abb81310a3214b476f8faa82630104abb841b082e04c40ab825f06c2093c40187dd0fb606d49888b271e791f6e20c841b076a0cc212fc157008202d4129841908361f6c12f824f10061f740ae81b5076a0ce42f785e71dda10360219592876b004c01080ce84bf106420d83551e89055e7c480b48263106c20b8131076a1f6c76f8041016a09fc1578e2500ae062c126843d016a08f420c841b0ff6200c3d387dd0126055c0da83310026033a098c41b082e0ed41b0804104fe572207bc41908363a4419995771d163dd476f8e950d72145c18d8e6d0bea3d8c73585e70bde39d46f38041016a08f4206828105ca09343fd87ff101e201c447881b103e3a0c9a886490c9e15c434c82af09ea13bc7b383151bea001c098822d01ee2fac12f4f75808202d420c841b05060b7c73c834f049e1ffc40d83330bde17d42f38f630c9239ac34c8f751cd94e86aa493a08fb704943ed53a19f6601047d78edb2aee4e84aa58e551c52550c730cedf1cc1552e020955b2b36552c29683612b91552e76f80f32aee02d47d58e250a32552aacdc1152b493d16ab68f44aa870d84aa1824eaab755dc7488e8b1cea3b7c74a85172ab637d415785491845556eabb8e8b1dbe3a5428b80f3016a552e02b8f849e9b183c7a653a1816a0a0413f841b082e) (ReplayFast.packedGroup 6 0x4c440de85ab1fe505ce0b988db008e01347e3812d0d72142c01684851fd23a643eb888f09e61af42a88fed0c4e3fd4301957c890b011c4118813009a3f1c09686b90a1600b4007844305b63f8411f8657103e3f8c17182e51fbe118c44c87df02b606347f3848504fa0d9c1ba83251fc9121630d86290fea180c7fa4463808e01347e3812d0a1613cc35e85510c663fb20b9c047009a3f1c09686b90a16185c016800f0fba225c74c931109e63fa40de854f1fe61d7433c86bd0aa21e843438fed08ea189c27186b4825f00b4097805d0c1650b4285817306c208ec35c93dd11bd09763ee889725be056a12bc05b04c505ce097805d0c161ae4a16850b008e0134016800f02e606e412887fb1002223c46484f30dca153c2a8870d1faa553c7ed417380ba182c35c942d0a16011c026802d02e63f441ab82511002232438886e482e70134023800b025e017430586b9285a142c30b802d0026003c0b9824d0ff620043fe888f1192230c279854f0aa23f5423c861b0c4e3f6c386863b0dc21a64ab8417384fe095c71b817284af17bc19a837502e7095c7e4412f80ba011c026802d001e04cc0968fcf025e1fec305825106ae3f44126827f1f9a21441408fdb1f9218a471b412f825a0134023805d285a002c097835706ba3f4c099800909da05cc3ae854682e701340238fd1101e37d47e7860b0c2e00b4009800f0cf20b6c12e86991f963f342f786cb0d9e4c547ed885105321ff4461817305931c3431d41738bb6187c1628fc905c60dd413e412f809a011c09681331f9e37d409780070c1608ec35c850b0c2e00b400a84450886094440088c90dce1b9439b86790e1a3f6c35386ad290217fc30d85e10c16142c40088c90dce1b94388878f0e32186c4038df31bee1c347ed86291f923f34140817284bb0b6c19b83351f963f341df837505860b947e4417384c6099434086fd0ee9002e02e86b9285a142c30b8047009a00b4009800f088619542f685f50cba05cc0058009026604b47e78fc71fae182c12e87fb1002203c42f85e111920b2437386e50e6e1c343888fdb1fa2193c1558fc90c423f5423b84af090a126c6f38fd885930d7419b8fd3077e0f341638fca84bb182c2fa825106ae0cd47e883751f92093412bc2811f9905cea16805d0cba17d432a86b90a16011c026802d0026003c22181731f8e3f5c11d860b012e09743fd825103720d741ab8337066a3f4c7e883bf079a0dd47e58fc9058e093479a881304ae1eca12ec5ed0caa110c44785e10f4e13cc2a784631d6905cea16805d0cba17b432a86b90a16185c023802d001e05cc1a6825d1fde025c35e84871132224c4478ff30fbe21bc46a8e991fd2386c7fa875d1bce3fc424d8ebb0909097602e860b285a05cc1a682410d72142c7384173808e194c0b98e4302e6182c1b086b90a16226446e84f30dca159447c4173808e194c32e85ed0caa1ae42858617005a004c00784431fde3f9432f80971fc21af444c8891112e1f7c40a800d113a05cc2b687f504ba3f9c1ac8e4e84bb17d432a8337066a0efc1ba82c904ba3f7a2b6c65b1bf217d42f6850b0c063fd42b6818d1fce0cd43248379262915b60ad86db0ad91af62858047001e05cc2794653847608fc32f8fe08ae720e41e441738a9e15440b941b983720d2c1a68fc683733f3c1b08fe482e711e47f6405d808e017481d8ff7009a3f74096942d0a1600b400980110cba124c2b88173101e223c27a87f70bbe176435b90211cf240c416d9009058e0efc19b4173a85a0044023805d2076197424985711fee08ec0268fdd025a38942858617005a0054009800f088a110c3fd817306920d6c810903126260b6c74186532012411c2ec809509ea22640068ed50bfe1b2c0dbd3150c9105ce3fd87d70cba3894285815d037606f481890450eba160433c8e830492411c13f80d9a62a18949e4405d808e01347ee812d1fee50b42858617005a004c0078871090e411402e904701b21f1c3eb815d037640c43ae82db1bce402481f849b1d21036604b823b025a110c44787a71daa03642ec8e0881b3110c04b812d04761e9c4078487208a15cc7118e271cf2094481888030eba0b6c3ee900902ba056c163881f037206dc0b980d9041220f46f386bd207e126c76b45738bae195c73c900905b640c2243c097025a06f4250857302ba1f5c42f888f090e177c27a405d825a181c73c9031012e08ec7118e2708860b6c74190090ff6200c32b880f0f4e1f74163881f02ba056c06c81b9036e05cc10487bb107a1af42f08ec70c3a017235ec6bd0d7e0f22438c047012e3fdc11d804d1fba04b430b802d0026003c221834906b60d548109031205621c4250849b208a40fc3ae82db2012195c6f390470c0e3a0c3fd880f058e0efc19b83310d6e0dd476390029bcf1abc33c85ed1e9921c600880471fee01347ee834920420d6c81883552056025c11d812d285a142c30b802d0026003c6f38e830ca6411c2eb85d910e23b5c3e34871801e004c01680470c2e50b40268fdd1fee00441a4902106b640c411d83552056379c32985d90bae3a0c8238097025a142c22180bf1d1621d4438800d0f623b54704c4f30a9e15447044e8b81e6025c24284af1db63a2c81f4edb8d5e13aa76bc44310be223c3d3848509e63b54257855108ee40da6f3c0971c4a)) (q (ReplayFast.packedGroup 6 0x1b643c887ed11ea1d12af7c03d049957b626985d2abd7164c34755e983fa071aaf1c3612bc5579e4179314abcb1b640a6911eabc714b441155e188ee03ac17a55dfab8201bc34a9008abbb2d3c69f83ab1afd576e0d48b3cabb30a8c1449140abaf575caec8a31072228caaecc39b074a2a02aebca9b19a60e3c52155d5abaa334c656839b16615756aea83a507222ceaaeacd11071e2dd2ae9d5d320520a347fd55d3854a0a2c8db519185420a247ef5163869a42da861d19121860d348b155d18b561a3aae7d335071157360238088ab9301842af55c7962205345bc55c383620f82ae0c06f04f156f67ef828d1fe9567e035959eab77015caa1552783723fda6f2c7970456549a068c0d11bc956d61e78336ab5729142b38aeaab53004400c808cab4f018c0308388ab4b46641a09164a27342d41a6913890cf29c4048480b9016219c99f55a18d2a13aaacfc37b04f5549ea6a9527084d3e160808f84a08f42cc07d9046ab3707a40485593901e08faa83d50711c9561e10c811aaafb21340a687ed039955de9d1807aaae308d49ab555b827e1422aa7c4b90f69550e01a9542aa970194765554380f654ce9b488eeaa27038c17a5507919e1a7aa7fc6d907424952a7ec2ef0d2d53de1058215023553ce11781eca9df230c3868642a9bf0ca41c454dd80ca11da0b9c17308a505760ae800901815306117811aa96f0c1c31e52c984864b22723c0331c8d098635f8260a95b547ca6054a5a726544aa3cc0eb29b93b8e1839478865b17ec19642eb8c063b8a12cc22d05d503de07b82589dd318147744e9180763a422f0c2970bc120261a588089cf300e473c4f1f807a3c7a772c6051dc92fbe26d8beea87f1e64a1f5445845a5112979d52f25e540de3119036904718344114f358c0e3cd2a4fc03904993dd601e8f7490e300ec43853e58c0a4f92097c61f025d3a6601b8e988f6700ec3d95485882a56aa174c30f05d151f606e9484a8e30ffca384579833e15e2a04c60d281151d62988ba49fe71e8c9ab418183023fca75dc0331d752d161498b44a8c70fbca7f538984664e228ffc233295929c63ce91fe903f10f4538423f847e207a46fc23b11bd508629c9532a813010422953f18416085408f53dda7ba4fc44ea83e712ed4fc61f483f512cd4f764e689eb07de25a29d0c60511dd4e2ea75829505463fd29b1c57b092520ce3848832a66f188c312878aa65b08c4a7b53158dfa0dc2988c3ff26170b2c24252f18b5e51a296fc09f01364bda90cc0210026045c0f080cea1eb069c2c650e584661732838c7850f021b4c9e150458be217a4324503f80da11d281dc213041a07ba81bc6590c1e17fa818c2af011d40263158476a00701a410f4ff384da0e1a211c2a1054e53ba175c30308464d8c1754fe99fd20d241b092449fd344b41a590f69fb33f641a5834922513f6687a836124813f5e7eb924b06c243ea7ebc34b069244d2723c285161201e212cc2591c8d37f605a8285050237f27ead481066d3f3e072821e9f97089c116822b14553f2618e83648b6b19a405585b509253f1e20293749f6f1a342ff468f84721a3a7d9c0a90b06124a411c04110453e9e11394749f331544aa64f8982560d249c24f7980c602227bac355049d3dc600084549edb186429d84609ecf0b2ca7e4f6390ce200a7afc18b16a53d6609c816c9eab18649634f49a6123cc2727c12d0a26393a7a2c51b0dc93cf60c8871316b53cd614f824e9e6300f40ad4ee980823ba23ecc29f0fb13c5e3e288689d6318fc75888c69e2b015ca834f0b86ea0cca77cc61726053a8630382991d411b8638686e09deb0cd41f047e38fc6109a776c02102d93b7e01081649db7015c9784ed78272059276ac03910a13b1ea3e824c88d312c423442638c3e015c14982629d77181c9964eb58c0e0932745c6c71d153a4624f84529d1714fc5cd4e838eb61bd2441c883096539c6302829f0c7d395602282a91c87018c0464e25809a116a711c40903e5382630393269beb1b1c6f9c139066d23e61ba880c85a3183416848dd8d8e395246ac6192a7511a602d862108d11ebe3d887ae912f185c9f84871893e115a411c45728ae0b4240ac0ab0cd212523fac6c7066d1f1ea2f873c8f6712a422b47758d8e1bba38cc56b0d7b227442a46538ca610aa340c72129e6538a329d409109518eea2f873e8bc300bc07d85b1961202022b8c2e504c515b63ab853f0de113d61b0824e898f1974246448780ca11d2242c73303620f7a231c5d508a9110e3c9871b28c510b690c9070879b412c872849f21c10b0e12182b2847b01bca104173a96e18f2097c60500bb1c4c148863e801704bc023804d1f8e0174a16800b02e60d647f3835f1fd206e40968df90d72142c0098011001e13b42a3823d1fde124424985710b0616cc2c085b109ea226440a842d077e0f347f0809505863f8c9fc82e51fbe0dd49678334885b0cc4205837906ee10b4217821f098e1e2a11ec047009a3f1c0b983591fce0d7c7f481b9002608f444c881505b63f8411f938b103e3f8c1df82e506620dd47ef423d808e01347e3817306be3fa40dc812d0d72142c009844309e6118c35e85511fbe17bc30d8fed047a0cdc31383bf079a3fd47f086031e6905ce023804d1f8e04b435c850b005a00440b98fef092615c427a88990fbe) (q (ReplayFast.packedGroup 6 0x20c8048cd30ef659ac04280710f0a0b84b7296f50582346ab0ac085018a04349739614adfb0fac68a56f9a21a1a748835625992e5af404196b52c4a5bdc6b186592df21964b7dcfc70cf15be61db96ba9a3703741f583f11a35589616f93792c4958563c487850712289410f4825829a1c7441255e98eae3c8aaedc6150cf1359e3c48d5f827a585263dc11127fd2eb60d695da81bb088c3bd87852bd231ec6af8d1b082a171406e819b175a05c40bb855d1acd5bde11b80e509ca047ab7ac2a9076e4b9c1c455e984465bcc424884d0fc21fb4a0081930b2657a2b79c799084d5bc61c282a907115aeeb5d86970c5a0aca512c24702822cf24d1ca2513ce0c144d156ef8be617e434b56e78f2e109ab60d2450686466291cd18324720d2c94d4c978cb21e243bd8c9726e208d416f811d29ee561c3548fcf2d81325ea8686590ef61e14a0093ff09ca5a246b186970cf218ac2d685b72c46325ab63d6c71a890db60ba836cad935b2469f51cf99a6473c0a68bf0adcb524cb6f96e4ad9f1b1c19a56b7adce5adcb6749038782240ab76c0592dd700cc99d533980664ce4124406b80d65ad2b74c78925fd5b9e5d18cc307ea33aab67cd7107ee2f02b65c5670aca363ab14cb5316aa15845ad4c97ad965b3c8e79629192e158cb6356e58cc60b5ab71c6132cdd5b8611780cd02355b7e0108336adb318ac2395587841a561a8e7d6d916e9358e2f191ce992f358c1828c96adbb0d1491a56dba4aa43fc1a6922a97e32fc45e156d9969a0c1459156d7968e0c1458e4cf982ee05d467c418183020cb2a6bd66129ad2ee61f283f107e62ee2b3fc20d2cfd5b561d583a116555b0634b96bb2d815b4e3cb87991b4d5b465e8830517115b3eb6385612d9b364c1828c80ad9735146a585611a855b266be830518fd5b1e6cd830519055b161f8968b2d8752840e656c18c5a0ad2b5fcc89060a369ab5ec60f2cdd2fc65c9830517e15aee3c487810ef64cdcb3791cf8bca1a5a8d8d1b105ca473aa7fc3f329fd5ae611383f12d1652840e154a3844e0fc4a51968aaceb17c4b3a56b7ad6e0c145cac3f107e62e52b5bc3f107e62fcab5ac7890f021decb5556a98cc21242b3bd6a92ced026e04e809b043d5ace007801101e15ac60a083cf06615abe0348476ad5b0c7469c56aba76209f2b54c6230c5a0ae2a58c20b29615a9e2a2854d0d8a1bbab3ec56719292486106967c923f1a1c34487850ace1594490891f15865a1c56250718a0241c2b52d6871905317e631968518bd53d6a7a83c4ad0b1c6c2cd819d2d095a8e1cd8c4aad43159c573569f8ace3582b4ec3b705715a6e3bd9348ad33159c6a14d538b36354ab4bc5a31afd5a562d584ff2a055a4e2e287f89387159c54b494392860e6c4e14917922e0e6c483569187e2304ab47c7590de93ffe7ff8297227d5a3600e8476ad17089c1f88426ac63090c15846d38a021b4a412c1751f920c74b188824ad1317bc2fa8696914f17142bc8721114d5a1eb3293c2ad0b071c3f7c7ef27395a0e0e381c3094e1284a41568187ea1c7439e55e78dde4b323ddd5e70f7559fe10c8120acfb086408f567b87d603d2b3cc4fb0ab5592e2d0964aacef09f415c55078f2a1b64a838714aceb17dc34b43838486091c1c15673871259c699a930c914f229c45f4109a8c60fbc0cd8108acdf188c324566d80664ce475d566b876255c27dbc6911f6d599e0c29667028559a60a980b920a1599e3688388accb13ecb31c55b0aae060c23b56618896111c2ab565f848e112c36885fea187430c0fc4577808602320cfc721033e15dab2ec2450486544ab2dc75b0de1596627d930ca7174e2c15094eaacaf0fa438e86d70e7d311636e86d918895956475939caca70e8458a56238aba588c2ab56519b56365c36e8cd4ac9f372436e8cde90fb15e443e947cac9b1c6c0ce964b8e7e59263f781c6a52311fc94856478dbe334ab22c6d90dae3152b21c71d078d59064178370ac7f1b64601563d85320a04800563b8f1e50941f986d92c254fa6a1893e8ac730a941458297228158de2b38ab2ac6b1aa49b546818b821a02b18c82b2c6158ce010801b01e158c641b836d05ca0f1ab17c1850711431e14b90c6aa4f05dc07a4a698aca29a2340c4130d0145ae13382b2a1870a9414b90c29faf3f5c861d0c322d6467a7f4cfe9233243141a691649e2f3c5c03d41f983f2549a8b5c34d06c245aab16c80b04ad407e7fa834b203d58ae105858cac53369c2b38d92ac4f16dc2a65625876e0acab11c17f0a0d40f681e82a505323fc2b10c21307111efe0ba93148f5701ec3df87aaa07b465c14b903c91c3236447050c39fae431a7eccfd92185587e2d6858eac3b0ad413383b705755416a828078ac37010422b557780b255dc7005619a876333ab0bc4e527fd16c601985b0aa2308dca8856158282087ab09d325108d584615a960f84ce0edab06c62108d9582e0d881a90a0d564eac9824cac1300cc75d80592671581e0c28386ac0b0104127413182621feab01c01b011154860209520ab27564c3fd42578c42095ab00c20d0ba54336866834b21a557fe40c87fd049957f611383f511f557ee11b811aabf3229c42355f7827e141aafac0392b7e1f263e4824c82170674a64810aabe705340c941f983723f741a490208397072c0fc81ccabe3) (ReplayFast.packedGroup 6 0xe6c37e8681138629045f98bb50f1e0c7438e87bf105a20bc41c88bb04020f22520c229029a15cc69e85672d0a34ccae88d368ae705340ba839b0ae5270e5d18c57197233ac0cd94a30fca5b1c66e46818dfa19ec3ca830713862e045c28567171a57443408b8e93870c1c11489c30ace29040a696850d1e164caf881c70336319c2d58c6894830c1c3ca82290d1e164c62980b91899270e0ba839b18b231b40a68573863a066cb3d87bf0eda15cc41640d1961a0344b7a8d1081a3334c20f89c3060e08e406849c382ea0e3c6358b9319420c740a694632cf620ec3b89640904b19ecaeb94d5104a29045198a2b146228d4522879508261bf418e871d040b518c41d8839105e22fc1029314904b53544128a4b15022a74111814d2d0a2a64ae889c2904b5354aeb8a4d151e296453d8aa9104a2bf2526c67b29aa1bf43ca85670d1e2ab45538a4914aa29342d5868114ad2a9e2c982232afa0534af89685038e066c55185ab154d55f63ca8a6f1506528c475951a955b1bf454895ab155a16ac3408af8a9ab2c346698a9b14b62aac57f8223029a5c12a51c82b106e5354172946a948f0c14b1d85a3148d2bee9bc89e901ba4de457d54238b6e1d7a63ac3eb07da2f120e6c1cd18ea1dec6b953258b5e508a6b9c6a9284d073663a8b7501ba073447397109aa7010c0674bc387ee5a1259dc3b10575247e2b28d44839b31d433a81cc8fcf0534b6241cd839a1f9c5a341cd8fce31d4344891f01ba07345ba8bf1081a402459d9676972b168c69f4b3b8aca20cc6a247e798ea247c0e683030f2e594c3f3966b16022c545928b1f108e2e542d186d926491f9e342868926b602bc3c08b890f2e08b4628814d0fce5ae42c98195033a163c64247e7972a55f4b4541cd815e2f0cb7f8b3b1ae6334c112814d0b460fdc0e687e7108e50946a54b4d9aa6356248fc91f0cea31d251fc0dd1595247e06e938f18ea1a2434280af0f024d6c5a6891f146e28ac5228a3b14621e5c7e58a5d2dce168c42694a30fda06540ce81cd147e054c2c785ab1479247e06e80af169a31d4339891eacef0edcb3b4b4d94b62b5c5218abb15fe334c111814d07ee168cb61942494eb2d3453a4c7581ba1dec63a932d145e29f4b8e85672692387cb778d60ae3b31d406e877b2e374cb45178a7d0ace4d24b85571986b644b2b8bc7810ef616dc3af86e90aca5c045a5862b10655c5670f9713ae263582b5ac22b0446293a63ac0dd16ea31d45f8939107625ad263ac9e918e9327e63e8303193d5c4e1818c9498e70c3c1838c7298eb31d406e939107622dd4b88cbf12d6b5ad420682b4ae1f088c0a689caae175c2c559570da4ea1c3493b570b95ce0c1453b57098cb219e2b83c40526f15c1618e868f0b260422b81d703057548ae87f922b069245bab81c2b300c65aea53fca7f15795c0632c93e18cee17fa035c78900d64f8413e56ff9aae0c0c6484bc397860c0c5c94d7399420c0c6b956f9962a0c1c59856f5860e3182b77c30f060659f2b72c3b526655b5e1828a46ad4b15945774d1b9a362d1ab29c3ab0606594ab0ac1450a0d4e3e9c7961515760e9451b5615873e0e84521538f99a62a141d58a309ae35a941d08397150135be3448785271e159cb0a8d6e978327a457d4b8797820c1c5c34c7d9ae20c1c63e56c78b460722b06c05b2c195aee0218088ad4b290c1ca8a9aad0f332c2b38b2aaceb1b6436e8aea94bb29741f983f51491297652e83f1152159ae181822d2dce2c041fa8b24ac4b082c2e85615932e0c0c4ee44cb841e132a639c56718e556d6ada8a6eaadf55bc1878307189d56d654783051509564664783031aa926464f18307132129fe53f830515f9544658e93ad86062d1a6b7c9db1a865a1c6a24d658d121e144cb89952d4a320264ecc890606352a626cb81189a531462c48258db2209264ccc7513d354444f44c7581ba2bee5578afb15912dd635396bc95df2d2c53ccaef14f12d361828ab096972d2c18383031ac92d2e63a830f19312bbe55a830515dd2cee5a6830316452bee1828a7294fb2bec53e8d6f0606327253eca7d27592beeac88afa96432cec1838b16961b2dd4591830714852c26584807c945f2c845868a37060a28ba590cb4b14820c0c590559194fa2aeaa88c30f060e31baa6fc13b0a85388e00a8023019d346e1d28cbc992f0fb45d84bf1801e56424f4cc870606352206ed50d01b924fe4a18397127d272e18e8108939327a41ca89ca9347279c1ca89c881bb03743bd96252cd65b5c5ac40dd8cb2325c11b80dd019a5bdcb3a8d632dde523c33c85bb1c45037611b8c97010a1dec3c296252cd656d41c582a901ba5444b3a96ef2c2a369c5f889a30ba2248408f875d29bd268eb4481111346346a5f8cc9701060214b12877b2cd656d41c582a901ba5444b4496752dde08dcb0a8da70cb22fc434b55b58cb25444b5d40ddaa22358c3bd86590cf203748e7c75d2801346e3c487850712087c6b395b481bb196464b96250552544411b96ef2cea585434b968901ba1decb35808501062fc617096e529f6268e0c285652d8d03763bd96252cd6325cb5e8659010a2fc44d191cf01ba5aec11b80e509ca5ba4b7c40dd8ef659ac041951120125a24b3a80dd1a35537ea8094df081503761f18d630cb201c433c840101b9346e11b82a92c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x40225c9d1571cca48225c8d2af274e14942879130971f125c8fb4a9995322e3c64382fd1a912e3e180830b18dd2e3617e8c8e970f185ca9d44c38c56130ca6e4b85842616325c1c49d21412e060548587036502f6306804101792dde82f849720b92be657c905896872d0c9004b4b894e12a49044b43a29e0a1c8d14b25844e2bea580c0e3023510ae580842a95db195c9b3823e931b2bb44c64b21a79e305257dcafb0855234e35187990456328c4694b198c5a53f2586d00d23e60a4c8d04b0b8c5612f434b4b01a8061a8257ed41315f7500c35143c181323a1a130c3c104c12be68bf849f23012bd69ea8e7495db58e4b1e95bc95cf08fc8a44ae58c12467a55ecb13186a0eac60b4ab7a202443c28b9108956b0a6c7fc4ab3825a14649c24aad85a2515ca044aa9955a2aa47fa8fdf05223f9a554caa9053a0a0c8004aa9955240a2556caad054e0a3c14d9140955b2ab489d829322f52ab614f8285236d2aa61438ffa954f2a9c296851924f52a9e931851b24b91b9e35d86e693cb484429390e09343012429993e6931b268480c898d1fc526864d09395226d268614f82852355264e80c829d1fc5263614f82871ff1260e32b94f092f725ec4c189e50602264a4c1c30b05fa26824bdc98d12f60c144c14aa5acfe52c40908fcf2d5d2a7602b8e4695332fe460a830518512a4660f8c2909aa3082547cd3f074e2d3a546c5b70ba12a0e287852320852a06368961494ff182cafa4a79969e159c6bf43979b4e0e5c67d4a7789aa51f253ac19d0336348252cd6292d9636542b18d9c94af1e1431596632db129363c495f6932308ac1138b04927f24fc4c8442b8f3210aa525c60d2a41250e1cb83ab167124fe49f83ab1285268e37e836e8d471e64351495b9346256a49ec3ab072e24f2350c7990d41291e0c590fe94831e643509403282528fe2918ee893930b2c0d283ff07bd15e62cb857893871c740cd96490e81267e08a93fe932327244ae4935997a0c0c628492f9ac65c220e6c3f3039a5a2a492c6150ee9248e24f9268923b40ac07d90889227198425c848c91774c5406ec1fd079103463bd80dd1ae60342412c5af27f915e63c983e90af25074a8d40dd81ba19d406841cd8b46584a06ec0d12c6a0734a8881cd01ba28e20e6c0d12c6a073406e8a5117760c0c5c441cd81ba03443438825132207346b788ba921b420c07d9026904b22ec0e680d1060619cc2b386870aca3592342c5ab0b1d073645d80d10d121a1c34281cd01ba1e1449a8991104a246c48e85ff0aca2ad4b329636904b24bc9c782230d121e042b388fb109a1fb444088250816267c4898245048e2494486891107c205340ca96831245267e2258017088a00a42fd892b02ca1bbc2a44913844623ec42488290ace1a2434386850f0a267c2ff86d9029a15941b296850636244cb3286f120e22b92489cae32d2a2bb2412c913104a249e12282e09227005c01485fb1226059437795e4904b1e1434286870d121e3c2b389270b8a088c47d884711b221142ff89c3147e1b640a68565104a5994b408aa4947f1e3c34486870cf61e145458a832cca1fe437d8a8c93871a1c34285ff044623ec42488290ace1a243c08785133e1b640a68565104a0d94b429665063652a4576499f8d0e1a142ff86890f0a2a2cb3285651519249e4938adb0aca17fcb328adc926b0374497938f1176088c06886890d0e1a143c28933157a24d454896e7029a1594424884d15e620a43f689910bfe5994378967515d60d94b48831b20e22be24c8c67301a124be52e892d957a0fdc54248bb993a28fa412c0910de2447a102c05b04c9034610280dd0ef603449968a2f14fa20942b393492e2520963bd932d14fa5a6c639420581ba1decb8d80d181a208141d89390840b037453e8a2f1386267cb4f820501a222ec4cf8b87138655bc06e8a2f029a264453e83a5125e5c5c41283e308022bbc4968d18933f270c06e8a2f14fa081406888bb0606267c2b28b4b104a59f24e1c0dd145e29f410280d111760c3c1838b8718e655bc06e8a2f029a264453e83a5125e5c5c1f18401104a3194577892d8b86549a45dc0dd145e08141148a7d01a20734ab788bb193e5adc36c892d170e0534b4285651ad22d2ca5d80910de23584b348d54925b08a41818b91029a15942b3968516963254a5d8c9a917728bc53e956f04520c3c1838c7d170e1b641fb814d0aca5a145a58c77297602443788e1f2cd231c2340c5a12835081606e8a2f14fa034410286812d42037453e8a2f0aca29e449688248d0303745178a7d0d0258dc06e80d1145e0814340891b14fa2094b52468181ba03441028a2f14fa0c1448696a50d0220960c280dd125e1e1441996790c565c02340c56714ed081606e8a2f2d6a29f40688a7f2b6a081452c96b70ace053457396850aca2bd4a5d8a78840b5ad43c28205029a0fdcb42856514f206143408ab70ace1edc5594681948e29d2102d6d7149d03460e680dd0cf62bec1f18c9907f6101441280d10d025be459084130dfa0e4445d8b0b16862ddc18e871d0f1e081245dc30716022c64592831d0e3a518c34788370b265952340c2290d0222ec6568bab1a26053436c96851a1e574404886f11a1a59a468348bb84520c1c5c18c4b18b6318c0a6819b18be574462e85a12be24e02340c67b0826) (ReplayFast.packedGroup 6 0x1240509597005615ec16f82dd02723eb47b08eeb04c23cb27f0c5c51fc13f962e285c300a201942338f8e9bdb3b242e28f111bda398c25280ff1fc3502442b84de9bdb3c44764860d0b8a37b4a048f3510aa221c26f830d2a4137b60228ded0946125c7da8f9b03ce1974050935b019e039408992fd26653efe2708fbd91121ffa79ac5c521413c6e0808f109cc33c4430681011db5382635f832498bb1e7c21945158a2a208a190c60d06412bde017807a95db00cc06780f326752b8643487bb900a3aea094c6151e364e1a093c129024e04ac3dd49838df21e141b9825305f51fae336944a8fd302ac730444180de11023b2d50b0b990c5e3d086890ba2083c2674313a59609f20dcc7a3265a06e20e3d0c106c20d2c87941b993061a2c9c887a303720ec47fc86b509c6458c27484d3062e0c4c9bc83e305be3cd45768765038d0416114814d0172072c3f487eb0fc21f440c9820302091d962c990470b562b8467e8bd316b635fc6c58dab1b46104c0ba82250172035423f819d02161d944414ae18db22f546c08d8d1b4a02e423f870d214d071e62e85931486296c57f8ad715c2088c0a686df15d216ac57b871b08fe06744769439038d317636c8acc95db1e8c3458ff90d6a13a45438cd326f23cd42c98983062e0c4c1f18b2b19aa331c5ce904704521e3c05c85ab0216333a4c1c7a304a34de411c825083731e8c9bc8239037209463ae85ce8373105c3d1868b2722525c9bc8ff905b60bdc4c186b509c64bdc33982df265a458c27483170626450404780eb08820b8c0dc8251087b2cac03b8a8684a310f41284983a9023c2a220c63308ed09467fa90391f8a401c3058039047e4dbc128443d8c0610f411d8299202640548058fbf200a10fc30e86bb1306382221ec6031fca3fbc7f68fe104821aec220861d15d906e6047939123920ee413983752d5e06e48db845d0122142c80f860305323fac7de8fe51fde3fb47f0843d10e2090435d861d18b947269dd86d9159a01dc5ae51b79fc60d2c80551ab8e0a15728b0d68719a54506615963f18594306860834d22c142cea408332a13f066ca3594c7039141c64198a58a08f59445738ccb0db23652800c60b2a812b9e36b96468d931b34364878a90271c043c586cd0abd20466dc8cd90db236da18bc4170f461a2c824938726f10c4e80093790d160b8c3d18699083e3fe435a84e309d21a3c8b182df15ce0c4c85982990c0e0c5c84f804120e10c5e30b88972a763eec83843138f460b8c8008ff90d161ad427184e927224de48b18ae705be1a6420f8313257a1a6417183130d1619cc16d82f723b208fc409881110b6206418b90472a76395495991350c1a14944384ae7a6f20b7c8cf919520c24de48a08ae725f6463a8b1ce750f6a039c97b51418d1e4de40088e75232a45048a2918f15cf2fbc429880f05b62b9a8a2c52f285945068cd9141112e002c86480fb031628e28a0d19b231e127c2878abf1aee03ec2a480451fed0c4e76a82990ffe206c18950a1a812215c26e5071abfe0c4a82cc62904f541563c7871d28d64b8c39f5029957e307c03b8b4e90af222442b5001a6f21a2c17187a3082e3fe435a84e320024bdc0738e750ce640a43ac86ef20931b0c360878aa08757449c150298ce648a490e91c92052484416f823f20ea204c42d8beea053456c303953b1df2117480d8fbb053e564a800c2db26f13fe6357936a9fbf0aac9e24f358f465162748d3510cd31cc433483de983b30741e34e878c1e192273fc66f27c1391e36c8cb499d71c246754e1f846e1e949ab4de78b6e172a6cec4e30d121e8435a4c1ba0920d3482a4bffa2c64512535c023092502062aa806d08f101fe040800100fd297e52f8bff14d60c0c60d46dd8dba334c36f8daa8dbb1b7436b8cd498cb489c28e921097f75c54b85429197f6319414e8291226d109633e84249ae711ccb6c8d6f8c5e1e2a6b0d3370c91311631482b0988731146214bf7aa523582531d56f2b69297e531830f060a297a531cbf7060e298a6b4c23d05f61a54b6c4c49aa3e00ac9e8806305f5310e6698c430dbe31226b2c281052a46da045c015003a022a6b1c22d085135866a683e51a4d2386470873c82ab00f4127930902a934f61588d378c521922699c5ef0c9134862f9968c9a3317bcb574d138116017c03284ce97f747cc5fd914c9a2311e403484cc8c770fcc3c9863b2849343e332848c81bb2124422882f106e03741b84d0dace24c7a675c18510664c3463695ce884b1e64a1e842482bf03ec73f807882b3057c00181589973189c3264cad841e05ba0ffc1ff0965328e0de81c121bd328630b8678993f303c5bc83e7182932762968e649937483c839849f24352fbe3028e9096330c1c5f746638cc62c624d0c1e713412a363ce8a8c993308a4b5a4c958e0259e2643c7272c3d1efe1cd87be98fb1c24b3344b58d0612d263bc0331e6931ce384960698db18ccae04c6b888e4b82441c5c511050976096825c98d3183c6f34c6780ca5722632d1ab05064562631c62d2bbd317e25e900897f70a1c8d04abd86160c145fd4a8f951e2af262ec65726e5316e11b85d098b312a42519082989b1c4438992289897004c00d808c8c47188c309864c97e715fc0d949e593ca148c29290ec976b19842464bab802a00740464ba380ca)) (q (ReplayFast.packedGroup 6 0x151a227c2610a1618044518805012614dc9818e2b1be2113c71747d18b8a170c6ea42bf82060afc3e7c0932a750afe081809308ba040c13082bf0f9e142c3e886010a16226c451888f100a3d1c3ec852f1d1e113c76047d99d1a113c75e47d18a163874300852f113637a470c47cfa85a040a35ec70d1b9d13862938e8e857f164c253942d057e151a26ec65d0bfd0afe2e085c309b9040e08182610f9e129425186bd0c06215c3ec80a109c2148c16f87d11d820afc7ad47d18cba560c3e88ebd057f0d7415f44e18c06171428b901f1e8e00b4020803f11223b0474f8e67110e079c34e84e1019d1af642b87d91cb61af472b85171e8e224444e86008d7b180c2bd85230d7a37ac01f85331c55215e3018856911700ec241886b08a51f6630188ef1d6d1f3e13086030f9d137e2e285c10132195c244410384c23abc4458e0b020631dc3ec835d06c23c647a58e7d02724cbc26f41038ffa230c757829f04c2180c38681030c85222e7578261111a39f444588031142180428f85111ee63dbc4d084de91170984757860311163ccc14e83570495222e4468e7d0e1a180c72a8ecd0c3e0a1c31f88c51142180428f85111ee63dbc4d0888a911b180c293803d06c2180444d88a3113a1ea440288d720263f941278e1b1eca3ccc13f82871119138607984e08127185c04946018b863aa226ecd7909f235ea262c5af21c9024e1308093098a183c7bb8eaf09ba137e7248efb0b8a1a7476a80ff1f7d137626e82df1e951376757860f1eee18041ae84dd1df6171434e829909be138226eceaf06ba183c7bb860109b63bec14c824b29de1ff2262c09304c23abc2628f4b06ba3abc30786011eee171477d869d0532137426fcfbd04951316757860f1eee131416f8e48898b171426284de9117392426fced51df51316401888b1d2e137a081c69d1df5024e1308093020613126f4c88f1e8d131630084c509463b04477c0410d7b170c291870d0d7a1152262c6010f9d113e1b08c768207024c1308601020612943e741038206024c13086011c5e23bc28b901f1e8e00b401a803f11221ec441088592026113c24b85eb0bd217946f48dfb1cce3acc75b806503ce02849ad802b026a1312477c2610126040c71785e50c023af4ac18eb710af125c3e7c5c30a461c3422786bd8d7a15a2081c09304c2179c2f286010082407c4778103092e1f3c1ae836110ae1f4616f8f512b063d5a3e7c6010a460afa081c59309a63f8479a869d0c020104229885d100a1db40fd82070ece19dc75d82d102060d743e787d111b2212c3a0842926d63562477c6010082407c2f384a508a63f84429885d01fe217c40284831e02237c78387db1cdd120e2e285c1200d024e13080930c1e120a42bce571c561f6c72844838c0238842418fb1094614a442b81011e19120e3008035203e3ea42f385c309062214749852d08aa216444f8fec890717142e0857b1f2e125c477885310be120c04b80991cbe0b747734093812609826f5c5c11b21221629993b68fb714cc3ed4093910a18046f58041203e3f7c3078deb2812214c3d4885d100a17142e188df1d26024c028806508ce3e2a049c6010082407c7d480452812214c42f80931f62502442c88b3113e17042e185230ad2169436c808704fe02f2049c5eb0bd2179c2e285c1008a14cc09d93b7005615ec04984831f2d3f7e2518fdea03f145c80f5039a7ae11526f5c60f1d8922162e285c301e637ac0288065110a128c7ef85171e8e224441084670c1e3e2a442c5c50b863f8426f88850f52119c7594deb8a4637aa7efc4a5092e3f7a6f5c0f30c02215c25284a3092e37ac7ef901f88aa4f5c7a34fdf8bca183c72f8fb11f2e560c7d44f478b82170c35c84ee9bd7183c6f548578b8a137c42b844e9bd700fc01d85eb0bd237ac72f8e930226043497e9448898b010c9a884c50142160c10f8113019d3a5e07f8efa911b3c649b28ecc88a30284015426188a2098474b85c10b8622347bd803f094a128c24b8e631f6a3e6c32e95831f5a04b428c84f10f62216422a860d1d9122361308e97170e389c78d8fad0c2e4c0c4468e629e37170c0c585130ad63fbc447889a911b114424d84a71f363ed4444c65d0a5e4d8c008846088a311447bd8889170e389a444c5c51e3622247a382611d2e062444687c51e220404150807e91133f7c4444fed831615aa444c8891fda3ee27efc8891f72407c713888d100a3aec764488984c23a5c80f8e2700621714444827f05563c44768810100ae137c03d87c51119222680f8e270b8a3f7c43188891e373c6c26f4fdf88a23dec30985c31fbe193c7688627267e3e3a80fc451170e3dea809c5c50b8656127f5c89f0ad53f9614e8f7488a3098474b85c50b861494228885310ba216442a87a9100a227c443856b09be06340c580f31e8e389c7f290312d763ee47648feb1cc5401e04b8482a00b06f42d34fef8b82170c09684f0915f120c42f88ae9fdb171426e869d1e213fae76a8f109e5b04ec0154e618f42172a6f6c05908cd09861308f7b15db185c22e42618b8a170c764860d1bda389c1308f8f00b2119c3d4885311de129425184971cc63ed47cd8f110092079c050829715d909867648ded1c4e098478d8fe084c33b246f68e271cc23b4403784470486010430684a50946125c7318fb51f36) (q (ReplayFast.packedGroup 6 0x181c14f8ebb28f638ca098c13104991f461c8831d0e3a1e3c36c87d111d61cf23e8c82b106e22ea0f8c1a7046616bc0f847c7883a1a4c3c54751a7861ad2262c62708e509866cf86190b9a082c57881af8d8a14d437641038a7613ea049c1030b8a17046c380930c2a134c2628103012617143a885ef035e2f242698d9f26d6040c04986d50eda171410081fb0ece1f1c27c8d831b1a35041308b508f8f134c6cf936b0206024c36a876d0b8a07ec3b385c31ab6375c5b683f50fa20eac3e3475189a613146cf936b0206024c3b685c5040207ec3b385c30ea21b0c362892b1ab62f9c4a885ab0fcd25466eb8dcb0daa2dba495c10317d11d462698d9f26d6040c04986d50eda171410081fb0ece170c3a88233035e24ac50c8a1b12de25444f084f904c2285a495c4d3012606bc22587510416367c5b985ab1255367e3ce85ad0b952dce376809296df09845b641af8ea2082c50781af15e316343bb85ca941f16b40b447518ba617343a881af8b561bb20d5c1af03551146021845093fb100ca3f492b8e5613742c74929a9921cfa3e3c7c72dcd215e11a84308207024c30a809310ae040c3ce86ee918b08dc2e6488d8e7e517cb73485782061e743d085f52bb6024a3f3c58d041617323b2c72b0bfe122c2c741038eca03cca2785930b82134c2e9936b284e083c08185ab1bce3692081c4d3284e4dac3b2944f0b26040c2e08bcb1b22350c2d688c51aed1d96a2785c109a61d942d593ff158d1d9608184d327fe2b0a397c1b10e660f72270c39f0fcd040e08184e109a64e2404986d50eda08040fd87670b864dac2e585ad1a8a2f345aa8d9f04c30fd4130468d8c4e5602270ce550207040c10795ec84c31684a6186808207024c269810304c21e1427086c52c02156a270c7852cc2024c34686151f6d0986081809309a61334267826108de1382346c5c113f913ee30c845889c3112404986151dcd1376224861509b9040e285809309a6040c1308b9b0b95098682486c50d82086c2ad41038126185434484d30b9616b4b84409389a60984049810309f61d942e585d30b56083c397868d09c2116426688571bd51a3639784d30eca174c108820f041a13ec2e585ab27fe1a34049892915e22844507888c925324ac494888d911a2dbc3c28fb70a02156a5b7c72b0f161334380848b0bfd2bc6269876509f6172c2d585ad0b26509c9b58bcb1a8623166cb876d04021d9c1fa943703911cbe27d84d30eca172c2d585c51b06098427d84d30eca172c2d685c50e5d1d9626984fb0d1a1de446287650f3a09842e2872f1b0523162d587b7041a1732446c5ef0be611bc5b7476581261e843ce957509a60984049810309f61a343bd87a1111a1d9426485ab08de11643248de91aed223628584e1099211bc22c86491bd51a3604985c50b862234346877b0f421e746ea8de11b7a136c578957526fd1a362e285c31b0a13ec26985cb0b56170c6c784d30ba6083c27d85cb0b5616b4049826108b23a5c266868d0d1219e2446c4fb012609842e285c309a623145b986d7111a172c2e985ad041e375c27084cc911b09845b986d7118a13ec04985c50b861e843ce8dd71b7e22349bf84e189c23a5a5b9c4d309f617142e18b731b9616ac2e585cd0f4208dc6e98add09b636b25b9c4fb0126134c5b985ab1bce172ca6587a12ae92dce2e18d8e918b13ec13085c309a61dec2e593ff0b5a16ac5b988c50d1236cc446c6d7111a136c6f144e18a161184026851f09c215ec29385111d1906ae0d5802a9d2f148c28f85111ee615ec7b74daf80223b7a5f4c5010e02598a5b7cfb70992133c2458219235617fa42bc6892cdd13ee72a8e9709a64dac27d82610eda17142e081fb0ece36bc2ad820d0b9a164c42b85b91dda35745f48b6f1bb2376c1d583f51e6b51842134eed9b5e134c27d855b041a174c3d0877b04323a5c04995750999215e2e088569b5f3a5c269936b0ef21e142e593ff284e174c2c9820f1dda13346d74eed89f6134c3bc85d3041a156422387050e02024c773c65d14d536be2e285c1040207ec3b38d5d17d22b7c6d78b6f1bb2376c1d583f503923aa6a50842694d729ac2ff4e9789a6379c7544e558b82170c6cc4de78f3a379a27dcea91caa112c04985c50b82170c2698ee70ef61e8474b8d991b0e27f427d937f099e11bc26e4ee79d523954269936b0b82172c9ff94271bce164c6d2ce970b8a170410087671b0e351c6d28d7b179e2b1c34483f50172133473587e906064fe46424ea98b8236446d1856716ad3a5e6d08e971af53956269820f0ba61e842e285c11caa361c6bd80e51d2f136c5634e558b82368270dd53b023937ae2918f76918b17142e188c495e71e745794de99f2e125c7bb4db395c6136c6ee4b739b7a36fc36b8db2889f17142e0844e95e716b4b128c868e5f362c36b8d8c8e571cac39785fe91df039426748d7809a1182462cdcb1baa1b5c6eb48a396e6119a44ec609203d223657986d715e1221e054849290af36446d286d71b451f3e00a802702cd1eb60088eec8c03189438085fe889f376436b8dda857f147c7b9410384c2180c0498103057e113c230945b1c4a00b40238e2f1c5637c41b0829f0e1a149c0c587ad00fa001caa9444f84c2024c285844f0a5e180444d888f1e8e4c0c72b444f8f9e024c22787d988ba) (ReplayFast.packedGroup 6 0x4a342a89292929728142f49661088e112c2ac820d0892084c3bf85910052005c4d3894b12da16fc0b581ec92db16e44b6494bacc21de4223844b0ab2083437c8143127e05c44e3837110562114418821308921dfc2c882190f0a266c223844909a200a400f8025002e252c5098a0d044606744ce94851331269e2db93be933759843bc84470896156410685d309a61be40a1893f02e2271c1b8882b108a20c44408843043211243c284d104261dfc2c885931336255c4b0934712a5266e223844909a2112c2c88223133a266c4d395fd26f227724d3ca1d28fa288a4ced19d2bfa5b9c1f3944113ad266e4d3899b133a4d1e23f9346938f111c2258143138d24fe1c5893ea77f27dc792c9470e7f159c50245e99e4a17a44fb45fb8e361e4c39f45e98bf617a4a7794cb277d53be0f494c28213088c08454d585363d72a65c75b0ddd3c962858029088a005c22594cb1e4a2e42a65c50b0bf617a474154c98c1a5812a63c80704094cc60d283d883d707ac99844f78b86170427b493f886a24fa5dcc60d2a452e665cc8bb8a98700a400b8164a95305344a554a38a921d6c2a254698052007c012801712954f6e9958454a14354cc03e42058c420812148c28d052132ee1fe8cbaa0974284825519da7b627728b4d19d22d20d048bc53dbae0e06e42fb52f582a61b7cb2544c98d12132296cc0ef25e932ee96c93da9423127c5084b9987ea2e625dccb99177232eaa31d27723320d3c94d5457847a21dc2434c1d8e3a3072a25d44b00ca515ca2c80e3011d5186a30835d20955186a3090c9068e42eaa30c34506be45b294ac49f2529516643b900905f5515e220808f00ca15dcb7b544f8ea61d2c3c55279a21a498428c9278a89713a4047543d896e39d2a1cc6c90a0d50de60a830317f14f7e82e86b4a7930ffc9ef518983da069478944e980ca2eac2bb905d088e4624b7b84770bc617bc54c84e90f421d428c4cc6d082e312c03285770f4a4de49c896f707f6121c80483b91faa4b8282ec627279135966b2905d007646226b2c0390082425a146cd652bb20a327c9c57d0e693786254849f1f2530063448ba2838f071c6f04bf597ea3002605c98b12f20c144c04bf598160c145fa541d8cb2196c3c5541b9302242c1818978a82b3004530830317e93c9e2f18f269f1b18347c64a698c2a55ea516ca691459504e9c985ff0cbe4bdaa01c6590cbe503a9f0c8772d524f820cbc5e5032d4fde107877b25ed4f863da82f6a7b30d542928f5ca7ab100c9cc53cf8ef2156a630c237023d0e3e1c78c60a7774eec8888523223d4eee292852725154ebe43b87b4a74f1c241dc53958f020bda9c7d25b01fe41f29c4d25d0a22498a9c2d1270a3e44929c0d59115a94dce252803b08a50e4e09d839298f300ec63c52af8a7e566a63cc0ff2b7d2ae604b80be94f717d495748fd91fa29ec17f82fd157129ee53d830918f149b607280df092145ee93a849724d905ce302861f02e50a366b2913b051a45ea6b2c2991ac94dbe8bd870d22f94d9e36284dca6af031c3d653518d16034212ec51304b93d763068f5c88f731b497293f9263e11ea99dc7572bb54c26912852324114b8e07182fa89cf039434484e709994b86384962ea57b478c1a490ec9bc337848c752af859e4c0202ec61f00b9489e02b828f2b1d430629890c08adf18742b7521b896e11027f5cfeb10c9476605284bb091d47262d780909a1f17bc2f386488b03160468751b7808a018c156808ca32732ac25b92eb001e0044ad88476a283186497550f9896e11da451c0590aa2228c2784ec39d86200a879c4af1c7d430636290b18af6141a850c34b06ba0d84878504ba0960d241ad923ca097447c1a190fca03f099c17d4ee3844a02e47714c758b465312085c59b02152ebe14f960897332e645dc8c75175d070644a956a8183025c0e084a10181401e30786af0cf11ece29487b29fdb17bc2f3864e8673520419c4fe58bce19e27f0c30f09b22bf21e3c2bd078d3f7e0cd83c493fb08c44fe4fbf8a9a4d8c2a44fbd830a1c2498f83891eb7099c1de4ebf8d7204b49ec4e79825a39e41ad85d91d7d3cb60228f2c9bf302d46fc828b1d393d5e3c9819d0b3639aa7a8c7031ddb0ef41c34c4787ce50540cd8c469dcf1da41e44edf8f4610ca74bc40518b9395622088329c5b0d348ad4ae78f22546a3e8c3ed0fa1232e465947c956f0a0c142900c956b2ad48d04aa7954e2ada408c81115ce593a4a7d21120ea1294912494b929e252c0154e09826638226f5c607049537a66f493af232537a624d84a5231131c632e849284ab0bf412a4c17969256b46784b8d8efe0f7207bc0f71c59248e491907d2106125c84049239246496c24d9258924712944914abd957a305c63883011aa92af655e8b8d1865378e2f985eb0c9137860e3923f0692449a6eac60d0c0e4982572c60515c9374e3138e869b97143c29190b09b67183c33c864b8bda17943254da58be617ac3254d5b8bf217ac33c45f78bee17a433c4ca38bda17943244be987420fcc36c836496e7184c9fb4b6fa91a07b25b6c4e328d12bc625b954a9437187c31e4a19a63639d2371c60b06ae1b8c1264a17a5fa0e4e022816a84ab0e4c12a91a092df328c82581bf20d125464a890fd0a2e43e24a8c52d0a32491a495c6172ae922ee0dc84ea8fcf)))) (q (q (ReplayFast.packedGroup 6 0xb948eb44e792f6091c12182452396477417291ac8787024c7a9436b924e266c4f5836b123603344b483f713590dae4cd89eb06d60f0c4e6436b81e6249c4b08e2285cf266c4da895d05ce27ac4e6836b07870fb44d6436b924e266c4c0847d12f60b8c00e824306d60c0417f89e31236139c4f083c3227a0a5c7fe84e9115646ec25891bc878725ec12282e50502451a1b5c927133626042fc82431686277c80393ef171e47f2173c95d08fa26d44cd897b0bf2090c17382fd06d6249c0668d5b27ba139c8d1914f16860a14803900f23fa4fbcaa591f723f2125c2588a0a86d70b9c4da897b05fa267450383f3132d0b9e4da899b12f610541718247048609144c7897f13ae1e4c4b1941b1216468c77b91c723ba034c116898705ce0f0c426884504121fe40b8836b0df20e244be4963924e02bc3c980cd1312258c1138c7492bb26d44cd89c7137225a44cd898112f6257448d82ff0486269a4dcc99b048627444ee93dd13ae25744d3c9271ab6022c4c686af25e2269c4dc9155050a40524eec99b13a2008c2fc89dd046e47ec248949b1ab527764cd89d1124e47ec70395971c46356c2d78b6c93af263c1f4897e93a325ec17182fd2836249c0668962938f356c0da950d115926e6acb91a6936b091c12283d9034a0b842f585f90cf2543471149a7801a17f42f585f90be629aa4cdc9571336356a4d2c19b25e9267600e8243002a453c8d18087050a403a4cdc7a3265a22b2329d16522ee0cfc86243a784560e9c3294999935a26fc4cbc3e9135526563bb93fc828708b40a1498787d2358a4bdc99512f35974a8f824310ee091499e82f5041e1deca7c497183163c7a085c24505c202bc085496f8e4e1d7a4b6c5fd0bd61bba2fdc59b0bf52586123824507fe4cc24aec0cd124d256612289571c460b824abcfc72922356a45ecee706e106c60d888bc92ab08dc5384953930225e44c5897f12c60f9ca1f494b9296143c289910092974424292925c813b0034072841b030a1c24b788fcf144a027408f4745846616e40f747438e8a1d843a1494786520f824a0c6952d5124fe0f380a1282124e635486b1209124c630f8607050e18fa48bc60d0c0a4562487c3f317c5241e96b920291fb0d2c80048cb92de43a245ec247048a1ccc1f048ad9c46249a454c8fd14bd229e45383f307e22fb2453cce907ea2e82441c1bb1cf1194e3cc865290ff183c33c46a38cfe232c3514843956e2ad23f8c6b90a2e400239fc03521411a0e2528517215117de93590848be34e6442b80ce804b17140124575845e03345804561a16e43541a590d888970e8c1d68cd288930af418d964283ff220442184d508fe07fca0f4447875657f2222c3ef2795009634188bc801b111c22580250ab20834006966108771de42e74241ac8220ea0f5d12f224a144c95641438cfa3f82014c50d224500360068025805227ea006c00d036a25b200fc49723d5005e525914c801b00340f596610ef2009400b80cf26e22774223844b0ab208340a1893f043205c43c289c7015e174ca8681151e4a007ca20898310621fb42c9894b1f4e274200fd045088e112c0a1801f0be209f4b4e84470896050c00f85f104fa41141dd897b23e640348d08293130d07ae223844b0ab20834b3087850ef2050c006801f004a17c400b80cf05b2503c13e85d32a1a07ac82282b5131a261a06dd14d1496479a06bd3890a46143c93d400d801a00a65028565128d00364f780d7001a17dca0685b712721cfc4b8400d93f6035c2b0831b00521cfc2ba89fb0ac20c6c06b80290e7e59843bc84470896156410685d3043205c43c289c70b26036c120822309a6104c21d8445089211fc6b2800d115222b443f884f29061fc41cd899d132d1fc651489a5144e50ec1fa919c805306d422396610f0a1124225855904321344109877f0b22271c20986f90b2600a4222801712ba255c4a989590f2a19f4453894107ba0f8ca1d89610b6e1d6c4aa81671721035e22389fb2cc21e14224844b0ab2086426882130efe16444e38413041a05c43bc81430ac2164c4b685d32a1a134c79287f112aa255c4a989070b6e089406b47f193f6111c2258559041a3c94b3087790ba6134ca86856112da271c209821902e21e140a185930446036c12080d70aeb16dc4fb4241888e112c2ac8213089259843bf859113fd035e222844908fe359406b40db888e59843c284490896156410c84d113e5035e0ce85c10876003445488ad10fe213c3f8948301aa243c4988917133900360ce824111da15d43b581332a9a220c44c80d701b600324b6cf25129725b44fb45e9893e4a5a2b1c3f508725284a124561929627ec2b0896d128e158c4fb4561933626e42b089f70b6e17a450483f7136917a64cd89b90bd226642b29468933326644d3849f13ad26e64a589fa9337252c510899b12ba158c50f499b937217a42db899b233a27743d28239145228544d2947f26e2289c58c8930937317a4014801f004a005c4cc89a713ae127c5088a0d0a7e26e4a54844708962872508c1b513ae284c5088998943b444c2a89118942700a400b844b0a16284c287816d2231284e222844b0a2614949434a0d888a112c2a481b52985275e222844708964a1c2a892809383136c77149a7888e112c84685512121266e1fa83f11381266622384490896) (ReplayFast.packedGroup 6 0x1b9a4a2c36119a511ae02c846a926719cc3a886450fd524562d68c5a921306742e080d5260e25ca212c4d5084917f600893528bd70e8436c81cc88d715440c5812d0ad6226c3d4888f08d5101e1ac81891d7d0bae175817f0ab10ff63088774811719fc520401d9362090c00e85eb011626344c2401d9266271400e83b7140625142fe8027002a24241fe8165122a25aa1fec08107fa101c4e787d1140d24560408a0b09ce0fec4e74909803a17f44bd8247004e091400a891513f20594484814d0ac20b944be49f981020ff42038a14803b007400a8a0c9267090c12392e1128a280c2b289f892330d84877491581020ec448a8919080a24ca48cc5fd048e009c00a87d10db224648ad8cbb1409285649987d11231284e8299065069641d2508d1f5229a0d2c8ed4a0d811258c22f9c59b0be517f604085fd270d282e123814d141343b486d834b217128160b292bc93ff0d5c66949fb8c2a5a3a4fbc06d200527ce4ce81ee93df461c1a6915e81db03b401549a58e3a26922f9c19d27a657e4afe41b78cba185c31392eb001e004423c84930c021cac0db42eb8aae20cc38083348497182c1ab829d05d654f412540018002001c0ad45eb8be617ac32743d387a6102a4f5c137039e05924f3c34f0495278e2d585cf041a1eda460c40903e9202e026813b0a6e05aa3e2c80b0409193631482ad0c99190e01a955500b221a43d487c5118201f42b395508c83190c2ea864093c300c498e49df8c5635ba006c00d2825277600694da93af003453d49d5801a3cb2228c00d08a1274e0068e7e8ecb00343b2472b801a1caa300c00d0c0106ae00681aa93a300345b74751801a1d424e6c00d1891271e006948c93870034a2847eb801a1faa4dfc00d292526f60068bac93770034a4749b9801a3eda4dbc00d206d26d60069514935b0034a5649ab801a54024d4c00d2949269e0069392933b0034a59499b801a51224ccc00d25a9265e00693c2931f0034980498b801a4b22392c00d0e49262600692e6930f00349744981801a2cf2015c00d005517fe00685fe8e770fd4afe945f0e8507fe2cb867d0f221c6c0ff88f50e7522f64248845105e20dc45e497f9836418247ece2d22951aee35d88fc92fb091c12190cd2169096633f8258863f0c7c3d349778f021ad24bac2170f1517ee1fa85fa92e7165c9a3496d883e2e624b4c40128ed259e1f1946092cb129463c496387ea3d5a4b0c0b52091257e1408ab69117127c445432180820c820c0c5fd030109463808250821717f408549478352251a4aecdfd1bf1256e345901e92b300e446847b38c121eca4abc60d15c90c5e271831692a7024c744493d81263c1249dc0931ed524de0498e14924f024c7d0491b81263e7a488c0931e41242e0498f3a91ef024c77048ad81263ae2455c0931ca5213e0498f908df3024c7ce468181263e8a2fcc0931f0115ce00682e312f64f42274c3ef138507363c981cc89cf0fac2b944e18b3659321b5c2230d010cb611584e083031c0c0c042e7853e59b2128c5ef2cc906c63c9965682171c0c196406b8c5a01aa083c3951bc9034e4219137229a0a3c7f1408181a6503404040d38362041c06984e6820f06c4085891a81a7041c4b281b112b225a44bd80d312e60c141a4914e8363091c1228081278e041c4b3879d12ca0f941288968820f041c456410b804e00540b2410781a6378c173810b01a6255c040879d048e09149e3897b05c6249c057810712fe302c4c0898b12a6066c3cc84d31cd6164c62d4107924e0b9c11b80810f3a009c1218015056a045462d8a8d0eae059c0d8891b020e24ec0a789ba85cf042c4ab80810f3a091c12293c704860b9c15a899f124d0b9e4bf83e71301042e493827f01a602043ce82431b4a267c4c640d38cea02061b582e70102034c12182b1021613a448589be89d317f412385eb2bcd042e493801d002a0334044408185ce0dac06982c3124e090c9f7827f1336091c00e85f309ce042c274833d0102468c8fb836905a21fec403820523f211e497085f88103139c173836b01a6042c274833d0586249c12193ef04fe266c2fe8247004e02048dc82d10ff6048c2fc836725c238248df93a90a163d722fcc93d12b5020619e827f12f6091c12185f3048a0da417291d105a21fec4038123040a38248e991d501020e044d444e992f6090c1228937229d042e4bd8243048a46c48f240d3804e005406989bf021625dc1f8816512be053448d41b192f6090c12284e8821726fc493897b12c203344ea893307ca0c0c08381b081a7266c085896101a60fcc4cc40d3924e042c6ad80cd12c206d43c9838b015e034c08385f90e3a1cf447b884f115623ea2fcc927019a25844bd8919060606c64b69202820f139c4bd8247048609144ae40d392f626ac48889b701a60c0c116810727e6134c97889bc82171e4c1c58927015e242c2fc822702161be44de81b1135631d44db46f989ce09144bd824704861be44aed2d7069624de8a382e522791be6afe884711b21e4c0e686f90e79246e4bd8243048a437c86b82e521a117e6485896512f617f42f58243048a1bbc2fc897492170fcc1fa8964920b1e849a448ab845a08ac48280cd126d1be612382450e2e1c741ed89d286d70dac4cd89ad13d625ec2fe85eb048609144f386ef0bf31b64274d2032382)) (q (ReplayFast.packedGroup 6 0x479c2529066a357316492f51a7998e35fc68e8d810fa233d25d3cba7173946760d4899a974f2e9c5e94f358f263cd28bac9fd076d029e4de80a6a2e71e3c36c8714865f0b4c19783dca28f567415a4987930e156a5d3cbb117aa1f445d340a7814e0b5a89fc3d505c144ee5ce8cbd07ea335270acaeb1c29425e09f9438962f425c9518b16a08b0464088821e8ce31e6c12980b5048619c2551caa30f153fee12980b500c652c496548fd829223f26b3cd67066135be31e947b17d5257e421914d1fce0a2c89d48439086257c14b82951ff5123e1e8833285131de43be9044815302a424742839ade0a2414140c9a59609e2061c0c3019200aa89ec3d11fa944965c38e751935448e05a93b0a14f40fc63694fb08e5426e3c9873d28be509284bd2a72546426a842ceed0775416e25891fa938f02040f981f5008a271a6fcc2171bf137a610980ad131103de07b815696ef106c4c4802b043e05041c448878356221a594cde916ee416a409c497214d1c1625384990946425a0c3d359030d108e21194ea8ddb34fc6c0899128cd112e82486ec8753204c8d585fe873b112c1ce83a919a50eb6382863487530eb41d48b2896ef37a45bb4c5998b249cc252908484ab31fc60f825519e90a0e8ab91a9050647b2884d15124220d2c8ef50f78832087a874c0332a0939ae97e813f0a91101e018840690db183414295ba8caf02842c1848e88d31e5c7354099892e195c04c84b110da11a272ace5525c1435e8a79201053e403a338c26f0ce1435686f8361240519c633586710e4a3e8a868cb6b16821f4459c506d9836129424b906ca19b26aca6050b79a4a32246d1887d1b15250eadb839b12862d221cdc39b2b5d42a608990a89fe7598c10c84cc9c371c0c1c24b23a6360ac23e9c7d302dd0e963818388872308c47f9438f9c360e441d2838e87230e44591508fa11e0ac285ad33726a942a608692fd130142967c483e0a14315245c88b52a1233e14899508f8c520c4a177c2ef0561423631391aa95d710643c5934b15d541963c3821b0ab91cb639683e0a097496c38792aa962f125c852439187222c5a822c043014211444c3813f0ab51cce39995c2a06f185449c86f4a05f41245bf5023829a2f0a80fcd4d197a1b646a55015967e2cdc3e88b5aa007084410e811a96772cec13e49778eee25da800cda91a4633ec3e88da6845f08bc0f74ffd8efe0f441c44fe1a7620c4a7e7c117021e087a7dbc60702a93e8e381878a9f43019c13d4a1f8032287a1a6d17d22ba0d3485e4f9f8f164ec4381827a9f3b45dc8b984b122e90bae9a282ea9f2315e45634f898cb62bae39685fe943f003c50f4aa3a90e1c142ff454b8a96296254bcaeb15162ba454b87d115451b4e39586d2873731241cd8cf09f0b1494293852125613e064ef84768e071c1c38185fe8ccb19943c54f6b8cbe17fa7adc74d0eaa1e2a7abc18916553c560c88f14954b048410e8aa49ea726044d580ac9e5b3cb4389871125393d2601a86052aed3cee926924f092e4942796d2550e1a494a790cf21211d3c960548e749e4303fc07d902c9e2b06347e94a47948e408a782c253016a087c4c48312943f006c4e641e1855a287a0ebc1e103ae087a77ec42118293b9e7ad83b6830f061c10f4ee38ffa230c38686409dc314b41b08f5c9d7f49541b090fe9d7304e46b14ea9955e2b2c549810714710cbe19785fe9acb359494d4e8985320a5c8174e7f8e9e412273cc2a92861394e1ba959c9bcb0d648c34d1b9a36352a52ac139005524a60ce871b125123f66f288fc835f18640d74a2b94aa394c51881531455394e0a781511491295651e8a8b029a2952716c35506b2456a711c35522ad386e66996a3162916267a49518806f06f401b880282bb1cac2c44037806e1f743e5815c9c2b102c7894dfd85fe0c246274df98f06163a6f2c361257913d6305803d09e92c6e3e485d716352b1656283031a891f2607f80390f922ae258dc0ff012e2c6c55c4da5930e156255cc039157135be8bb91ed050246d2144c289052a44fa539ca73155e0bf45324d6586c2445a6b1d481066934ce1ae8343248d344e395858e99770d6c1ae90ec997332e41aa833d21ed32e68838349246132760d4802a98f314d427d4c49872a0eac6844c1ba0d6482424d920698173be430b8e1a828f05f40a349efa09627bc85f4bed91de344a5d6c60129ad0b5616a81ad28dd2e663578b8f8c1e32e25b7c51d0ad510ee2d5843b0f6d2db63ce94549687154c2be857f0f1627dc62f4b3d8c1a586a572c1450da2339255bc60d1f112ad60e7821e951b14fcab04a7b814e087a535c227073e57ca52fc361193928a68ad9229053e406a2c6c491091e19942c64993843e271c97f46c382260434511821e8d6714e453446ab8dda264c36086c30d561acc3c549939a661bb2211c38b08464e2c4c94a27844e0f9c75493cc944b1b24aad4a23839e4bfa510c9f708ed287e0218e42943b018c156942e942b00cc1428f14938b18244e24a0d980632f41848a8694170a141264a07806653b49b48a028a7714eca9c4a058a1e3e32501c03300ae0a1403e49f9807611520b6c13903d205b24e7c00f299d05b629e816c938b0d3477e498585163e124bed4c70ff50e8e4be83a3073b0e745a3497d96220e7c60a4973808a0592373c60b0696) (q (ReplayFast.packedGroup 6 0xbe6111814d1a3e272c6cb428d851a0be4858808f051a0be48a4940117560f348ee8c4f0c5a2a644eb933aa2931e743784c4f851a0f34a25907085f30be49c8828d079a512c83883b885f3023c14683cd289647741de8a5910662a64627914905f24d1416d92cca2930e7494d462da5e61d1c12993b30c5a32964b08ca497ff2ffc8a44c4f997a33441858c028bef313c5fa4579a4d617dc95e849d21010a3662592d705224774328808f02320f34272939114e22a6414690fb2806576a146d39104a2512c419928715323c9c5bf93b30a920a34a8984f9059615e2987cd7d183e0c0463f52d7877a477498783b9079a512c41983bd082e0a448ee808f023204442a4813f21f5449676a82992b953b1e3038ec6a1634de4b2d868e9cbb0a647c643cdab520f32330c66109190f361e68c4b011e39745d590b1046325cc42b81e9046142c672e83cd189625cc148808f0232011404691dd0ca20e74778906723e64d640e991f1238a12a45c391e69cbb0f3462589730522023c08c8045011a0ef420b935903a61a3a6dad3630bea42c217cc2f92a250f3672e94af011e39741e686f12abe1d3ca0043cd93ca397414891dd011e13943288db51cea449495883cd16360d849aa4e5da5ae23548ee808f25ae4c7430a850b2d4e1d649ba83bd073a39729c2d6cf0d8e43de0a0813d21ee0cca9b4c39d1de14b5e5c392d69c5b38b48a690dd06c247d29aaccd3180618e466852d7a3ba19447df92d7198e471496a535396361c3464d534ba66a150a9a3c66109254c7699d8757032d4c3e34785b7032e4cea96bc3cd16364ac496b8c9aa1f715342db8fe521f5138664c84e098af453c7c691f6989f315c1858301189d4a6e553929aa60f477432852f581c63182148c291011e27ceb7b92f518c108c620b8973046227cc9cc51dba29a43741a491daa6034dac1de4665ad124122330c6610cc94bd606f8e7493e707444f94db599b236d496a52f1832e576a976d2b9093e42ba950d09909424a82716ce2d21720d5c87652b786be456a8b2c2a3052a465a661c34706ba459262bccc305fa315a72cc6071cb142b695490ad256d388e71190e6a5ab4b548ac52c9890e5604348937c9edb48248ab922514be439a1d1c7c72b3e4c3a148c08f05224dac8ee8c6101c62a62148c08f27fe1e748ee8db3011e4dac1de93ff0f3a1de4462892123ba4bb40238f6d194231349648cd305220e1c59a83a318694bb604793ff26d60ef43bc892118364bb414883870732036a976c08f27fe1e7463080e323ba3c9ca18442b8cfe10aa974c9bf2dbe3c4a86ad0d5229d46fe8df9176a5cf439c1b0922489c3053427052d786c2557296ad0eb06c248a2504c70d22b523f647e8a08875350641d452c98bda500ca1852bda4d641f2469cda716b6234c6a552b5a0ca2a8a7d1c41b1f454ac68299151093e4552956d3e1252d42b624f90aca5471e544e0523b808248ea4e1d5a91c86270a94ed5a91896273454c529b9b26308c1858d42902b20546f752978fd21cbc6f752938aba155c0bf90c0a51b480c86f852d23ed20563978814a50f307c69f830b1af94a068f390dd0a3247ba906c65f2bb531969068c64a4f7197c43f520d8a46147c9065273a5da5542626cc4d23e61c348fa52559372133a927c9a705f548ee01d9052a43b1ca47894c8f85fe0c3464751c5983e35fc31c8d7ca26f4e0c3514db7a26e531c4294db59b6e30bc31c8db4813347b48f391a123d2471404c91ea85f354bc031952d01c60be27f2c5f51fc9485e51d8ad70aca2b4287dc54d0a9216ac284509fa13e0d6c1a190faa13f48ec1a4911ca0eb0dd4a4086349637484490e849f20e921ce11f88732afd26968f59067093e479a4c2c49b16351f2624d87c88a37015c4c244078a36101a1f6c3ed1349105626a8414801b25e400649d1810227420afc29702bd1c16269870493bb547c4ee49d78bca275a4d4c5a3213d263e4bc89a88d9f25e44c7448f8d9e123a16ac0e705a924563ce8914a2471364a0550558af614bc2f284930042179c28346a384a6448a341c4970d05105618286a2804b10540124fbf8cba3efa093c413024d057e019815e910700f444143ef87de415284fc3ef213d26fe12389bea0db43748f3914d14be47d231ac6732a1a00743f589970c690e8e1d191ec983741b460d9217093e41ba903c2db27f109ce98f82732cbd477e1ad835d221d39768f2914d23ce397486e432f81e2087a0d4c1a9065d424628e90909f0b3e149c250918a4642422d9c5490a9a16cc28451ddaa1a023a870d21122a20d848704a7394e60bfc1848c6ea3af0c2469f4579984e303c6168c150af230828eaccc723a736046bf8bc7169e35ec811c223204504266168c0f16f22c44ae38108a3a3569c5bb50ab833610e24b6c96d2155416e8fc905b23f90e0e1c28383131142aea948d4c9c37386c1218380962f1c1495a90ab093e4a9a382c705162d472e5a3814d1775471e813829722ed47068bb8f8d24b546fe14c9274874747ac24d9066873b0e741d18c02a37b4b6c15a488d8f1e22324e1c383138516462c8852f1a2546ee2009335294546e61cf8b5aa35731648d584a720f94346364855a96d343445b4432f81020cbc1ef4ef596f230b41fa8c14835b00840d68ef484ab095469f4b0daba62c328d8d1ed235b) (ReplayFast.packedGroup 6 0x1e2a956c067099d4a9665f8bbd07d6345a5d8c3e5176128f651e8df31985270e7c689c322fd4a8e5958a8726aa2e7405c80771f894a8669f83f1178d270e7c689c2a53b35f469f8bc7287e31fa94dd40109d52bd657a84c6a50f1a8c4e9513b98a23344543913b1979428e7f6855a9b97372c2878523093e4aea341ccc31652428c2bb835d0d05428e252849721454346868917ea47317a48408a5f15f14256921849f20f117a62f490949987330c91c5061a0c2307a8d9d1b31b0143c66688a8709b6331a673d2e121e24c3262aca8b19ce315426d8cd88d070d0c6998683247d3e4e00895648d2f1a8c34b46cd8e961b347c9506194ca30a45bc8c2b25462fe27fac625289d3c867908ff493832f2c6a18d931aee32044e08ac291a732246d3867f11a53eae291850f1f55417e82f9060a13b4a9424d909ca1471a0c851526b8c3e04c262aca8b19823154673913b845a44ea91bc0810cee1c943af517fa2fe48dc1a5928a87af087c1eb8beca37326241c451b592ae182c30392b2a3672b3426d8da8a357460c7329284a30f461c525928aa26f44dc13c44c1866242cc1998d5f09825a222d0ccd50b422e7287ad31321e943de3bc90f6a343121454083db07b21b34b055195845644ee33f8afaa1ef1dfc3c28aa2a1e32a0424293349fef3fdc8cf8293228543467c68af896332e745438cd519a22c6462850c595024c2c99a5081a09e127c88a49f992ae27e2836c6e90e8e277c4e9505f893e465281ac03b20bd330e66196c09fdb1dfc3c2878715453f0e87b83349f8333a462a8ba119ce2a2c58c8cd895c7277c2ff4a3d947a2b8c8cc835f21893c8655690349adf35bc1ac834121e135be88f833f2479310e6219414944327dc10f8a2101d200aa586cf2101fe04047e14a7ba0d247f407e900e84a3028c53d409981320ae49358250864f11cc23a85ed064d257e8f383ada0ce12a48f842519f82026415c950d161a29946b786a909c6257c3d0801d14da46141288fed0fd6173c2bc83ad0c5e083410891ab0ab53fb661093490b562de42638c27017211fc8404fc181320ae4a868aa91ade24345324d6f81322aa415c8d6e92bf026415c8b0d183d02661589391073a1abca86809912be24345328fc1157d257e80691b12051026635787a10d4e4f7c9c8950d12be0b7499e8a7323ce40348f6809920da40a4251913a92bf3fb4ab1895f2722543428582dd267a4342831cabf1a7e0c0c63f4edf8b5616dc8ea466787aa199a68dcd1b2daa46e46694d6faa1a1a6416f82dd1ade3b7c99e8a729adf479c8d091f3229a245c30f8d6e9f8346cc7e084a523693f067e0828b20c544ee49f91f094bb02ac9564a4f83ce5042496ca5d125a293a2b0c561227537a610c8de8a1df0d1c1af90eea50705840e789f70055493637486eb0bfd29ce539924ca4d74e441ce519194e24642928cb4f19ea34fc0838d7ea1a3493414691e6a11b29643138625211a588c2ab92b5041a15f42e74a6d98562c442b28c248c0342342ff860121a128b65168a6ca49b50dc5325231852a0a847f851b5a04e0a2c8da51b3a3ce409414591b2a3a3184c46b4d119a2213124e0c799138106ce00d81b2a35713e42a98660a32316ac9c14caf995e2c42333c6670e6946166118b110ace30aa897d50d0ca144667c6924c989f313c91850b18c4e13425fbd157149648225d5d2d117562fdc9014817a092205a662cfe31cca4042421d157202e0a6c8f640d381a6257c4219190921b331448691eca13f4cdc2ff50918c264f02845c703070d3e1607e8a649d7f183c9e24bf38032006c5f989f6836700640d992ca9c8700d401f8fd09bbf148c292910e9bbb2d6431c8b5a9b634c7c9724d65a5fa4b1262cc35d24a1313e93b834b22ed06be3ad81ae98970d048a54bff9d7e45ba5fbc357229d2fb66af833697574b448f24b17a356316492d4561962e35341fb8bba83d715845ff834906c24732014d12f03d614840144b83a1223e121f4cc2d182a0fa46074b1787e60fc45ea4ae9aa522fdc66a48a7999e331c65e8c5119a2105466447c5914e350a2a8c5510f892b8e1ae9718947b35948c1470595c628f42b28ae883c71c1458b81e325412dc60d580a893df36c46d6856516bd27360a98151160d243e4878cbf173e0fd466f49c386ba0d0c91f499d92ce27ba487c90f1ab20fdc5de490f87e2243a409c4a510251f3e292850f22311b0e84f91848caf37745b885651bbd15de94192850936422a12ac74f0e8e3e8a0f1c4a9170507660f181d9043d007e047801f083a105ca868a99003e106c20b81d307323bc20e9d531003f074c2bb8061011e010c361801f03a6023c08a936a803f007c0e98577011e543408a81131532174c3bd8a1e803f023c0e9950d0ca215dc0308113022a010c721801f2a2e174c3bc8eed077618b200fc08f03a6044c2bb935900ca04540218e43189656a41ce85d30b9a1de43bd8bed139a195c1de91e7138647b400f825483bf02040f287ce83ab077c0ea821e8c5b38b46268cd2886f106c6af94e4879b178c9f14291a56e42e2146cf8d229908c66af802a83a72e1c1e68417051a0114148808f175656a46258e4302220464118899d12e605ac0e981d1034a10dc3bc83b923a237d49a543cd851a0114625816b12e60f348ee93490ef64a72146cb870519)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e3474e4077a75e37ba03ac0a309a100a60149379095a08e41f182df080a0fec03a934329ee3c9c247903d131a30a46168c0316f2303c60f819b0b462b9c47a87ed08722c4203ac02926f210141fd82db05be12b40c7807500ee0bcc1d1898d06ea0df434784170f4a50742d5933b1e4e3f9439a8dcb0f16291434a88bb26d50e8e5328c2d16f230ac58895c7044a15945e18c252976309a179c2f30de20244084c98d06ea372a03bca8718064d549518b2b00ee3c8203ac029095a4de416f82db080a0fec0c782390f4a01d41d18109131a08e420b899126d504266078c0d063a57ac08443a3a6f210141fd82390f4a12b417985a1131a0ccc36583a28b434de420284ad01224bc46e5431f94722b3454f8a932e1e2942179ca65185230b45bc8c0f18461e4411283ec80eb105c66a89b3135e2a1c6688c03194e2e746598791131a0c341798aad2476245c2d0850b1cca11547f190532296214c03a80b1063d16865ce822519aa332c2d084e9029e2caa0c7c18f26d50bceae290b305e6359a0c7c3b1056a08e420b818f13231a3c2d58f2709d64fe40d9827c831f0ec413f809122c21bc47f2833311fa07e40e3868f0b26063c07d897f1f1a148c2929050831f26445158a97031e296c57f8aab13962a6a247c41707620c4c15a43a3ad62123c1d195c49b97430c47e4a97952e159c4c84d738ae60bd252fc9bf05ad29164e7906104f22632521c6cf18d928d65448cdd060e314a519c3b1228d284e3da82e0932328cc5218a350fa229122f4c2df07c61d74204842d253917362f4870d21264a5494442599b962c6c288920a83e7332c9cc8d4307e22f2a014c02925e207ca0ffcbc10716094c1ba88fd150e334465e825918a107ce0f982db05be00a46ad838b0b9a4f1c08e84d303fe40f44c6919483ff5bdc11b811b1e4e5abc13f82b503fe35ca34bc6971a9907fe1c583e32dee43c41ba811d09a653dc419899103fe284a4c8d4f713221d1452c4991a07e29620ffc3e308164a7439983e10e2e1ddca008593132235346a48d41203e07fc6a3499193223cd434bcda9060a322a2e6d0a7077a0e2cb078ee7178209fc0f982db05be00a452f83ff04664d2c47e910903d231942e68f8d09a61a5a53ec70d11a5297e1c58ee7178209fc509c40b07164b6c47e87331426442404891d50a1612947c686978d2e234a176d35305da1c34875915914be483a296c52d21bd07ce1de81f3056928be517856714f9453e83491f7093e47ea2f4c5e9251507ce9e581f29b4b369452c503d846e046c070903ca1e3331c6648cd1197a3144212c305084935ce11b8253016a35ca868d33115d2241a773cbc121e244ea76fcbc10ac2270e8a791f72406315c52f850b0122437a0f9c1f307791a5e8ad870d22b107ce0f98ee704a602d40148d5b04fe0b848688237019a15841db826d06ea266c965931d1cd6043c07288c50d2e3b7c70385ab114e45fc4e1849723014c7604893bea597142c04893baa1a309fc0f98ee700522f049e6931d0ac107ce1de865f05ba3b9c12980b50052356c13f81f3178208dcb7b94f702361ed49658f2701be09f416b83751caa1cbc453899d14b240fc285856121a247520f9c0291dce0b7413f93cd0ac22ba411981a5279207cc1198253016a16e42d78f271fca0c4c9db930d14b14f368fb92030a46315a6b9d4f71ae54f2e01492f0a78f08dc58053c399aa331c2d18b9ca77f4eec4ce8ccaa70721dc97184eaa6831ed49a04d19a7063464564830b155d465654c8b11182a30a48ca8bf8a5b34fe43f492d8805300a41de4a799a86364c1878ac28e4b350c6c98bcb19020fc4a1f42e9957e35f469f82e918fd00a63ce866f0cee5034b08802907c60b7c3ae874d056a50042e5824309d62f0426983b7253a3e8c25c842c80535844a06866f010229e415a8253016a00a46f383b7261609bc92696268053094c05a8081281a1e743378677076e0244137837d0e4a274c076961713824ec4aaf86c500514ece2e5875727632f044f289c094f35844040879d0cde0ad41708a790b6e0edc137924d246d29e6a0693b1023a367c5e089c10fd2306c53c53b184a602d43ce8677076e09bc1be8725161641c29d4d4f7207e53ca9cccd431b262b0c1878c56a02358441de4aada2a2483c14f901085db456c55692108463094c05a824505da09a41668230a7273f94793861509ba5c242685389861e33ea9c1ca65182a0c3c614537599a232f41878a86a6970dd4ae2531d95d24b6c998530ba6663f3eb728135026e3f3a979ccb3197a0f9c5ce52d786ba3e3490852d1847a4c34ace48e3a29e480480791f91d76016447152bda2b6292c908432fa5960dec1974d19861a0c246a446cfa7f211043678d1905e941ae8298f8d20d5230613382b48b7b16f446052bb9eda23f48784b4b9696501c9104b4b969641ac251906e832f065c1d283b6a56f085410781eca19b094c05a50a7856a0ef281fc16102c6433281ecf2704f135ce793831287af40f48ab9223053e405a034c41b08e6429c6b9903f08ea17bc03483d6a5670ddc1bc83d712ea087a64bd5252566325c5ea52b387ee0fac69351ab9a9236a41fa8bd0a0bf1c3482f918e828733245438cbd02863342661c70d18551a5e66191aa8a8b20349a2854481db1a5c3c540e981d203b2585d41d1616) (ReplayFast.packedGroup 6 0x285e009960293b71a544bf84eb059a26024abd1b512ae463c301918c93832afc69f830f1af925fea8995a082af02bc089810d1336055c6af49678f824bf22f4c13502c217a2266d1531f1a4812178c8770999063e010878505c20bc40c7470585ee0bec16e92b681d303a4267457792e6102c09b81351ffa0f820f5d2390aed04c609889e511fa3f02098c70503d63f647eb81c70c3a255c0988b531f1a25fc4fc885310aa1ea446193970aca1c3499f914282631494291905121a6432401d805b02611c166698fc10ace259a32cd20f1f1a45622d0ca5d05c1074e06290a8813b08dc0e996f709ca0b7c04e85a08c57411c95e42ed88320cc2051c0a300520bb418f84c38ef64ffa176c0a30c5600a45d186951cf2019403a81d32d76022413f804509860c7c32c95db15fe306c5fb91b3257a35fc36c82ec8caf0b346b944cda682250218fc06518bd0a2603a92f08147028c014831f00ca01d47938d5b08ee11e4072828926f90c7e014806500ea3c9c7144289846e4ffc1448c60814701d4978831f26d600a40328089008a5aec98d81d3055209fc18f807507160edc32b80a31f7e2f0460d85491e4e11dc23c84cd25c252ec10793352792475232bd45701de0b2cb388fbc81471c140518bfb21c23e3432b881122b5195e0518bfb1eda270416e82df19ce195a4e0cbfb20d63db425290e093730b84974899c8e0b298c4f28c548caf195c38243d3881610641e949b39782158462b431f80520194044804503a60aa4b5d931b09a601d40388f271fca50f49c1847916fe041613f838b12f60f8c4d984ad07621a3c1fd8ba70b26469c58c831f020a40545ae49b387c60e2c1db872525c24c341ff933492f73c4c9bc8edf034a08cc0f64725a53a2f0464d8a7d16351a46acb82e08bd30edc76b96f0899748743af4259942e07b20c7cb77076d01d60148075031e0454a53418f805201d4a06840c80eb01d43c4877b04b200a4b83940d1366063c11b94a72c2e50045b68a71114e134c08896890eae293450b8b910e49063e01486770cde096403a877b0f1200744bd931b031e367c2e984930995063e014931b04b201d44d986770cde1dec3c49707003a25ec3488e7913722f0426984b90bd2063c78949b3ae0e1e243bd87850cde19dc01489790d2a25ec11b801f01c625e415480850106544c1db82cd16ed25ee27585d31bce08341d48a58874716ec47e42e98cde19dc3a683a280eb5c1c3ce82590cde19dc03a94010eba1d2c04083a280eb5034b83879d00520e2c4bd80750b96174c3ae81d32636103410782e105522eb417d82bd05d101d627580290f3a5c1c4bd801d281a19bc33b81d3263610341549383136601d43c192b514b126ceb83879d0cde19dc538820f09a231c439383a280eb5034b8389c100ea1d644d94075803a1e74337867700ea1ca45518a5892f734645e082a905f64e0ca4c45bb92f6280418289da88a300741da845084b300a412c801f0b7608dcb83802900ca2a5c54d8ba30986317c964809d076d2a5eb8395568b775c1c0148a970b76007a54bc79d00ca2e8c62f8695285602240228de7276516ee014866f0cee16ec54b4bad98362d2c2d68c70952f1e742e585d304222a5a2ddc029055201941c593832d765c1c26984eb096e17a4337867705c20af4174842d0eae16ec2db8a971e1e2704291956a952f1d740408a968caf136c32b4b158552007a12cc0290cde19dca2582a92e0e2bfc12c955715371e740328a9b05be1d34b7b8f8095371e74337867701022a5ca0042598f3a007454d8bc1152e4e0c12c82fa95ff512c5d1887701a12ab603296ba95571d3c8364a9b882e10745e04a978e961d4c55189df2b012a0e3a687551ac129163ce9400946337cc970413185ca04c2247cf27091d01e60198078945f03bcace4991877a0edc15a837d04ce03447ad4967966228c41838b148e470aac9e043d3843e0f4c3c545a1a6f20eda077d3f90b4103ae6b480eb01de11d2367c4eb2c1e21da1a3cd3322ce0d1c8cd45a18d9e11042f195e0805300a452240a3945e2792014d40d0052028c32841f38a461494895849f20a103de3ce8b6d0e4e084499b40a381ee028c06580c505be0204014827f0cde183c3248b750bde189c31281f28a072eec2cc8d4683e708dc079879d0c1e50045b68a71175a1d5ca278503016a55ac2408f8d0c1a3b6c54140a381ee0b7401482ab16ea0bdc3ce80a30eae264410885ce81470ed4b8380a31bce07ca051d70717821684285962701464c2a2d0c3b503e74b149d840f780521e7407b823720064f1c08d80df239e183c78987291ac103de01480f70e9a1d743ce860f0b9e08446b040f780525c1c1c582e1057a07cc3ab8991083a55ac70b80f71bc20ba212cc20f0ba107ce170827f2e0e09646f3809103e64ec45c893bb059643144b392f284b300a417082bd05565c1c3ce838b09d621dc5e082e904b2270453885b72846168410692370e521c8c1db833729f509662858c6513ca16b43f482591a1e4eda53dc1db2505296e0a684e8948b272c0144a2b961a29ea145c28b05023fc24e5cca310fd26ce632959b13c926be3a3874f21692646307895d8e8e1d3c6b045a1a9be15321d1cfa3076d01d643b82e11e2601dc03a42f3a3fa48941ae9156831f0edc381832b2c424eaa051d56b12ba)) (q (ReplayFast.packedGroup 6 0x31ca2b9c5730b67269c97b457784a602d44c5449ba77a46221afc35f093615dc6f290be8aef0d4c1a890c886bf2ffc8ef917d06be42f22aec7791fd91336266946306a60d5c8c144cb89965c32296c4232782034a266d46318b245da265c7110e264b0a17ccdf305f1130688c916e89370d541a78357223d109682592a8879f3cb41d1ccd306ef35bcb6d4347a4fe1c3493e42e9a59a0b0417442f9a59a0ba64b68f2d19a50a26895849b20a1084e66e8a89061e32fa0ffc595144d071e5a68bbc830f061c0e38bc48347185c22e85bc815b068c05641eb95b235641878dc683d313b42f94161877a00a40b0861708b207a46518de710fd07a60b08ca310fe00a430b92eb00222dd422c8ef9055600749c185b70f3a0ba426541d3a1ce48948ab836121ce489480b91572352182c0c58a14830f16642d18d6c82c30ef40b081870051063e2ab85590ef258020b0c18f026200a430b82a91df20edc0b086790cbe0b841f181fe82c30edc1ba8253016a04c41c5816111fa3b9a0e3c597177d063e01483b704ce061e5c382b482fb50b4014416194c626444ce4157861e2ef20a2c2691359050e22092f925a104d64d6827c82632bb40144105a0b6238a014c02900ea028e157801e80eb01d400f8028813b33942f78e3680eb0a2403a809d26d501d601480a3010a02740a182a900ea04d416f815702c24e6c13f837713564fc411785b9026204140be8145172105f61db92e114b1058603a813502ae0b6c16f80290146021404e82a906ee102c49083b71ffa251c4d58c6082af00a40518083013a055c9cd80df010a04d41ff8b3303d20b7c49083b72de21de462d4157814604d416d8029010a0aa403a8ed70aee0eda09ac0810052028c042809d028609fc09a80cd2736505c17080df13564adc789813902c204ec3978815114e055c483910918360d1c6bb85172579055e08286832d9104d613f80750ac2270c04080290146020c042814300ea38341db8135133a055c7f289b8826b106c040808502ca024476b81d3004204dc2f48b8d1e250416b668d42814702740a1802900ea028c1d88a17020a0fec2018331149a0ec495d86591fd23f5c34e9000820b4de4051c09d028600a44ab82a904fe028c03a83b706ce2f0408282df0262142c266906b026a45448d2803912fa093209acf8d1b6e27e2098d047129e18aa082c02900ea050c08283b72636285c00e827f07162f04098897b00860b74b5d898900be3f9477390d104664ee419b4131a636285c00e827f008a539c0b5898900be142c62b8ae904664ee2082c27f149a2f042b081ea813b04140989379085e500409a802900ea041408c811102620ec49bc8403010a105c97f83fb174e084c0be817f05b604542c98d5b1ea6027426395d10af645845c890a105f233da0bec417030e39ac52c4135805204140888119010a04c420b80750146050c1d8937908060fec21783e3022a020c82292ff098204d42ae85590f0a04fc5c084d128022e9c26985930afe469c2df90b70a1605f447e8fd7038e397482f417d99a23354b0c8cc8826b3c9c7f28d5b0e1606acb7b941d0e6a24bc4ba4131805204140a18075026204d41db818f02fa106c8228d5b137505f60c2817d1fca16cc52c4377848e0e8c4d8418f88360f8c1c5814903d207448228171030a045403896f727fa1e340c78b47123e352a0c7c18f04561f8c0c9418f963a2d645a88425169d04d60988029020a044408c8115010602144e389d1026a16e47c941358102259c4c0413180ea04d42058419020a00a41db813106ee0f3c82241318286134c09a83e3031e0edc03a840b08320b6c0148105010a045408c811102621ccc47e85bb137a0f84822877f0eee37a42728660831f32f46688b9d287e314209ac0750052041408a814301020b8432f80a7010a045408c811102620edc20d9045030a0ddc4ce8cd316561594666413182ca04d497f96e900421e1c3be83d30f8104160c784ad0052063c2968a170762050c03a810526f20fec19888fd1632331a082c029031e10342968a170762105c269814301a24de416d842f1ac600a498d8a1702860aa413f80a300ea01c409890fb1f7e041232cca8719a20c1c628452d8052285c02284ad02c9063e1c5814309a62f0489d818f005201d450b83b7083614b41ff865914ba23f232cd4e70b9b07740e893588a5b0e2c26981431782234c014913b04fe173496a93cd13ca14b22e6ca1707162f0489d827f008a05ac285865918ae14b696b8a08831f14b40148a4d09a6050c13f807507162f0489d90e111fa063c27583d105be01d42b0841900522934269838b076e0de42e684b90e4917363c585c70a9a4ec20c7c5611782063c4d9452d805229340a1827f00ea25b42058bc103d74a344d9418f8a5a480a0a1c18f00520aa40a182db05ea083ca8782f6831f00a4154814305b625fc17b414380520aa40a1804305ba35cca898a16828700a4154807505c20b34165818f03d650cc2e6877b265a050a2e6ca1f29ce1c120a1c2a910ee09fc574814313b63f949f08a3d0b9a35aa52ecfe5066d07ae97a8a4d055221dc13f937912da276c3da81ea949b273ca7349dba30e050c823901f0a16315c52686d915960c3c6d3418f80520aa443b89792706276c2758013003604649bc818e949b2b346a6830f1b51) (q (ReplayFast.packedGroup 6 0xc541888699118d09268b681e12496478c5d792411d761ffc40d8071053231b463182e301de0c4420f8a6522da478c0f0924b053215d4a2182db193e48f20f0cc592042078483c91e322da00e414b8af71006092440e8ab9247e184c07d92ef08ba003c87e8355246a0aac391942f0d320b8c18a4af7a3c6078483c8c59204203ec8b682970f862bfc57b924095ff2ae491f91e303c241e462c902122da0a5c1218f2b088212bc62a9245130a06dc9214ab9a3c6078483c8c59204203ec8b682970c1a2fac40187c30f96216c55c9373248a2bdc920806f15fd2bde02c8af6957341e48b69243212a2ae20f0c2df187e267487e8c5b03c2408262dd1e322da0a5c60182ab1eae48d261fcc3f20423166156801e987f3be491f8c3f248a31563578c418c523a1a61fd16d23c60a5c5f5880310b650247c684a30a16559c9244c398c0e0a7c2b78eba985f08f498f8a2e918f107c0b0463daae648fa03ac63d011e40c48b682a9249601d48f191af118e20141908ed5247e309677c90788c7b54345814075a3c60a643038637184a46bc154944b248218745c3863d0d3201d2612d1e30c3e0a64303863d0d322c0a10bc9cf00be003c10b81db26b130665518a008523435465d829086ef0ddc87796dd221d2ffe5df80da834750b477c81a297fb015c1428a9697f70ad48e24bf78566007a5e2d0030e992f0e01c958b293d2efe13f801f08452ec69b787130e22467a5d6c41716124bfa5c6c9bb003d2e0600f8f79056515362e4854c8f374acc7e1466b8f3618443a3866b0d4e39fc84f4b77aa1a1e849b585d3195a29ca5aad67125c128c6b2c8a3085170a2c9ae4905920a13aa57dc67d09aa2bea5a6c083003d2cce00f811c9633007c0904867a81a219a584d50d009a00a20b5c015004e05aa581cb87005122de20b841b073104d68449263093e49ba074d50d1bc6343c65182370c1e3a1c5ba86790f3a29c484640ab8cbe0b6c91b8678814b1e4c3a040238c1e008c32e86290bfe029405580210032004435786a70d5a4fec09a86c91f464b4407488b695ff189c87c4ae3827e4302562c5ab09f2278c2e7877f2c552a6e0448c6714b12a5e0198b08950b1b24551850895075674956827c89b335f455f84d91ae929f633a802894df5aec206806100be075c9fe483380ca539a0c3d063030e20cc6458303159929865628c829353307c6078b7914ca26a46164a5d963a4eb451c47259776351c6a087251a99104e209840f19dd29568148cc4838f2c142d18b5c830f061c0e34a4fa32209f232dc54d0cb61522526cac1153e2abc5668f91157d28f6a088a4f27f916566138c230b2a2de2512c225017207123a6c74d2a1a04c2511c78b06fa5aaa419c5a30b2e2f3a3a6c74d01db20cc076950d0c1e2a0a419c0ed05be31a408e448f846e0394272812081db03b408e80cd091e03b4a53448f81da52c4419823526c2123a419d1bd05be0204076827f056a52c49bc83b7118209b44cd8147133a52c4a8688c527fe1ddc1ee896d14464eec4194a238a5e516a50ad50d181600a24b1c61700511d565e98d4b1b46258c6d540ed81da1d3611b950d00523be497d942d16020b84008865f05ae32843a2c729120d03b627282372a1a0b7c01494f716020ad4a16874501da123ea868fc7091d03b6121950d0052185c16d83b725b609bc1be90a508161d543a6866f01d9284e5e98bcd0aca2c12333d4810cce1e2a3d5c43f00b21eaa0bdccf916aa05ec59b428b85163ffa504c5e524a9280e2b093ab12cd07e60fc8fd7053e0a4c89c8ff69403277c23c4967a5e6259c1f88bb093f34a8466349dba11e0aea4ebc61911ad157e2ae855e8be71b1c2f94967adfa2eea419ce0d10651d263a483cc898b08f426282b48ca732e432945839a0e1f4469540a98b0602a2370c6030dc10bf64b382fc930f2894b198508922f245c8a88607241d20ce66989d70e1a20ca27ec02109fa261a4ebd1591eba483a419d2111eba456a175c83305d52746133887685db0bb46b1458da2c61974acc84908b1716342c549c3a83a2b8a3e3c1d102c91c1e38387c68897185422549bd9f962c0a4dcd2090a4a439a409c813215926ce9848b92936309bc1db4843908648c48e3429d853a45948df429da446455c14e91ec8cb31b6432c44e98b4613a24c8c675132126b617f8c52932310143ac816093172014428497f809205aa4bed15723fa0d6c87341a9804206a416b497ba8b60b824bacb4916ce0c3c51d44c1898245bc929829923c925be9ad8a1285830f641608c9c92cf37f4a0a42fd94c22a1417e8a6e92af062c5014813902642724a7c7c3000e01f23d6c7ad27ce05a463849478c0e3ac2497d081222124a637487470e9e4a1a397c57922f2292c92f4217842e1cba235c51308d5247e69a835e88a32fc42284909aa1a5bea483c79d28451b364bc924e8cc31ddc330465b8cb61b32469c97913ad229e1238a54902b09147b547e3803a543450047c1810a3d4a2c8c72b0b211e362cd89288e6b090c78246ab8c221aaa397c20b14451c9611289088d0702044e9427384e631ca330c781227919661f9909a88670d7c76b92cc886310cc9fb84308c5710cc218877b2a150e3e1c795d5060e575a20acbfd185e30fc6208c39082a30622f9c335066605049cf45e98f3a16b44b745bd84ce) (ReplayFast.packedGroup 6 0x36046bd84431a7d03e605c872508d21d5206cc09320c603e43f981c8817b4dac1db402381b2191423086af0d5a1a9c307950d003a19b449986c92902412405e847914b243dc369818f02aa4d1c0118b2288f31f642a140bd88f202f406c83bb0c8a1abc35686a72a1a132473a858d1645132632284c905621a34a4c84ce899308f469d8a8288f319b405e8fb30d4e1ab423086af01b2543400e89332092520436483bb0c8a183c87b86010da64d1cb31820d00464c6c43b89da817b118435386ad0d5e0364a86801d12661b24336860f08f21abc06c86750d5a54349b583bb017a3be4ab982b104a62c9c4869427125a3aa205ec6af01b219143538d110cea1184356950d003a24cc9b5904929020eec05e82df259a331c5938f3b284e158205ec27f017a2c9c49140bd92861324a8680db14b2485c4f785ab284e4e3c7ce91d3017911e687b81550aad0eee1dd80d908c21abc35686a70c1e543400e866d12661c0ca40960107090eeea86801d0d4e036423086af0d5a183c155866d12661c0ca4096010711063e87b855681b34174357936b0776118406c87170efe19d40c786af0d5a1a9c73094270ba6164c106820f099e160423c83e305be306c3764479803e19d4357950d08f252d45f8942f0a37421404c447998362afc4878a2a8777118406c86750d5e1ab4353860f2a1a00748ee8ff914e634eca1385d316ee083c31493fb296a510439582db12da2c34526418f8d5e55cc35685d31df208349b584611d7e03643bf818f1dda0eec1cc890c831f3afc357950d2ae641747309145031e11e40698a2c88f31abc98044618d5e1ab4ad141558c4e34447f9860080e7001c0398154875f2efc31480d2853719dca06808121160a6c6d780911e264eac394880d120d0a6e170829b252e1fa49a28a0e85373a5c1ce86770cea19441d7829b157a2ffa1d7d2eb0022004c78993ab2d9e0d7c601429b8af2269499d835f0bed0a06155909084c70a5cb75424f832216c2124c0f313360144b7541598a4206fc0ac407b86ce0eba03cc651278a026203ac60b00660d5c14d824e80df45b403791af00f2491403d924b050e187c03a90210066092203ac07b00de01d45fb4249a3c608fe72c8ea080f701ec11f80f304924bbc91f4249a2da01bc8d782492042183476d407b8492408403d8079248a01bc8d7916d0092013483c923f094a03f4436423f80de46bc124902100ae45b4142807b00f24914140923f0c1a08fc13195428503565403d42638202478a124c63d00f603a403791af22da08fca04885d100a0c848f1423f80f249142518497094a4924921893f20f101ee87e807b0a1608fc81095350a4a48fa11fc07b0a1643f411f9243049248fc30984610022004c2908513249236d4923424980de46bc02b916d050a43f403c924512a214ac1249249094a15ecacb9078847f01bc8d7805722da0a1403d90fd00f2491411f923f092e0926306873f02a202f211fd3f500f7478c03d8079248a01bc8d7916d050208fc91f860d1772146c252902120f203a4556423f80f655cc11f92430c2601bc8d7916d050201e4922930325d641e40078985095e3b2a11fc0790c263cac981811d003a06da03dd16d21fa00f403c924500de46bc920862100b6478c1408f8d247e55cc8108101267211e403d41e182025baa03cc07923c504be08a8aac80f301bc8d78079025e0b9416e91cc825f01bc8d7823f03c21abc8b6812f247e0c843fd88070502095c9208b8f00520ac211fc1e122da01bc8d7812f247e0c843fd8807101e01e414082dd239a0b9412b823f24822bc492141e1a2da01bc8d7812f247e0c843fd880700f20a04925815f204201d416e82b3239a512c17282572481057e30f83210ffa230c3fd88070c1a0a0413194b71db504be77c8079a0f204bc91f8b87204203ec03c412f82be41e403791af22da0a043068321212a12a43fe924911860784925861f025e4e5c72e92350ace01d42f0902083c31974803875d0b41057e83c81e1049248fc03ccaed00de46bc5c3902100ae45b414090fd03162a740af80790baa11e64ce87bd100e15c416d91cc849301bc8d7916d0502292a0f0c06f235e45b414080fb20422e1c525923e80df478c037824903c241e407d902100ea48d434c80f3272211e4a238d1888f3478c037824903c241e407d902100ea1a649c889e883c3478c0f0924b00de1a7492282490d3203cc16e82df1df213ac91e802927224fe49698a6280df0924079916d23c6078492582990c0e19c491f804117d6200c42d806f248a03fc83c8e5d08a6128c24b9249248624fc32e958312a101be0f0924b22da181c8f182990ce248fc5f587fd11863804920880310b601bc03a823d263e486c517924305ba2fbc83c406f83c2492c8b6860723c60a64338923f17d61ff44618e01248201bc319844108f2207455cc4e3005128ce63688c785ba03ba40ec2bb1b6119c612491e3170e408407d8c24849309248108075170e48fc8b691e303c2492c14c8beb0ffa230c91a824920421c4c5658641272e554434e861b2482491427294dc84933cac038824903c20aec3a6916d2496478c5d792411d761ffc40d88030f860a6403f8575857601bc3198479048615d4171827d146603443848a8717822abc56587eb0ce219cc3698acd20c62b1c2cb963a8aeb)))) (q (q (ReplayFast.packedGroup 6 0x229a147cef9005103f680c80fd24450a2614f86070c7d0a1614291970c0a462a142c6070c1a4aa212ac2550f321e4c6e342559aaa1e446ac41eda9ce07b2127c79d289e1742102d323057107ce43b86331a7503feac1857b0bea47642839219027d00360069127219201043068255049a200c42d825b0a16292c127912d040a44d407f8029221e3a545c88713170630ac20c82bb03e604540eb424f840a44d407f800d0052443c89390c9008218348768255049a1ff4461869d0e261902102c0ff001a00a48879127219218348768255040a3f74142912d0202093a142c205051e3f7212ad0c921da0a5c14c8570847f0f04982825483034d3c3b2400d801a4fbc828861308b24bac1028fdd01fe0a3c8968de701fa24ac6d9945305122afa006c00d170e3f7202ec05d2746489a05fc2a70e2606449d2400da1da003477c9050801b44d401780fb001a06048958097017e1f2c4018ebb2191003689a861701f602bc0c0912b051212848969133047e44a4a1691452192142c8988ed505ce0a143fd80070c66110411e92d1111e12fc2a7800d0d6e13ca11fc0fb047d060689a80fb015e06048c99129047f2ebc864418180e203fc896811d0d3a2b2207fd0ed01fe08fc7ee82a50b7d03fe1c79051047e3f7401190c91df2449c07f8180871f08fc1c785750bc3008c15a438f871e15d686485750b7f008c89a4575847e3f74a8686371f0a06060c0912c871f08fc7ee90ed01f6543434c8023226a432415d8c391d76181c89487ff10360c541718e5301f615d42f0423f847e0e3c5c39126871f0e3c52590c8871f081489a838f219108fe5c39127089a16fc8948c0100ca543400e85f720a2129489686b1047d17de032950d2d7516fe8649127040a44d434c90ed0b1b010430382990ade3ad211fce950952127c899912b1956197425b85811831060689a869918720a1489484e3088103fea86818120a2129407f8abe830319b433986990fc6543416e90c921da183402081811fba040413182971db629942d88059049a434c01182bb22521ffc077881b1ca615d20c0c04121da08140219135053208fc525861b0c3a187c24b85ff2252434c8958a33145e028415481808ae33f741029134871f0a6487642e584fe007a102c205219103fe07f90ec840b007cab9912721da0ab486983210ff6201c13f8023040a414416e90d905ca095c6e99128840b0ab4ab9912721da434c19088030f960abc102912d01d2259407f84a521b20b6c1af8a88840b0814ab99126840b1abc074930704fe0ab415790c921da434c88783210ff6201c267912904ae08141718367071d155e01982931d6a1ff446186070c3e3e34738856717f90a1686985570c0e0a122abc033225a434c149861f047e43b22a1c33d00dd146e25b8e06851f183c357828f005231a422c89550a350a3e357910f03220a3a29ec6270c910a3e887860f0a7a4f04588828f21a514f630780711a790a16019828500ae093440187fd0f86230c29e9127244e3e3454b910f0ace24c489a86af005114f60198285049a1ff446188030f86015c9138edb221e03cc28d9135143649ac18390ec8a37185c3578c6908b21406538823902c1133e3578dd28903142ca1644198cba15ec9b189130042141ca1c85e70ea61ac4aba43d38c1e2dd43248ff51e4d075eb5d840d00be01840eb425fa45248548ad8c39203508763f48690843759bc8588648818f031c6d74211ab6656e49c041c189025564267956b0382106420d821b123e097c401885b0efa08442e789a11f56096a10dc2110efa079410d8789043a1e1c20b85cf07a629c4acd44cf9c4a1df4108853d0b9d070628d8543099e54c42808f411d4a02d47028ef102be07022a1c4cf116d140607484cf0efa14042fe8a3c8a37133c00f4501899e54c43be82110a0255e42e74501816a094c20e8417013222a49b444cf899e14fc108877d0b9d133e20d8417076e02d4129850103ce0ac40b3c04902ce133c50b45018092140479f811501124ca4a0680b504a61e1c15986112af62a6a280c2110efa1742267c0e9022604346b290cd17ed0e268dc83890196561a17ec2fd2a1a2fd2264d6bb00c62fda23cc6150cd62572239c0e3163111a63d093ea88c303ac69d4443826e1f1a1e6c79f079910d6815834b2039104e3a682ba87cf428c10d8aa2879b08d421a43bba9021e6a12ac0392b7d08861af8cd2839317b42f18255079905ee27c85ab2a050556a4a890081f31ae47a240d9a54a03645d983e5173d03661f383f1196902f63d085d304220834a13936b2a1a007405e86730cea19b4851855d0752451406c85bf192a1fac4998633011e146a06cc5010afa270a05eca590b56164c3d080230d6a1a1c3448473017a29646f3942726d6158406c8a6d077a2efa06cc7a100461ad49a88689176a543400e86730ea2174c108820b04424dac06c953b14de306c0aa40d9820a0b6c15d82b525b61cb205ec0230f4229646f3850b0ba608441068221284e4daca86801d12da284c05e89330d6a17bc9a8868908e629348ea840b017247f483484d714de238a05ed50d27d629cc0478673003a1ad43a886870d122ed406c8f5104f2003c5f892eb1836474c52a40238d5e0eec05e802281b325b4209817b1426293453a80f914ba418c53080d90aca42da07cc0f902ab) (ReplayFast.packedGroup 6 0x58c0c3950d017610246a683ff1a2a1c746a48791197a2a642dd80cd04620f8c637867f2d92052cb7b8d410b8a13540c985970b3a351c6a18d4b203e1f4439e8cef11d652ec3fc86fb1a89064e38e874110fa23d46a38881290611f44ca858e8297061ca8681631a9202ec2048d4d07fe345438e8791019a0f8c63785930e8223d4440950d1a925bdc2d78d4114ee351a05dc3e302c62d1c5dd80bb1a9a100465e8d150336052c21c87e5114a09643ad85b70b5a350c0488d47049e067a0a5c16301760ae46a640bb82c62eec5ca81631a7e058c39b8bbb07c632f48e580bb203e1d0a05dc163197a061c5a382232a1a352463789d9153209fc07988f111ea1f843f68881033210e40a581cb03fa02bc05d96f71a82135425a87ab1a36064a0b1c1872a1a058c70641a1aa1a0ba20b1c1872a1a0be434b96bf060a058cb66859d2d91058e0c3950d2d7e0be434b8305046e06a417e942510921f841d5822b0b762a64a00877d2d92168cb6880cd046208bc0d0814902c626ac12296e0860b5434b1d81a885fb164cb1d42f9830e5434b5f81a904b2159c2db96cc85d3013c17042b98b260966522818684a31d643ab911a849f13b4a168b90848b01c410f8171032508c64dd94f683532c741828b58830f2f040d48187048a0c0c11842459782061c33a8acc83e7008c35a41a99782061c33a8d4c830f2f040c382451a8e06a43d0938d14ba408c5dd93492d31061e0d49063030e093c128830303e63204642859d0e3618ec52e4251830e2b0c9c6856714b9061e5e090630f4206a41f987932692093c0c38303045a07cc5c48c8501721e32127c6d92719061e0c38aca848b2f049c687a114ba15945308567158a350a0f9c30318a20c0c6448303178207cc118c675191507ce5e0830320c61e8436c882517120e840e6418783521b641f983a1030e29842b28a5c830f1cdc5e087a126922b145288ac7030e089c38d888c835324d454341a3aa1a334208fc0d5033a11fc51287e510f62294259876b11d903866018c5105fe2a1a06fd50d05b64fe445d40b5844608941138a36814f198c15c404f814e08dc0f9865f05b60b749bc8b01009e19e443f89630576108c05a835f05fa18b205ac1f3014e197c027867912c621fc21182bb05ba5bdc11b811b19423f9458082db26f2091405a92dd2752093c442839d01ae105205ac0910a160e7477a84c0809f197c053823705ba2c04801958704a20b5c08d94f72dee0b6c0f9940d0cee2db453887292756116401480b50122013a05aca8108b203849bc8237048a26ac4df8f590352276c5c883af0829029e11b865f048a03a416e96f7170e068c1298663016a029ca53867716da1e7453881112536425c3a583e714b1029e0748b870346094c05a8029003e020c16d937905ba08dc0f9865f048a3c9c7f280df0222029c5c689c70b720962053c0e9003e021405382cb04620be2053c253016a03a40418085048a029c13e821f0e6a0dfc17440df803e020c042823727fe4ddc08f89210ef209f406f8a5f2de10be64b682f9079d0bee62082b08537258c33c4281a59e17fc1378334849f0b7416d91fe83e7197c30a86790c2a197c122874f049e17fc0f9825312c2198c16e96f683e707cc30a82450cbe093c926845f01d2068a127c74f0e8e07cc07486a3170e068a0f9c1f3048a093c16e900308f1093e93d81f385b6185416e811d200653dc0f9885705762efc127920d0eae1d1c3a7940d08b207dc3c5954f280a0e742ca872e849f07cc5df82bb05b60b74a7b95870c2a197c33c82dd0c2a197c12286e912520a6c07186cc83e7185432f824500522424aed84591252429a0d1c02917ed0426011860f2cde008c3078d37083a3a1c9c182fb0c4a083c127408b811610ac0f9408b819234fc33a802903462f1c113838b02120fb420e842901160a044d7862325c60582214c675019234fc01481a3178e089c1c5810907da331c33b92eb002613cc22e845913da19bc21487590e8e1d3c92689b50d861c1c176442980522e1c77c80c91a7e35f40b08bc525aa0c2c60f41098cea00a46638b870cee117477c80c913da18dc2148161178a307c08483b2885318dc5c3867708b219d44948bfa83e7032469f86751afa07cc1858c1f01165b248b582b304a649420f9c0c91a7e50345e382270cea35f43cc84291096233c283854f0d4219f40f98d748a9f19d46be86770ab21d64663854f1afe38b431c845d01b515668f2854f819257720f9c4d30cea35f433f869b18fe07cc9fc8e8705b64802283c22715fa50fc3b5867b0cfa31fc4b48d751a3a4fe415e8c4689e703240d189f8811713cc215808a89e7032469f86751afa19dcb64830f157e038c687898e8117032469f940d178e089c31b86751afa13cc0458c7e8857503421544f3819234fca068bc7044e18dc33a8d7d0856290433e8e871aea18a443b442b819227e21f6cd3f1afa31fcb64842a819303249bc438f8f4a4dc2064c38f2a1a0b7c7e383fb1e4e4e441e08db30192307a1c7c40508060fec1c7939107830ec48d3438f998e307c1c78db3272200a44b192f1170e117408491a6871f19cc33687a3157e2f1c1128d1d198e36044f68d7f234e1e3c38183ed169e47546bb856513c635e2064c235082e007c4c6934329ee0322173c55b0ab218bc23b42a79b5e)) (q (ReplayFast.packedGroup 6 0x27417f82290602061451d9707060e12b4270418584520bfc18083b9061a0614b838dc6830b08a45b3809d0e6e15946dd8185095a08e45ef9023090210ec6e0430795b20c346e3430199ba0c3454442ff877a2c4c04e8c052e0e12b461b83c116f508a6012950d0372117c60f409d986a02748978229004902760128c35013a08a656b830d061237140dc8d56813b30d4012950d01c637145ad801f06165b846ab8be126c24d0c6698199029a471404e4025845202ecb8380bb060227f417f80252a1a2b645f18cdf1b924de447383fb1a16139c69742ff804a02ecb838b6a84530c04a868abf183e0bfc63f402584520c0405d89fd004a1cdca868307096a28ec270ca530902408cae88ad2896b0094114830701760c044fe8737096a13b417f8b8b0902408cae88c8c896b1cdc5bd8b130783120481184e0845302ec39b83c12721009605d83010f46543425a8a8918a62cb44fe822926f2239c5cf80d119a60fec65481f30f1e32d437e817509c61c740cd802519ad13b6180950d163e0bfc51d44b58602543454489ad18090c1e180950d15ae30d417f8c90860302ec25a830115aa323c61983071b8e28d49c893791b8a0ec41fd8582860f5c1c05d430198fe12d405d83070602299c27683fb080a2a8451a8ad927220ec456b87d1152913b69bc80ba894f033425344b5896a4c3a270d5d1186112d605d8fc71c3e0f06a7483c0894f100c0d04481836a024423f86f11022003223fc1b508fe2d844e68b2c88ff05340a78cd88653004c194838288fb1a240f9409da18e3f6a033c13906ea33cc04e83310bde0064033827712825102239c61504861b1c49285ff0e8e1d3c351445fa3ae2afa1d1c27f003e2632128c0230eae272a0f8c343264d072609c8a8c82130a5c525408b81162e1c88881c904a2543458180c92bba43fa045c1c921be3f4c045911d054a04240f8911082130e8c084911681170e8c88b86af0c1e0724045950908be44449f782e088bf0e8c88b86af0c1e0724045867921be1134128802910ae500c05d43a38746072422f950d005243fc42b95dc88bf0e8c88882518392032412843a389a6072486f8c0b1df22e1c5868abe8423302c55f41099df2185c5c38fd321be42fc14b904f01f64de40e481a105c2299c1d195090422042436782ba874742fc7e986af09c6447415a8baf0882444a128c1c921be2afc69f830903e3292c85f41d78cba123c9368e072bf507260e48fd3170e44440f8841704a2075c3a587530cee35840e48fd3170e075c53e90ff0eae003412890df223a1c3c1d191170d3a369a1d1c1c91fa62e1c0eb8a7d21fe1d5c006911d0e1e437c15183a3063e444c30e835f128e42fa1d1c417010207247e98b8703ae29f43ab90ff001a447438783a31d2e19bc33b87530e96094486f944f1f462a8ca40870b0c624e0c05d42518cea075e0e48fd3170e44440eb81f1a23612a424e84a3209e445488b80a12b2e04540f88d5283af42fc0e48fd3170e444412881d7209e24bc252865d200e445a0ebc41703923f4c07481d684a344740e48fd3170e437c12890df222239749dd8a690f9d094688e91110a1639720e4d0df00e2094430b8ef9217e3eec14b82e10392542434c845f2236040c00680230c164474771824c88bf094477c82e10c2e0724a8486990cbe42fc82784a70942445c88a90072326447461c91128393094477c82e10cbe185c9758013209e116404084732236129c250845f222e445492682f90dd2553c2d081c9066911ce12886170b6e116222fc2511df2413c25091150bd20872128d11121be42fc14b8f8d0a164eec3e7851d04a229a21a8c04d1dad0cee1a7833b06a242ea1efc2cb25ee0bd41348781291246741ef40a58b361c6c42388d901490f663ae8c5c82ab0b2c1ec821502a910e6978816087ef0d841fb441d8c0e527a05ac0b5193226f220bc41d082e02ecaa495591de1086e10d84ea885714745dc429384fe40a20b9c29302e510a60dd906e8523299426b8c208513008c01440ed81da43ac0118e6d07a503b60768103001903b63868b87090242e47e6829f1d761ff446186410d3224c486582890bba1f9c87186d5100223243038e6d0852218412586e50e6e43741488fe51ca64d940768161292e3c2a214c6d521b623f4a9b441b8d8e3a0a20ad055111110260f38fcf15190fde01e84f52aa6253c40143ed9f9e4b121f3c3bf266903e607c88de879f085ca73425da1d2001c2c440f990022324401803d06c21ae412e80f88383070485443a988e64fa2197cfaf1d71085e0e08216860b181470042fd802613f217cc2431251058e20f816285d31e0c33042b98ce6258a027d50d009d096613d85ef0486178c2d98274849f076c0e08ab4832f1dd40cb424586f241d2118c3f709c108be20d832e83fb09fc29641cb809229ea0e2cd5b272506a630c8816833f41941d4419d92f215ca0ccc1c12615064e26d84d71b1102ee0b181931a8e02ec0c38b472a1a35246378a99034202bc0668bbb2d92088c0ce8503197a472c0e287e510f629dc6a080d103420314638937e8327061c05d81632a1a16ec54c96c903260684062950d0f3a245439385ad0bd2139408a8ef9005239d46fc8665250e0ac20c9c1a1019a2d1c5dd8223015e54346a48d4d0f2231d468a804f0909052e8e58cbc8177) (q (ReplayFast.packedGroup 6 0x544c1338ba91a1232a4240902302f6341206ec0dd013a00945d98d171a5a33b4afe826725c2212418d8829196a05345f440e7824e032406c80dd016a02dc03b950d0096095404e802501ce2ef411584271752211413392e1106e1124a8940e7824e032406c80dd016a02dc03b80e7020d049e02580cf819e337a083c0d9016a032467881c3197d039e0cd809d004a57f442688450fda20dc1b5946b057a4fe4a0795130f0a1dec34982671a02278c68281e92cc5037604e8025071616f41cd40d9816a01dca8680c90096095404e8025160e2d9c5a48b3916d6103c4e8826716be544c5ad85c50cfa0af41658b410e3a51ac41b8839108a22fcafe86fb071616f45b140b5816e01dca8680c90096095401280b5160e2d245b58203165a0e34b45830d109221345a08829105e1fb416594432a261e1412986ff16c603645ad86fd014a0dcc5b281710f6d0366596847f16c21b7c609836504522d9205ac0c91a7e02dc05a40d581d20aca05bc0770192027401283e30616036205ac395045601dca8680c9009609540128427108a20dc05a88772a264b8c15e82cb0cf602dc37e8d8101aa2eccb498bd681ab51ac68e40b797c23724a358d2c816b0e54012807701c605d4a8680c9009609541158427109220bc4c187e1013a25e41298269020e0db437f8be1063636f4669848106f629ac696807105fa0b2ca21899b0f0253dc1f0404b816a0324012809d00ee0bc439b80b70096331a05bc36701b254340128b0717be2ef45d98b9f045631240ba96f3063a2124422882f106e0db41b882530ed20f1ca8940b5804a027403b80b504ce013ca8940b5804a027403b82f119da2ea41668ca880ef032403b8157016a1cdc0258212816b032403b8439060101de04e802512f21a2c0d58077016a2744133867512b6234c99e82150432039c33984170b261c0c1d293350b161e8433340b58cea02c60d591a680ef03240d580d9016a0b3c0588675016e09c469f8bc72dce211441b8025013a099c99e82bd12b6085403b856701aa34bc723873a81ab066ca1a83cb28d6370c38b86851b7102de012809d04ce4cf415e8b0716822dac1f786d9165902c6167836309c603240d580d9016a250c1b78b0714762d244a4894d16722d045af840f0f2e5b9c0cd85c501aa289c42688470412049c3f688d902f23e9c05880b70f4e1f5c0ad80dd1659056e5a08b6916d606c40ad436f819234fc0648943059e0d8c27181ab01b202d420796e7109a2afc67a8d1d178e35d40ba819b0b8a035410442cf835634b45f08b5b033603246ab86751b92158c669427181920274012897907160e6ca5e945d22d60b3c1384363804a1a2c0f5c7a103e506ae04e80250f42065633686730d1625e41659441267a085413585ff15d61b2c85240cf97c6012e012819503d606ac200896905aa522434580cf0602012c01441ab835634720f5c1950356027401282f11a39065606481ab013a00944878d2f1b920b2c1b181eb2a2606541338d0a86c7009416580c91ab2027499e825304ce342c0838b6a832b009416580c91ab20e34113950d2886544c6e3825516d61e0412996f3029a05d442487e1105e29ac1b6807106360f840ca94f7015e5ae2178c401061506ae0d580dd059b0dbc67a80c92bba0efc04e802504ce19d40e18b551afe05343cb8565144e36ec2c9830f148a2b420e1c09d004a099c0a682230192577413f897905c6355c1c48ab10622544c9718819057a0b343c287fd05e20fac0cd83c5107620f441487ed06ca0d8c0e186db293d0e2604e802513a2353c2e28267029a0fac1df80f502e205dc6a887092ce50dbe0648b490192080caee83eb03360274012897916722d6c13396e7108a20dc33a89752a264b8c15e82cd0f0a0f14178c31b071202148dc42718c8e1c0a06ec0c906ce0dec10180dd071a305a101c22716910376064837b061a0c741f5819b004a0b8c1e0827116922b5c37e93152dce547406e8203109a2114129876b0e42220441b887715a60f1456782bd10e612cc17b84d305e22bca186d50d061909c60cd83eb01920dec1e0831d004a0b8c1ef884d108a220441b83c529c60f2415e88730ed24fe41b78253267a0bdc17a82f1042a10dc1878270886f321c6e043df87d603241bd83df2dce2d6a1efc0c916910f0618e80c9105a20ac41c884507921d842138b4886f70c741f5819b013a09fc111814d02ea23fc45e83c1105a0dec41c80f50eda0f221e0d31506e2355c3b1968a86f70c741f5819b106220b43f688271072070c7e4836314fe0f12186c31d07d6066c0128b4916ce089c1c696f3109221144178837078a0f2415e87692a26094c1b741ab819237246ac8227077e102c1f5809d004a1e5c1d08427109220bc0d58d0b04ce2dac240814d0aca022c5188dbe83570efc1b3831d0f7e06aa185c0e312f20f7a177c0e312f252f41338437059a4b8c4c082ee860f105c012830101c602744bc96e1286651c404289bb208a0c1ca5e82cd13110c1ea0691a686034e444e042ffad760b82138d1231a9d08a618d873282af2f7c0ab8a5283ab008c15d41ab96d22cb20c2c0210cad05160a289dc813b08a404e8651003e4e2c60f409d877a02747e38417003e009404e9343046a038c1dc82ff045225e49bc865107460dec138821f03aa032c0d591d4813b) (ReplayFast.packedGroup 6 0x3be401482df26f217a4454887f2e0506fe77c802905be13ac9bc93f911525c0c17d840d281a272a0c0c181022a03a41f78025019a0b7c02582dd015e17142e081fb0ece139477c8029271630ec5be84850bd2304463a8c3c830306040748926830322b404a82df07860d7416e88f7019a012c14c8deb0ff6200c400885f111e22d446484df109e1974acb8485030225ec0148857122a25b20c0c5c10a163d1c37c958309fe246c39c85a90dce06fc4888df312a5012e16e809503021abc0258ed31e1a08ee77c82df1d3e3bec77b804111a21fec3d4885f09be3c0428d90131dfd012e0c08ef90d621aa4a86801d012a17142e085c309c60b7c339866d0cea4de411d8adf1ba2357418383030612113c6498c3b1b9a012c0ca8a3d0cb508ee33a866d0ce60b7c0c084e3004a1ac416e80af012a17140fd87670b861214412823b17ce34c463a8dd6847754341da8bf126f2138c35886af0d52007456283070e5608ec20692c5064226c415d4321877a4e2c1af8c0684771abc354950d07460bdc99082b5188506063d08ef912760b7447b809505be22b41e1804111a21fec42f84df109e11f47034095812a398c16e8eeb1d921a0404a8e631e223be47bd83211c4e183414b844717d63e3c3fd851b10be137c7cd40958892025476440b38b02171c1784095883a3e6c32e83211c4e1a0411d80951dd656243f48f8f082a3dec30b818101662ebc7dc900705b617a220ac41d1f361a0404a8eeb2b123e3c1908e270c1a12ca04ac41d1f360c847138681012a183c6558fb91f1e2b848094095812a08ec20e8f9b0642389c0c08f7b0c1a12d41908e270d02486ca1e84b71da2006476585571f71060620e8f9b0642389c01786810b8a170c97d8aed285a464c0088015001a142c7c78c711cea10fc02c841508d63eb42c381810c36062c7f58e3a88d73fbc09687ae882b1a048c98f8f15da00341908e27082a11ac7d6441d8b8211fc7bd8aed285a00342858ec9089212847da91451f5a3fbc44188931ec221bc16d84808643135c3408321099e3ee420e8f9b170e3dec764804105ba3bac26f8f11131621d226bce63083a3e6c5c38f7b08ff127c224441d9d920c843408b871ef6486c578851b1da23ee47318287083a200c42d84d704b50c867648f8f0d022e1c7bd85c50b8611fc7dc860f0d5e1934768805b0c4211b4434880506423c4223fcf8f170e3dec80988630f5221bc429825b09c23e6c23f84df1cc60b7477544e1970e3dec26bc50b0d0214742878fad081e3ed225acf8f0967111c788448189be3baa23fc60d111511e62e285c31bd9117e14b824c889718742e285c3050e016c1268f6308d911260128f10888f01042e285c3052e01641268f6308cd0dae9dc836a83c301640f041f3a6a207ca185c3e30616259a21dd047001910de1f590aa86cb038c22080ef25c65164165836514ad106671f80591e2d105e3ac808107d9104e38786e285db3e8c176434d869a104c006834900dd104e1a5891883ff346c6698ccb173a333c6598cbd16561e5c0a781fe882331dc0198ec2880f405c91290e722ae487c30584068813105c20440ff882e03fa207c41708310fbe20b841287db105c23c43d3882e0f4a1f0c4170b990f7e20b8c188793105c335418f882e063a1e3c4170e990f1620b8a848783105c50043bb882e0eea1dfc41715c50eae20b8a228737105c3334395882e276a1c4c41713850dee20b898686e7105c22541cb882e072a1b8c41715550dbe20b8b0a86db105c51041a9882e06a21b5c41717d906ce20b81b286cb105c5f94363882e39aa19cc4171abd076620b81d8848b105c1224313882e3d6a186c417206d0c1e20b8aa28603105c81742f1882e3e02177c4171fc10b3e20b8e7e859b105c5a14271882e264a134c4170d55095620b89f68453105c4ef41b7882e06da10fc4171271084e20b90b28407105ca0e41ed882e513a0f4c4170671070e20b8fd48137105c04d41b1882e1b220d5c4172091061620b831282f3105ca664171882e4cda0adc4172901055e20b8c6a827f105c09f4145882e4bfa093c41725f9041e20b878a81cf105c10f40dd882e3e7a06ccd831586135c6bb40cf8f6e13e45c240b5934e503a058c1c1003d027620b83ec809700440108144804b02d433a8025016a012c04e80b1019e099c99e895b041e08543458bb72a1a0b7416d81ed1181033e20b8025016a0274058826712b60864469868b12f2191432383a50bfe1e84a4040b1816202d601280c900960c1c05a89c0816f00440c240b581c62c0cb70407787fe0552025c0d9016a02dc03b950d0192012c12a802501ba039c20881070446066c0678cf11a163424a4e8d030e3a111c2e186fb109a211410487f9106e5362067c0d9019201dca86804b016e02d406e80e7020e088c12a809d004a274413392e30cf6033c41b8839108a049c6ab8427071623a417741278822049c6ac8d4f1aa21c742e286fb117d049e1d596e6819f01dc012809d04ce544c15e80e70192543402580b7016a036406e810728d6033a083c255013a00945ef8bbd17c62ea45f08bdb045627441d596e70b861bec5eb94d31089039e06e80d900ee027401280e704ce544c1658d2d0aca34a2073c0dd01b202d468485651a05037606c80b5009601dc064809d004a049c07380dd0596))))) (q (q (q (ReplayFast.packedGroup 6 0x93a04ac0a1013e025211fc035007e37da02dc5c50b8615ac44d889f0f52216402d423b9166216459e88ac83d717046bd41d784fe2faa0c0d4bf0ef22b120acc5c50b865832025c0970b8a170425088af009503e629b88d6812b3b6426f8f6880cf009449e405b9ee2119a025c5c10942401201bc095009600dc02d818100ce19748c992fb002239d46388015285a185ca9d85c303ae0afc27185ab2aea1a3c2f4920715dd019e02d8617012a012ca9d8aed285a142c0338e2b1c5e37c472888df06c21fec401885f111e1f7426f8f471c6a395c16d852f1c8a396c0c5815880cf016c04a8037285a142c57686172a76019c7098e8501f23ada033c05b012a00dca1692fb004a185ca9d84a100ce002c70c852f1c39019e07d802509422bb4a16850b03d608ec2978e8f00ce3b0211dce8d1d7a019e305829706c2019a0f5c0970b8a17047a3889911261f7c402886f09be12242eb81eb1cce0a5ca4f41eb9d32237c75582db1d3506064558617285a11745c3850b12a624dc45680f986c203ec305829700cf062c12e405b806e012c02d8067124e00940df802307a5019e02d80f9009622ac49d80950c1207ac4278067121600dc2e0870f004a06fc11d81810df108ee35c824b115907ae24f848310d621c20c0c57b1b45016e0c0823b00ce03e401b805b1d4e39747a1405b830200dc11d80f900b63b1414a8f8c80b7060402d8037004a127c25480f9012a1714151870f03d608fc75b8ec11d66197425b848d0b56373a11fc2a31ef9060611d805b00ce03e401b80951eee3ccc387823f05b63abc76c80390302092c35d87fb0bbe1ae478c880f058e0f9c7b7423f812a019c7998f4b06a608ec6588f76847700dc357860f00ce08ec5ba86490c5219e49c18e97017508ee01b805b00ce025432e865f04763ccc7b48ed909be21d440281811d5d08ee357803701f2192c13f80250cba016c0338095093e3ce47be8eb680b708ec3578dd3009608ec3578e491c9a183c2e285c30ca2192413f861b0c5238c402d846d047e21a215fc55d297d08fe4028beb1c5d08ee04a804b01f239240338e411cbe00dc1518f7d1c5d07ae939901280cf03e401b804b012a0ae401480250cda019c0df86a90d5e1ac40f58e491cbe397471741ebaa1a007434c81eb1eee180c757803905323ad43fd87fd111e230c7a38f6f036217fc30d82c883d700942548fb11cba3b020dfc8ab123612a449d4067805219b401b80250096025403388ab1276127c01d884f037e15ec44e86f8837f123434481ea80cf00a453e80f90d5e019c0df85c50b82367415f8ce2837f1abc0258e5f012a17146ce85ab0d79019e01b80f900521abc11d950d0096009453e809500ce127c05c823f037e3e5c75b82991dd108fe11f82bf812a17142e08d9d1bb61b646ec423f8b8a36742d585af17c908ee2e2823b2a1a36742d58ada847754342e285c11b3a2b7a033ceaf04763d2c01486af1eee180ca86869900cd08ee01486af1eee543416d8eaf1db200e442887fb10be223c26f8f471ed23dbc0df840f06c214cc73e40f9806e012c04a85231276392411d823f00525434357801d1eee0afc16d8eaf1db200e442887fb10be137c7b481bf06c20d2c73e80f91e310afe04a804b006e148c11f823b1e963abc291893b00521abc7bb86032a1a1a6472480678b8a1704033829906ba1fec3fe81bf10be230c7b480970912176c164423f806e0254025852304760094724850b1e6608fc7a58421057e02e40d093910e222aea15fc0950a463abc04a804b006e148c799850b1c9208ec11f8f4b06a60604400883f1c221b5c669423f927600942c980930eda1d9c1f182db0eba3abc76c8039052a06043fd885f09be3da4255865d081e21e48038f6f11e63ddc35c8741082508ee04a8523057d06063058295293d03b69959012806f060402580370129019e1ae895905a2392201bc01d0b8a170471c893d1d3e00dc0338f09094212a47808efb0cba2e1c8c98617285a11746ff8eff0a1639bc46f81bd0ff6200c3d488b51c7e16a47868737200d019e0768efb003a38e401b849f1e02019c401885b0a46096a0dfc65d003a17142e182b9005229f463486a90d6206fc18384e319c106fe6ce858081f31ac435482b90cba04e4197824505da12dc2c040678cba03b477d860b127a2564a4f82d111be3bdc13f8357069639bc3ae8ef31dde401c03383a2806f182c01c893d006e3c240768efb2bc639bc07c895905a23bdc1ab834b1de63bbc15c802902720ba433686a90d620bb207cc93d0ff6200c42f885b0906115c780850b0a2e103c78340ed8c16185c22e914501da03e47834037837e3bec30b942d08ba142c73788df06c200da0dfc93d0b821ecc294885310b22ee4411888f11660d5c1a58f470b4a3bcc7778f070e6e31a457283a28303012c04a804f2a1a03cc71c893d1da6068474f81811e0219740df80291df63bcc1ab82d11006216c3d98f090eba55d443f8bbf1e1a1c3c7728cab1dfd06fe32e926d170e57ea0c0c5c5047e137c24f84a110ea3bec7848805112e237c076404b83023a7c04a82df1dee0d7449e82dd1da6012c77c823b1df63c34168860f0ff6217c26f8f012b2e17a4aba418185be012c16e809303023be401481bf11ee22b449d84cd05a21fec42f84df109e1974703959727f2) (ReplayFast.packedGroup 6 0x1de406741078476019c01b86150cba07dc0838539037e543400e8133214608342e74133aa1a019c0b585c50b86138c9fe8132837f00dc033865d03ee18542e085c32bb61d643a38af5010212e41838d9902d2082c5384107806e019c32e81f70c2a08ec08386c50a0a50840df85850b0e020418384b9132e5aa4b848011059d07de30a874f0d6219e2083c067006e08ec0fb84b9020d07de32e861515ea0c3433c41078cba019c01b861509c6576c3ce874703ee041a11dc067006e08ec27187570cba576a11dc0370a7e098411d92930d822e6a130c067015216042e485c704ab0954178423b8b8a170c6c241ef806e17042e1853f0a720982033c03703de254c2b6806683e303a441941bf8a721b144fd4067812e11340df806683df00dc0f786f90d8a07c42988b9a83e305ac04b844d0b8206fc48d852b037a08ec2d341ef82d6025c01d80370a323fbc3d888590c2a07bc3ab8067093e213caba802305f6249a0f7c0970a323fbc44988b1089a05ac2e081bf200a246a025cec100963ada0e2d2ef004600541f6892a8303328c65040cf8eee033a059c4b700ca02ca099cbe71b5a02e456e4097812e04cc73e81f102d600dc2e285c10b8606040e28f73037a2f245e7896b178e139427184a11ed2122c30a95750e9e1c9c13441c58302025c0998e7d03e205ac2e285c7034e07bc0e28d771cfa2f1c0a98cc683df585c6c18bc9029e2d420e2c1ef017207145e541ef838a2b0a0d3c5c50b8216ac5e78d871af6139405c8ac68303025c0998e7d034e06020e2c0370a262e947b741a78b8216bc2dc8b571b2205446674181830204cc7b981f1012e05ac2e285c1046607bc0d38d87096e35ec2508f68830307c404b80370b8a1704a06823303de08540d38d8709c60712099c1f1012e06042c98133207608cc0f781a7006e18642e085c31b32116463c93cf2691060604b803702060602100cb97031d060674780370c3254ec70e8c79030104ce099816a82bb148412e4133806e1864a9d85c10b86040c22c92eb18f2142c009801502ba08046fb8e8f1d1a04cc73986c70fea0cd4130d503261a3662099c5c50b8204cc3fb88a311263a0443791931d0a12842414201837a38740c0cf1b1f49057601b81030c3217142e085c317922f345e7818108de464c0ae41f1812e05ac01b85c11276254c0f882c7123606f41308bce83e3254c01b81f11236080449b8f1b28ea1be2100c53b006d07c62c990e4812f00dc0f8816b029200dc04b853f062e07ee01b86d50eda17142e0820103f61d9c6c38d830b5e171c2d68d751792363405c964b15820f8c1fa93711a810c5e01b853f01831d5c2718f22812f05ac01b88951d5e00dc30a88950072025c34c86af043e19b43f18f770bfe3bec303861b1d5a3b5204bc0370c2a025c44a8f7301823da425b943d2aea3c94690801106e20b3ea0687ac818300a4250848310ea1f340608f4b05b603bc77d82c9a72202ea04bc037012e081e44a8f64812f00dc04b81f1912a24ea04bc037040e07c430882bf012e1abc7b4865d2aea4cec3a387590e9e02040b8936709ba2bd425c82ce857f056423c8ecd18b2382a0f8c2071eee404c4348805057d025e01b886310de21a440285c50b82025c24184df0912128476c85d71ee60b6c7458eaf1e9607c478c42bf9eee3bec76a8eae84d313aca0684b9060e2f32103c895006d075e80984791c4105ae01b81d71c5605ac44a8e4882d7081c15f8e4d04d205ac72b82c9089a075c71588ab006e17142e085c31c5e096c429885f111e1fdc27784f11c7a177c0048df50a8a1224a81930d1ca212dc6e84207857e39341348e5b0592081a134ce2f03ae38ac01b92af0a7e05ac72b82c90b8a17042e1860d00821154429885f111e1fdc27784f11c7a177c0048df509121bc40488729269a16d4728416b806e075c715853905920afc72685c102d6551c048802d036a38bc306845510a6216442f88b304d2396c2d487370de10b261648036857f00dc15f82c98a16147428782c91cb50afe15f87a910a60c5a15fc1d71c56056423c90131c6237c48db8e5e84d3075c71588ab006e336c36294210aa61f6c2be8e5109be38d430a875707121ac4a8442518d7e04cc27b41d783ae094472f41d7857e394432e81d70a160c7c429888f1fde395c1348e4911560c0c72684b7287a123400c84f908e9094618f8859113e094472d82691c9222ac2e186af16de00a40c68e408643197420b9006863f09a472481d70a160c5e12d8e2e84a309a4724803f03ae142c128803685f7181422a42bf84d2392401f81d70a1600dc15f8e5b04a309442988e5f1cae0b4630290391fdd0afe1348e49093a0afa134c1d7006e14d430c8e572a763c6c6f842079156171410341d784d2396c45585c50a420b4472481d71cbe0c0c72682079aee360c24e84b71ca1075e1688e4904d2396c29080930ee617140fd82070ece0bec07481d71b062b0c18b868f1b26350c18787d485f709a472d85211ebe37c20ebc8ab15e23944717849d167a21745cc880503ad0b4627d803684d300dc13481031c9109a629288ab006e0b1c72482d11be20bec726875704d2397c181c0ed27c90bee455831f115600dc3ab85c706e50b4601b8f1b05932e9472b42c7820600da15fc0251c7109762e1818b1fd611e2127c06100be)) (q (ReplayFast.packedGroup 6 0x543473781bd1d2639747334007800600dc36a87710ece170c02d80ff0c1a02740ae819103921844028825b10a6216442f888f113e15a438a88e500da233c079950d03ae001c29e8f82800f000c04987730b8a17043b385c309e213bc00480070bbe098c2448eff1e021a9425b8d8883af543401b8611000614f42fc406d81fe014412d8853111e217c01b81c90c2200ec02480030b8a17042e1801d00da1be42fc84f109de09443138009024a177c35b891113d64cbc24485ff1bea19a4427406d806e072430880ff0076000c12d8853111e075c7c1862700da19242718eca83af17042e184f109de049435b803b006e4ccca0693ec839303fc02d803b009200dc2e285c10b863ea4287956904b627ac429885f111e13c42778251001204942ef8f29265e4ccc2448df521ea3a447cb415d80b605740e4803b01d2045449341c9aa1a000c01b8e211c1e06f6308853c82bb000c0ae8e211c1e069e313816b80463a1a036c01900d9057600194e700ca05742fc406d803a5044036801b0092073c0ed836c82bb00ec98c8d53049e539a04ec0ff008200ec04386f902b2142c28e8fa503ce02720acc5c30e32096a043c5c30a1e021c2b540ff915a016c0018ec5099e3aca043c5c10b86226c44f888f10b213bc2ec845480b7016c04388ad000600ec08a88331d65021e02d803b0092085c04386f90a1e025672e893c810f4c5c01d40679cba3bfa02dc03b006e17042e1805b1c32143c6fd825b10a6223c2788251024a019c701405b8c0a00d4028845510a6223c02d803b006e17042e18ebd09e209440928ea300cf25fc6fa81ef2d9d016e302803508aa1eec42e4051807600dc28780fe8007170c001810700ce01440eb87a910a6016c70c8fa9103e190c14f8ebc80b7016c04a80370d8a2e6c0288067047e041c0eb87a910a6021c30281bf08a9021e0288107010d02560288067047e041c0eb87a910a600dc285853108aa1814043ce931c4205747d8405b806e021c01d4051820e000c01d80370b8a170c021805b012a3ea44938e93022a14e409d801d02b2119c028935700550566083803b012a016c7628e9300063ea403387a910a6096c4d0851d1f61025603390130f52214c02d8003007600dc04a8e8d1d7a096c07fc51d2ad23e9204ac06720261ea4429805b006e0254285853904b6399a04ac05b012a00ec02195451ccd025601b86c500ce404c3d4885300b6096c28e839317363a3a02dc067020e14941818ec500ce149418181070c1a096c02d8853031a1ea47a18159162a3b3a033c10701da000c01d80371ede24ec7bb901310c621bc033853101fe3da426f82dd1db1019e076803700063dbc01d8f7300ce382c0ae8e7d010f0124aa3406781da24ec0838f772026218c437803b012a000c7b78115003a354c0338e7d049e2752033c0ed00063dbc0838f772026219444f803b10c621bc04a80671d9a3abc303803d0895019e49d803b022a010c2e1806700c639f4290856b031a021c1548f32820f00dc054c023012f105c4e54067827615dca08404b8066282a001c003007600dc04b850b0a1a144c03380a904a2012c44a84091ee5025e001803b012e22444108159015203b449d8e7d1d9a09747058043022a3de2076c0370c324c0c01d40a9912220840018037112a404c15f8f76812f000c2e285c10b863fbc12884f109de001c09285dd0d6e11b443488650f72227c01d80370b8615a404b80a91cfa39cc30c93ef1d2654ec3898df71cee5b3c672836701832d1473440a9806e150478c880d03de37d204bc03b12fe019e01d80371eaa39f2001c5c50b82170c287806709e213bc00180c080cf17142e188910f62208442c846508ce17547b8404b807600dc48881c9123500ee02580a9034e05ac04b803b0b8a17042e1850f00ce13c427780c1800e17649ed846680cf025c05481a70096143c0b5803b0b8a170c44887b1104221642318464809702a40d3803700ce012c07685c9037a030404b8e8d0a4a0c0c0838fa88153019c02580ed0b92171c25b80a90b0209520d3c03700ce012c07685c9037a03040b5809700763a040d38f830a4a0b447c541bd8af647641df41a7812e03047408525006e041e308806701da171c0b585c1020e36449a481a6820f03b402580370b8616ac2d6857b13ea08046c740ed81da05ac04b80c1037a3a3c25481ea81db03040de804b00ce00dc07683211d2503b60b58097018206f474784a9020e012c03385c50b8603b46bb8e81019e12dc6c241bd820e012c0338097006e17140fd865d03ee06f47d883031f0e12dc19384c7158a360a0dec03700ce012c32e81f727fa041c04b816b0b82170c25481bd17b22f740678bda83f7012c0338321006d03b604b860502d600ec0768452820f03040df80968097030404b8107009606fe292851d1d1d012e0b58107037e07ec241885f10a6030404b8b3d0096399a0fdc107037e030404b816b0b823e5474281fb037a169c4598859167a3ada083c067006e1d5c11d81071e4508ee0b580670b72069a0fdc0c1012e149474241078eae0c32060c107006e1704060853f037e35ec2e180cf1af106fe04b816b093e12a47ca40c1820e025c0b581bf093e12a47ca8067006e05240b580c103f506fe2e08d7b239217046bd8107012226549924133a2924ff404840cf958a) (q (ReplayFast.packedGroup 6 0xd9427541998e0229620c8c23718f605120c1c981021a0ce20c0c38b021245a2099c1331d0d05c60118c4082bf184c07a415da29a479c9408f5c82b345348f38a0523dd055e0ab891d01f641dc1a5905682af10d47f340e783a2077407340cf8b56033a0a9c01f202d05462f685e501e904ee0b880f482673114328412f8c4e03d204bc6af0302184c9758015025e26dc22c86af012e00449f789d30c5218949c183130e8a3c4a097c6af1a1d01f601e884100f9001e25f8006822f0f440e1410f8bde0cda084c3570a85041e30782ba81eb008c32440ed8c265b8ca14864881830e7448640518336014441e83ca808f011c5c040b389422f0a036d0bd00da03b488380b30d5e0f4a059d0dd01663f44060800d052e443415d8cc281830304880810300d9030686e90bd01ea02cc0608fd081eb443486e810701ea41340368025093e441432e933b0212397485e410981da441c036844d0a16103c553410781ea41340598fd101da441c22686990132437401280fb054a127c7a491052436440a07ac0b3089a42f407a910d020e1a6404c90dd0576163416e86731486440a083d0bd01663f4407a910d053e183416f808101da441c86e82bb02be433c16e80ff01e6045c08782492dda0ce423d910281ff4e4468c40f5a17a02cc7e890dd0183030407691070d5e01b47c6850b2bd2377a036c06d209a442c85e90dd01ea443414c80ff220212a421540ffa17a01b482690dd01ea443476a87fb0f52442c97d80250022128407f910481eb4374036904d221603b488386af01ea4bec01280110942441432e892b092603dc74340f581663f4486e90bd00da413407a910a81ff02cc7e880ed220e464c73a90f3220503d607a84a9220101b677c9101221603b488390dd004a1274882851b1c0e197488184af01fe443480382dd1d2e01b207fc0b31fa2437472186051c7e21a4402845f217903b607691010c2e03fc82680ed2606440207fc0ff01663f4207fd0bd01fe443486e807101da440414b81070c1600340e29105130a12bc258910308820ac45b94107a1ba0a5c07f910d01d20074076910103c21f2488181b7220903fe076910109a618dc07f90dc81db42f4076904d089a43740598fd10182292c7c6849709464414885865d2b06252a076c4a501d902ce0979107170e4404083910d0212543408a90dd209a0094254849f2216441432e80b32676440c00690bd0e1a4492097cb87220203b4252849721ba413488282df00860b7470380a10be201b2084c0ed011e4c6c0848107170e440486e970327224134254849f2216441432e936318e2252c2d58a7882132e1c8808107221a1a6404790dd2e06009482684a50952127c883910b220a02cc881858d2179041e08391072ae6440400f82ad21ba00949c884970176441405bc0b727c1041e074860f0d5e13ac326887705924372080d65f1c3503fe886910702020a940388c0b0576299207ac109220103b601290dc819702e401240c7801e4bea060c297054242f2053c0a701822c12061c38b0722346a060c14f02a62caa053c14f02a22e7204fc603053e0fda04ec3c927d9026e34a80ef1746029a04ac0232a1a0812049d04719ee332c68f831d00dd021e17180ba80db4fe405d406780ce1004ab6406780da019c3758a5880cf019c36386f3080237d48dd406da61a100499a40678d8e100419b80132281000e00187f880b7000c07a40518006082201fc8a7070500ee69e82ba806f49fc8bc834b24650026a3d8304800f0b9c23a4003807e000c0838ec48007000c01f803b00a2388431380370c22001c00485250c9e09fc7c64051800e0024292818b02b100fe01d80070012149401f818b1bf639746ff403b80a200ec456403f800e0024292803f0b861c6417d405180a2001c004852500760254493403b807604bc00140518006019401d804301d20222001c00300a2383c00380090a4a3acc0ac818d1e6e028c0338f8a80a3000c00380090a4a062c0ac8eb28013000c01d80370012545c7b24009807603b449d8009025e382a004c0ed00123ddc3138f4d127500260768eaf1d7600dc07680071e363dbc362818b0b86200c450856b0a1614845cd8f72800f00ec01b80070012545c73e4009800e00ec06380370012225449d819900750026004803b006e07940f38081039604ca004c003040e00da003c003007600dc00386c50012012429c850500b6014404d806d0aaa3d3c0f293e680a300ec02480370a721b142828051003a04ec797802a80db00ec01b85390d8a141402480030b8a028404f94ab013615544d08f1d1f0e3b747bf849d1205016e11993e680a304ec02493e703be073c0ed80c31356060c0734009800e000c4a98e81001200ec0878117022a17142e085c3091e36146c389f10196031427c81571b0615fc0df40098012014402d806d00063a044a980070b8a17040438d8709f2360c0df85c90b8e0b32043c953089a2ae2036c953089a17142e18ab91b09016e7498df71e7a39da028c0031d02133c4a9400980063a04556803a800f000c01d80071d02002455680071d1a000c740803700a23a4c30886270c9e399c13f8a0480a3001c6fb823f1d1a143c0438051032239da028c0370b82170c40f8853100e223c2788251024a39ccb67836706ea0302004c0071d1a143c0018e81006e) (ReplayFast.packedGroup 6 0x88ca86871d088a1fb447a939d1b4d01f63c886d9013a541c34f876900f9027636c876f0ed623848b9407f86fa01ca03ec8cd0e7901ce101829a80cf3f1ca868b5916ba2d3c3c89379095a53a459583e3160a071c59f871d15ce23ac4798837119e015c59b83b1003e2c442478ddd276a2d4202cc4d31429015e0cd94e080ab1e949bc823507620f1c15a81850e920bba029cd0f27d901460128000807b187476340319e5a0882002c08b24560d5419f915e80030004912807b0c32001402580590096439c000922500f600f429a921f025a142c018922322ae181c02980512aa5014e04e804b21ce062c0a94051806203e201ec09d003e001404e80310002489403d86190096439c1eb803d24421484604806712f900f60189223202e012c873818b07ae00148ab86070002489403d861908364b1c8fe897d20de01f42d881bb00e500168ab809d0062488c000922500f6186402590e71e0647840958349007a46a4121809f0146405c1eb8057031631dc7db851308221fec401921f2426203c09187c3258e1b143198c6d25ca278403f906f0bfe0b8c1b3800500aa014c11281bb0caa0b1419183250e3e0142051d1e10146027e04e850b003e015e8ab80312446012c873901707ae25c201ed1e10096439c1a48031244600f414388b910061f0c02b8957202d027604e827f0062488c000922500f6186402590e722ae00f4303812f202e027c0c591fd12fa22e440187c313c201fc03992c7085104be04e80a380024894a9c807a813f455c04e827f0062488c000922500f6186402590e7202e062c03391e11e3e14842899221035e487a033c6c700ce1bd204ec27f0062488c000922500f6186402590e70a1614d490f812d00ae405c0c591570c0e3c7caa991e100b325f4033877480af000491288d500f500c602590e700f655cc80b803100ae47b4000922522ae388c421951910061f747278c79243d015e03d8057014601ecab9901700ae2dcc90980590096439c0c59157036e0a2c03e40578096439c03d9573202e062c8ab81b704fe0aac8d4805700f901ee03d804b1372439c0db8b9280f7012c0c69157241226e403d8b1507463e3203dc04b241226e403d915707ae3e3203dc04b21ce405c0c589b9241200049129157140e2adc8d491e100f647b471194d480f71b1c1218611055602749e040018096439c8ab83610c160004904807b013e04ec80b828b031604ba09dc2e5013d04be4e28ab323c22b9490f409f8002482402590e71dc2455a03dc0012412455c02590e70a4e47b47be804b21ce47b48ab8527000248241b094d505ca405a000c0012ae6488c386804b21ce25148ab4001a2ae182c02590e706c21b5480b818b013e47b44218f750e222c3c4008407000220d403d9344813f012c80b86d503a6012c8739157013e488c15580a38046424204fc18b0a4e027a025caed009603e405191571f1a482207cc27f003e0f5a051c0a326124824287921f0a3a51d491040a38146489428f88972441028e28589d6809703e490f804b0a1e14340979208809703e490f91570096488405191ed031e04ec91286b90c161c440e486e5202e236cab9885b04b6482209dd1570096488405191ed031e03e490f819923c20674904813b242653540f89016833b012c910853f0c22235a0ccc04b1d1648820c7c357067a0d3c91291e123fa184429f841a825f563491040a38096488444b82888097455caca9209033a028c732818f033a455caca92090c1a03e490f901704b62174402812f23fa0d0c8f088f9009646a2097c853111e18440cc91e11f3204bc909419da2ae5654904819d10863e320ced1ed031e184407c921f22ae01140e2833d069e47848fe81390d8e203446e819d06ce4c3450e868d23520a0c2a89212838b03a4aca920901f2487c8ab8593038a14520c7d1572b2a482407c921f244a072c8f683570e22063a0e5d5950511072630583570e2254fc03a40f98c1e008c0e480f9005107260e4853723a1072630780230396072491092090a3a47b48ab80a91efa48920e5c27f27820a0a0e4d1570a6607249128897039647b41ab89b28397008c44b860f261248248ab80a30e460a2c7ae959b05e507263628533173506de8ab8149036e4b9a0e2c3cf1695063614e818d21cd06de8ab814912fa0d248f0819980ce0ff20c6d1ed22ae4f649044001a3c20cfc095814904fe405c0c491570002482430689b92aa500061c582bb000246a40afc62902bd00061c58253056247841b48253067e0e2c095827f0566455c01e8809244a0004a9a8535243e38249b68e4e80030da419f812b02924824a6487fb1006201c09187dd064a177413289b9031a00020c7c0410fe104ee7cc93d704b50346a86809b0eba0f3404087570cde19dc1e9813b03da0e74593916b01a231345d58cd282771c0c593409b813650343ae83cd009e020433b866f0eae16dc2f494a714b206640c782eb012246840db409b87b2072409d875d010219dc33786750ea61d2c3ab85b70ba650b452c820d038a0c1c0cf8d19013602ea0e4c13b0eba19d43a5875709d6241c2f4937b285a06640df81c5a3ea31348f385231b2906fe96c80ba837b2b2c6d3830f1a9506de1bb81fe82771d4c3a5860f027506663a5875d0ea608a434185b703321724a0686750ea61d2c0f6836f097a)))) (q (q (ReplayFast.packedGroup 6 0x25c5c380c901ea16dc33a80e50d1e29140b040f5856a009407686990d521ac42718301088235fc6c08cc70db2097a076c0df056a13aca8492f11e4e4fe459d816081bf543497883ee819303241de40bf8d1e0ef2050c0bf01be00940508023189a35fa050c6170142379c22c40a19df2084430b80251e4e028407a953b238a03f483940df9df2225408180e501be4bc2072c025281a1d644658bc6817f02fc44a810301ca042477c80ec82131d6409440ed804a232c0fa8bc681cb02fc06fc1031cc102fe03f821101e64dac0b040a198160094000861709b254ec22c936b1bce24ac0768439057501ee00f807b01420e2c07482c30226020c086833913350286062801f00f60e2c07482c3008602844c483850ef2267a050c07b0716387c593406b8086028422880e9021a020c08a8113017a0b0c159802b038201ac3f487b5017e05e40bf846080d730bc035894125ed01ae03585ed0bea1cd45048b7080d700ac248888711de051c03540bd8226091c0c1407b80f6114400f80bd022a285205fc2d9252d02f608981150106043407480f3014209fc02182c30056060c0e08125027e02f405f80e51972037a072c06d1baa57bc3ff881b01ca1a7493092791f19039618c831505c6058a06fc06d1baa57bc3fe88c310061f743fd888f129602448e08f3124c248b492e869d2a9a159432040bf81424c0ca8b845b0bca151c2d58492817b09fc8ed815d2a2e18b203dc40d022a03a403d801f1df2013c05e8025017e45ec93040bf8552000ca8980ba817b01ec07480df23e502460488f8c80f7103477c801f04fe02f403d80bf01be479c24b8a4a81bf543414740bf803e3be405e807b0226020c086950d0c6e009434e849709321f8c4cd8127051e54345e88b5924be01b416f80d1029e13041c791aa80f7045413f807b017e470492d850b02ce024205fc2a9000602ec16e9512817b0454a8680bd051e49a205ec113003e020c086950d1df202f412182a923d6496434e8e5d16b22f444cd814f024e01b205ec01f2a1a18dc14782b281231494036404b823a4fc43e04049844e08b45244015805a01140268049002a004c008800f00520ae4a86804b13fa0ef41db80230bc2587413780e503a207746ce822e809700b4025804d00520ae453e80bd0122011402480110046367473a904722b648445148b1b149502f60488045009a012400a80110292008ca868d9d1cea02f42c985ab23aa326c58d8c1b09a61c345658bd31b16047c6d140bd8f42173c347842d04160ef41db91d50bc209bc689404b805a01340148a7d16fe1bc410f853f1cc100b6026804501be00440168049009a011404880bd08460aec6018091008a012460f80bf009604741488a6509b6367461440bf8122013402480bf085a4ac41ab834f1636453c3ac853f061a3c8a05fc04d0122245c022802d002a004c008943d0cba39d463884af097204247f19153017e4562084c91706ae0cf4126834f0ff6238c3d481092036402c30a81f726260bb2084c109240a38fc90741099f1a142c08492290eb207dc1b941099c7e155c90a875903ee329205ec423201a479c8a691f31d6a292c3fd91b1134a1ea4a1e8e7521e647a2051ca110212312c8ad4091825602f40268029017a028c4fe809116120ec4091804d001e29f435787a309c6009426988bb26f21a3c1fd85930b5644dc1d18c2117f2303c43e8c268257013405e80290146011401180bb11820ef2091c04d017a00a49b580dd8046030623480ba817b4e44022804901ba047405e8123271603045324123809a011406fc0bd00f1037605e80450092037433980de81bb011402680bd00f24e2c0248015001e037406fcd19278e02ea06ec0990d621aa433a866d01ba1c5c60a8b11180630b432c8c2a80f3183c03c40a3808a048c0518123008a013400783b70f4a4de4256970726d60fec048802901be1aa42f0827d20860eaa091c12307724e42091c3b3024654343398675008a0134024800f0132416413d938b0bde33cc5328c0316421bbc0ab41239a32003c05d80e3009e096417a40f980524f52072c2e11e26197c0d28f8905020f7205ec04501470aec0b882b0813f0b4c1ed40418212313a01cc09f008200e484c409fa06a462a01bc181006d027600183bc80ff1e8405e85ca80fb543401480d080b3587405d4055980630a45888c2d16f2303cae3822300a9000e02c800280cf134ca868b1901ca2a4202ac79109d1000e03e83b1000603a40518067094e3f1ca86937929d201545d3814d00fe1b64978800c80ff33f469296972e1d01f6001809d01461e4403384a726f253a41f1807d1afe34945e985a30446296a03ec07d2b8e2de46078c1f0446168c04f407d871618e403e4003a6f2334c21780e907f60f8c04e80a30f22019c2538fc7173a32cc111807f0762329c37e93c315ce531447580af00065bdc33e8cc880ff543400f83b900fe300a051c0a31f8e3352051d37901d23f1ca86842f01460ec400f8c2d00ff01fc4c640a3894e3f1c5ea8fc7014633fa02ac42f046a2c245d684430322038c02a40a387f63f1c69380671f8e0c746d587bf10621a3c3f68593086d027604e8fc72a1a36a204ec1a3094e02741f19378813b53a404e8066813f1c743f78444813b027c04e950d1af9027ea868bd0813b54342d18d23029a) (ReplayFast.packedGroup 6 0x46c11a80ba80932c5c02484e5009215e473a939100d201848f34069a72239d41d6806181761bdca0040498af2012450c405f97a229441878bba8093017c58b857901ee012434784bb096e12e41d680bb037e02dc97b8a1f29720b6c8ff868f1a3203dc05d916b0cba06f403081f70f3a0d1c48f93c280c31a3c68c827f29ce00740c381bd012209ac07a8bb080bf2c5c2bc84b70d321abc02f907d24ae479c93091711baa0a642b78ed480bf1abc34c84b700af015c254905720ce41fc2c6908680af47c48bc92670b1a49f2024ca19097612e4930868f00921854931870d037a479a024c68f0cba19e43ce85cf2636023c105849302d206c44c780bb23cd00be2bc8b1720fa4094017805f00921aa48f380fb00ae458c164405f8af2197493695fa80af409493084af096e495c20c82a523cd0126812926109d6012443488051d7645c2024c4af096e38fc92b4031800e0aea014c2cb0e650066265804119a500560cd839f044e0fc40ba831d117a109c3b087630482015a005ca172c39001e00580190052001c4fe950d0092241483883b6801700642208029000e5434005803105ba0b6c00a85e129ce40243828233093500c600c84410052001c4fe950d00160edc2f080fd00ca285c17f94dd1caa0ffc08740198052008c6ce4015802a00a4005801904da178200cc019000e5034014950d003a002c01182a900be0184032816f018e00541d882b90cda065c38183a50c6a02343688c7d05c2039c0ec854a802b001c8ba8028800f001c00a8029004654346ce8031037208e40704031801600a415c8007002a008ca86845d0cea0074a688ed702ca04dc2b0803105b6102c2f089b12149001e003804980fe00a2003c06900521aa435880490cda19d415c950d003a002c0118007060201cc6ce83b10e0639540498ef925f60224008826f1c29024eb53854d0a9216ac09240898052002c5c385e080e701a401486a90d62012433686750572543400e800b06020edc9bc82390d1e0fec2d580730bc22e1c50b85490cb60f12039c5ab0366293c1d54069805219b415c800b000e01a40dc83b680d3543400e870304ce1f4a003c0290d521ac4a86801d0016008c0ad87eb00d20654a3c826b02de084c99a8219000e0912034c0290d521ac403483b729d2084a034c0290016008c6ce86b10d52012433682b92a1a00743818fa3048a03f401380691df2055a034c2b90052543400e866d0d521ac47d1815b0cea012400583010046367412280fd0e06009c17487eb08e20ec42a683bb2d6602242b08030809301a402480290cea0c34053843a809300a46bb80690d62134c33a838b00e601246cb8bcb1a86411c0e64049805219d43e28d772a1a002c1c58cd3198233a45458ba10f2e01242d180b9288a1ceca629645032a32da039c00b076200a433a8069061a1aa4358937907f6084c04940698052002c011950d00d202743d1946503e61a24039409d8052543403480231b3a11a405d807381b20002034c029285a002c03487a103e62792034c1270de101560c984d880530ae402a828f034200a49b58161015201a2014c029012e01a60058055051e00a40d0942d170e4de417082b502c20be4a844055801600a45c38055012e01a41e3875901bd01a60148b870016025c975800f132203b202ac02926d6302c084816080170274034800b024e0154280400b801601560348029020602fa005c00b00d205f2005c0f1077a1e941dc80690ca20274047801d05720a3c014936b00e64bec4958fe51e4e5c24275877f06fa4e9c1bc800f00260f0426882150b22142400581f900aa2672005c651011e4d54064904100163f12078c13100d30ef4034868e81c3273c0a28daf01e101a61dc807f09c6027400e83bd047251fc15c87a10cda1aa40a9867518d2100c1fd808f03721a64675830100d2091408280e104be411c2d581b3226d038611c947f08060fec04781b901c229b46e58a59139e464413c410587f633ac1d18a6c81831aa400040598d62000201ac401120100c66ce87a12a1a00d402c8bf11c0e03043548031060202ec90190d70dba315a060cd9d0f4225dc06082f1020900d6a868699004a403c90091f7006a4e848d188550882230c8fc8293060901666ce866d2a1a0b844b78af9057a453c74480bb059601644d440318d16543496f83012822404401841578eee0ba489f81c282a73e8c1dc414f98da4b9411e8273261903deb5e860f01d2272c3ce8e8701ee18941e983130b9e172c10e820f043502362fa832b05ad0116022808d07c2273a0a4ca1729ce0f844b941479e2a291a073c0e7139d04ee312816a825f2e1c1f7406f81361d7a020cc4f00825692006c34d001a0d5c03740ad922602b2096c12b281a04b42ce8c2c825b308c6168597019d04ae5bc859f18462de42cc80ce8253147c28892be80af0fac02b41278cea05f205ac979016900d601a8172817b02f400f409f8e62027a010c0210651009e01382fc824b06c41bd4123836a08c208fc3e3140503f624384c481030204160406f86820d6485d400d801a01bc19f834c81eb06ac26e4055880610141fd8055183d033e53680cf184d03964e78015054d032621e8c0280071e9400195708143185c22e80a1012e2e1c01280c927220aec2118a8f195d032630b92eb001e117422c80a12606)) (q (ReplayFast.packedGroup 6 0x942758055252100d61878cd12da6107c0de8163059603bc68c830f07425a2c4248847105e236400394bd19f601946d489690e5210043bd80350be601ba032c3a10db217ec6d0802906360bac69c8d9a80c3017c00a803c808b21dc9fc8253057a53d44d14015802a01740228175271233ba02ecd15061e348a00aca93155e005454f402f80ba0abc017405d80ae017407b82b280bb014402b940d00be4dd405d8267164e01b40a6803c805f001c01280511a360aec15980632e06573404d802e80af014405d868b004619d4003916b004a2c9c02b80430f4211a46ce830122c65c0c02e890515d22c9c2058ba7017241ea02ec007208e50b409a40578176065435880dc80a3001c9c84045829a0fac02d404395262b2c5438a9f0fa22b3201ecb4716b20c3c51c4033805600cc038811d005600cc038944d01d20e3c015803d23060004066803300e20f5c01594b101760c2c021403d806600ac01e803300e200aca26803300565434079804500a2194494c8baf251e00041c7804f01de02ea028c03300e203a40184045808a01441c780cd061602ea028c02b00660334022807129620e3c021c0bb193e3d9c77a40338056010c0198b87009600ac0218ef90065010e02b805100ba031405e80cd169a010c015804f05be01ec040838f12ce460a02ec00705ca03a402e802b13e501760158001089a543449181e31652204c02780d11fca017430a92ed06ae28fa02ec0b5000602ea028c02b00a1015e0158ff10c1a03cc003944d204e210c42b902d000210844f387ff1036021c188404d800e04ca025c02b0239011601580008083102c4b6808a807300945a7900f03124792015c0450006134ca86802b00724714025402b8006346c00180450176010497d800f15da50b404b8007008a08dc015950d14e23c9c15d8279155232ba020c04d0006011405d800700822692026c003008a02ec003804109ca543473a865d098e004497d802f267616ac2bd80d72a1a364c5a98d831a8608ac57d404b817654345a78c1f18fe34fc6be867f074d0116020823700562c02020c00300720ef401c800309ca134c0668041008a2efca868c29182a2de4610867d073a2c92022cef9007200ac03c40419df200e40158079004a00e45df812d2a1a30a406680af000630545bc8b110f320cb46014039800e00ac07482ba803300cc01c805d0032001c44a815f0995006600c80072b2a0aec61540198082225c58a8045055a2254961919924ee0064960860706a206d40f2940d018642bc49580b32571010658a86d52ae6010402b919680832c54ab982430096010436a880b00320134094404b8daa30ac2ee86b90096251c1ab880b24e1010658a86d51856090c020804ba2ee55cc00c8139265e0d44a0680c312560b6c02581488083180c58a86d504960184020880b02720194a4f932f2105019630188010ffa232446186e11c66190439b92650d3224ac0a140618c0654fc6f5405d807200cc44a9595000e0172026c04d02d9017626582b31855015e9619275099627fa01ec297000100e613f801f000e210a019c039034e01fc9548039000200cc171803d2132001c92d80ef05460b6c942918b050a10841a789e710021ffc41f881b0622015c39b80cb07f1015e165834f0842325c07c8cbc807b00cc46380388067001c01980390566567411e803d000e00cc159918b00ae001c8c5925b00ea0004942834f14c5015e003925b007201d40008a6306ae0d5495591210eb21acc968403d807a0fec686403d800e00e4159959d047a4c7c220826f057601948c5925b00ea007494282ff0c560d3c98d808d09ba01ca019d2a900720004a258c6d2066470c003925b23160a14019805c807300f401c80bb000100f601e800724b500f61c59390807300f413f803923160b8c94f8075000e496c03084c90086285c02b82ad1ae6470c16c8257250a201c3fd89e680c3496c13f918b20660aec0198e4b00c100f68c58001000e496c14a803924b6000416f82dd250a10c477e4039800e00e48c5800124b60a5484c8075007a40cc07d8a64807b007c01cd18b0002496c14a803921324a7c04192a90e2600f2041c001052a0b8c03a8057049a1fec3ff88071036095c8e182ad04ce40cc07d8d710621015e3058056807b4a7c01e92a880eb0004001807501d2001c92d82b3288e02ea03dc0cd00f501f6a58935f072901d60008b33004a03348c5801f20660a5c09592a700060b7c03e8ef5250901ce2128cd280c301d402bc0a925550126796814716b500ae0748057022a007c02780070586021497d808302320444a868061004a4e4468d80bb009201cc97b82e1297a026c01587811fca06b420585af015901cea868115003e001c04292fb00c20094024809b1e4e020c714406180e6015c0748007189a334c9c88061166901ce02b80e9003e001c097827f23ea479c291828c80c3015c074801f000e313466982c3010602140888119056618b4051837f04e100ae015813f06c6369202bd50d25e204543ac81a0805f00bc030801d009215e432e8b1712be041c02b84eb0cf24e4425c84bb0f3a02ec97b80b704d603d4055405780920754017c061009215e432e8b1712be01cc01780ff0d32026490d805680e71abc8038e971a310186030895e80d3033c8c240618af219749368049278e) (q (ReplayFast.packedGroup 6 0x144004866f0c2a001c00187570e9e173c1068e1b164e082c3ac940d00160042004c00125e1000e0048013066a17bcb678001000e4e440b5800305660e8c61580171899000e0048013066a17bc00396cf02d64e442f383310002000c01d8fa104ee51c40134003800e4e44031800f000618b2009c0130282006c004800102e2005400e827b04ea3d9c7934015802a00c2009c01325f6001c00a8009268a007c00580d302b1007e0288009000e0ac41cc40098042008c01282390466007c00480278002001c15d80e5004d00263638b7f08e617b4004402580a2009430a86c716fe29c43794025804a001c00f8021057600040038027802e18b2012c00700460dfc0008139004a219c7938fe501ca0dac0168998804b001c00f80210575007e0118063000e008400f800f272209bc012862d0d8e00245bf4025800e000a011c00718e600845fb82b7155229b2010c001000e05ac09d81510c520e1c106887f07a6522a00ec3310666006c73d4003800600ba00cc0030291005e0018d18802b000c50b400993a60074001c007002a00243198003046e00ac55240098012005c9c88015048608dc019800300565434a5393ff0ef21dec47782bb28a60334062807d02423fec4d5810b007e00849f6896d081601040a3843300722cbc26a8b30802f005411b800300560ea41d7823700ce00ca00ac015046e00cc06a8066802b000c0694011823e4792007c00329cd00260258003800e2e1c00580330012007c13f800f0006346a007d1e7235a005a004c01f018a002400580e9000e0b0c058862c8013001c004801f018a02f4a8b8b4d021a044c0668033001603a403d82c3229a45448a5899b016204fc85c806b067e455424b8cc68013001c70f8d1b0056007c13f800b11aa001c00780da800b002c6264001806a0014005805901820004357800703aa108c005867518560c04626400580221abc5c380050d32001c8ee827f001600548f391f3229a47a40048bea802b001c9c88d1a8023002c0004005800e001404a80231b3a1102007c00b2361001600f807f0d621aa43368673000e053c33a80152a1a007404c8ef925f62bb4a16800505c2003c008801302b620541ef862f07aa0e6c78981e9297603aa00ac07f0046005400c8007047a0aca00cc01f0d621aa4a86801d000e19d4339866d05b6290c04c92eb15da00140078013022e0f7a00ac0270046009400c930d0029009e00f86b10d52543400e80070cea19cc336855d029e0c1c6398099285a2bb4002802707a207a2012c0070129006601185550c66001c33980150cda040200ac00705660b6c51740058032001c00280250d5e2e1c21181d50029009603f801980320094ab9804c804b001c0028bbf008e0aec00a40198056001c0028e1f003250b45c38ca10b72513404f815112da012200cc02b1189001601280050046001c5c380190846300a012c0050c2e001c5c381fd1806006600380a9057500160038aed001a0064014810900090066011844d000e00d401e80250032194a012c03d07c6001c5c380a108460aec0968025001a225c01b40258d621aa4012403d800e4b3444a8029000900d6269807e80530cec036835b068a4572012c1ab000e4e1c0d48004802b0034601400b8016013c0058015071e02ec01584c3281d00560058015017600ac07182df18c10056001800b80a200540058057077900560058057005e00f41d18a65182a08b405d933d057a0b2c01a89a907d2303c00a816f0432030c47d8845106e590c18d8381181a0094014403d8046002a01ac675001500be00580570f42023c00e839d004619d46ce8015088200bc2e78593006a299460a918500d208b49a4871b1dea3cd201ac023177d00be01186730cda08340cf842314d900560058057002a30b2014c00b00ae283200acd4d06122b32005c00b00a200bc67781bd005202ec01e93750ace29e401a8051005e00f49ba8b2701765034030801500bd00d63ca8d4d203e1f4468a82cb01de15946a2817b1a8e0bac0918077177500be028800b01763464133802f006a00f40de856516aa3512017c05101763464133800b155e017c0218d15007a03dc4b3814b1a36016c0bb8d4525c20394020802f2c39010e02880bb1a320b2c00394bc806b0b2c9ca89c88053002c0288d48804b0c741c683e5183a54aa005c41f1a32058c005802504ce00a4165803505ea0bdc1f1821528d900a620f800b02c634640128267061e06f401e856516aa366a012c00b061e08b420f9375037a0e8468c827f02c60b8c67d802500ba0f9418e87d12dce36a44248845281a001c417883700be5474b568fdf008a58b415e80ef245d0096005830f083e4dd40de83a102c600d403083f31b51002e20f9375037a0e84b69816300aa010c0308acd07e6002c03b802900be2b1c052968a8017001c20f81bd00aa4dd40b18d190742010c0308acd001653fc1ff805f0bd60092005c05300165b3a030c0071ece1004394820b042a0554a39938500dd010e20f81bd00aa4dd41d08043281a018202ac41f1a32058c00380f722d5011618d830f072e33ecb69841f037a058c00e9375268a0fc4b458035109201741998331105e066cb5685ef0bea179c00d813d008a366c23b855e806b107c02a803500bd01561878163297236241ff89c926220b5439884951b42) (ReplayFast.packedGroup 1 0x6000407b40038012000c003800b000a4b3400c800c800b0024003800519a5002e00480070576108c0028c2a8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35713 : (runProg 6 (evenMask 217) (s35713,get4 s35713 0) p35713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6776,(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R (R Z4578 u36 36) u100 100),(R Z7519 u88 88),(R u15 Z734 15)⟩,⟨(R u86 Z1535 86),(R Z5224 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2541,Z5978,Z2541,Z2541⟩⟩,⟨⟨(R Z167 u36 36),Z3686,Z6974,(R Z167 u36 36)⟩,⟨Z971,(R Z4813 u90 90),Z7688,Z971⟩,⟨Z1874,(R (R Z5466 u36 36) u100 100),Z1874,Z1874⟩,⟨(R u63 Z2821 63),Z6135,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z372,Z3885,Z7108,Z372⟩,⟨Z1189,(R Z4906 u76 76),Z1189,Z1189⟩,⟨Z2121,(R Z5618 u102 102),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z6371 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4210,(R Z7240 u82 82),(R u79 Z555 79)⟩,⟨Z1388,(R Z5088 u90 90),Z1388,Z1388⟩,⟨Z2329,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z6575,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,Z6817,(R u65 Z28 65)⟩,⟨Z758,(R Z4688 u124 124),(R Z7548 u88 88),Z758⟩,⟨Z1617,(R (R Z5269 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u49 Z2610 49),Z6019,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3730,Z7009,(R u65 Z227 65)⟩,⟨Z987,(R Z4840 u102 102),Z7741,Z987⟩,⟨Z1933,(R Z5508 u124 124),Z1933,Z1933⟩,⟨(R Z2881 u54 54),(R Z6182 u82 82),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4012 u36 36) u100 100),Z7130,(R Z404 u88 88)⟩,⟨Z1248,(R Z4963 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2149 44),(R (R Z5667 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3140 63),Z6423,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4360,(R Z7308 u88 88),(R u79 Z645 79)⟩,⟨Z1407,(R Z5108 u90 90),Z1407,Z1407⟩,⟨Z2367,(R (R Z5780 u36 36) u100 100),Z2367,Z2367⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6643,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,Z6871,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4748 u76 76),Z7604,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5295,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6055,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z272 u22 22),Z3793,(R Z7043 u82 82),(R Z272 u22 22)⟩,⟨Z1038,(R (R Z4860 u36 36) u100 100),Z7829,Z1038⟩,⟨Z2013,(R Z5535 u90 90),Z2013,Z2013⟩,⟨(R u113 Z2940 113),(R Z6219 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4076 u76 76),(R Z7185 u82 82),(R u65 Z449 65)⟩,⟨Z1292,(R (R Z4993 u76 76) u102 102),Z1292,Z1292⟩,⟨Z2182,(R (R Z5709 u36 36) u100 100),Z2182,Z2182⟩,⟨(R Z3201 u54 54),Z6482,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z691,(R Z4420 u90 90),Z7352,Z691⟩,⟨Z1452,Z5145,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5808 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3355,Z6719,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z6916 u82 82),(R u65 Z116 65)⟩,⟨Z939,(R Z4770 u90 90),Z7649,Z939⟩,⟨(R Z1763 u102 102),(R Z5441 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2738 113),Z6098,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3859,(R Z7085 u88 88),(R u79 Z331 79)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4881 u124 124),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5560 u90 90),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2986,Z6323,Z2986,Z2986⟩⟩,⟨⟨Z492,(R Z4120 u76 76),(R Z7217 u82 82),Z492⟩,⟨Z1308,(R (R Z5022 u76 76) u102 102),Z1308,Z1308⟩,⟨(R u44 Z2245 44),Z5735,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3232 63),Z6531,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,Z4522,(R Z7494 u88 88),Z712⟩,⟨Z1499,(R (R Z5163 u102 102) u124 124),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z5860 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z6749 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z6792,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R (R Z4588 u36 36) u100 100),(R Z7524 u88 88),(R u15 Z741 15)⟩,⟨(R u86 Z1546 86),(R Z5228 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2549 49),Z5990,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3691,Z6981,(R (R Z189 u76 76) u100 100)⟩,⟨Z975,(R (R Z4817 u90 90) u102 102),Z7694,Z975⟩,⟨Z1897,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6143,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z378,Z3978,Z7112,Z378⟩,⟨Z1199,(R Z4915 u76 76),Z1199,Z1199⟩,⟨Z2135,(R (R Z5623 u102 102) u124 124),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6387 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R Z4218 u102 102),(R Z7249 u82 82),Z579⟩,⟨Z1393,(R (R Z5092 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2342 u111 111),(R (R Z5765 u36 36) u100 100),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3261 127),Z6590,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z6826,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4732 u124 124),(R Z7565 u88 88),(R u15 Z763 15)⟩,⟨Z1630,(R (R Z5274 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u113 Z2624 113),Z6030,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,Z7015,(R u65 Z238 65)⟩,⟨Z1004,Z4846,Z7751,Z1004⟩,⟨Z1942,(R (R Z5512 u90 90) u102 102),Z1942,Z1942⟩,⟨(R u118 Z2888 118),(R Z6190 u82 82),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u1 Z411 1),Z4022,Z7144,(R u1 Z411 1)⟩,⟨Z1273,(R (R Z4968 u76 76) u90 90),Z1273,Z1273⟩,⟨Z2153,(R Z5674 u102 102),Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z6439,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4370 u90 90),(R Z7313 u88 88),(R u79 Z656 79)⟩,⟨Z1412,(R Z5118 u102 102),Z1412,Z1412⟩,⟨(R Z2371 u48 48),(R (R Z5787 u36 36) u100 100),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3318,Z6663,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z6884 u82 82),(R u65 Z66 65)⟩,⟨(R Z885 u22 22),(R Z4754 u90 90),Z7629,(R Z885 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5312 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6063,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z284,Z3823,(R Z7052 u82 82),Z284⟩,⟨Z1049,(R (R Z4865 u36 36) u100 100),Z1049,Z1049⟩,⟨(R Z2024 u111 111),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2952 113),(R Z6231 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,(R (R Z4085 u76 76) u102 102),(R Z7201 u82 82),Z459⟩,⟨Z1296,(R (R Z5003 u76 76) u102 102),Z1296,Z1296⟩,⟨(R Z2186 u108 108),(R (R Z5714 u36 36) u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3210,Z6494,Z3210,Z3210⟩⟩,⟨⟨Z695,(R Z4462 u124 124),(R Z7410 u88 88),Z695⟩,⟨Z1470,(R (R Z5149 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u112 Z2495 112),(R (R Z5816 u102 102) u124 124),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3375,Z6732,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z6948 u88 88),(R u65 Z127 65)⟩,⟨Z949,Z4778,Z7660,Z949⟩,⟨(R Z1788 u36 36),Z5449,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6107,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R Z7091 u88 88),(R u79 Z341 79)⟩,⟨Z1153,(R Z4887 u124 124),Z1153,Z1153⟩,⟨(R u112 Z2076 112),(R Z5571 u90 90),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,Z6346,Z2997,Z2997⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4146,(R Z7223 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1343,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1343,Z1343⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z5744,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u63 Z3237 63),Z6539,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z716,(R Z4548 u124 124),(R Z7503 u88 88),Z716⟩,⟨Z1504,Z5167,Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z5887 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,(R Z6753 u82 82),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z6796 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4596 u102 102),(R Z7530 u88 88),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5250,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z5998,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3699,Z6986,(R (R Z193 u76 76) u100 100)⟩,⟨Z979,(R Z4825 u90 90),Z7705,Z979⟩,⟨(R Z1920 u102 102),(R (R Z5479 u102 102) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6158,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z386,(R Z3994 u90 90),Z7118,Z386⟩,⟨(R Z1203 u22 22),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2139 44),(R Z5650 u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3087 44),(R Z6399 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z585 44),Z4326,(R Z7264 u82 82),(R u44 Z585 44)⟩,⟨Z1398,Z5099,Z1398,Z1398⟩,⟨(R Z2347 u111 111),(R (R Z5769 u36 36) u100 100),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3266 63),Z6603,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z6838,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R (R Z4737 u76 76) u90 90),Z7571,(R u79 Z787 79)⟩,⟨(R Z1653 u88 88),(R Z5280 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2635 113),Z6039,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z249,Z3745,Z7026,Z249⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4850 u102 102),Z7765,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1978,(R Z5521 u90 90),Z1978,Z1978⟩,⟨(R u118 Z2899 118),(R Z6198 u82 82),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4044 u124 124),Z7162,(R u1 Z424 1)⟩,⟨(R Z1282 u90 90),(R (R Z4976 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,Z5681,Z2168,Z2168⟩,⟨(R u127 Z3165 127),Z6454,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4382 u36 36) u90 90) u100 100),Z7332,(R u79 Z660 79)⟩,⟨Z1425,(R (R Z5128 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2380,(R (R Z5794 u102 102) u124 124),Z2380,Z2380⟩,⟨Z3324,Z6691,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z6900,Z88⟩,⟨(R Z889 u22 22),(R (R Z4758 u36 36) u100 100),Z7636,(R Z889 u22 22)⟩,⟨(R Z1734 u36 36),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6071,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z300,Z3830,Z7057,Z300⟩,⟨(R u86 Z1057 86),(R Z4870 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2029 u111 111),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2958 113),Z6291,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,(R Z4090 u76 76),(R (R Z7205 u82 82) u88 88),Z475⟩,⟨Z1300,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1300,Z1300⟩,⟨(R u44 Z2191 44),(R Z5719 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3215,Z6503,Z3215,Z3215⟩⟩,⟨⟨Z703,(R (R Z4476 u36 36) u100 100),Z7434,Z703⟩,⟨Z1480,(R (R Z5154 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5823,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3395,Z6736,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R Z6955 u88 88),Z141⟩,⟨Z960,Z4802,Z7667,Z960⟩,⟨Z1811,(R Z5455 u102 102),Z1811,Z1811⟩,⟨(R u118 Z2790 118),Z6118,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z349,Z3876,Z7096,Z349⟩,⟨Z1171,(R Z4892 u124 124),Z1171,Z1171⟩,⟨Z2105,(R Z5599 u102 102),Z2105,Z2105⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6354 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z512,Z4164,(R Z7228 u82 82),Z512⟩,⟨Z1364,(R Z5039 u76 76),Z1364,Z1364⟩,⟨Z2295,Z5751,Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z6554,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z720,(R (R Z4558 u36 36) u100 100),(R Z7508 u88 88),Z720⟩,⟨Z1512,(R Z5190 u124 124),Z1512,Z1512⟩,⟨(R u113 Z2532 113),Z5955,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R Z6757 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z6803 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4626,(R Z7542 u88 88),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5261,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6007,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,Z6994,(R u1 Z213 1)⟩,⟨Z983,Z4833,Z7715,Z983⟩,⟨Z1926,Z5496,Z1926,Z1926⟩,⟨Z2859,(R Z6174 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z397,Z4002,Z7122,Z397⟩,⟨(R Z1208 u22 22),(R Z4954 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2145,Z5660,Z2145,Z2145⟩,⟨(R u63 Z3126 63),Z6411,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4336 u102 102),(R Z7277 u82 82),(R u15 Z620 15)⟩,⟨Z1402,(R Z5103 u90 90),Z1402,Z1402⟩,⟨Z2357,(R (R Z5774 u36 36) u100 100),Z2357,Z2357⟩,⟨(R u63 Z3273 63),Z6626,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z6860,(R u1 Z41 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7581,(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1657 u88 88),Z5285,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2665,(R Z6047 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z262,Z3763,(R (R Z7039 u82 82) u88 88),Z262⟩,⟨(R Z1021 u88 88),Z4856,Z7802,(R Z1021 u88 88)⟩,⟨Z2006,(R Z5529 u90 90),Z2006,Z2006⟩,⟨(R u49 Z2920 49),(R Z6207 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u76 76),(R Z7175 u82 82),(R u65 Z440 65)⟩,⟨Z1287,(R (R Z4982 u76 76) u102 102),Z1287,Z1287⟩,⟨Z2172,(R Z5700 u124 124),Z2172,Z2172⟩,⟨Z3196,Z6463,Z3196,Z3196⟩⟩,⟨⟨Z682,(R (R Z4388 u90 90) u102 102),Z7343,Z682⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5137,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u112 Z2387 112),(R Z5801 u102 102),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z6707,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R Z6906 u82 82),(R u1 Z92 1)⟩,⟨Z934,Z4765,Z7644,Z934⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5430 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6086,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,Z7081,(R u15 Z317 15)⟩,⟨(R u86 Z1110 86),(R Z4875 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2040,(R (R Z5552 u90 90) u102 102),Z2040,Z2040⟩,⟨Z2978,Z6311,Z2978,Z2978⟩⟩,⟨⟨Z482,(R Z4112 u76 76),(R (R Z7212 u82 82) u88 88),Z482⟩,⟨Z1304,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1304,Z1304⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5724 u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u118 Z3221 118),Z6518,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z707,(R (R Z4513 u36 36) u100 100),Z7487,Z707⟩,⟨Z1494,(R Z5158 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R Z5830 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,Z6741,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z162,Z3675,Z6970,Z162⟩,⟨Z966,Z4807,Z7675,Z966⟩,⟨(R Z1815 u100 100),Z5461,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6126,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z363,Z3880,Z7101,Z363⟩,⟨(R Z1179 u88 88),Z4897,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,(R (R Z5611 u36 36) u100 100),Z2110,Z2110⟩,⟨Z3018,(R Z6362 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z529 15),Z4194,(R Z7234 u82 82),(R u15 Z529 15)⟩,⟨Z1371,(R (R Z5063 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2319,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3249 127),Z6566,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4566 u36 36) u100 100),(R Z7513 u88 88),(R u15 Z726 15)⟩,⟨(R Z1526 u22 22),(R (R Z5212 u36 36) u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2536 113),(R Z5962 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z6765 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6778,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4582 u36 36) u100 100) u124 124),(R Z7521 u88 88),(R u15 Z735 15)⟩,⟨(R u86 Z1540 86),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2543 49),Z5979,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z173,Z3688,Z6975,Z173⟩,⟨Z972,(R Z4814 u90 90),Z7689,Z972⟩,⟨Z1893,(R (R Z5467 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6138,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z374,Z3886,Z7109,Z374⟩,⟨Z1190,(R Z4910 u76 76),Z1190,Z1190⟩,⟨Z2130,(R Z5619 u102 102),Z2130,Z2130⟩,⟨(R u127 Z3057 127),(R Z6373 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4212,(R Z7241 u82 82),(R u79 Z556 79)⟩,⟨Z1389,Z5089,Z1389,Z1389⟩,⟨Z2330,(R (R Z5761 u36 36) u100 100),Z2330,Z2330⟩,⟨(R u127 Z3256 127),Z6579,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3560,Z6818,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4708,(R Z7549 u88 88),(R u15 Z759 15)⟩,⟨Z1627,(R (R Z5270 u36 36) u100 100),Z1627,Z1627⟩,⟨(R u113 Z2621 113),Z6025,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3732,Z7010,(R u65 Z232 65)⟩,⟨Z988,Z4842,Z7744,Z988⟩,⟨Z1935,(R Z5509 u90 90),Z1935,Z1935⟩,⟨(R Z2883 u54 54),(R Z6183 u82 82),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4014 u102 102),Z7131,(R Z405 u88 88)⟩,⟨Z1256,(R (R Z4964 u76 76) u124 124),Z1256,Z1256⟩,⟨(R u44 Z2150 44),(R (R Z5669 u36 36) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3151 127),Z6426,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4362 u124 124),(R Z7309 u88 88),(R u79 Z646 79)⟩,⟨Z1408,(R Z5112 u90 90),Z1408,Z1408⟩,⟨Z2368,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2368,Z2368⟩,⟨(R u127 Z3299 127),Z6651,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z6873,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4749 u76 76) u124 124),Z7611,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5296 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6058,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z275,Z3794,(R Z7044 u82 82),Z275⟩,⟨(R Z1044 u22 22),(R (R Z4861 u36 36) u100 100),Z7831,(R Z1044 u22 22)⟩,⟨Z2015,(R Z5539 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6222 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4080 u76 76),(R Z7187 u82 82),(R u65 Z450 65)⟩,⟨Z1293,(R Z4999 u76 76),Z1293,Z1293⟩,⟨(R Z2183 u108 108),(R (R Z5710 u36 36) u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3202 u54 54),Z6483,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z692,Z4428,Z7355,Z692⟩,⟨Z1464,(R Z5146 u124 124),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z6720,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z6920,(R u65 Z117 65)⟩,⟨Z940,Z4773,Z7651,Z940⟩,⟨Z1785,Z5442,Z1785,Z1785⟩,⟨(R u113 Z2739 113),Z6099,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R Z7086 u88 88),(R u79 Z334 79)⟩,⟨Z1129,Z4883,Z1129,Z1129⟩,⟨(R u112 Z2064 112),(R Z5561 u90 90),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2987,Z6326,Z2987,Z2987⟩⟩,⟨⟨Z503,Z4122,(R Z7218 u82 82),Z503⟩,⟨Z1309,(R (R Z5023 u76 76) u102 102),Z1309,Z1309⟩,⟨(R u44 Z2246 44),(R Z5736 u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3233 63),Z6534,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z713,Z4542,(R Z7500 u88 88),Z713⟩,⟨Z1500,(R Z5164 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z5861,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R (R Z6750 u82 82) u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z6793 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z742 79),(R Z4590 u102 102),(R Z7525 u88 88),(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),(R Z5232 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),Z5991,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3694,Z6982,(R Z190 u100 100)⟩,⟨Z976,(R Z4819 u90 90),Z7696,Z976⟩,⟨Z1911,(R (R Z5472 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6146,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z379,Z3982,Z7114,Z379⟩,⟨Z1200,(R Z4918 u76 76),Z1200,Z1200⟩,⟨Z2136,(R Z5624 u102 102),Z2136,Z2136⟩,⟨(R Z3068 u124 124),(R Z6390 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u44 Z580 44),Z4242,(R Z7250 u82 82),(R u44 Z580 44)⟩,⟨Z1394,(R Z5093 u102 102),Z1394,Z1394⟩,⟨(R Z2343 u111 111),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6591,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z6828,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4733 u76 76),Z7567,(R u15 Z764 15)⟩,⟨Z1631,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1631,Z1631⟩,⟨(R u113 Z2632 113),Z6031,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7018,(R u65 Z239 65)⟩,⟨Z1005,(R Z4847 u124 124),Z7753,Z1005⟩,⟨(R Z1945 u54 54),(R Z5514 u90 90),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2891,(R Z6191 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z414 1),Z4024,Z7151,(R u1 Z414 1)⟩,⟨Z1274,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1274,Z1274⟩,⟨Z2154,(R Z5677 u102 102),Z2154,Z2154⟩,⟨(R u127 Z3162 127),Z6446,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4374 u90 90),(R Z7317 u88 88),(R u79 Z657 79)⟩,⟨Z1413,Z5124,Z1413,Z1413⟩,⟨(R u112 Z2375 112),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,Z6670,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R Z6887 u88 88),(R u65 Z68 65)⟩,⟨(R Z886 u22 22),Z4755,Z7631,(R Z886 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u124 124),Z6066,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u86 Z285 86),Z3826,(R Z7054 u88 88),(R u86 Z285 86)⟩,⟨(R u86 Z1051 86),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2025 u111 111),(R (R (R Z5544 u36 36) u90 90) u100 100),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2953 113),Z6246,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z465,(R (R Z4086 u76 76) u102 102),(R (R Z7202 u82 82) u88 88),Z465⟩,⟨Z1297,(R Z5009 u76 76),Z1297,Z1297⟩,⟨Z2187,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2187,Z2187⟩,⟨(R u118 Z3211 118),Z6495,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z696,(R Z4464 u124 124),Z7412,Z696⟩,⟨Z1471,(R (R Z5150 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z5817,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3378,Z6733,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R Z6949 u88 88),(R u65 Z128 65)⟩,⟨Z950,Z4781,Z7663,Z950⟩,⟨(R Z1789 u36 36),(R Z5452 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 Z2781 118),Z6110,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R Z7092 u88 88),(R u79 Z343 79)⟩,⟨Z1154,Z4888,Z1154,Z1154⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5585 u90 90),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3008,Z6347,Z3008,Z3008⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4150 u36 36) u100 100),(R Z7224 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1357,(R (R Z5028 u76 76) u102 102),Z1357,Z1357⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z5745 u124 124),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u63 Z3238 63),Z6543,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,Z4550,(R Z7504 u88 88),Z717⟩,⟨Z1506,(R Z5176 u124 124),Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z5943,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,(R Z6754 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z6797 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4604 u102 102),(R Z7532 u88 88),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5256 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z5999,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3701,Z6989,Z194⟩,⟨Z980,(R (R Z4828 u36 36) u100 100),Z7706,Z980⟩,⟨(R Z1922 u102 102),Z5483,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z390,(R Z3996 u90 90),Z7119,Z390⟩,⟨(R Z1204 u22 22),(R (R Z4928 u76 76) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2140 44),Z5651,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),Z6402,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z586,Z4328,(R Z7265 u82 82),Z586⟩,⟨Z1399,(R Z5100 u124 124),Z1399,Z1399⟩,⟨Z2348,(R (R Z5771 u36 36) u100 100),Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z6614,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z6841,(R u1 Z38 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4738 u76 76),Z7574,(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1654 u88 88),(R Z5282 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2636 113),Z6042,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z251,Z3746,Z7035,Z251⟩,⟨(R (R Z1018 u82 82) u88 88),Z4852,Z7767,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2001,Z2001⟩,⟨Z2902,(R Z6199 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z426 1),Z4046,Z7169,(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z4977 u76 76) u90 90) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,Z5690,Z2169,Z2169⟩,⟨(R u127 Z3166 127),Z6455,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R (R (R Z4383 u36 36) u90 90) u100 100),Z7333,Z669⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5129 u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2381,(R Z5796 u102 102),Z2381,Z2381⟩,⟨Z3325,Z6698,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R (R Z6903 u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z917,(R Z4759 u102 102),Z7640,Z917⟩,⟨(R Z1735 u36 36),(R (R Z5422 u90 90) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6075,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,Z7067,(R u15 Z308 15)⟩,⟨(R u86 Z1058 86),(R Z4871 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),Z2030,Z2030⟩,⟨Z2961,(R Z6295 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z478,(R Z4092 u76 76),(R (R Z7206 u82 82) u88 88),Z478⟩,⟨Z1301,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1301,Z1301⟩,⟨Z2229,(R Z5720 u102 102),Z2229,Z2229⟩,⟨(R u118 Z3217 118),Z6507,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z704,(R Z4478 u102 102),Z7435,Z704⟩,⟨Z1483,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1483,Z1483⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5825,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3397,Z6737,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R Z6956 u88 88),Z146⟩,⟨Z961,(R (R Z4803 u36 36) u100 100),Z7669,Z961⟩,⟨(R Z1812 u100 100),Z5457,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6119,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z353,Z3877,Z7097,Z353⟩,⟨Z1174,Z4893,Z1174,Z1174⟩,⟨Z2107,(R Z5606 u124 124),Z2107,Z2107⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6355 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4178,(R Z7229 u82 82),(R u15 Z517 15)⟩,⟨Z1366,(R (R Z5045 u76 76) u124 124),Z1366,Z1366⟩,⟨Z2300,(R Z5752 u124 124),Z2300,Z2300⟩,⟨(R u63 Z3244 63),Z6555,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z721,(R (R Z4560 u36 36) u100 100),(R Z7509 u88 88),Z721⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨(R u113 Z2533 113),Z5957,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3462,(R Z6760 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R Z6805 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4646,(R Z7543 u88 88),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5265,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6014,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3725,Z6997,(R u65 Z221 65)⟩,⟨Z984,(R Z4836 u124 124),Z7717,Z984⟩,⟨Z1928,Z5500,Z1928,Z1928⟩,⟨Z2865,(R Z6175 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R Z400 u88 88),Z4006,Z7124,(R Z400 u88 88)⟩,⟨Z1235,(R Z4955 u76 76),Z1235,Z1235⟩,⟨Z2146,(R Z5661 u124 124),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6414,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R Z7282 u82 82),(R u15 Z621 15)⟩,⟨Z1404,(R Z5104 u90 90),Z1404,Z1404⟩,⟨Z2358,(R (R Z5776 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3292 127),Z6627,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z6862,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4742 u76 76) u102 102),Z7585,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,Z5287,Z1659,Z1659⟩,⟨Z2669,Z6050,Z2669,Z2669⟩⟩,⟨⟨Z265,Z3765,(R Z7040 u82 82),Z265⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4857 u124 124),Z7807,(R (R Z1022 u82 82) u88 88)⟩,⟨Z2007,(R Z5531 u90 90),Z2007,Z2007⟩,⟨(R u49 Z2921 49),(R Z6210 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4066 u76 76) u90 90),(R Z7176 u82 82),(R u65 Z441 65)⟩,⟨Z1289,(R Z4988 u76 76),Z1289,Z1289⟩,⟨Z2179,(R Z5705 u124 124),Z2179,Z2179⟩,⟨(R Z3198 u54 54),Z6467,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z688,(R Z4394 u90 90),Z7344,Z688⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5138 u36 36) u100 100),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u112 Z2390 112),(R Z5804 u102 102),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3343,Z6713,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z6907 u82 82),(R u1 Z104 1)⟩,⟨Z935,(R Z4766 u124 124),Z7645,Z935⟩,⟨(R (R Z1760 u100 100) u102 102),Z5431,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6087,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7082 u88 88),(R u15 Z318 15)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4876,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2046,(R (R Z5553 u90 90) u102 102),Z2046,Z2046⟩,⟨Z2980,Z6314,Z2980,Z2980⟩⟩,⟨⟨Z483,(R (R Z4114 u76 76) u124 124),(R (R Z7214 u82 82) u88 88),Z483⟩,⟨Z1305,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1305,Z1305⟩,⟨(R (R Z2238 u108 108) u111 111),Z5726,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3222,Z6519,Z3222,Z3222⟩⟩,⟨⟨Z708,(R (R Z4514 u36 36) u100 100),(R Z7489 u88 88),Z708⟩,⟨Z1495,(R Z5159 u102 102),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z5831,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z6745,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3680,Z6971,(R Z164 u36 36)⟩,⟨Z967,Z4810,Z7677,Z967⟩,⟨Z1817,(R Z5462 u124 124),Z1817,Z1817⟩,⟨Z2806,Z6130,Z2806,Z2806⟩⟩,⟨⟨Z365,Z3881,Z7104,Z365⟩,⟨(R Z1180 u88 88),(R Z4901 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2112,(R (R Z5614 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z6363 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4196,(R Z7235 u82 82),(R u15 Z531 15)⟩,⟨Z1375,(R Z5064 u102 102),Z1375,Z1375⟩,⟨Z2326,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3250 127),Z6567,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4568 u36 36) u100 100),(R Z7514 u88 88),(R u15 Z730 15)⟩,⟨(R u86 Z1528 86),(R Z5213 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2537 113),(R Z5963 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z6767,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z6779 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z737 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R Z7522 u88 88),(R u15 Z737 15)⟩,⟨(R u86 Z1541 86),(R (R Z5226 u90 90) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2544 49),Z5982,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z179,Z3689,Z6978,Z179⟩,⟨Z973,(R Z4815 u90 90),Z7690,Z973⟩,⟨Z1894,(R (R Z5468 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6139,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,(R Z3974 u76 76),Z7110,Z375⟩,⟨Z1191,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1191,Z1191⟩,⟨Z2133,(R Z5620 u102 102),Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z6375 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4214 u36 36) u100 100),(R Z7245 u82 82),(R u79 Z557 79)⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨Z2338,(R (R Z5762 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u127 Z3257 127),Z6586,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z6819,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4722 u124 124),(R Z7551 u88 88),(R u15 Z760 15)⟩,⟨Z1628,(R (R Z5271 u36 36) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2622 113),Z6026,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7012,(R u65 Z233 65)⟩,⟨Z989,Z4843,Z7745,Z989⟩,⟨Z1937,(R Z5510 u90 90),Z1937,Z1937⟩,⟨Z2884,(R Z6186 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z406,Z4018,Z7133,Z406⟩,⟨Z1259,(R Z4965 u76 76),Z1259,Z1259⟩,⟨(R u44 Z2151 44),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3152 127),Z6434,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4364 u124 124),(R Z7310 u88 88),(R u79 Z647 79)⟩,⟨Z1410,(R Z5114 u90 90),Z1410,Z1410⟩,⟨(R Z2369 u48 48),(R (R Z5782 u36 36) u100 100),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6659,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z6880,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4750 u76 76),Z7617,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5297,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2680,Z6059,Z2680,Z2680⟩⟩,⟨⟨(R u86 Z276 86),Z3799,(R Z7046 u82 82),(R u86 Z276 86)⟩,⟨(R Z1046 u22 22),(R (R Z4862 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R (R Z5540 u90 90) u124 124),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6223 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7189 u82 82),(R u65 Z452 65)⟩,⟨Z1294,(R (R Z5000 u76 76) u124 124),Z1294,Z1294⟩,⟨(R Z2184 u108 108),(R (R Z5711 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3203 u54 54),Z6490,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z693,(R (R Z4430 u36 36) u100 100),(R Z7399 u88 88),Z693⟩,⟨Z1468,Z5147,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5814 u102 102) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z6728,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z6946 u88 88),(R u65 Z118 65)⟩,⟨Z941,(R (R Z4774 u36 36) u100 100),Z7653,Z941⟩,⟨(R Z1786 u36 36),Z5443,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6102 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3862,(R Z7087 u88 88),(R u79 Z335 79)⟩,⟨Z1130,Z4884,Z1130,Z1130⟩,⟨(R u112 Z2065 112),(R Z5567 u90 90),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z6338,Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4134 u90 90),(R Z7220 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1311,(R (R Z5024 u76 76) u102 102),Z1311,Z1311⟩,⟨(R u44 Z2252 44),Z5740,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3234 63),Z6535,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z714,Z4544,(R Z7501 u88 88),Z714⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R Z5872 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z6751 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z6794 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4592 u102 102),(R Z7527 u88 88),(R u79 Z743 79)⟩,⟨Z1553,(R (R Z5237 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2551 49),Z5994,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3696,Z6983,(R (R Z191 u76 76) u100 100)⟩,⟨Z977,(R Z4820 u90 90),Z7697,Z977⟩,⟨(R Z1918 u102 102),(R Z5476 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6147,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3990,Z7115,Z380⟩,⟨Z1201,(R (R Z4919 u76 76) u124 124),Z1201,Z1201⟩,⟨(R u44 Z2137 44),Z5635,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3085 44),(R Z6391 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z581 44),Z4244,(R Z7254 u82 82),(R u44 Z581 44)⟩,⟨Z1395,Z5095,Z1395,Z1395⟩,⟨(R Z2344 u111 111),(R (R Z5767 u36 36) u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3264,Z6598,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z6832,Z35⟩,⟨(R u15 Z766 15),(R Z4734 u76 76),Z7568,(R u15 Z766 15)⟩,⟨Z1644,(R (R Z5276 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u113 Z2633 113),(R Z6034 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3741,Z7019,Z244⟩,⟨Z1006,Z4848,Z7755,Z1006⟩,⟨(R Z1948 u54 54),(R Z5518 u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2896 118),(R Z6194 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,Z7157,(R u1 Z415 1)⟩,⟨Z1277,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1277,Z1277⟩,⟨Z2156,(R (R Z5678 u102 102) u124 124),Z2156,Z2156⟩,⟨(R u127 Z3163 127),Z6447,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4378 u90 90),Z7321,(R u79 Z658 79)⟩,⟨Z1414,(R Z5125 u124 124),Z1414,Z1414⟩,⟨(R u112 Z2377 112),(R Z5790 u102 102),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z6671,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z6889,(R u65 Z70 65)⟩,⟨(R Z887 u22 22),Z4756,Z7633,(R Z887 u22 22)⟩,⟨Z1712,(R Z5419 u90 90),Z1712,Z1712⟩,⟨(R Z2696 u100 100),Z6067,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u86 Z287 86),Z3827,Z7055,(R u86 Z287 86)⟩,⟨(R u86 Z1052 86),(R (R Z4867 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2027 u111 111),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2955 113),Z6255,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,(R (R Z4087 u76 76) u102 102),(R (R Z7203 u82 82) u88 88),Z471⟩,⟨Z1298,(R (R Z5010 u76 76) u124 124),Z1298,Z1298⟩,⟨(R Z2188 u108 108),(R (R Z5716 u36 36) u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u118 Z3212 118),Z6498,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z697,Z4470,Z7422,Z697⟩,⟨Z1478,(R (R Z5151 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z5818,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3380,(R Z6734 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R Z6951 u88 88),(R u65 Z129 65)⟩,⟨Z951,(R Z4782 u124 124),Z7664,Z951⟩,⟨Z1791,Z5453,Z1791,Z1791⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6114 u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R Z7094 u88 88),(R u79 Z344 79)⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨Z2083,(R Z5589 u102 102),Z2083,Z2083⟩,⟨(R Z3012 u124 124),(R Z6350 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4152 u36 36) u100 100),(R Z7226 u82 82),(R Z510 u90 90)⟩,⟨Z1362,(R Z5030 u76 76),Z1362,Z1362⟩,⟨(R (R u44 Z2265 44) u48 48),Z5746,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u63 Z3239 63),Z6546,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z718,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7505 u88 88),Z718⟩,⟨Z1507,Z5177,Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z5951,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R Z6755 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R Z6798 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R Z4616 u102 102) u124 124),(R Z7538 u88 88),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5258 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6003,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,Z6991,(R u1 Z200 1)⟩,⟨Z981,(R Z4829 u102 102),Z7709,Z981⟩,⟨Z1923,Z5491,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6166,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z392,Z3998,Z7120,Z392⟩,⟨(R Z1205 u22 22),(R (R Z4952 u76 76) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2141,(R (R Z5653 u36 36) u100 100),Z2141,Z2141⟩,⟨Z3093,Z6406,Z3093,Z3093⟩⟩,⟨⟨Z618,(R (R Z4330 u36 36) u100 100),(R Z7271 u82 82),Z618⟩,⟨Z1400,Z5101,Z1400,Z1400⟩,⟨Z2355,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2355,Z2355⟩,⟨(R u63 Z3269 63),Z6615,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z6845,(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R Z4739 u76 76),Z7577,(R u79 Z792 79)⟩,⟨Z1655,(R (R Z5283 u102 102) u124 124),Z1655,Z1655⟩,⟨Z2645,Z6043,Z2645,Z2645⟩⟩,⟨⟨Z256,Z3747,(R Z7037 u82 82),Z256⟩,⟨(R (R Z1019 u82 82) u88 88),Z4853,Z7799,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,(R (R Z5523 u90 90) u102 102),Z2002,Z2002⟩,⟨(R Z2910 u88 88),(R Z6202 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,Z7171,(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),(R Z4980 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,(R Z5691 u124 124),Z2170,Z2170⟩,⟨Z3175,Z6458,Z3175,Z3175⟩⟩,⟨⟨Z671,(R (R (R Z4384 u36 36) u90 90) u100 100),Z7336,Z671⟩,⟨(R (R Z1442 u90 90) u124 124),Z5135,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2384,(R Z5799 u102 102),Z2384,Z2384⟩,⟨Z3326,Z6699,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R Z6904 u82 82),(R u1 Z90 1)⟩,⟨Z922,Z4761,Z7642,Z922⟩,⟨(R Z1736 u36 36),(R Z5424 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6078,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3842,Z7069,(R u15 Z309 15)⟩,⟨Z1063,(R Z4873 u102 102),Z1063,Z1063⟩,⟨Z2033,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2033,Z2033⟩,⟨Z2965,Z6306,Z2965,Z2965⟩⟩,⟨⟨Z480,(R Z4096 u76 76),(R (R Z7207 u82 82) u88 88),Z480⟩,⟨Z1302,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1302,Z1302⟩,⟨Z2230,(R Z5722 u102 102),Z2230,Z2230⟩,⟨(R u118 Z3218 118),Z6510,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z705,Z4510,Z7438,Z705⟩,⟨Z1491,(R (R Z5156 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z5826 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,Z6739,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3670,(R Z6958 u88 88),Z147⟩,⟨Z964,(R Z4804 u102 102),Z7670,Z964⟩,⟨(R Z1813 u100 100),Z5458,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6122,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z356,Z3878,Z7098,Z356⟩,⟨(R Z1176 u88 88),Z4895,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2108,Z2108⟩,⟨(R Z3016 u90 90),(R Z6358 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4182 u124 124),(R Z7230 u82 82),(R u15 Z518 15)⟩,⟨Z1369,(R (R Z5054 u76 76) u124 124),Z1369,Z1369⟩,⟨Z2317,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2317,Z2317⟩,⟨(R u63 Z3247 63),Z6558,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,(R (R Z4562 u36 36) u100 100),(R Z7511 u88 88),Z722⟩,⟨Z1516,(R Z5208 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z5958,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,(R Z6761 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z6806,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),Z4648,(R Z7545 u88 88),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5266 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6015,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3726,Z6998,(R u65 Z225 65)⟩,⟨Z985,Z4837,Z7731,Z985⟩,⟨Z1929,(R Z5506 u124 124),Z1929,Z1929⟩,⟨Z2878,(R (R Z6178 u82 82) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z402 u88 88),Z4008,Z7125,(R Z402 u88 88)⟩,⟨Z1236,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1236,Z1236⟩,⟨(R u44 Z2147 44),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),Z6415,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4352,(R Z7289 u82 82),(R u15 Z622 15)⟩,⟨Z1405,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1405,Z1405⟩,⟨Z2365,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2365,Z2365⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6631,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z6866,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4744 u76 76),Z7587,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5291,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6051,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3773,(R Z7041 u82 82),(R Z268 u22 22)⟩,⟨Z1023,Z4858,Z7816,Z1023⟩,⟨Z2009,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2009,Z2009⟩,⟨(R u49 Z2929 49),(R Z6211 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4070 u76 76),(R Z7177 u82 82),(R u65 Z446 65)⟩,⟨Z1290,(R (R Z4989 u76 76) u124 124),Z1290,Z1290⟩,⟨Z2180,Z5706,Z2180,Z2180⟩,⟨(R Z3199 u54 54),Z6470,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z689,(R Z4402 u90 90),Z7346,Z689⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5139 u102 102),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2393,(R (R Z5805 u102 102) u124 124),Z2393,Z2393⟩,⟨Z3351,(R Z6714 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z113,Z3641,(R Z6909 u82 82),Z113⟩,⟨Z936,Z4767,Z7646,Z936⟩,⟨(R (R Z1761 u100 100) u102 102),Z5436,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6090,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R Z7083 u88 88),(R u15 Z320 15)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4877,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5556 u90 90) u102 102),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2981,Z6315,Z2981,Z2981⟩⟩,⟨⟨Z484,(R (R Z4116 u76 76) u124 124),(R Z7215 u82 82),Z484⟩,⟨Z1306,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1306,Z1306⟩,⟨(R (R Z2240 u108 108) u111 111),Z5727,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u118 Z3223 118),Z6522,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z709,(R (R Z4516 u36 36) u100 100),(R Z7490 u88 88),Z709⟩,⟨Z1496,(R Z5160 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z5840,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z6747,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3682,Z6972,(R Z165 u36 36)⟩,⟨Z969,(R Z4811 u124 124),Z7682,Z969⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6131,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3882,Z7106,Z366⟩,⟨Z1187,Z4902,Z1187,Z1187⟩,⟨Z2113,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z6366 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4202,(R Z7237 u82 82),(R u79 Z550 79)⟩,⟨Z1376,Z5065,Z1376,Z1376⟩,⟨Z2327,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z6570,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4570 u36 36) u100 100),(R Z7515 u88 88),(R u15 Z731 15)⟩,⟨Z1529,Z5215,Z1529,Z1529⟩,⟨(R u113 Z2538 113),(R Z5974 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z6768,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z6790,(R u1 Z9 1)⟩,⟨(R u15 Z739 15),(R (R Z4586 u36 36) u100 100),(R Z7523 u88 88),(R u15 Z739 15)⟩,⟨Z1542,(R Z5227 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2545 49),Z5986,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3690,Z6979,(R Z188 u76 76)⟩,⟨Z974,(R (R (R Z4816 u36 36) u90 90) u100 100),Z7691,Z974⟩,⟨Z1896,(R (R Z5470 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z6142,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z377,(R Z3976 u76 76),Z7111,Z377⟩,⟨Z1192,(R (R Z4912 u76 76) u102 102),Z1192,Z1192⟩,⟨Z2134,(R Z5622 u102 102),Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R Z6379 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4216 u36 36) u100 100),(R Z7247 u82 82),(R Z562 u76 76)⟩,⟨Z1392,Z5091,Z1392,Z1392⟩,⟨Z2339,(R (R Z5763 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z6587,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z6822,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4724 u124 124),(R Z7563 u88 88),(R u15 Z761 15)⟩,⟨Z1629,(R (R Z5272 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z6027,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7013,(R u65 Z237 65)⟩,⟨Z990,Z4844,Z7750,Z990⟩,⟨Z1939,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1939,Z1939⟩,⟨(R u118 Z2886 118),(R Z6187 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z408 1),Z4020,Z7136,(R u1 Z408 1)⟩,⟨Z1260,(R (R Z4966 u76 76) u90 90),Z1260,Z1260⟩,⟨(R u44 Z2152 44),(R (R Z5671 u36 36) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3153 127),Z6438,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4368,(R Z7312 u88 88),(R u79 Z648 79)⟩,⟨Z1411,(R (R Z5117 u36 36) u100 100),Z1411,Z1411⟩,⟨(R Z2370 u48 48),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z6882,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4753,Z7622,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5310 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z6062,Z2686,Z2686⟩⟩,⟨⟨(R u86 Z281 86),Z3800,(R Z7050 u82 82),(R u86 Z281 86)⟩,⟨(R Z1048 u22 22),(R (R Z4863 u36 36) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z6230 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7191 u82 82),Z455⟩,⟨Z1295,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1295,Z1295⟩,⟨(R Z2185 u108 108),(R (R Z5712 u36 36) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u118 Z3208 118),Z6491,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z694,(R (R Z4432 u36 36) u100 100),(R Z7400 u88 88),Z694⟩,⟨Z1469,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1469,Z1469⟩,⟨(R u112 Z2494 112),(R Z5815 u102 102),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3372,(R Z6731 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z6947 u88 88),(R u65 Z126 65)⟩,⟨Z948,(R Z4775 u102 102),Z7656,Z948⟩,⟨(R Z1787 u36 36),Z5447,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6103 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R Z7088 u88 88),(R u79 Z340 79)⟩,⟨Z1142,Z4886,Z1142,Z1142⟩,⟨Z2066,(R Z5569 u90 90),Z2066,Z2066⟩,⟨Z2990,Z6339,Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),Z4142,(R Z7221 u82 82),(R Z507 u76 76)⟩,⟨Z1341,(R (R Z5026 u76 76) u102 102),Z1341,Z1341⟩,⟨(R u44 Z2258 44),(R Z5741 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3235 63),Z6538,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R Z4546 u124 124),(R Z7502 u88 88),Z715⟩,⟨Z1503,Z5166,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z5883,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z6752 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z6795 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4594 u102 102),(R Z7528 u88 88),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5248 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5995,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3697,Z6985,(R (R Z192 u76 76) u100 100)⟩,⟨Z978,(R Z4823 u90 90),Z7698,Z978⟩,⟨(R Z1919 u102 102),(R Z5478 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6155,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z383,Z3992,Z7117,Z383⟩,⟨Z1202,(R (R Z4923 u76 76) u90 90),Z1202,Z1202⟩,⟨(R u44 Z2138 44),Z5644,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3086,(R Z6398 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u44 Z583 44),Z4250,(R Z7256 u82 82),(R u44 Z583 44)⟩,⟨Z1397,Z5097,Z1397,Z1397⟩,⟨(R Z2345 u111 111),(R (R Z5768 u36 36) u100 100),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3265 63),Z6599,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6836,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z4736 u76 76),Z7569,(R u79 Z786 79)⟩,⟨Z1645,(R Z5278 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2634 113),(R Z6035 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3742,Z7021,Z247⟩,⟨Z1016,(R (R Z4849 u36 36) u100 100),Z7758,Z1016⟩,⟨Z1977,(R (R Z5519 u90 90) u124 124),Z1977,Z1977⟩,⟨(R u118 Z2897 118),(R Z6195 u82 82),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4040,Z7159,(R u1 Z421 1)⟩,⟨Z1280,(R (R Z4971 u76 76) u90 90),Z1280,Z1280⟩,⟨Z2167,(R Z5679 u102 102),Z2167,Z2167⟩,⟨(R u127 Z3164 127),Z6450,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4381 u36 36) u90 90) u100 100),Z7331,(R u79 Z659 79)⟩,⟨Z1418,Z5127,Z1418,Z1418⟩,⟨(R u112 Z2378 112),(R Z5791 u102 102),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3323,Z6690,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3619,Z6890,(R Z87 u82 82)⟩,⟨Z888,Z4757,Z7635,Z888⟩,⟨(R Z1733 u36 36),(R Z5420 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6070,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R Z295 u102 102),Z3829,Z7056,(R Z295 u102 102)⟩,⟨(R u86 Z1053 86),(R Z4868 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2028 u111 111),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2956 113),Z6283,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,(R (R Z4088 u76 76) u102 102),(R (R Z7204 u82 82) u88 88),Z472⟩,⟨Z1299,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1299,Z1299⟩,⟨Z2189,(R Z5717 u102 102),Z2189,Z2189⟩,⟨(R u118 Z3214 118),Z6499,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z702,(R (R Z4474 u36 36) u100 100),Z7423,Z702⟩,⟨Z1479,(R (R Z5152 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z5821 u124 124),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3393,Z6735,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R Z6952 u88 88),(R u65 Z130 65)⟩,⟨Z952,(R Z4799 u90 90),Z7666,Z952⟩,⟨Z1808,(R (R Z5454 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6115 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,Z7095,(R u79 Z346 79)⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨Z2104,(R (R Z5598 u36 36) u100 100),Z2104,Z2104⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6351 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4158,(R Z7227 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1363,(R Z5031 u76 76),Z1363,Z1363⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5750 u124 124),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3241 63),Z6547,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7506 u88 88),Z719⟩,⟨Z1510,(R Z5185 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z5954,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R Z6756 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z6799 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4622,(R Z7539 u88 88),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5259 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6006,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,Z6993,(R u1 Z201 1)⟩,⟨Z982,Z4831,Z7711,Z982⟩,⟨Z1925,(R Z5492 u124 124),Z1925,Z1925⟩,⟨Z2855,Z6167,Z2855,Z2855⟩⟩,⟨⟨Z394,Z4000,Z7121,Z394⟩,⟨(R Z1206 u22 22),(R Z4953 u76 76),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2144,(R Z5654 u102 102),Z2144,Z2144⟩,⟨Z3124,Z6410,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4332 u36 36) u100 100),(R Z7275 u82 82),(R u15 Z619 15)⟩,⟨Z1401,(R Z5102 u90 90),Z1401,Z1401⟩,⟨Z2356,(R (R Z5773 u36 36) u100 100),Z2356,Z2356⟩,⟨(R u63 Z3271 63),Z6619,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z6855,(R u1 Z40 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4740 u76 76),Z7578,(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1656 u88 88),(R Z5284 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2647,(R Z6046 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z258,Z3756,(R Z7038 u82 82),Z258⟩,⟨(R Z1020 u82 82),Z4854,Z7800,(R Z1020 u82 82)⟩,⟨Z2004,(R Z5525 u90 90),Z2004,Z2004⟩,⟨Z2912,(R Z6203 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4050 u76 76),(R (R Z7174 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,Z5699,Z2171,Z2171⟩,⟨Z3177,Z6459,Z3177,Z3177⟩⟩,⟨⟨Z676,(R (R Z4386 u90 90) u102 102),Z7340,Z676⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5136 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u112 Z2386 112),(R (R Z5800 u102 102) u124 124),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,Z6706,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z6905 u82 82),(R u1 Z91 1)⟩,⟨Z927,Z4763,Z7643,Z927⟩,⟨Z1737,(R Z5428 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2719 49),Z6079,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3843,Z7071,(R u15 Z315 15)⟩,⟨Z1075,(R (R Z4874 u102 102) u124 124),Z1075,Z1075⟩,⟨Z2034,(R (R Z5551 u90 90) u102 102),Z2034,Z2034⟩,⟨Z2977,Z6310,Z2977,Z2977⟩⟩,⟨⟨Z481,(R Z4104 u76 76),(R (R Z7208 u82 82) u88 88),Z481⟩,⟨Z1303,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1303,Z1303⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5723 u102 102) u124 124),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u118 Z3220 118),Z6511,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z706,Z4512,Z7443,Z706⟩,⟨Z1492,(R Z5157 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z5827,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6740,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3671,Z6959,Z158⟩,⟨Z965,Z4806,Z7672,Z965⟩,⟨(R Z1814 u100 100),Z5459,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6123,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z359,Z3879,Z7100,Z359⟩,⟨(R Z1177 u88 88),(R Z4896 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,(R (R Z5610 u36 36) u100 100),Z2109,Z2109⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6359 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R Z7231 u82 82),(R u15 Z519 15)⟩,⟨Z1370,(R Z5055 u76 76),Z1370,Z1370⟩,⟨Z2318,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3248 127),Z6559,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R (R Z4564 u36 36) u100 100),(R Z7512 u88 88),Z723⟩,⟨Z1519,Z5211,Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z5959,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z6763 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z6815,(R u65 Z27 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4668 u124 124),(R Z7546 u88 88),(R (R u79 Z757 79) u111 111)⟩,⟨Z1606,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6018,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,Z7000,(R u65 Z226 65)⟩,⟨Z986,(R (R Z4839 u36 36) u100 100),Z7734,Z986⟩,⟨Z1931,Z5507,Z1931,Z1931⟩,⟨(R Z2880 u54 54),(R (R Z6179 u82 82) u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4010 u36 36) u100 100),Z7127,(R Z403 u88 88)⟩,⟨Z1247,(R (R Z4957 u76 76) u102 102),Z1247,Z1247⟩,⟨(R u44 Z2148 44),(R (R Z5665 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3137 63),Z6418,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4358,(R Z7291 u82 82),(R u15 Z634 15)⟩,⟨Z1406,(R (R Z5106 u90 90) u102 102),Z1406,Z1406⟩,⟨Z2366,(R (R Z5778 u36 36) u100 100),Z2366,Z2366⟩,⟨(R u127 Z3294 127),Z6639,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,Z6868,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4746 u76 76),Z7596,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5293,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6054,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,(R Z7042 u82 82),(R Z270 u22 22)⟩,⟨Z1037,(R (R (R Z4859 u36 36) u100 100) u102 102),Z7819,Z1037⟩,⟨Z2010,(R (R Z5533 u90 90) u102 102),Z2010,Z2010⟩,⟨(R u49 Z2932 49),(R Z6218 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u76 76),(R Z7181 u82 82),(R u65 Z447 65)⟩,⟨Z1291,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1291,Z1291⟩,⟨Z2181,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2181,Z2181⟩,⟨Z3200,Z6478,Z3200,Z3200⟩⟩,⟨⟨Z690,(R Z4418 u90 90),Z7347,Z690⟩,⟨Z1447,Z5143,Z1447,Z1447⟩,⟨(R Z2399 u102 102),(R Z5806 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3352,(R Z6717 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z6910 u82 82),(R u65 Z115 65)⟩,⟨Z938,Z4769,Z7648,Z938⟩,⟨(R Z1762 u100 100),Z5438,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6091,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R Z7084 u88 88),(R u79 Z328 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4878,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z5558 u90 90) u102 102),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2984,Z6318,Z2984,Z2984⟩⟩,⟨⟨Z485,(R Z4118 u76 76),(R Z7216 u82 82),Z485⟩,⟨Z1307,(R (R Z5021 u76 76) u102 102),Z1307,Z1307⟩,⟨(R Z2241 u111 111),(R Z5730 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3226,Z6530,Z3226,Z3226⟩⟩,⟨⟨Z711,(R Z4518 u102 102),(R Z7491 u88 88),Z711⟩,⟨Z1497,(R Z5162 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R Z5850 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z6748 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3684,Z6973,(R Z166 u36 36)⟩,⟨Z970,Z4812,Z7684,Z970⟩,⟨Z1873,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6134,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z369,Z3883,Z7107,Z369⟩,⟨Z1188,(R Z4903 u124 124),Z1188,Z1188⟩,⟨Z2115,(R (R Z5616 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z6367 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4206,(R Z7238 u82 82),(R u79 Z551 79)⟩,⟨Z1381,(R Z5071 u124 124),Z1381,Z1381⟩,⟨Z2328,(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),Z2328,Z2328⟩,⟨(R u127 Z3253 127),Z6571,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4572 u36 36) u100 100),(R Z7518 u88 88),(R u15 Z732 15)⟩,⟨(R u86 Z1534 86),Z5219,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2540 113),(R Z5975 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z6772,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35713 ok35713)
