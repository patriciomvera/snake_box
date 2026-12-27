import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848737165393964) (lf 57349) (lf 57349)) (node (lf 15570641032) (lf 981870488727535644) (lf 15570641032) (lf 15570641032)) (node (lf 1777753) (lf 7248535608) (lf 1777753) (lf 1777753)) (lf 1958111)) (node (node (lf 1286283) (lf 15033720928) (lf 1286283) (lf 1286283)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 1677910023) (lf 774698308798349328) (lf 1677910023) (lf 1677910023)) (node (lf 16980091037) (lf 8043735281518988918842) (lf 16980091037) (lf 16980091037)) (node (lf 13429788191944845590572) (lf 11409391658) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795)) (node (node (lf 1564827) (lf 1080966172666970136) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 801715506838388744) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 1098981670956531768) (lf 66528440295481) (lf 66528440295481)) (lf 1008895936393117712))) (node (node (node (lf 1335435) (lf 954870335063883822) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 100066832859176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15034163414) (lf 127550328922186) (lf 15034163414) (lf 15034163414)) (lf 17249050817)) (node (node (lf 9731956871) (lf 1135020366734786638) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023577) (lf 819750797746552878) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 945837292856688660) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 84628054252200188107210772) (lf 131951059927056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115624304800) (lf 8855446067257749012544) (lf 106115624304800) (lf 106115624304800)) (node (lf 62129856946281) (lf 14093533240) (lf 62129856946281) (lf 62129856946281)) (lf 3506545)) (node (node (lf 15100813469) (lf 116556286296088) (lf 15100813469) (lf 15100813469)) (node (lf 1744981) (lf 81370236354580) (lf 1744981) (lf 1744981)) (node (lf 8255266875) (lf 134148203970628) (lf 8255266875) (lf 8255266875)) (lf 1597464))) (node (node (node (lf 4764803079) (lf 1008913531129298998) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 138549740404776) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605909) (lf 972852292208590856) (lf 68725718605909) (lf 68725718605909)) (lf 3277077)) (node (node (lf 10805715081) (lf 1135026965952036954) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 954858786567913518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 753700) (lf 16040911047) (lf 16040911047)) (lf 3260747)) (node (node (lf 1286173) (lf 11274616856) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 138552693194836) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846332147) (lf 14496235588) (lf 16846332147) (lf 16846332147)) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 8043537106642709839900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132995510293) (lf 12819152934) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366077) (lf 837759151358033948))) (node (node (node (lf 9740061028098481635332) (lf 107214866939962) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685041813) (lf 9297942734051098345516) (lf 12685041813) (lf 12685041813)) (node (lf 1843297) (lf 9932406804) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 1220629) (lf 6346382602065745772560) (lf 1220629) (lf 1220629)) (node (lf 106115557187757) (lf 123157516910646) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108541542568) (lf 11140530214) (lf 128108541542568) (lf 128108541542568)) (lf 3539287)) (node (node (lf 846764701413228692) (lf 837765192095219736) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1695823) (lf 8265123242996786741326) (lf 1695823) (lf 1695823)) (node (lf 16443662549) (lf 134154915053656) (lf 16443662549) (lf 16443662549)) (lf 774708755769425936)) (node (node (lf 31338833174565) (lf 8264961085922410414108) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834326425623) (lf 1564764) (lf 47834326425623) (lf 47834326425623)) (lf 1056887) (lf 819747502097350696)))) (node (node (node (node (lf 155659) (lf 981891932693938220) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1080949680529866780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769431) (lf 115455096930372) (lf 66526963769431) (lf 66526963769431)) (lf 8658067577)) (node (node (lf 1286289) (lf 16107044931) (lf 1286289) (lf 1286289)) (node (lf 1107989974220161190) (lf 123156845821996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 972858889278521364) (lf 1925351) (lf 1925351)) (lf 3277113)) (node (node (lf 14429642899) (lf 7084369458605781860368) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 9298239979323086733370) (lf 516151) (lf 516151)) (node (lf 7584210991) (lf 972870984175124522) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 8191210140627507527822) (lf 927847081589604376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020456222141603906) (lf 891787499385962504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943320) (lf 134148203774008) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1135014318145765392))) (node (node (node (lf 7158066364012550996100) (lf 95665565057059) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 8264979106917989695528) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626206978123) (lf 1044953867785855064) (lf 67626206978123) (lf 67626206978123)) (lf 3219847)) (node (node (lf 11745222791) (lf 1008922877850550356) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 105564793733166) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 11140382756) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 3959660571) (lf 783712100156669976) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 1135012667536113728) (lf 1597507) (lf 1597507)) (node (lf 1657395039200723052) (lf 884792) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277173)) (node (node (lf 1335331) (lf 1008926169741606936) (lf 1335331) (lf 1335331)) (node (lf 51132995625029) (lf 81371108990996) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 118753430536266) (lf 16980599003) (lf 16980599003)) (lf 117660831105048))) (node (node (node (lf 11208302727) (lf 864793393975787578) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 954855488033030184) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057693) (lf 93467615510536) (lf 68725987057693) (lf 68725987057693)) (lf 3375389)) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 103358120001572) (lf 15503777959) (lf 15503777959)) (lf 3457359)) (node (node (lf 10478164982626875818004) (lf 92367030124568) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 123159932829786) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 16375513156) (lf 16577880243) (lf 16577880243)) (lf 3539325)) (node (node (lf 100617059377319) (lf 9297915703657241051164) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311307530389) (lf 891806191083634730) (lf 119311307530389) (lf 119311307530389)) (lf 114852675792889672658419772) (lf 13087506460))) (node (node (node (lf 756683911430455428) (lf 13087801408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12617924756) (lf 819749698234925100) (lf 12617924756) (lf 12617924756)) (node (lf 12987084341976450695200) (lf 81370034765844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309863)) (node (node (lf 10182981044251920580612) (lf 6346436645261274316816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107357) (lf 8265123229802647207990) (lf 12685107357) (lf 12685107357)) (node (lf 7315742795) (lf 11140825126) (lf 7315742795) (lf 7315742795)) (lf 3359067)) (node (node (lf 221207) (lf 1008901980485435416) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 1008926171352268890) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 16375513196) (lf 2023543) (lf 2023543)) (lf 837759150552727568)) (node (node (lf 57728185999399) (lf 9297996768450533867548) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311441748167) (lf 884831) (lf 119311441748167) (lf 119311441748167)) (lf 909375) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 94568939716652) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 6862963506918730334248) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287332377) (lf 7248535620) (lf 53332287332377) (lf 53332287332377)) (lf 8658034801)) (node (node (lf 1417349) (lf 16912769148) (lf 1417349) (lf 1417349)) (node (lf 35737953558569) (lf 7822347323339725979692) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 846758099980615700) (lf 1990891) (lf 1990891)) (lf 3473723)) (node (node (lf 963870385950048390) (lf 9297996761853464100880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 117660629778496) (lf 1564855) (lf 1564855)) (node (lf 16175194343) (lf 103366038880306) (lf 16175194343) (lf 16175194343)) (lf 3178861)) (node (node (lf 6509830173) (lf 13825064984) (lf 6509830173) (lf 6509830173)) (node (lf 120410953392339) (lf 74773166784520) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445145505848) (lf 134148203970616) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107213926793240))) (node (node (node (lf 2483200005) (lf 837769597188259894) (lf 2483200005) (lf 2483200005)) (node (lf 12684992683) (lf 8265006128515753967656) (lf 12684992683) (lf 12684992683)) (node (lf 138003407855771) (lf 134148203970623) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 1187857) (lf 981902379597906006) (lf 1187857) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 117659421818926) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443580645) (lf 11945787428) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 10537361547) (lf 981870486713761816) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 131955220676686) (lf 680003) (lf 680003)) (node (lf 17248952553) (lf 118759872987196) (lf 17248952553) (lf 17248952553)) (lf 3375481)) (node (node (lf 417827) (lf 1135030259721961496) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 6375899172) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 118754504310872) (lf 16846250203) (lf 16846250203)) (lf 13087211544))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 9298167911833444024360) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794719) (lf 9127362568) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 10403094675) (lf 702640708586242064) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 1135002771931463726) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642281) (lf 118753161936932) (lf 66528037642281) (lf 66528037642281)) (lf 3227987)) (node (node (lf 10478164998020239958036) (lf 837764092583575576) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 963883583311200390) (lf 131956428636256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 16375513162) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 127005875314855) (lf 7084333436405832597532) (lf 127005875314855) (lf 127005875314855)) (node (lf 118761551708308) (lf 1564740) (lf 118761551708308) (lf 118761551708308)) (lf 139105067245757) (lf 963877533110681628))) (node (node (node (lf 5033517067) (lf 1008911880586788928) (lf 5033517067) (lf 5033517067)) (node (lf 134153036513428) (lf 8264979109117012951084) (lf 134153036513428) (lf 134153036513428)) (node (lf 1153045214564909216) (lf 9002776801278559600660) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359023)) (node (node (lf 14295408787) (lf 6715389541134645952528) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 9298239977124063477814) (lf 12953559213) (lf 12953559213)) (node (lf 16846250155) (lf 103365502009386) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 778263) (lf 837769590141796376) (lf 778263) (lf 778263)) (node (lf 1843407) (lf 1135030259722158176) (lf 1843407) (lf 1843407)) (node (lf 7986896983) (lf 1098976173398458418) (lf 7986896983) (lf 7986896983)) (lf 927831143100301328)) (node (node (lf 57727112224777) (lf 113260167282716) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211661586583) (lf 891810589130145842) (lf 118211661586583) (lf 118211661586583)) (lf 2105583) (lf 1134999476013858856)))) (node (node (node (node (lf 1204359) (lf 878304193596047406) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 774711502937882664) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709622509781) (lf 1044943972181205062) (lf 123709622509781) (lf 123709622509781)) (lf 8657969217)) (node (node (lf 3154255887) (lf 981897981551394894) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136297) (lf 1008900882584829996) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 81371108769812) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 31337759285257) (lf 9298023783451228373008) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 12885884992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911023) (lf 12616958008) (lf 16040911023) (lf 16040911023)) (lf 3408241)) (node (node (lf 4362346513) (lf 15033171992) (lf 4362346513) (lf 4362346513)) (node (lf 8929206034056162730178) (lf 81370236092436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615723) (lf 1098981670956793916) (lf 8389615723) (lf 8389615723)) (lf 107214866432024))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 119858042454056) (lf 61026049810471) (lf 61026049810471)) (node (lf 137453853434010) (lf 666607516205088776) (lf 137453853434010) (lf 137453853434010)) (lf 3457297)) (node (node (lf 1224996691971784712) (lf 1008926174237950042) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399583387) (lf 11677925422) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040927463) (lf 13288128548) (lf 16040927463) (lf 16040927463)) (lf 3293511)) (node (node (lf 12550627467) (lf 774711497837576216) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 119860995244116) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679219) (lf 134153036005436) (lf 7852679219) (lf 7852679219)) (lf 3506553)) (node (node (lf 10773096719422698307588) (lf 6862945485923151052828) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51133264076821) (lf 118753631862820) (lf 51133264076821) (lf 51133264076821)) (lf 2072701) (lf 878296495806578716))) (node (node (node (lf 13745036271623) (lf 1008908582051905594) (lf 13745036271623) (lf 13745036271623)) (node (lf 16308953267) (lf 7084333445201925619756) (lf 16308953267) (lf 16308953267)) (node (lf 1843423) (lf 9127690248) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 14161207443) (lf 9663873040) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311917) (lf 105565330604086) (lf 68723839311917) (lf 68723839311917)) (node (lf 132506789388457) (lf 1098997064119549988) (lf 132506789388457) (lf 132506789388457)) (lf 3359063)) (node (node (lf 10805813397) (lf 1008900880973791256) (lf 10805813397) (lf 10805813397)) (node (lf 12175256455500754599946) (lf 138554572243056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724918087124272316500) (lf 134154512400466) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 107212047581200)) (node (node (lf 8486285992611741450374) (lf 8855220867485170778140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 14093639762) (lf 1761367) (lf 1761367)) (lf 1153060609606975676) (lf 107212853674012))) (node (node (node (lf 11476787339) (lf 14228414548) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 115458653700116) (lf 942183) (lf 942183)) (lf 3162419)) (node (node (lf 14295408773) (lf 7822194185559232315408) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472877) (lf 123157785346106) (lf 139101174472877) (lf 139101174472877)) (node (lf 68727060930605) (lf 115460130095146) (lf 68727060930605) (lf 68727060930605)) (lf 3408225)) (node (node (lf 1319055) (lf 1135007169977434136) (lf 1319055) (lf 1319055)) (node (lf 1974497) (lf 74773166325768) (lf 1974497) (lf 1974497)) (node (lf 16577781975) (lf 103358656905272) (lf 16577781975) (lf 16577781975)) (lf 963859940119330832)) (node (node (lf 15570641062) (lf 131951865233436) (lf 15570641062) (lf 15570641062)) (node (lf 8191327264458147414166) (lf 6375948344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056431) (lf 864785697394393132))))) (node (node (node (node (node (lf 90117) (lf 954870334929666092) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 891816086688284732) (lf 53332287348821) (lf 53332287348821)) (lf 1958079)) (node (node (lf 1417355) (lf 15033983072) (lf 1417355) (lf 1417355)) (node (lf 93696104730989123407757334) (lf 113261241024556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 7748434233061047418900) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 3691192343) (lf 9297933711458680799248) (lf 3691192343) (lf 3691192343)) (node (lf 139100905906333) (lf 8855446063959214129210) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314358828) (lf 134151828045866) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539297)) (node (node (lf 1826971) (lf 102262634922008) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 105012487716872) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 115454224400440) (lf 66528306077753) (lf 66528306077753)) (lf 1008913528579162128))) (node (node (node (lf 1597579) (lf 963877534318641198) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 7896026211044618059816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034163412) (lf 115455097012306) (lf 15034163412) (lf 15034163412)) (lf 17248952513)) (node (node (lf 11745239183) (lf 1135020368882270286) (lf 11745239183) (lf 11745239183)) (node (lf 66524279021593) (lf 9297978763947629002798) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 972858889547218964) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 84628054252200188107210760) (lf 9664659472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 140750441922748) (lf 1008911877701107776) (lf 140750441922748) (lf 140750441922748)) (node (lf 70926084186217) (lf 14496235576) (lf 70926084186217) (lf 70926084186217)) (lf 3539313)) (node (node (lf 12953329809) (lf 1008923970718318616) (lf 12953329809) (lf 12953329809)) (node (lf 51133264076883) (lf 891794096455729172) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255135803) (lf 9002956972751445442630) (lf 8255135803) (lf 8255135803)) (lf 113262784528408))) (node (node (node (lf 4765048839) (lf 107214598504502) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 7822347321140702724136) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 91268592222216) (lf 68725718605853) (lf 68725718605853)) (lf 3326229)) (node (node (lf 1187977) (lf 1080987068958376032) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029082) (lf 8265105211006091182126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 15570108452) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 33537051025429) (lf 954855485616750616) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027664488512300269574) (lf 123159664394326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443662547) (lf 753732) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 1368103) (lf 8264898035527627112476) (lf 1368103) (lf 1368103)) (node (lf 64327672045589) (lf 91265841004582) (lf 64327672045589) (lf 64327672045589)) (lf 68727329235005) (lf 878304192388087836))) (node (node (node (lf 92918464454791) (lf 1135009371618508858) (lf 92918464454791) (lf 92918464454791)) (node (lf 16443220147) (lf 6863008545114027376684) (lf 16443220147) (lf 16443220147)) (node (lf 12987084341976450695256) (lf 81367618846740) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309861)) (node (node (lf 15944596496403) (lf 6420169578360718196752) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115557187741) (lf 131953610063926) (lf 106115557187741) (lf 106115557187741)) (node (lf 131957033582760) (lf 103365233573926) (lf 131957033582760) (lf 131957033582760)) (lf 3178841)) (node (node (lf 270363) (lf 864786790262095896) (lf 270363) (lf 270363)) (node (lf 61028197556295) (lf 9298239990318203011150) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549861) (lf 884828) (lf 16980549861) (lf 16980549861)) (lf 878297594512916496)) (node (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 103366625961301253300994070) (lf 778332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1056879) (lf 837761900606865448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885470511148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 9298239962830412316700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332287348761) (lf 118753631862852) (lf 53332287348761) (lf 53332287348761)) (lf 8658067569)) (node (node (lf 1417361) (lf 16107724912) (lf 1417361) (lf 1417361)) (node (lf 1107989974220161174) (lf 131952938975276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990887) (lf 7305757411287486660628) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 12282159239) (lf 819734305072136208) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1135009369001230394) (lf 516143) (lf 516143)) (node (lf 7449960527) (lf 93465736871978) (lf 7449960527) (lf 7449960527)) (lf 3178857)) (node (node (lf 2214830105) (lf 1008911876090232856) (lf 2214830105) (lf 2214830105)) (node (lf 102157552558725185994768402) (lf 74773166637064) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950943288) (lf 115454895603768) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620666875928))) (node (node (node (lf 1409359877) (lf 95665565229102) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 837761897721184296) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133398212635) (lf 118754504335448) (lf 51133398212635) (lf 51133398212635)) (lf 3260675)) (node (node (lf 13892706439) (lf 1080980471888609364) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 864786794020339758) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 11408850980) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 6107144219) (lf 837755296490422296) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 116562057658446) (lf 565315) (lf 565315)) (node (lf 1657395039200723048) (lf 16375513144) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309941)) (node (node (lf 303139) (lf 1135026961187029016) (lf 303139) (lf 303139)) (node (lf 64327672045651) (lf 91265840758820) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 134148203970634) (lf 16980598971) (lf 16980598971)) (lf 119859854393368))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 8265123222106065813544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718556701) (lf 6936741458422261956616) (lf 68725718556701) (lf 68725718556701)) (lf 3391773)) (node (node (lf 5570207763) (lf 131954482544752) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026797) (lf 1008901982096457774) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908841) (lf 118753161838628) (lf 1908841) (lf 1908841)) (lf 3490127)) (node (node (lf 85837127663781805736280084) (lf 1134999473395925016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 131956025983066) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 118760544075846) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 96218610196615) (lf 94568469331996) (lf 96218610196615) (lf 96218610196615)) (node (lf 134704470319253) (lf 1564728) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672658288700) (lf 927831143905607708))) (node (node (node (lf 92368641532038) (lf 927847087293972544) (lf 92368641532038) (lf 92368641532038)) (node (lf 16376103090) (lf 9297978762848117375020) (lf 16376103090) (lf 16376103090)) (node (lf 12987084341976450662432) (lf 93468420816916) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 92368640737296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 8855446061760190873654) (lf 16980091067) (lf 16980091067)) (node (lf 7315742763) (lf 127554489745446) (lf 7315742763) (lf 7315742763)) (lf 3391835)) (node (node (lf 221199) (lf 1080959575597105176) (lf 221199) (lf 221199)) (node (lf 16040714439) (lf 1135026961187274842) (lf 16040714439) (lf 16040714439)) (node (lf 8121147507) (lf 846774590507515954) (lf 8121147507) (lf 8121147507)) (lf 864780748316999696)) (node (node (lf 57727112241161) (lf 105563585773596) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804250415315) (lf 16376127604) (lf 135804250415315) (lf 135804250415315)) (lf 115457138689183988937637950) (lf 954870334661230632)))) (node (node (node (node (lf 1335429) (lf 107213927415852) (lf 1335429) (lf 1335429)) (node (lf 102815948431499) (lf 7084324435803647606824) (lf 102815948431499) (lf 102815948431499)) (node (lf 66526426865689) (lf 108858027098182) (lf 66526426865689) (lf 66526426865689)) (lf 8658034785)) (node (node (lf 1417373) (lf 16913031292) (lf 1417373) (lf 1417373)) (node (lf 35737953558553) (lf 8265096202707324796972) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 945837291111743508) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 119859653066816) (lf 1564847) (lf 1564847)) (node (lf 16175194319) (lf 11945934898) (lf 16175194319) (lf 16175194319)) (lf 3244397)) (node (node (lf 2214797329) (lf 14227767320) (lf 2214797329) (lf 2214797329)) (node (lf 118211795902611) (lf 1044909887320743944) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955257345633878072) (lf 103360267583548) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 107214061027352))) (node (node (node (lf 4630683653) (lf 878304194132918326) (lf 4630683653) (lf 4630683653)) (node (lf 12617883818) (lf 113260972589096) (lf 12617883818) (lf 12617883818)) (node (lf 137453853434066) (lf 127550597431391) (lf 137453853434066) (lf 137453853434066)) (lf 3293449)) (node (node (lf 1224996691971784712) (lf 1008923977362178134) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550665754) (lf 119858445107246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 458788) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 12550643867) (lf 1008892084880637976) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 13825409102) (lf 1630403) (lf 1630403)) (node (lf 140753663541480) (lf 12617220156) (lf 140753663541480) (lf 140753663541480)) (lf 3424633)) (node (node (lf 1368227) (lf 1135039055815114776) (lf 1368227) (lf 1368227)) (node (lf 64327135158293) (lf 108858027065380) (lf 64327135158293) (lf 64327135158293)) (lf 16846250171) (lf 138551552344088))) (node (node (node (lf 13355901063) (lf 963872585778118714) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 1080956277599633448) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778331) (lf 118756383326216) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 12013707411) (lf 774698303697911824) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 102266795671606) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282160193960349040680) (lf 118753161986084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277139)) (node (node (lf 10537361557) (lf 864785690750451736) (lf 10537361557) (lf 10537361557)) (node (lf 1035941177349128326) (lf 15033368672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867123) (lf 118761349382226) (lf 68727597867123) (lf 68727597867123)) (lf 3539327)) (node (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098997070630109332) (lf 778308) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141304224719037) (lf 981891931620196380))) (node (node (node (lf 1171595) (lf 107215269593152) (lf 1171595) (lf 1171595)) (node (lf 16376103060) (lf 837764096744439852) (lf 16376103060) (lf 16376103060)) (node (lf 843877) (lf 9932570644) (lf 843877) (lf 843877)) (lf 3408175)) (node (node (lf 10537312389) (lf 6862963493724590800912) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 1135007169977974838) (lf 12953559197) (lf 12953559197)) (node (lf 137454927306922) (lf 11409063978) (lf 137454927306922) (lf 137454927306922)) (lf 3277149)) (node (node (lf 86441664369572614215221262) (lf 864791188308672536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1974479) (lf 1135039055815180400) (lf 1974479) (lf 1974479)) (node (lf 7986896951) (lf 9002956961756329164850) (lf 7986896951) (lf 7986896951)) (lf 927848735286345744)) (node (node (lf 57728185999369) (lf 116558702215196) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116164759) (lf 1044932977064927282) (lf 135804116164759) (lf 135804116164759)) (lf 2105567) (lf 819749701120606252)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 9297933724652820332584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159866687700) (lf 108858899685446) (lf 123159866687700) (lf 123159866687700)) (lf 8657838145)) (node (node (lf 5301739535) (lf 1008919577168183374) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 9298167914032467279916) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 972858889278668820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 48929945329673) (lf 116557896908816) (lf 48929945329673) (lf 48929945329673)) (node (lf 96718788228421268288241696) (lf 138551351017536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040714415) (lf 557112) (lf 16040714415) (lf 16040714415)) (lf 3441009)) (node (node (lf 6509830161) (lf 16107044888) (lf 6509830161) (lf 6509830161)) (node (lf 8929188018558074372242) (lf 12819005460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615707) (lf 118753161986116) (lf 8389615707) (lf 8389615707)) (lf 105564055535640))) (node (node (node (lf 1220741) (lf 927848737836482614) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594852390) (lf 123156577386536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555817045) (lf 9127100424) (lf 53332555817045) (lf 53332555817045)) (lf 3490065)) (node (node (lf 149535729000456) (lf 1008926176385433690) (lf 149535729000456) (lf 149535729000456)) (node (lf 138001394393259) (lf 138550143057966) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577798375) (lf 606244) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 14698111115) (lf 819747494782369816) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 123159530176596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332403) (lf 13288128580) (lf 8255332403) (lf 8255332403)) (lf 3539321)) (node (node (lf 10773348923201055662114) (lf 92369446043676) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327403610181) (lf 6376095780) (lf 64327403610181) (lf 64327403610181)) (lf 68727732084845) (lf 878297595318222876))) (node (node (node (lf 13745036271621) (lf 1008913531397734458) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550824083) (lf 95669054717996) (lf 12550824083) (lf 12550824083)) (node (lf 1827035) (lf 134149546344456) (lf 1827035) (lf 1827035)) (lf 3178789)) (node (node (lf 12013756563) (lf 1008885487810838544) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 7600923349557583544374) (lf 68723839311901) (lf 68723839311901)) (node (lf 131957033582820) (lf 7248511012) (lf 131957033582820) (lf 131957033582820)) (lf 3408215)) (node (node (lf 103914654638229) (lf 94566053412888) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328513094792527882) (lf 16912449656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936101522781798484) (lf 14496268376) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 734172510832263184)) (node (node (lf 8486322021408760414342) (lf 783712105122873372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 65426915254343) (lf 14497079384) (lf 65426915254343) (lf 65426915254343)) (lf 140754468946108) (lf 1134996726765027356))) (node (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 8265006130714777223212) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 118757188632596) (lf 942187) (lf 942187)) (lf 3277107)) (node (node (lf 954848892909928580) (lf 7895981161854204739600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139101174472861) (lf 131953878499386) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408036) (lf 118758665027626) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440993)) (node (node (lf 1564833) (lf 864793387331960856) (lf 1564833) (lf 1564833)) (node (lf 1843345) (lf 860280996443275272) (lf 1843345) (lf 1843345)) (node (lf 16577781943) (lf 103359059558456) (lf 16577781943) (lf 16577781943)) (lf 963877532305375248)) (node (node (lf 127554691580040) (lf 10469965852) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571222) (lf 115455096930360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056383) (lf 11544059948))))) (node (node (node (node (node (lf 90119) (lf 963864889196724268) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 1008892086491807772) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426882133) (lf 108858027065412) (lf 66526426882133) (lf 66526426882133)) (lf 9445859000902036996286)) (node (node (lf 10537279621) (lf 16107044899) (lf 10537279621) (lf 10537279621)) (node (lf 135801968418983) (lf 116559775957036) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 801722103706828820) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 5838675991) (lf 95667175669776) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1008908579166224442) (lf 532543) (lf 532543)) (node (lf 1957999) (lf 1098971775351947306) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 1237135) (lf 1135009369000722456) (lf 1237135) (lf 1237135)) (node (lf 63227757764691) (lf 74773166489608) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305946681) (lf 118753161936952) (lf 66528305946681) (lf 66528305946681)) (lf 107212048367632))) (node (node (node (lf 1335443) (lf 981891932828155950) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8264961092519480180776) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 1044950569250971730) (lf 1794139) (lf 1794139)) (lf 17248821441)) (node (node (lf 11745222795) (lf 963886881576763476) (lf 11745222795) (lf 11745222795)) (node (lf 11511056563710617518104) (lf 8855274920576303972398) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7852630117) (lf 972858890620960788) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 138548129792016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1153027620231151776) (lf 9298167925027583557696) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13577380161132323242088) (lf 753720) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178869)) (node (node (lf 15101075617) (lf 1080981565829988376) (lf 15101075617) (lf 15101075617)) (node (lf 48933972369477) (lf 81370236551188) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599027) (lf 1098987168514932806) (lf 16980599027) (lf 16980599027)) (lf 116561319460888))) (node (node (node (lf 9597689991) (lf 1135007172595253302) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 8265096200508301541416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 747672308692598792) (lf 68725987057749) (lf 68725987057749)) (lf 3424537)) (node (node (lf 1319057) (lf 123158389522528) (lf 1319057) (lf 1319057)) (node (lf 9224227824150619963546) (lf 963865985822670894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 884772) (lf 16577781959) (lf 16577781959)) (lf 3342667)) (node (node (lf 51131384569877) (lf 1008898681950502936) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 131955757547606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 15570108484) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 30239724216359) (lf 8855193845887406506012) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135043605) (lf 91266713640998) (lf 64327135043605) (lf 64327135043605)) (lf 68726792364093) (lf 864780749122306076))) (node (node (node (lf 756683911430455428) (lf 1135014320964337722) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16443138197) (lf 7084369473998944649260) (lf 16443138197) (lf 16443138197)) (node (lf 12986944728738600517664) (lf 81368424153108) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326245)) (node (node (lf 15944596496389) (lf 7084252365015470014480) (lf 15944596496389) (lf 15944596496389)) (node (lf 139101174472891) (lf 12214796342) (lf 139101174472891) (lf 139101174472891)) (node (lf 131957033566376) (lf 11140628518) (lf 131957033566376) (lf 131957033566376)) (lf 3211609)) (node (node (lf 270359) (lf 11677319192) (lf 270359) (lf 270359)) (node (lf 43435743043599) (lf 1008923972329013334) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549845) (lf 16375513180) (lf 16980549845) (lf 16980549845)) (lf 819744752043212816)) (node (node (lf 57727112241189) (lf 102265050841116) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215151126) (lf 15570821224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007727) (lf 864783498371137576)))) (node (node (node (node (lf 1106053) (lf 1008913530458210348) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 1134992876326813724) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882073) (lf 6376095812) (lf 66526426882073) (lf 66526426882073)) (lf 8658067553)) (node (node (lf 11611119749) (lf 1335416) (lf 11611119749) (lf 11611119749)) (node (lf 1107989974220062870) (lf 11543707692) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892547) (lf 846758098772656148) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 14429642887) (lf 7084387473004291375120) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 113262583201856) (lf 1581247) (lf 1581247)) (node (lf 7449731119) (lf 1098971775352143914) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 2214830097) (lf 105561169854488) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020455122562727954) (lf 945830694914506760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950812216) (lf 1098993765584617528) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212852920344))) (node (node (node (lf 2483101701) (lf 107214061633582) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 105564391079976) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033349713947) (lf 127550328922204) (lf 50033349713947) (lf 50033349713947)) (lf 3285391)) (node (node (lf 13892968591) (lf 116561319755860) (lf 13892968591) (lf 13892968591)) (node (lf 32439015923739) (lf 113261375242286) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 972870983906312228) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 6107389979) (lf 864776894657298456) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 117661569302606) (lf 581699) (lf 581699)) (node (lf 1657395039200706664) (lf 12617023548) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342709)) (node (node (lf 319523) (lf 1080987063388209176) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 1564708) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 972892975481421906) (lf 16846315739) (lf 16846315739)) (lf 123158389325848))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 8855446054063609479208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441861204) (lf 9127264264) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3473693)) (node (node (lf 5570453523) (lf 1135039058432458864) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 1080959576134516782) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 6174474276) (lf 66528037642343) (lf 66528037642343)) (lf 3539279)) (node (node (lf 10478164998020239958042) (lf 783720896249823256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 127008023044231) (lf 14630715482) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846315699) (lf 13288439878) (lf 16846315699) (lf 16846315699)) (lf 3383707)) (node (node (lf 127005338443943) (lf 8264916049926136627228) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704738771093) (lf 12819333180) (lf 134704738771093) (lf 134704738771093)) (lf 114852675792889672121417788) (lf 927848736091652124))) (node (node (node (lf 92368641532036) (lf 954868685058244672) (lf 92368641532036) (lf 92368641532036)) (node (lf 134153036513428) (lf 7084387488397454164012) (lf 134153036513428) (lf 134153036513428)) (node (lf 17248821465) (lf 6936741465019331723284) (lf 17248821465) (lf 17248821465)) (lf 3309867)) (node (node (lf 10537312403) (lf 7822176171160722800656) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021037) (lf 1008906380142968886) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181262891) (lf 11140956198) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 188431) (lf 95665565057048) (lf 188431) (lf 188431)) (node (lf 13893165199) (lf 1080987063925211232) (lf 13893165199) (lf 13893165199)) (node (lf 8121147479) (lf 7969840214434912895026) (lf 8121147479) (lf 8121147479)) (lf 10939924496)) (node (node (lf 31338833158153) (lf 8265006121918684200988) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311441748119) (lf 16375513183) (lf 119311441748119) (lf 119311441748119)) (lf 2105595) (lf 1080956280485314600)))) (node (node (node (node (lf 1597573) (lf 1135001675037114412) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 94569274638376) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526963769369) (lf 945864779774967878) (lf 66526963769369) (lf 66526963769369)) (lf 8658034753)) (node (node (lf 774704907479498884) (lf 954876383787122766) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 66524816023607) (lf 954857687056285740) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 972858889278619668) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 48929945346069) (lf 8265006115321614434320) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 16175194287) (lf 118759201898546) (lf 16175194287) (lf 16175194287)) (lf 3285391)) (node (node (lf 4362346521) (lf 14362001432) (lf 4362346521) (lf 4362346521)) (node (lf 120410819158163) (lf 105012488142856) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 103360267632700) (lf 2056315) (lf 2056315)) (lf 107214597963800))) (node (node (node (lf 4630814725) (lf 864791194952532022) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (node (lf 122060489244826) (lf 666607514057605128) (lf 122060489244826) (lf 122060489244826)) (lf 3375377)) (node (node (lf 149534722342920) (lf 117660831383638) (lf 149534722342920) (lf 149534722342920)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 12616957988) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 14698127515) (lf 1080949679992307736) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 138552290541646) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 127555966140476) (lf 1990771) (lf 1990771)) (lf 3449251)) (node (node (lf 1400995) (lf 138546787581976) (lf 1400995) (lf 1400995)) (node (lf 51133264076869) (lf 6375948324) (lf 51133264076869) (lf 51133264076869)) (lf 16846119099) (lf 756694358065217564))) (node (node (node (lf 13356032135) (lf 963877535123947578) (lf 13356032135) (lf 13356032135)) (node (lf 12550856883) (lf 6715398563727063498796) (lf 12550856883) (lf 12550856883)) (node (lf 778327) (lf 9127559176) (lf 778327) (lf 778327)) (lf 3473695)) (node (node (lf 14161191059) (lf 819734300642705424) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 8264979114614571089974) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004648) (lf 972892974139195428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3293523)) (node (node (lf 103914386186389) (lf 11543085080) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575395639430) (lf 138553498501216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867093) (lf 14093615186) (lf 68727597867093) (lf 68727597867093)) (lf 119859854393379)) (node (node (lf 6715398561535624495238) (lf 7600842270470639566876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134154714497172) (lf 13288333382) (lf 134154714497172) (lf 134154714497172)) (lf 140754468946164) (lf 1008913529384468508))) (node (node (node (lf 1269899) (lf 1135012670153392192) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 9297996777246626889772) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 103364025614356) (lf 876645) (lf 876645)) (lf 3457327)) (node (node (lf 117108525670533) (lf 7084324422609508073488) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980123837) (lf 105565599039546) (lf 16980123837) (lf 16980123837)) (node (lf 68727060930667) (lf 108863060230186) (lf 68727060930667) (lf 68727060930667)) (lf 3318163)) (node (node (lf 1319067) (lf 12214255640) (lf 1319067) (lf 1319067)) (node (lf 1695889) (lf 666607518017028104) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 972875382221635634) (lf 16577880279) (lf 16577880279)) (lf 954852740864573456)) (node (node (lf 128104447402121) (lf 119857237147676) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804116066455) (lf 6375899192) (lf 135804116066455) (lf 135804116066455)) (lf 2105535) (lf 837764099630121004)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810658) (lf 95668786282536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 123159866687700) (lf 118753631862858) (lf 123159866687700) (lf 123159866687700)) (lf 17249050865)) (node (node (lf 5301985295) (lf 1008919579315667022) (lf 5301985295) (lf 5301985295)) (node (lf 35737953443865) (lf 1135001672419835948) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315726437) (lf 7969939277134040809492) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 48932092846101) (lf 119856431841296) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705601568) (lf 927847084408291392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8855513644349823500462) (lf 13288128568) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393)) (node (node (lf 6510092321) (lf 983064) (lf 6510092321) (lf 6510092321)) (node (lf 8929206032956583854226) (lf 9932890132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615675) (lf 115455969345604) (lf 8389615675) (lf 8389615675)) (lf 107215269134360))) (node (node (node (lf 1105927) (lf 954870335600754742) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 131952670539816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057755) (lf 74770549080072) (lf 68725987057755) (lf 68725987057755)) (lf 3522833)) (node (node (lf 9731956873) (lf 1080983770423492698) (lf 9731956873) (lf 9731956873)) (node (lf 102816351084699) (lf 927837188803641390) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 14093533220) (lf 15638257863) (lf 15638257863)) (lf 3195211)) (node (node (lf 14698373275) (lf 837761893560287256) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 131955623329876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 606276) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 7600815248872875294748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933972254741) (lf 127550328922148) (lf 48933972254741) (lf 48933972254741)) (lf 68727732019293) (lf 819744752848519196))) (node (node (node (lf 22541666230281) (lf 1080971125435793466) (lf 22541666230281) (lf 22541666230281)) (node (lf 16308986035) (lf 8043564137036567134252) (lf 16308986035) (lf 16308986035)) (node (lf 1827031) (lf 846751500763332616) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 14161240211) (lf 79172890460176) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 9298023804341949300790) (lf 68723570745373) (lf 68723570745373)) (node (lf 1080992019110461608) (lf 93469628776486) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424599)) (node (node (lf 12684894365) (lf 1135001672419213336) (lf 12684894365) (lf 12684894365)) (node (lf 12175328519691862294538) (lf 8265096221399022469198) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250566740) (lf 127557845188696) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 878287698908119056)) (node (node (lf 8486322024707295297670) (lf 9297942725255005323292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 14496292952) (lf 48934106488855) (lf 48934106488855)) (lf 139105000128700) (lf 1135014318951071772))) (node (node (node (lf 10537279627) (lf 14362894422) (lf 10537279627) (lf 10537279627)) (node (lf 65424633258007) (lf 8855301941074556616748) (lf 65424633258007) (lf 65424633258007)) (node (lf 106994141370981130044981282) (lf 9932865556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875)) (node (node (lf 1237015) (lf 8043555114444149587984) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 12483231802) (lf 12684992669) (lf 12684992669)) (node (lf 13429734148749317144620) (lf 11409260586) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473761)) (node (node (lf 1269911) (lf 12482723864) (lf 1269911) (lf 1269911)) (node (lf 1974417) (lf 12818907144) (lf 1974417) (lf 1974417)) (node (lf 16577650871) (lf 945859281344233528) (lf 16577650871) (lf 16577650871)) (lf 981874338628845584)) (node (node (lf 127554691580040) (lf 138548935098396) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061472918) (lf 6376095800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023663) (lf 13087637548))))) (node (node (node (node (node (lf 155655) (lf 981879287706239020) (lf 155655) (lf 155655)) (node (lf 32438747488267) (lf 9298167905236374257692) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106603545) (lf 6375948356) (lf 48934106603545) (lf 48934106603545)) (lf 2105473)) (node (node (lf 1187973) (lf 16107462768) (lf 1187973) (lf 1187973)) (node (lf 855784546461073558) (lf 119858310889516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876131) (lf 9002812830075578630164) (lf 1876131) (lf 1876131)) (lf 3522871)) (node (node (lf 12282159251) (lf 783705508053106704) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 1080966173204283450) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 9002956957358282653738) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 1564823) (lf 12885426200) (lf 1564823) (lf 1564823)) (node (lf 47834460741651) (lf 74773166587912) (lf 47834460741651) (lf 47834460741651)) (node (lf 66527500640313) (lf 6174572600) (lf 66527500640313) (lf 66527500640313)) (lf 1134996725959720976))) (node (node (node (lf 1597587) (lf 1008913530592428078) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 102265856147496) (lf 33538124898341) (lf 33538124898341)) (node (lf 51133398278219) (lf 118753631895640) (lf 51133398278219) (lf 51133398278219)) (lf 3187075)) (node (node (lf 13892706443) (lf 981901280086278228) (lf 13892706443) (lf 13892706443)) (node (lf 11511308765289750265880) (lf 837765196256067630) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315693637) (lf 1098959680724238356) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 1269787) (lf 774704900767711256) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 9298239982621621616704) (lf 140750441922720) (lf 140750441922720)) (node (lf 1657386792662171752) (lf 15570108472) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195253)) (node (node (lf 1008911880453062800) (lf 117655797940248) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933972369429) (lf 1044916484390510612) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599019) (lf 1098993765584617546) (lf 16980599019) (lf 16980599019)) (lf 117658683621400))) (node (node (node (lf 10134560903) (lf 1135014320695902262) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 8855392010868080934952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 8560036922513145774088) (lf 53332555767837) (lf 53332555767837)) (lf 3490073)) (node (node (lf 1204243) (lf 1135030262339436640) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 981880384332185646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 16375513124) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 10478020867438799962132) (lf 1080956277062172696) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12027736550504384708614) (lf 14362280022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 884804) (lf 16577880275) (lf 16577880275)) (lf 3441021)) (node (node (lf 88859811120682653817520134) (lf 756690507358601244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134704738771155) (lf 12819185706) (lf 134704738771155) (lf 134704738771155)) (lf 114852675792889672658419804) (lf 10940022812))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443220117) (lf 8264961094718503436332) (lf 16443220117) (lf 16443220117)) (node (lf 106390194929471084095537184) (lf 972858889278357524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162407)) (node (node (lf 46731190542357) (lf 85771570872336) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 138550679928886) (lf 12685107373) (lf 12685107373)) (node (lf 1925227) (lf 118758396592166) (lf 1925227) (lf 1925227)) (lf 3277145)) (node (node (lf 270351) (lf 954858784151683096) (lf 270351) (lf 270351)) (node (lf 12322920488879339945998) (lf 8855446081551400173658) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513980628) (lf 15570141288) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878301992559493136)) (node (node (lf 31338833174537) (lf 8855274910680699322396) (lf 31338833174537) (lf 31338833174537)) (node (lf 103367511432038939215052822) (lf 1564780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 974959) (lf 11275624488)))) (node (node (node (node (lf 1138821) (lf 1080958479508570156) (lf 1138821) (lf 1138821)) (node (lf 96218878664843) (lf 6715389554328785485864) (lf 96218878664843) (lf 96218878664843)) (node (lf 66526963769429) (lf 127550328922180) (lf 66526963769429) (lf 66526963769429)) (lf 8658067521)) (node (node (lf 1286277) (lf 1597560) (lf 1286277) (lf 1286277)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 7748479269057321205780) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 14429905047) (lf 102264245534736) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 116561118134336) (lf 1564859) (lf 1564859)) (node (lf 16175194347) (lf 11945836594) (lf 16175194347) (lf 16175194347)) (lf 3309929)) (node (node (lf 4362346525) (lf 1135012667535654936) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222074355730) (lf 972852292678778888) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643491687329514818043960) (lf 118753430536248) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 94568939094040))) (node (node (node (lf 4630585349) (lf 1135014320159031342) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265865949226) (lf 7822284270745919422504) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 104576584825608357357961242) (lf 7248535644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 1135023667417153620) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 116559910174766) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 93464662720548) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 10537361555) (lf 10469212184) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 123159127523406) (lf 614467) (lf 614467)) (node (lf 16175194345) (lf 115461338054716) (lf 16175194345) (lf 16175194345)) (lf 3252619)) (node (node (lf 352291) (lf 123153356161048) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 6375800868) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 1098993765584699474) (lf 16846315707) (lf 16846315707)) (lf 131954482479128))) (node (node (node (lf 13355835527) (lf 927843788759089210) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1008898683561574440) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 103363220307976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3490077)) (node (node (lf 10134659219) (lf 138551552344184) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 9298239972726016966702) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 115454224400420) (lf 66528037642341) (lf 66528037642341)) (lf 3162451)) (node (node (lf 10478164998020038606868) (lf 819749693805658136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1035945575865442498) (lf 138553095848026) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16309182643) (lf 14496235594) (lf 16309182643) (lf 16309182643)) (lf 3408255)) (node (node (lf 100616656707719) (lf 774704905868115996) (lf 100616656707719) (lf 100616656707719)) (node (lf 134154915848402) (lf 12617244732) (lf 134154915848402) (lf 134154915848402)) (lf 114852675792886373586534460) (lf 954870333855924252))) (node (node (node (lf 1138699) (lf 981890282822516800) (lf 1138699) (lf 1138699)) (node (lf 16376021140) (lf 102266124582956) (lf 16376021140) (lf 16376021140)) (node (lf 15101272225) (lf 765693306687799316) (lf 15101272225) (lf 15101272225)) (lf 3375405)) (node (node (lf 117108525670547) (lf 8264898028930557345808) (lf 117108525670547) (lf 117108525670547)) (node (lf 139100906021021) (lf 9298167919530025418806) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943787) (lf 11408965674) (lf 16040943787) (lf 16040943787)) (lf 3178845)) (node (node (lf 516119) (lf 1135002771930857496) (lf 516119) (lf 516119)) (node (lf 1071978770998018190) (lf 9298240000213807661152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 945853783786160178) (lf 8121147447) (lf 8121147447)) (lf 13087408144)) (node (node (lf 57728185999397) (lf 9298023790048298139676) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441649815) (lf 97862910771250) (lf 119311441649815) (lf 119311441649815)) (lf 2105591) (lf 92369916461096)))) (node (node (node (node (lf 1138823) (lf 878301994572759086) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 8264916056523206393896) (lf 102816082649227) (lf 102816082649227)) (node (lf 12691792317210438565912) (lf 108858027245638) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 8657969249)) (node (node (lf 1171471) (lf 963883583041880142) (lf 1171471) (lf 1171471)) (node (lf 31339772715033) (lf 8855446056262632734764) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990851) (lf 81370035027988) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 31337759301641) (lf 864770301345923088) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 131954281152576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943791) (lf 127555295051826) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 6509830169) (lf 14630469656) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 74774039224328) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 945859282015502396) (lf 8389615731) (lf 8389615731)) (lf 102265520603160))) (node (node (node (lf 1122437) (lf 878307492667850806) (lf 1122437) (lf 1122437)) (node (lf 25841409253391) (lf 117659019165736) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126021967331868826) (lf 81372987424776) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3440913)) (node (node (lf 149535729000462) (lf 1135024766928781398) (lf 149535729000462) (lf 149535729000462)) (node (lf 103916399648939) (lf 131953073193006) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 557092) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 14698111123) (lf 1134992876326060056) (lf 14698111123) (lf 14698111123)) (node (lf 1459221260487139394) (lf 117661971955796) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852679251) (lf 12617351228) (lf 7852679251) (lf 7852679251)) (lf 3473785)) (node (node (lf 1466531) (lf 6346436651858344083484) (lf 1466531) (lf 1466531)) (node (lf 64327672078421) (lf 115455096930340) (lf 64327672078421) (lf 64327672078421)) (lf 9298289549712696230074) (lf 774708756574732316))) (node (node (node (lf 1122313) (lf 981891933633462330) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 6862972516317008347180) (lf 12282388627) (lf 12282388627)) (node (lf 778319) (lf 127552476479496) (lf 778319) (lf 778319)) (lf 3490079)) (node (node (lf 12013723795) (lf 864770297587499024) (lf 12013723795) (lf 12013723795)) (node (lf 35738221912093) (lf 837769594302578742) (lf 35738221912093) (lf 35738221912093)) (node (lf 132506789404841) (lf 118753430536228) (lf 132506789404841) (lf 132506789404841)) (lf 3342675)) (node (node (lf 12684861595) (lf 954857684640038936) (lf 12684861595) (lf 12684861595)) (node (lf 12175328519692063694914) (lf 16107110512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936103172250681428) (lf 14093746258) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 89619861536784)) (node (node (lf 8486322024707362447522) (lf 8043564128240474112028) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134154915848340) (lf 778314) (lf 134154915848340) (lf 134154915848340)) (lf 1153060609606975676) (lf 1080971123422527516))) (node (node (node (lf 1400971) (lf 13826023502) (lf 1400971) (lf 1400971)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 9932668948) (lf 942181) (lf 942181)) (lf 3506479)) (node (node (lf 14295474325) (lf 94567664025616) (lf 14295474325) (lf 14295474325)) (node (lf 106115557073053) (lf 9298023806540972556346) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930661) (lf 11409113130) (lf 68727060930661) (lf 68727060930661)) (lf 3375457)) (node (node (lf 1319063) (lf 1008906378532012056) (lf 1319063) (lf 1319063)) (node (lf 16175079631) (lf 105012487553032) (lf 16175079631) (lf 16175079631)) (node (lf 16577880247) (lf 1098976173398655026) (lf 16577880247) (lf 16577880247)) (lf 954870333050617872)) (node (node (lf 11342758024) (lf 123155772080156) (lf 11342758024) (lf 11342758024)) (node (lf 9076798002144061571270) (lf 108858027065400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056439) (lf 878304193461829676)))) (node (node (node (node (lf 1204363) (lf 927848737299611694) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 7084369471799921393704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564376788) (lf 6376095818) (lf 14564376788) (lf 14564376788)) (lf 17249050849)) (node (node (lf 9731956875) (lf 1080977173353726030) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023593) (lf 7084369475098456277038) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852597349) (lf 945837291782946836) (lf 7852597349) (lf 7852597349)) (lf 3473729)) (node (node (lf 48932092846089) (lf 123154966773776) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 954868682172563520) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974385) (lf 606264) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 12953329821) (lf 16912449560) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056095482002) (lf 846758098034458644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332411) (lf 118754504278084) (lf 8255332411) (lf 8255332411)) (lf 1335320))) (node (node (node (lf 2617319431) (lf 981891933365026870) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 11275272232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555816989) (lf 74771354386440) (lf 53332555816989) (lf 53332555816989)) (lf 3195157)) (node (node (lf 1187983) (lf 119859854639194) (lf 1187983) (lf 1187983)) (node (lf 7010609527555859234970) (lf 9298086850338686091310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 14496235556) (lf 15638257831) (lf 15638257831)) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 864783491727163416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 14228062292) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 14093533252) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 7822176177757792567324) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045637) (lf 7248535588) (lf 64327672045637) (lf 64327672045637)) (lf 68727329366109) (lf 878301993364799516))) (node (node (node (lf 9740061023700435124228) (lf 102265521111098) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 783720901215895596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 1044909887320424456) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 14161436819) (lf 6198808649475800924176) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 116560447045686) (lf 12953559227) (lf 12953559227)) (node (lf 1080992019110461608) (lf 97867675353126) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490135)) (node (node (lf 12684861589) (lf 819750793317302296) (lf 12684861589) (lf 12684861589)) (node (lf 99740291233317385788735498) (lf 8265105228598277226574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549875) (lf 14496399448) (lf 16980549875) (lf 16980549875)) (lf 756694357259911184)) (node (node (lf 1384489) (lf 100066027552796) (lf 1384489) (lf 1384489)) (node (lf 65426781003847) (lf 14967046232) (lf 65426781003847) (lf 65426781003847)) (lf 140754468896956) (lf 774711505823563816))) (node (node (node (lf 11611119755) (lf 14631329882) (lf 11611119755) (lf 11611119755)) (node (lf 65424633159703) (lf 864785694508711980) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 9932996628) (lf 1892581) (lf 1892581)) (lf 3326259)) (node (node (lf 1677910035) (lf 8264916043329066860560) (lf 1677910035) (lf 1677910035)) (node (lf 16980091053) (lf 138550948364346) (lf 16980091053) (lf 16980091053)) (node (lf 13429788193594314407980) (lf 127554758180906) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490145)) (node (node (lf 1269903) (lf 1008908577555300376) (lf 1269903) (lf 1269903)) (node (lf 131956429406352) (lf 9127583752) (lf 131956429406352) (lf 131956429406352)) (node (lf 66528440393833) (lf 103360267518008) (lf 66528440393833) (lf 66528440393833)) (lf 981891930814890000)) (node (node (lf 127554691580040) (lf 8855364982673246896156) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798001593970114710) (lf 127550328922168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023615) (lf 927836092177694764))))))
set_option maxRecDepth 524288 in
private def p22894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3434546818e9a1a0238ac7150e511bce38a86f28dcf1c5437346898e2a1a22378c72f0de11afe39786be8dcb1cfc37246598e7a1962367c73d0d9d17ae3a985ea8e131d3c2f547078ea217aa382c74b0bd511f6383847c8cb31c1423e46578e1211f20b9c65702e5195632a81728ca719640b9462b8ca605ca005c62b00150ac618382b085670c1c15942b5860e0ad21f2c45507c90f8e22a83e287cf11541f3436988ae0da21acc32f06b10d76197835c86af0cbc1ab438d86620e32233c45108cd118e228846288cb11442324db7877a36da739c19d1ce536861878da089ff116c27f4327834a0c9a731c1b31cc5396e1878e5a9ccb0cd47324e89833638aa706c61b1c1938962a78e249bd30cac6f44e09834211c2701c3071c11376e1968e0288bf0c4c6ed42478626091a126c31304990dbe22f836e843706d410d421f836a087a10ec1b5043910ce22d843285130c44144428d86220a32147c311051d0e6619a8398858f0c3c16342c1861e0b0215fc30f057d076e0d981da83af06cc0eb41dd83660772110c1b504410e7e19a839e83ab06cc0ea435586660d521ffc45d07fd0ff622e83fc87f711741fd428786220a1a145c3110515097e0db825e844706d4111435386660d4a1a7c333069d0d461998350873b0cd41ce43f788ba0fda1fcc45d07f10c8e186832286430c34190443788b610da21ac45b086910e622d84389cc30cd47304e33833e38ca6f2c45d1bc937be1888dee9d0f0484742c6fb0c8b1cd43224e83840a32aa124c1d503b6130c1244e81998e16fc6604e4780660cea075c0eb1c8e0cea36fc7010dbd1a0e39a86829cff14542994e7d80ba313273dc55906761abc3954e79809a076473bc0a9014a00a219dc32b067539d6246801d03b139ce228861b08cd39c630d8411088e039c49f8e190dd139be1668e6c9caf39bc72b89410526288272bc29d1cad39be4c38ad9052e28b21cdc335073539b62238e668dd3063c16686db8252052a0b2c61308aa10bc1c186e90dd61d343a286f70db6390c0b283e49cd7184c2078447127e0644381814b0ca31a943284e67833a399a217c12d0b460e0c2174da18b560b02235c45108d5287e25f84e09347104c207840513451446288850f093525ce37d87338e6a1cca49fc4510322111c233493b92e6287c49f82951275287e150829b143d25ce1518299053e25ca26ec4bf09b9329e6538da1076236ba734c5ef0bee17521cdc54f073526366a48c81076235621cdc0df0735260e4c689830596256a733c4510c36119c707831c85870c3c1614e6581aa0e72668ce5f1cc5333e66783a907463342667ccd5076a333a731c04903b5398622d845d0731397e26384c30c0909460d882509cbb0cd406a839a9cb716ac1614e078c3a381a72cc3350735395e4ba8291130d1c3e38786338dea18ca72ac333097a0d4a6e8c1b3097e075a338cdd10ce1394e04c823e858b0c3c162424b8626092a728c30d033e0c82727c2470a33146428b849a9c9b10342058b52864f18941934e4b89420cea724cc73189a046c691435b8c16172a105c32f09da0d6c0d7807104150cf6253833c8d5f1bd43574e478d62190e34b86429c8b122424585b69b7b13246de4e43881e119a720c6210bb538fe0cd8e3d813238ee37e86398e3e18e405b4e398c4a06941924e378a120c2c04c823c9c6b1d0c3a287189c670bec718c621064938be28484f90a5138b6307831a9c57114430b84689c53068c1924e278656129c19c4dcf894a373a33cc73d0cf1389606f839e85030c2414046318c621aa2706c3051c19388e01783389c431a6470fc74d0ce1387622884691c37052470cc6f90c971d143254e178b4e169424d41d9836607626dec1b31b79385618683269c2716a42ed4e118a1214aa707c6a10dff1c0437f4e0d833a0c7a705c03b019e00a2704c5a3025a0aca703c50f0c0911c622c84708e2311f438885009c0b128c0df4e03896e010c1a34e018cba18c639f86309bff18742ea4dfd8e26197a6fdc6270d4d1c46388873d0e0937e62df83c30ab537de04a815302b2062215cc047008a00346f882b9031137d62808df38d561c4e39787129be3057406080948c5b18b4394855a9bdf15f4087828a8d771aec39e86a69bdb005c0078deb8186019a6f4c4ab00660f1419e4de78766032c0754de58afa043c1fd4de3832205cc23386530e9a1bda6f0c0eb0c83198438a86409bbf191c38087389bbb05e40bb824b0bfa0a326edc5150495140e340874d0e6113fe2d4843680db01dc04a406b80da003403544758a0611d427f4dd989d21402067c0d1019e06226ebc313049132be22f851b06dd177e1158cae8bbb17742f685de9bab014c0144dd38cd21ae637a86b89ba31d3438b46b38e7a1aea313c6270d6519ae39e866a8cdb13ac3364dcf8b821402369c62d0da5373625983448e1b1354314c6290e1919ee316867a8d6b18a435a466d8e2214021adc35b0c5e19b26e5c6bb0e7a1c42361c60b0a55091618982448c5f18bc3614dc98c221632333c73d0ccd371e05d8dc58dfa370e38f86389b83042408680289b7f042c0838028864b0c341924dbd80aa076a18ec3050639269e208840f0806269a6ddc5f30be20ccc1b741bd835606f26dcc04d00a206226dbc3a5076a327a6dac22b045a32aa6d9c19d0635) (q (ReplayFast.packedGroup 6 0x1a2c77c4f9d85363936081856f038d2d0e4cc8e4d16853e267c4899c9f3706d421b807b026e088424980289f33043c1ff4f97887a24da7cac59b1cf1048e0cb81229f273e4c5a3841513293e4e204840b13393e462b6858c9f1f040c77640dd85e6394206cc0dd01b206227c6c39107ed3e2e2088b3e9f13103c4c94f8783463852776c613032e10547764f859bae17c470a4f838346188c70a4f8185ea3c8a7bfc30f026606227bec61709f2166c21e85cc9ef70b2c7bcc2051d853dde15a8f7506393ac610282cb0b4604b475882b51eeb1a3434d4e219c4208227a7c19d1d611c5e7a7814c89cb1c1438b44e389c611fc2724f73831a38ec77f4f718152074c1254f219e4202da08ac19b08a202e431a8dc30c561bf408a846a9edf00dc04a4f6d87220fea711c45108160414711846a9eb7146c7ad4f6b89e208827b4c03900cd041e08382868d930d9c36486fc9ec711140cb8f629ecf043c1fe4f658e5219ca7b1c4111ca7119c72985ca9ec30e7c1ea4e798c1a39e27afce7704953d7619a84349eb702b41254f59826605827abc16d01713d561c884349ea704ec21c4df98c16063427c8df89ea338542f785f11e893d3e32786929e9b1a343394ec582521674762814c80db00ec0364f4b807602527a4c20f1bad3d1e314847c9e87072412382450bfa3d0a317c36906ce12cc317835c9e8b07241258f43830a0a327a0c3911bc93b2e264805506a90b861708eca9d2302b47484f3f80ae070c26581fe9e7b17ec2ed4f3b8072381c0144f399ca6119a79bc6450d3a08f279ac4c506a93cce2d484389e63387c11d4f2f833a3aa2796cec704350f8e205810508d60f8c795c6dd0df5052607381488dd71bac37c4f29863a0534793c64f0d413bf604d80b69def3b9419d4ecb9d960834192817502f23bf233dc6d90dee11aa080c6231c5103fe08080ff04a219ec005413182523bda097c12f026200a277bc2d51ded3c9608181229e47068c7184f219b86195238bc7170a5104962358e8502491b3604c863d8d9a18f405b4f1f8bde17dc2ed4f1d8c3e16ac2ed4f1b8c1e0b3c7674f19840a33c278bc5750c093c5628683668a9315243024f13833e3c4631183249e1f1434104465d89aa18a432e4f0d8d42195e37f846a8c5f18bc32b4f0b8096019a784c5b305893c1e04c85091bf13c1616d860f06393c0e0c68eff1da70b547694f01813202da77fc4490c1a0d1a765c20d0bda17c4162817f1d953bf67658efb8bf20b1277cc1291def167415a4ef58c1e0c742e68ef38e521a6a778c20505693bbe2d48ebe9d373a6c2944eed88d63a140914517848a092c28b82209dd712bc774c035066e3b9e0df8ee58cca1ac2771cdc508d53b8604c8205016e38dc76fce1f0c693b7618d864702453b6e6df828c9db302741b44639889218e276bc5b5086d3b5607381208c7306447448eaf0dfa05ac31c4ed3825211240c88eac9d4b141c7524ed181323b3e18e8ecd9d6a02da764c5091d913b2e1068dd69d933ae474e85289d8f04f421c4ec58b9a1d2632887489d8704b42d182b49d173a2c05b4e799cf20d1a760c10502453afe09a84389d7b0e442194ebb9bfa1402757c1911d5d3a662ce87350a12081438b8e1f0d163a6410445e38e4214aa296c13d0b6a10e2293c52d0bc6149a75cc18f1d6f186418e4eb58c761a82759c0a31bad3ac630d831c9d5f3a24756ce1902993aae37f86769d53186c18e8ea79c1e0d1a752c09b06cd3a8e25884e09d431c742954e9f8252053274ec6a30e453a6e74a846a8c8f191c3504e9982d60ad274bc3471d2b1bfc3904e938a2a375a748c51b1bad3a3e286823e9d1b314c62883bb18b537de6fb852a9d17370c3264e7b8da61ab271ace350b9939e62e68e538e521be2727ce891b8a02e2725c1eb1985390e39485cc9c5f0c341934e2d8e0a1bda711c62b0ded38760cf8e149c0f011402381889b8f371c7444e0582e61c1a6fcc0b70a5237de31e87229be312ac73d4de3813602e26eeccb70956331a6e6c60d1b6711242334cd1875e31da3a9c515048d1d4615a86958d2a1c0a3a7c03b1bed1d362288de28573005c15c4249836609220b2c56d02c91d2e1898e4e8e8b06cc66847438322387239fc1b31cf11cf63098e428e6b182c717472f894a37e2217c453085d1c7e0178e4a8e03169c703420b80e2082a37ac30b1ca51bb61828e2c867b0cac19e46a58656388a234c17b1bb90cb61968dcc835706ac702431f806e37c20dcc1ab037108f6182831e84130c2c11e41af835e08221afc32f06bd0d1e228846886830cb41a04283865a0d1a0e3c309050506b60d681c6847f0c2c11f423b861608ea0dfc1ab037d06ee0d581ba838306ac0e042538362094a1c4c3051b650c6e182831a86330c1418c4317860a0c5a19cc32b06710cde195833686870cb41a14345865a0d121a4c32d06910cc61988388871f0cc41c7438b86620e2a1b3c45706cd194e35286528d471a9435146958d4a1a52343c6a50d0d18f6352863c82e71c040b9464f8e02193a365c7010d951a5e38086ec8c771c0431d46478e02191a332c6970cc919fe34b867e8dab1bd436a471d8e3e1c72364c71f0d9119d638f86748dbb1cd436e47298e8a1d0a375c7450dd51a363a2868c8e0b1d34382462b8e9a18aa36cc74d0db11b1e3a686c68d17) (ReplayFast.packedGroup 6 0x12bc7e986630d5e3f56257803506713f4e0e08225044e3b5c5e34fd1844a3bda7e7c4eb0a013f36351873a9f9711dc19d4fc9806e3e3a7e3c19504793f1630a8fab8b1a1cec351823c9efb185411e4a7585b629d278dc67904a12f060cc8f1a938b00fc0f189c4972b019c0fb495f852a0a844af4b8396ee07840f18b8296f7012c7da470f837613f66fe84fc89a7017c38784d296ef2f445bd8fc5175a2ddc2518f7d175a2ddc25181c096f73f145e08bd116f62c0c0ef8bad16ee128c7d5833896f73f145e88bc1044a0c3c5d68b7709460ce47e38b7b04522e527e3c6b10cca3f145d68b77035707c40d54fc5975a00d45e84fc38966134a7e0c0491ed12dde5bb8be49f7f150c72c4b7797a22eb4257831117820c4c6e881f516ee077c773cee706712dde01a802f16ed3ef656c829b1631124624882228c6300bc19d863100bd3eee7be81bc9f470a6c1508a64861f0c3c1888313043a3e8c10d4fb98c663ec27dbc0d304bd3ed60618f689f6704147c88ddf9bbe04827d8c04100c13ebe018811903da27127d6c07704453eae358866503553d1e01681aa8d0b3d1c26a46578cae1a1232ec4a30cba06aa7d4ce0103793e9e22b809d02e5235646a829511ad3e96264805503b93e8e244801703b93e8625481c11bfa37627c2c4af006a3e1277bcef703813e7e25983409f37012c1aa44ed80e213b41ae4f8f809637aa7c2c1c11efb198c35783389e932a7c14d89629e2b150c2b34ef981be153c12f4ed7861e0c4c7624ecf94fe0a4c5344ec580ee086a75ac4b31cc701041414641806203a432081be9ca70fa472e4dd587d212f41aa4dbf8e2a19825b3c5431cc92c0e18883130092075254bc5090a510c9e206832694a30c1c2ce87048d031a0434c4a4d8c32292e0cc8ece866f00d419b8ee5037915360da81b3048d15262a685488b9b16742e64a2b805239dc7a44a259bae092c10881cd0935280e04e8f14939317bc2fe85328d93066c04d86c908d5271e01681ed095a271603089c19c0206fa4dec18901b237524dbc13d1dad02863068e52813f027c050802892973ad411e42b38252167415949478c3e0bb42ed493d8c1a10f41a3475185ee0c92292c19b1df9116e16e82051df108be0d180a3045e3e121f2c44902990c9e082856d07c908be04581a301463e047c185251c5e08bc043808908b60c9a2f9c1a30641116e33784f915110c9e03b8fa30486070c1868b6d16de280c4d689cf03162a5c16e820304422c0c2788ef902521a3c34986830c9e3e740a68aeb08863dc45b3845b1f3508be29281a31f06028c03b8fa31f1e06d4186822f1c2a0c9c19085ef149a230c16f82f1044212242408e6309ba24f2117c08b045e1d44305852503463e0c05180771f46090c0e18f8f040606d41868e15064e0c842f785ed0be60b2417982df16a6088424484810926398c26e8947138628a40c58ef914561a3c221868314963e740438a251ee23e6a4a3c2a315a51d4611785251f1e3e04186832716e229441518d288cdf0dec5aa422f8a4a3e04186822f064e26c2117c5250406068c18683270642256416482f305be08bc499897f1f3e19ba38bc24f0aa209c2292c1a30e2e3e0c7c782031f020c8416482f305be0bc429289b70ea2252c27c8946936f14940da80771f1e068c0518fa31c2a17bc19082f105be088424484931cc63e0c24084dd05e60b2438b82031f022b4c3a889bd09f226dc49a49bd936a26cc2688c57137307b466149b783223bfc27c86f71f3e2602292c1b500ee3e3c0d180a31f4638542f7832105e20b7c11084890926398c7c1848109ba149449ecdbf15a51496292819103460c8416f8e150c0e1c5c7c78f81129624f42248a2a8e3312bc19d452580ee3e3c0d180a31f46385419082f105be08847c1848109ba0bcc16485ed0c0e11441018f81138e34a46df89c9137226dc4e283070b3a270438c83750a4a26f42c085070e11398e01b804904ae398a292c1a306420bcc7c78f83138a385430383750a4a141c4de49c18b3a1a3439482b51efa049c21c89c0938f271c529cdbf1a511c5e045871694570b54762471794561c5c69449df8346273a38bc0891f06277c7d081970346080c38b89cf85be0c8238bc717139e13e416e8a08939f29cc16a89ce8e2f3e9427c8a730e2e273a515c9df1f42065c0d180a300ee3e8c1218f8f040606d470a83210bde188c16482f305be0bc411084810926137451582971b7e294c7d2ca09160e1c5e2248ef902521c5a6dfccc503de359a529c4f9010e29a47b882569457183450c8a2b138e294c22484f91d89277e7d081a3014601dc7d18243040606d40448e15064217bc16f82f10442124c4ef8f711b7d2b4e6268d2703e232ca4efc1a306420b2420a860d032e070c23586fb0dee1a0c3458f9d13be3be45694fa19f4a3e82343c6870e053e960d186071c293e860d180a300ee3e8c12181c3036a3e847b88e15064217bc16f82f10442124c6dfc08704af36fc014825705153e8e12585f1064a0b7c17885169f433e040cb8b5b082a11ac37d86831f3a2b9a705c077036a382a7cdc221092606d401480d91f353e3e0d18e15064201dc31182f1014617c412581cd05be088424080c309b60802756c191025610fc7568466924f0a6c7c7475192a2249c4ae812903223bfc2ce87509f3f))) (q (ReplayFast.packedGroup 6 0x4cc1748255058542960d981b7051141868308120a14712e426d50a184ba0b0a650c6090aaa163264ccca1074a326284fc6030c02033c07d509d951a25542098a84a07704cc72d4fa3807603ea7a8c33506660fda767cfa31d9d3cfe0db83350a9e126a234cf51039211a232bc657124e3cfc81d509b85ea0c8a4abc593152a255a3c8c78f0f22126a409c8111026126a406c80b101a126a12cc2590515426614a903a9d0f10440cb80e71d0e24fa7efc1b503663f7a2f0cdc107f9164e209840f12b1163e2c985e10b1d04261fe810907ed1d262cd812b0b961d240a55097820a3b7284ac1c303f1424e16c82a10dd93c361508f0ca1230b6c4e6414f81ce053a6efcddf0b19423e20a908d8c2611aa845c01f003202ba844ce8708c9421e12a8deea08f043c1474f3985e63c4a2e7c18b0c12112420a8f390b9d145e823851694cf2a6414d8a6691df065c0c988ee9c333864233508585be420e12f826ea10305d421b507f96ae104c59e507d88920b6c821507b81c20f52084c109073941e60e481f8a0ef05f414750238206408a74fc19105a23a7a753c61b1d4e0e2283ac6130cad0f9e2b683e68caf065c32b50738c2e11aa838c1030241195e7ce84150cad41be0678110a0db105458c506b8ade0a6c2c84a958822105454a45bb8b761c12834c423072210821a4c4b70691017e319805ea0cf043c1465065806a06fa7ddc0351f75418e0c7815185b61bb20a7c14f02c60542704c4191c1141860b4814aa0bf0d4c0548244a0bb2c5c571829313350ade15b826ea0b701440ed4edd832a3b72825c0752095416602383fea0af01540ec50559336414e5ab841516a1411e05290468d0318540ca86809f133e2c7c4505187220f3a7fec4151ff9413e2b781031c0941363098197082a11aa4d5c00d1355412e0ab80949d831034760436b86d601541a948e1801e2382824c2611bdd30fe54682a114ed1a067ce86810635253e14a894e8d7300ac61f46698cd21ae46ed4f0d832a3c32823c07704894116743846a9e1b105478650439ce6383c1c44f0d8c363c341c450418b4638b281fc01f012940f60e4828ca07715bc2c8503989f22c6a81bc04b1ca9376619e8df31bb13f7e051824491c3005c03341b191c223cc16a8902801706c4005470f89521c3a730ce611fbd3ece2068fb2945715345154a258a322892092c1970249388e0cb8e22857308c415c44038876100a7cac4a11dd11cf6304873c9ec710f47ca4337895e0cda1f2c19107c93b463068f629d9318647644e9985a63a62581c1991da1059620481648e8b2c0c3a249a7877640a23d4c1910f51268e4d189a6a02b066c80a46eb887e1baa33dc4090cf540d601881be9c8f12847234dd9894e37627d3c30b1f4d3e2e20a8f8aa0670664780463985ba18e2754c19b1d5140c60fa9026a033042c80c502f85ae3ae2159c2d505653c161e48e52928f16ac4a34eff831e3c1238fc1911dfd0cae195871e8713186c1c44b6787962d9a816d02d205e218c16687daa05f0b3c16d87c0a05b212443a82d50f8940ae25086a4a05312ac19d4f678afa3d9a813c4b1143d409625c84bb0c091d460cf87508e7b103c39e50238ade0a02810c07700e6375a80fc391026a10da1cbc5ad072d40760298350872f04d41cb8436a037013c0c45019839e0a324dcc1f313713e460ca81208f5310fc23347a78f4e1ea424d48d1831e06640ca88d096cb10247c849a7934e26bc4d3840716c9405e17c8f22a02b026471d8e88a02713e43058528a023026c2838368a01f06943128470a01b15142b3500b80ee0882804c5f10bf21752803c5ab04aa0bac161817d050d1bae09590048807100c21786eb08c924f60cd893ca00b06440a65003852a0a4c4d74f918c263e42800c7030d46383233dc613032e19ec1934fff82be01dc1188f4a9bc301240334731806237840df46d98db21cc27fec6131d593fee35c86629ff3046c4c94e61878e39827fbc15f1e953fd66df81be9e8f07c47a34ee7806a3b9a6e3c19b1b8d2c062138b009fe7067430d823d1c1e39ca7f8c9fb087e2d4a7f7c09b03363b8c05c400b865e3fb4066800a9fdb109c7e94feb88b2117421046d3808612dc1a2400b8da6002a4e0c105032e102c3068e8708cd26c635d833c86bb13a436886d30d7e1ab41ae8003067918b6274842706ad0f864e08fb087bf18b4356436587c20f7c1b283631c0926ae00b809493530a2c146825903a3074424d4931926226c44d48449135526c621f844313613c3e04e8f0e8dcb105c37286a89c4302742868e209fd304ac3a14ea18c32141c0cc8ea104793f9e30b8e891fcb3a542954ea19d421a7a730c5431cc1389619a8e248b9f18342e74fe38c3e38227f0c2db05aa25ea29dc53b0b3a094a7cbc1b303f11cf622884450aaa1cf44b9858c9cb70bac72d493192623e5c4994fdf81b20f1c72c46d59fa619f636a867c9f3316a421945d78bee17bc2b185d69e5315f47cc4213842604e415f4ebb9cf60cea38cc0350e312f367e6858c97372f445e68b9b17592f1e75d81be97372f1c5cd83c117c12f9e0c78f28978f2f9c7ed8bc69fa312bc01a8fd09fb708c476b4be79fb62f9a7e9c0cd1fa53f76257803503813f6e1148fd9895e3bde01a8ef69fa714f41c64bcd9fa62f327ebcfa70e0d3f4e5d68bd1006a) (q (ReplayFast.packedGroup 6 0x136a89ac4bd09b544ce2848704a263122c85f512f87ae0f442b0839e990332046a18d65078a31f2896c3c11a7d246e5958b3f12362cf45878a3509a23a82895c27304d2151412f41e59a4e079465951299a8635541d88c7ca24f17e42f68532a24b0bd4891c5650bb9448617f85dc9eef038437441638596081430c850902c608240b3816b1eed058e3398e1f0d1a1a6415a81631d6d447e26b84d91c2d35be25783b101961902064c0cb019235ba88ec2f11c71446e51389bb059a28b288cc6170c1a2c9a758c19d1d61059621d8164a00716ac80148e583262392590c6111641426e310909aa0470a6c8114ed98a1a3b624d3c02f134d419e2be9066a0af132482b51178b623afa1b2c45706c926f619989bc81ff040c07f505980964162043c0c3010d433e867907299d733ac0f08cc29f9b2d445a5843f13f107960f28ce093430a7414f89a09dcf184c23346f182fa10da355c6f10d5533462578ee6931b3f34668898c9903445c64083bf18ed445e1e183c11a91040617a8100935f0a7c4d74e978c2e3a5c2944a13945a284c51f511584aa368250ccc4d1a4e07ac6704a1385422502507ca1314320a545074939942624e41508a18a113064407390889d3b3a7475b5113877e0cea884c56508453a7674e9108a20f06d41194e019c0206e2532c29f0532299262fc1ed1885311e139910704d5311662281ef03c2311a622cc4518bd44460f38ca88987130c0ec4c4583ca31126eec3c921b136366ee8d89895a12bc6a44d839b060f141d88d8c9b0736241d98d829c9733ec1148d5e8973392c62b84b91875392e5698e4b19512b4e0f881e319d526e656989b918ae07bc61d4fcd931a0ecc1e28d3e897307c40f28c42818314dc2ad40878182021c25c8fcd09c143967338868a1a3316461d822918913f362fc85f11f99427e6708c4d03c632ca6aecc431876078462640c19f02021c2fc85f106f6434404485db0592108c7c48c531aba03040f88cbea10713445a94fcd8ac617522afcc53197e07c46ae45118ac6157c288488d911a420a736ca3f147610544a040c1945a28d451d8e6d137502f651f8a35081e28ea043d0e521a20dec0ef8089010e3f3405e80c11f12427c6af8c7b1ab632fc86e8ee51a82198c1e086af06793f361be8fcc99ef13a467b4c6798ce046466550e586f64344211454f8a9e439261cc03118713b9625481be835700bc8158ee5035543462fc85f10aca17526dacdb521a1443e6618cff0452359a7e6c5f90be23f342ea50df99e608a465b4cf5997208a467a50c5a18a27ac53b82d115e936d66da8d01044e33127e6d0c9040124ce4998fcca1a333c469b822919693b3e7678952a19f185c7f250c5a18a0b5c1668a6ea18b272c16589e4929f3b3c4a7895aa0070bac1624fcda1aa43125a3c6151f9a08f2576c2051e1d101e86790d1167e101c5a34977a0062bb41508976987f30fc4aa4f8b832a063c49748438f3a210a446c88d21be1e7a7c4cf891f162662886c6190479442e6a0890b197d21ce1fe8b428f3b21cc150879ca21318642944cd199a231e274ace950a4d441e06980faa20b081411d51039f163e244c54e9b8c2e3a6a880c415162905260c58148a1ff067430d846b1c1e3d3a7d5ce9d1d6d26a630a856f20063eaa12cd0a513510746852810f20ce09640e850fd93ee105449750fb951210544aa50f992aa039c5424933a1aa06540c78932a1ef108c1c98420a1eb08341738232a1db1a8c1c44aeda0062bb256bc29315ad420e20090ec9087210c3d84af3a10609ca4dac9b505262bca879c437162543c62aa840f088a02827e6cfcd0b1d06b603381fa8087010c0d64db38c1210546d950ef82ee11c2876c5e1168523960ca818b11c943ae17382c4a1d3067423550e78e52171a872c0df0739438e1788322a1070b9c84150b784aa42dc1614fbb81c209ca485c4af1f750d26021834891bb00dc03348d591ba2354150829b1211237648b88dd0526242a7d4cfa900c13e2e7c48f8b08262cea562c40b15892b0e20a840d158525ee06a83ce92e325ec14a897090e71e7414a8794908721cc149884284270b9c12a8212a1c3108c69150df882a220286ec0350062325228ec48f092a147286dc6150635436606a80fa84170aac1054b218c26185459050d7962e2d5c150899aa1ab06740c881971259434e80c8256a1a3104c2068b36a19f264c4ca8405133943362778222a1973d9c5a150c98962428a863c99905422d4a7c9c2a116652d0e7c98b428bc33d442f050c59316062c4f650c39f122d0a85dc6150c322d5a204c4091561180630185f90c0217c485d50c180ea01cc0c450bf809e0d4a85ec07b031142ee72f81dca173093c7014e5b84aa396c85bc17d05153e2e7c58b52a16b007c07d4ed18b3a0b4c76846ed8542104c37650898822111c84450b385ea38e2858c0fd051d3d367a682b0a083114482087a8a15f10fc095874c9c330cd44db88c0906f112470c83e48ff71b7c35046578536195a3cec79d053620da260c7fd0ff6126a1b5c4c106d5423e0cd846aa0c30bcc71c46ed81ce065416d844b0dda1a7435086450c9e418254ac1030ade377a4abc3810dba0c9a32bc197211e25cc20a86130cad164e2c9895b152a2a622c9c59312ae2a4a856c5f90be2176a855c381064d42a60cb873ca14f) (ReplayFast.packedGroup 6 0x35043f482250046124c19a8c9d19a6335466b80cd0a7a109c667838d0dae1b4433f86bf04a613b415482211959327664e83351ab60ea46a94c9d9ab6353c19a8d53192b00d42578e74915f0cd464a83d1193632746518427075222ba73acebb1fd9358625790649a9704cc15f438f88aa114c1c74d15864a210a457c335114e342c7ae91ab086622bc0ba85ed08e246c2673c60d215d1fa66a08f85197d13f601684a909fa06f21f0c3e510390e1e75a86a6870b32fc62983330fd2077c6a0802f1a96010419a8d53095e348c0fb8faf18f60f8413a8f2910fa0e146b083af1dd50e166a084af066a354c77581bf04ca0e141c3865b1e3634521f0c01d091a20e40ee83e505260f823f4c7e91a46079c6738e7507ca0a743d051c9894e1a9225bc3350bda188421988c0808712dc02151c7908e3ca445b51b5889210f48da4607a366181c3ee43e587ca08bc43451c581ba1efa8e1c0dd10d1470622b87a2a37b1eac4db8798a3770cd442689b710fd210684d88688ef7210479488b28ecf1d9c794877aa37305d419243e587ca1dba8dac75d23561dfa1f2c86901ba0f92802d005118a185c46550058c22184c4614e7f866a1bae07b83d08c93064c8274607a37623221f2c8690046005404a87c907ca38bc28d837f090a12343118e7e87cb4474234818d05c2146c324860710a220cc04d83e5213621921f2c4510e3e1be4381864b07ca0b248de879910ae04ac8c143e587ca1bac8dc4607a36e181c21f909b05e246f4460460782520b84013849708d2097c80282c90c0e1d0c0708268a00b04a40c690050c961be41a386078c0e438a324c469031a0b8428d889d10b6210422b809b060e04a484d88c9236a4614324862b02061eb28dfc7bf1e521f428dec3351eba10cc0ba85ed064946ee21f88c0a373215c0938f5ca36f3b4c38f47499176216c16a8748a36b0cd487185ed086646ce8d98443089222ea8d9c7d5087a1f4a8d8d1b10896112445451b18f9e11143ea51af81ee0f528d6c25504d53e662b283ce9a170cd47cc451b8a360ccc056836e99b705f40bb81608a270ccc289836e8bbf342c2ef8cda9a17089c1168d0aa35704d47ae4edf8a4a3b7c78748ad882a22b28d4c333066a040c082854a995f02b4657454b907a3ca445243998a960e6236cc56d05420c9c36c858ca34f067c17981608d0f065c6d98687204546961788ff4856f0adc139506da0da261a8d1c2cf21e146862a3839c8d2b1a541594e798892064473c519f81be3792108c211046546761de8eeaa337150c1ce519985ee39428b6c1b500960ccc01b916c835f00140d7500da01a09a28cbc07f2169465603b8232a327028c1255191832210fc1a3508d833642328c7ca1511ee01744aa50478afa411a7d8c11f1f614636245848309b5462e0ed8dd1009a375a7dccfb90cc546260c7910d0d4218ec0cc8efca30f0b3475c518582520b540a64f2585263c9278bc45d1e2d39fe2708e7e9e23122c24184e08a93152412f42b182520ac21cac19f1e2104de09b8395086902ee6778d0f0556346205ac0b502ce02ea675c6110d3a1a7c399871d19d616428c1c3090206194a85ec60f0256110c5f350a181362932837c1e703d616427fac623064516be2d790a09fcb0be48af4631894218c274ace951d113d9627c859d040a17247b28e369e6f086c03c90bc9dc307840f18c4c98bf317c6704ecf8a1236b630b8fe52285367e0c68ee09b3b065479b4251819a09426b9d06f03113296247848709b5253e4a78ece99333d9c82b9066929f0c544a743a7874e32946cf83b11b590e9e64c83bd074e367246dc1950332236a643c291038a3382060c4ad1fea0302641cd73190e0ebc6414d73878a0ec46b951818c4614ca8bfc449032202828bed1431c1e4432217c441085d45de1318dee827704ec8bb4f1185ee3c42779c5cb1de6436a7cdc4bd1f3545ee2588566a2f345442a1853f030e0fea8bbc13700513c9e793831a8a0741ac28190228b5b16b42d8849a804b004c01280faa16b003c85a4575897615d424d400388ae114c0015175877e309a8b9c0391e15459e1ab9167089945c600c80fa80071adc31386bf0d4e0d640018338889b114c228844ca2df077c668516d80ee00a2226c5bf089945a622a845102360e9c20b91690d9e1b8a1abc45708a613a41ab4f9f88ae11547cf516b83de40d273dce7b22d3114c22a80cb0715459e35986ee9d6b189c75a516582ee0fe28b1c041068545861d08fd884a314f4128515f8c420c8a754c44905b63aa2753c19d1d4d455602a9154a2bb0c042ee4db99b7207728aac4c906a53dae2bc83fc85770aec7b54247a2aa091a8adc489090213828acc9bb00ba24ba2a3c54b0a8e18128abc5750c0a152c1ff5155814a08828a9c4bf03b545462a0853f0c09453e0c682dd029945362cd84410b8d452e07680f31ced45260cc82cb06393a3e04e8e8e8a53141c29451478ada10342c85145820a15b430a823d0d3a191436e87331f220c9c1d9858c87cf041420683e68c8f191c88651438c2e423a8a0c611211e1bec37e87330e3a1624675c5e70a5507a61508e0c83cb079467581ef03d232a289fd02509b51d4689c84e28c4b18943a8513d9a4a34a42df8d2aa277066418e46718a1214a4338823e9297252c05b513983ee12fc26d51378916)))) (q (q (ReplayFast.packedGroup 6 0x1ecc2a887dd0c26065c22883a306660cd408983e510d220bc18581510e72050c14d88471e5222dc082904d0dee0b148578097013202743c488a31b763e1a162c30b118212dc7ae8f87024e1e2404c862a82a31bfc82641438c260e8c19983350285044e309819707460ccc19a82a10226050e2c68b650ade471a089c3a30e721cec37f86a30f520c6c70c82cd10c9038e2a883a1074618341b2851306ba038c1f2811302861e343dc87cd0542163439c86ff211e022c3ae414387460cd416d907d08921e9415085950b3610cc3d54113866a1f6416d84490f4a16542cd8433117d038e1b285130c1a154423083a3066a1bac219860701c621a486a8e730df61be438187330e521a8c08987d9117e0b6c36b41138746044c3c687cd05421632089c2db02a21b5c15087aa81c70cd421983a106ba18342a884510746038c16482c50bde188c08987b10f561e343c987af0b361ea416a830b0a121bdc382856d0ade21443ca41138c460b2419a84330c1a11441d18497090a124c246819708ce1bdc3fb82d50286044c409882d11964054045878482270e8c0cb84670df61ccc2f7811316ca16342b7883910a30ccc19a8f29216e215240bc333066a205c7948822822717bc14d811310a2206485b881690a317bc1d1830b0e9a025c04e8dbb10a242dc41d47f78fb21eec3e987d70f9a0c2c2cd9132858b0d7416290e30f710b161ae855101c60b24011849305aa438c192821f0fee05d416246eb8c1a154423083a30b2a17b43758f5d0c0e1e94164885d0f561e343c987a903220b6c37e88691b8638a4780875890bb15442ca87a5059217b430684510746065c23386fb0dee1ccc42e82db064621a242ec5f90b2a0e8c3ec87bb06161f342c687050b120a8428484cb10d246043eb47cd86660cd42b6856f237d1bae2fc85950bee18342288333066a049c0be817f07fe0dbc37584490f1a1f643dd87d10f9a065c18581050ada0e32375c3330bee0cd40be83ff02ea17b42ca855107461e942e788691ce60b6c37d878d0fb21f4439982a116c9173e164832486bb15441ae860d08c211441d18333066a11248d9878d0fb226dc7ae8433032e1f0c093817d02fe17dc2ca85f9060e0dbc1ff87cd0fa204142b6838d0f760f9484982a117990e362868fd686bb089401184930dd60f94434821f0bbe038e19a87a50b2a16742cd85970866215c45f87d30f560b7c2e780e31b2636546cb835d07191bae1d18335033a0b6473980a10df21c0c2ca859b0e521a8c21986eb0f5514ee1d1867f0fd1144e1b2855101c246ac29d843d115a22fc3d5851305b23c32289c8ad235610f430683e510d220948d3817f0266022442b91b505a608147b28edf117a144c44c453b81c218341d180930ffa14ec233819b032e02243ac453ba356183437c87030e521a8c29d81970dd621a417991a702663ebc27c8f750b960b4c789885c8dd70b6484986d7117d14ee8d587ab0b36172c16982d90f3221a4213c133234d0d961d08365235603dc29d86eb115a324417e8426915b46ac21e809310111bae8d5860d0aa2008c24982250dd610f445f87ab032e22b415083e510d2209417991a70266215c102821f18d922b61d18333066a3ecc54a874991623ca441f46eb8746324417990e48a7746ac30685510746008c249853b044a0b4c16c83e510d2087c8d3813310ae1e642cd843d032e31bc233822b0dab439c37c453ba356024c213c809087a1d2464b43658aa211841d08335084e0f341b282c904c61bac3038c9f190a03343d2859b0daa14ea3d2c3a322fe02840cb878c8dd718341d18333066a3d74219817d0bee16541ff828b22fe1f443df878d0fb204142b6829b032e377a1b2c60d08c20ccc19a86eb191a322c5cf8c8f192211248d9878d1eba10cc0cb812702fa05fc2fb85950bf20ffc1b787d106ca1f32375c4610dd6181c63e47499fb231a2375c335136e3d7421981750bda1d2416786ea8e931f0c16d86eb864a21a2213c46107460cd43f48427115e09941338d751ada11248d982d3136e1f0a1d1c333066a10041d18f291ea20fe42f785f702ee11c42198749115a1e941e783d10dd615941338607116a34546bf8d87064a3334257886905b23bda45ac7490f66105446746eb866a10043a488ad0dd61e92456ccd50e931004199833507460fe40bb8f510bde11c43d688c5082622b41e787490aca23223d3ce3310d11d2619a840107460ccc1fc81771ea217bc23887ad118a104c45683cf07a2099407085510bee10cc0be85b90c1239fc30387d504ce062c16187488817141c74e43a38802125c2428493091a41943d383a31cfe22d420988a48747100420590651166403c4348493091a121424b87a7066a1f441d183a1079e0f4445a856504ce099415088b705b635e46bd8d6b1afe332464a8d7c874741943e88493091a121424b87a7004e005419a88a501f6039c6db8c970746324a832c7a1081a223a7f6ccb31216346a66ac41119a93ebe2e38f758b3a166c42b4f1b860a0c2c1f288269d7722ec4db885a9d6b18642954e758a0e1424725c89d0a36209a456c8ad1151354e04d877699ab103c3d84cd3a23a21a2656ce3910d1328e28d88208f4b22b43d24c9d90ee146c40e440b90fa102c3d046d78b36183c2e546d19eea0aca33fce4b197d060e0c18604884f) (q (ReplayFast.packedGroup 6 0x4041bd853b0b03038c1d1801d002a107c1c2453b82020c1c43f85a30a760de40968453111e0ccc19a8f290f42222c3b788390c22141c04d86488a970dc443b453b90ee0dc408044cf85420d760ca910c8653223c0718333066a152a080c88f07460ca408088bb06ba1fa4201c0e308450d76309837311320d741be877e86bb0e8c84786f70e06387c351914907ca2bb441241018652040444142c581c621ea080c0e310f60aa40718023092610ec08080930442108c1d187e91a12335c1148db082031f241d181011cde0f92080c3a3111e05941b982a90046124c111853b020239bc43441018322223c309812d0b46114c183835d02020b121aec3a3111e0f843818191025a114c1ae881f102e026c8c1879286bb223c309830701c60e8c1998335013242bc07e840306ba1434820856907fe1072201c3a307c21c0c0c88613025a114c183856f2306410428687a2858b1dcc3b182c5013a143482787588653222c802888f01c60e8c20188a711760ca444c851b06ea20940a1877e86531144089830707460ccc19a85070b021c142cf85a106521f4c0c88129127e1c0c26783e5104a02743d58e2323061d22267c3a31cdd0ca628387550b721e9c1d190e90e061a8c37e871d033a0ca418e8e9b0a560b2c26684cf0e2116061d186f7127e43a43d387d28807220c802888f01c60e8c201876f06ea16042838509112a207c0b2843b07ca0d7414a8ff28b03038c2c0887a8a9715b42b7854a8b0340142d18453060e223c1d18333066a059421d84630dee1c142b788391e5221f2201c12d0b46114c183888f01c60e8c0cd91430dee16042b684030c0d16061d191430dee114c44780e306660cd42c088a51e5220f42b786078e0a141c2848ca3112916061d191430dee114c21d86070b0215bc38285070a12225c28d88228b030e8c8a186f703361b6c3828fe70b0245f40a183e5102d181e1d191430e061bdc0cd8333066a181c36d87050ad20ffc07e86530132026c34d46db8a0e142434dc35d0a36205a303c3a322861bdc0cd856f0e0a142440e83e5052a45f2246c2951c19044e19983350ada15bc3a440e3911e044c44180e30f42413437d873306660cd47948613074620e4081829b091a03842b7858d0aa20f522e4c2f50bb1141680090e8891b065c82240e38226038c19a84211f31044e08980e30c3e21f4199833508324594238411382261e821f0c6130f51044e07181131a1621fa089c5c90a0a038c24686450d3a044c34d86070c2a3f1a089c3e102261854150823c8227041422a8112891b172407181050a0a115436f86db02270f9443482f51c720bd431083e1092e12140118493091a1f5478d8783104e04ac08986550cea438c7188ff5043e20340ba88c3200638dc102885a8db715941d1833505421b6a36fc3a301c6159408283350d36181c36dd07b1f21181e30380e28b93038c2b283d908c210842e4469b8542181e7c088688b930cd41e745139d0a3b9a1c2c0670709141607183350aca46ba1f0c18b03261d721b2c2e31a95081e6778cb3045234a20a8c3350e0a29442cd8eba82970b9c12a826881ff0ccc19a856d0ade1dea071c0e311060dec07f87c90746007400a8067070a10644498379040e0cd48d580f702960f540a887a103260dc43b942078c1618244654151a356052c199836502a205fc103850506de21da103d1ab0296081c3b780991939081e8d5836507c20d9c103888f0ada21f20a8c551034205840a882c905fa1a6c39485c906e2227c27c8800884f0ba47ac43e1860a0c1c18583e510d2109c40c436788aa114c45843658b3621fa103d1ab02960684382869902a2049c70283710f46041444b4151a34e058443482c90639052e22b87a1111e222c43e876f10fe0414304856d0a0e026c0c9859b02961c1c70286df0d960c9c216836682970c1418583e081ff224c07180ff110504c615090628227026c04c8e4a81ff03fc045837906e2334c16d8877111642843b740ff8282008c00a837b0129039619a91bc81c71e84449811301c605441b283e510d20e8c224860d0322119c37b868b02821144194814b117e1d54412830b0a26038407286071eea215c16a82b3026204a422d87a50a72081c40480ff05e218ac2f980990efd181e16f8607107e1a1c36bc24f04d9181e16f85cf84aa09b2289c3a3089218340c884670df2192c37d864506660cd425b88570a2604844e081030e91144e16f829b235a20fa25bc2d50db5052e1d184490c1a064423386f90c960cd41ea8f5d0866038409381750bda173c0a5436587461124306819108ce1be4325833520fa0a8445f89b710c23ddc1ea415182a20b2430683a3032204ac41b41519f7605421aec333066a20ec7948896858b0ccc19a876682a31834224812b0746064470d84668227038c19a8113235e1e32089c0e3066a044c8d787d88227044c32286fb2099044e0718333066a044c7948151235e11841d187d1020a048c02b842107090546449802309260a841f2886901ba1eec0a8875d1f0e188c2f987d705be0bc43e182230f72081427c8d0082a31eec011801501620544178809482a30e8c7fa87d7028738fc8a1411382260a6c8e288428227065c19a83d50746038407b812102061efa071c55101c61ecc4678113209a1bec39981430542470a089c0e3119e) (ReplayFast.packedGroup 6 0xafc09982c106ca0e340d9848d0926125c25c8c870f8912e61c68365036e06d415f8133091a124c1608497038a04f416d886f088606cc6744497906a0b6c3de44938fca0b6c3da448d86ca04f40db81b5057e04cc11987f9100e42f43db42c1836e06cc0da82c1057e17dc83b43658be60d92242c1b51b690d961b2847d803606cc0098b9488cf06dc0d98289050e17bc192c17706490d96883836488c70b5422481291d5d0d961b2876d0fce01743cf43659122004c0108389012a06dc0da83650026006c034884b071a06d416982051895116e0f081e300ca3172220c4d10a5510ee30b85071bee1492217c3db0ef1107621d886c84f70abc13c827b1c09102e2b4828e88070b3c3fa43e587ca1edc16687f487cb0b2c16b87c087c3066420543a3859e44ea1c6c81b070b06cc0da8fdf0ea6006c0d9801300ce0e1424381b3091e07dc26f43898932121c24a848f09810e1625c81fb0fcd0e0e17f910682a315947198024827b04f40a84367836e06d41758da086c717dc2f782df23720b0a19ac0130036019a199c2fd04e50ca62b781030c8a1a0c39981212046163418dc0e10e2d0c261f48eca858f3ed40618ded008e01143a742c596aa27dc2218b4885770f041d88d8a8417089c10541718322063c0c6891482a306dc0da85b5058d05360c7818d0ed504c608c811d18a5044e0ca86471f2103fe30d850481cb08c415d40e383ea137a011c5090045009e7708c5e8047070c11f401d8c1a119a00ac01d002a1f24011837d1115008e1d1888f0046220c01391bb07c21c0c35180e501c60ccc19a80ff0fd21ff420d90171e5221a4246883881ff0e8c44780231106009c8dd83e10e061a8c072902f1081007604480158046038c1d1801d002a108c1c2402386f603940138023002a21344a380950b56187c177903b034204cc2ec826502c1039644980e5058a110408940e58262053424b848501c6159c162888f0aaa03946188dab065203fc1b1860908ae0ccc19a85cb0e821c142b781711e5220e207fc3331b490396162888f0aaa1824072832908ae009c1d1833510b63c6c07f89b71176166c2e587470e821ccc0a88ca10a1a209c1f282a10f5904c60728883059232b409882c5111e155424b848501c6159c18a879d1b2104c6162888f0aaa0ccc19a8f29058a125c24280e30ace009c19a81311b5d039644980e5029b166c089c0272375039644783a311260b1422281130c260534199833501ca3ca437c872908c2125c24280e30ace172c2e3841b063505962cc859708f9039644782c51126009c072883302ca1e62072c3a3111e0b14449844502261bec39986ff0c260ca422b802706ce0c242b7816519420a541f283830e0e166c07243838a1a1e4a1b3c335136e20fc24b848501c6159c0a6888f0c26224c16283a3088a044c37c8729229a166c2e5831b08c2108a0a6c88f029a0b12194c2c5111e05342a58883058a009c44783a30c26224c222832902261be4394914d23750ca601391bb0746223c162844502261be439486130a96125c24280e30ace166c2e5840306370e8c3f4822d19b105962b78366829b1554449413190fa0e0c8dd41138c26118a080c56f052a1632013c0e310f6009c080837b06660cd40b88f292356223c0a681131c5e21a2089c59d062a0b3c3ce8113033206543ac41138aaa18241d1831b1de61a74220873302263282080c1310f91009e0b28131111e05343ea80e30f9e0ca41f280230552124c1118555092e12140808567004e005419a83891a0e34141d880fb18e10e26098888f029a1f5407187cf06520f943dd85552362167424b84850202159c15483a3004e00541998335040a1fa407d841d0f4a3ca4155825f190635c20b2c88301c621ec8d5888f029a125c24280e30202159c15480270046124c19a8555088a0ca4653816507ca097c1118d771a1a0aac0af8d9886cf0a6c85443298b3a06748d14165911e0534304859d060e038c1d18333066a3ca41b38165065222a4453812d071a225421786930d421c1c286882107ca0b3c1c4829f056a1fac1018f42885f1bfc231438d8746146c1ba837310421ddc45591430a1238b20b2c333066a3ca41b3888f029a18242ce8497090a038c0808567060e15540b288b301fe22ec21783830d2e369c6d1870706c639d444e8373118505960a6888f0aaa0ccc19a8f2904ea18242ce8165116204b41c682d321e2172c0ce874107ca1a2c7788816871b038c1d1841b0fd105964478165029a223c2aa80e3074610743d58ed10fd105c61bd8580829b040444941318202224c0718131089621ea098c53b01c604c40c8818d11520dec3bb4131826205c48e0853b01c62254194888f0c12053441083e505aa223c304812917cd053616a859d02520c1c286814c82e314ec19482d5111e18242ce8129060e038c28d837506e620843bb88ab031a0264284859f02e205362f58651029904c629d8329111e18242ce8129060e038c0c591a908b604c4410838d112a167c1ba80990eed167e1d1874d06e222a21c6c457071904c607191a90316223c28d83e5112a04c422b86a102e6022c6a9445b8a760b5444786090252038c401845b10422f9c1f2445ba352062c094845b0d26193c7d3914f112a0dd43bb453b8282125c24280e30202159c0138015066a03ec4c641019a16))) (q (ReplayFast.packedGroup 6 0xe3404c80b70c6a387c71b838d091a0e2234dc12d05e2219c217c12d02e60b241c6809914990cd608181050c8d04f60b9813d05da0e3404c812d059229341b382df10e90bb60a0812d0042004c3c382ed012904f609e8173025a10bc1738334885f0e340b98509013237e43888388866b182c09682c9071a1df43b0859b088613e471a873482e704b434d8173085e0cd437582e710b11bae09686eb05e204b417388488e73192c8a7442f82e610bc34d812d0eb61e043b4813d0efa10fc16f812d05923cbc3b5471185ce04b20b9c42f0d3604b4164838d06160cd4388875b0ee21e040c881290db6115c04e876b21fe3d3c79786a1089210fc22386cb02e61e1c3be87751db20f742d48ebd0ef11c4619a812d05e21c4421787390dd61f1478188748e730e0c19a47118d36220236dc31509290cd60108335085f04b4179869b025a0b241c686db0ee21e043b584570a1a186c87f8f4f1e5e1a8434c86cb1db21c043c38445087a1dd43be8135027a10d43b48391085e2942380c12d071a0bbc1818eef0ed21d84758877c8db704b41c686db0dbe1bac463889b05de0c0c42c880b040a3c3c3398eef0d1a3dec45c46eb871a04b4164861b16051b7e09682c9071a21ac43a82ef060621243fc82051e1e19cc777868d1ef221ba36dc88110ce183409682c916060e3234dc379110d1a5e74c87688d27014c80d45c98c4215942e440ab815600a2340c2d71e5d175e17582150bae126a2e7c2e90b9d19a60cd8e4e8ca3126c38084da8c93106423881771ed9191e334804281c712fc0714015802a3d7a2d6c0150b5915d600a85748277005409d412f802a04ba315c015223d181e00a914a8bbf005476d4511802a144212cc01504b1074600a81d08b8f005486945a1802a28aa04fc015013d167e00a8a2484af005412b4599802a382a28cc0150a31163600a8f3a8b03005439f454b802a1d2a29dc0151c2d146e00a8dc080530054014449b802a126a24cc5bf08e9125609682f10ed5060e24c8487092a123c3c841818302060a282c3a9192913062848eb489730b6c85e449788ba45e2249c5a90ba912160ce917c883b2b4c622440b8c3643a2201cb8317590f96251916a857f067446d42b98c364462157c2eb2229039603b80e4855b005411a838d1ced0aae2a18e6084f73f6c15c4279831636ca11bc2930d01079e30a9098838b009c6548cb303ce30ea0d6c2f30ff1054625384fa80d332ac66e81e300d23122096c38d036a05441f28f1904f60f940a88237038a0e3418581b70366024c20e84031e3e114c09681ad0ec202640cd82ab0ffe14342928f210c6a03f470f868b051e1bd470182790fe50aae1b9827b835a08dc0e28e33036a08cc0a882bf090a0f941c6830b036e06cc0da8761101e1fe404c85090332186475b8cf119c62f3c34c82ad055e18ac13d870501fa102c3f9415182a206b6044823682a30f941558151059606b4229812d220e06641c68099061606dc0d9878f10221854150823d0d4205cc08181050fe6411c40241ad87ca054416581ad083b071430e82370126384c403415182a207140d6861d083a384c437441d82a206b488387f906f221c40e281b50bba177c2b2841c880708dc049837910150aae0a883e5036a1dac16582330ec106b611b81c51c6632940d6840308ce1f920d6cca5003606cc00981ad0556329423387ee855732940db81b5038a36847cb84670fda0aac3f1446783660792155c23705960aac26880930fbd100e00d81b3002606b2194c415209a0a6c19486fa855706dc0da8d17055633fa11bd1070042004c04a837b046d0f960db81b5038a368442542398c3e384a11bd107080606dc0da81c51b420e340d984850fea1edc405812903220f9415f8ce3055e08e411b84970fe6124c23387f8892f0e3411b823908a20c2c13d861b092d0f960db81b5038a36841f287f902a307140db826b02a209a2249c451071a0c2c0db81b30c363d3c350869902e6124c3824497a1361fe2201c1c50042004c2018f23220e0252201c403036e06d40e28da1220e125c3fc4403836e06d40e28da10806130425c884889830894010801309820252201c1b508060b4467844c19e460712201c3a3038a100c1658f810f8912e611281b7036a07146d0849787ca33c2246c2051095116e3e2844910e1100e0da8cf0874708941b2c021066b004c04a41c5890a071213ec60f22763bfc3ad41c5871209f40e242bf836e344213ec1b303ee022c19a41c586ca06dc0da82bf038a1f943fc884904fa0e8c22d82ab080632aa22dc1b7036a32c4201c1e101750e8e0db81b3036a33741558cde84fb0d943f2808b0745071622d808b04fa0afc1b28499090e12540d9848f102a1fd4201860f19c62f3c65a81e106321a8434c81c5032a1e4222dc27d057e0d9422d88150fea1d84201860f033244ec5e7849688b70d941d1809320590e8e00d81b30026338c22d8cb484fb0afc1c6830b036e06cc0da87f10fbe1f8c246860f01161d7c6718bcf19e2344404c8199074608e415686a10d3205cc52880fd04fa15a414787e08807100c3fc44978d421a640e2c38d061606dc0d981b519c633c468881c5047208dc15687f314a205cc249c569216112363f882cf0fc50b0671d8346857f0afc3f882c1108a0e341b288750366321a15fc1b7036a) (q (ReplayFast.packedGroup 6 0x441229fd04d1c1e07a2156c5750bc101a612a82df00d104e610b81391df6375a126c2ad04991476028804d031113b60f88eea892b0af40c4448f878a3baa246c15303110b962d582e50bb1104e2098ed4890f01ec0c4447d8b3a0b548bf446788ce11f408f811b18c511f661e811d1869119e6338c4088bb159c22d853f0a8214bc29882ee88b744dc2b3427d84fa1a4a22cc27d0ca10b1e13e82c6887709f48d0442f84fa35ca215c27d1e6d10a613e8548882309f48ab43df84fa44fa1eec27d21810f6e13e8546874709f48a8438984fa36e21c1c27d20490d9613e89bc86c709f47bf432f84fa166206cc27d01b10c9613e858c862f09f4703430384fa1d3a17dc27d1cbd0be613e874484f709f413d40cf84fa033a177c27d0c09062613e818885db063c1668f270dd10ba613e869306a50a3e24f828f0ab10ad6016865c855700b44e2428f8e1a1c9a0f1c02d007e078c03040c1805a07b4060427d9fd609f213fc2291f9d09f622c845d16862f7a0dacff1169906b611681bb0cc2197c38a87130ab611ec6e7419d8cca35820c1c0f7234d05ce0ce8e9c827b103c49f40b3873a150c2d285d880e33f8449582cf125901a61b190b7051617b4192406580ca259c20a8ac080cb103c208896c804307e4035401b89560efc2df83df0679004e0b9838d00d20bbc09681b300e2004c17882e710c621243078065025a0b240db81b3208e214c3cb885f020a103402e829d1db9004e00d8071025a008400982e90f2d01966438830803705cc03481df003606cc009805d00c901c6010801300e202cc0a0809480cb01946ae40b380e205cc1c681b3036a02cc09e820519ba32ac0f08cee827b06b43db40b382e601a403880b3071a06d402b805d027a078c7418182827b06cc62f8ca8816705cc0ef801b0366004c0598065188502ce0b981df0036004c176817300d2066409682c903c20c5c15a86a080e305cc1c6806901320bbc09682c905e20bf415580710fb61f1413e86a10c7602cc02e878a80e301a409682f105fa0aac0b9838d013201c409e828f04fe46143268dc3016601743cd427f86e2116a09ec06905de01c413f813d06e6233213fc38d00d202645e0406985de04b4164878700d2125417382fd04fa1da43ad86a1031e193c13f918480d301a4096838d0042004c3b082050ed20ba6174809480d305cc0ef801b036606d4009806885df0e0c17c817303be04b41c6801b036606d4009836706021edc17787c085f304b4010801302820bfc04a42ef840a01a2176c06518750ad61c680990c76078c05c42ab833206343e2413d825a0b2475c8371027a231a147c12d05e20bfc43a41ad825a0bf40d6812c84ff01c422483710f0105ce23e87e6829b103484b413d851e0e3204ec19b016d01c609682c9071a05cc04e814d013204f45268070827b066c366407182e601c40a682ab013a3a94808813d071a40540cd84290856149413f8dc30dfa41ca13fc19b071a026430b84510a120c2c292843b1e4218d426583dd1c3e1c14233823f04fe191a09ec14d02e601c41558ea5013a066c1c680990c2e142409e86770e4238dc11f8a970a5612d4265849d056a13b436086bd028638f43798629068e119c227840f09a90ad61c685090cee38dc75286170e422a5c295849d056a3f3c6e584ec856b05041d142ab825a0e34450886b05f20bec17287ff0f96367c427413d83360e3404c813c829b01c40968787029a0bd43b541a987220fe20a6c0710f0e1dc404e838d02e6142409682c91e5e3d3c0ce8e9d0d421a6434f86cb1c3e1c745018f0f09821274380875b05da10fc3b484ed040a1acc336407182e6027430b8451071a142409682c9061601c43b8814d1e5e43fc7a7819d1d3a111421e85bd08021a8434c87750efa1c1436585691db20cfc1ed8f8d0ef105361c6876b029a1d6c38f86fd0e3a1cd424a876080e305cc04e8617071a066c2178f0700e20e34224901480e313e41c685090132185c15582b50bc60e3404c819b0c7a0e3404c8509056a19dc11f8e3709ea13dc30b8451061606a47529011065e01c417781eb0a4a405431a843d0b7a1c1431785730ae2191a177c38d0cee38dc7528071065e0264284823f096a132c27a84f70c2e114418581a90cd210f42de846709da18bc38386bd0ad61c3215ac19b02790aae09687cb10d60bdc3ff428f83360264766413d8c7602da04ec09d071a04f404c8173025a0b245268866813b0274147812d05c60bdc0b9801b0026019c28f838d090e123c15584df08ce1fc43ef8e990fc50aae24381b3091e136c0fd428f825a0bc41b2409d813a04b414782fb0f8d0a3e09e809d0f8e16e41c6809902e604b41648a4d0dbd04f604e8173025a0e343ad813d0f0e0bec17783030dbe1da43b081630b2a168c75f877c827b04f40a6c12d071a0bdc17186970ec104f61c68509025a0b243b580930ec213e474e81950ead02761c6823502e6147c28e85090042006c057813d07121dc43c0876905561d8415a87870c161b6c094838d013a115c09682c9036e06cc0a6876b063a1a8434c8fa71c3e294407e823f0ad209fc1478764856b0e0c3b042ab825211641c6812d05923a6410287871e1e187c3398e1f0d1a1a6415a91870b2a168c3b5877d061a06942198605201e17541f582aa871305cc09e869b031a) (ReplayFast.packedGroup 6 0x2bc067407180e21dc44c782cd13091ed600c87f0804f1ed401381319372285208ece49023a04c2013c7f30f6a1fbc03b80271c5e1ed43dc87f51c9226e44a047f586f63fda3f7c9b90cfe443c86887ef040d1c1e51e84f914810fce1f98706851b455414647f3804e38e43dc877a8fdf161c08f89488f6b138c1bc8026869f3b4c3d94027869e009c2638a148263348c0988c7a898f131c6914181830206221a7c0270f0d0a36833834f203a13141464027804e350469184c70f690fd614483f5050d1f2e3e58940852f0a5c1518ae48f97288414d8a3e804f0fdc3e59027004d1f7e25f918a8f97071473642b78f96346a013c7f30fde2d0c1be8e6d22b6100c01384bf0fbe14543d3900b04820c3c15b47a79bae3a440c2804d217e1e9a3f9c7ef06fa456c3bd8207201601dc7fb82b6853325d414c899c8fe3005c09f851c8fdf138c1fb47ed92563a6449447eb885e0a22138c2df045e3b1208ec11f023a30da013c02704e11f964cd84f9133d1f8e2b283d68fc30a8c5a9455d856e402a2abc4f916a911de2ae84770aad1d3607c874c8fbf32646e844c798a607b465f43f7937239b20ebcde51b7a0fdc1fc84c720b5075664c81d520ae075c0868f6a8fbb142474d4765a0da1d923edd10d047a2c845b647d99632134458b47d785fe448a3eac5090a0e27523e9c2c50b791f46061806a8f9f04b40af80248f9b05740ab81888f4b0cdc65940eb806603aa06bc0d70f491f2e7758cb28f93285454684d115151b5663b83a918f106060c086d48f8f0ef463947a78f4e19cc2f785f703b51f162f28ef48923268c7ec42bd857a124412f42918522283a3e1ca41144e28ec23e89ba8f83111c22289fc8f7f05fc6eb47bd9a5631cc1e28d1a8577346c15d8c728f131e2453b47bb8a32092a3dcc54714251ede27184d11a4d053630a814c8f6b334465f469b9a363e14659430f861e1a6a15ac1f105691b6616b8a4a829b0a840a64405832a101213fc4a904fd040630a81008a9b185436c40158a9a00520e8c57d03a1167e1c2859e8a970e142a547a18f422f2a3acc6110eb11ece0c88dcc8b6316c475e4139814a04e2172c62105c904f6309813c880b10148a247b185ae2f9a36cc40d0db1095e85282568f5b0f1c78a456b8ad634c214fc29f127119f677c82151e7d09467e9867d04a11dfe3bf87ac8f5f292451782a112851dfe3bf829d05462c8a3d6ca31149e0a844a245dfa14a177a3d5cb5b133e0a8458d47a985420a544bc47a7880221ca3d2c0db03111e8e3c28a3b1d4e28b23d0cb7703c22eb23cfc9bb14820b6c5164601a19a005c300479d8a360fea36ac0d908750d1e30686d5068d1e6e4ac8a99054229ea2bcc57905dd1e363c68a7a8f332a2407f8a7684e3444461d40858a8609c203ec07d010a00a23cbc3a10f251e5665a8fd91a591e4e6a08fd9197d1e4616a8a6c8f1f0b3453a44138316104a3c6d09115351e2e07680f300511e2654782db13950c6630a83188aeb17dc2ba429194ca29fc1488a68853f0a7c53f829d12b50a7e14f82a312a51e1e87d8a8c85f7070c0eb8b7705f51dce5478a77139612e454345478ee6261c14f899c83d7127c0f542c5858a151c4fe843f169d1e165208a3b089226ea3c1c13b0869159e22489f289a7033c07d41eb83d6134a245c47f0916159a3b9c2a3053a2c623b7c76f0ee6278c16989ee8f0313c4177477f935e262a3beca2d01fe28ea3bdcd19196608b469444958622043c24a8dee8ef334d462781eb19c51dde86f8d468eeb32d469a81f1189d1dce16582d913d11dc603889368edf0b5c16e82d115ed1db63b68b1b05a62bd23b6c2d905962bfa2b5cd5f045a32fa149c293133a15ac4ba476b996a33446964769997e33446a042939f7a0a4c1508ae4893b128424e8d468ecf00cc63047659316440459147639f2626423b0c99f130e24bc25c89968ebf0f747fb475d91c207da3abc75703ed1d6e4b48ac31595164630885908eb3184c3048b6e87bf12c42e883de8eaf12fc1c443d387460f6c1e94755823235ba3a9c24303ed1d3e8cf8dee8aeb13cc2ba474d81e200a23a5ca9f12c60a6c55545338c3a14ca3a4cdef1d951d1e3a383dd027d1d1e06280bf031108de0e182368ce7100486541db85f6076a257c4af0ce51d1679583268af33c5c2bc849a8d9b1b34594474195b22c6472689868e7f2454484891720ea235a393c19711ad1c461f98188822311bc20c81108e0f036472c442f8af615dc24d41118312107c217811101b20f52380c62b0bb50fd602983f48dd7442421190f701e20f52374caa1052625b236fc90d05a6246236dc07501291b3656e829b131d1a5e366869713d51b3616c82d713f91a6e03b869b1e951b064fc82d7162d1a6e03b830302b20144197469785ba2c6a269c03f096a134a349cff509b519ce1e08ee88cdb2aa44b282a1157119a658e8adb05362622069c0d3005119762df85c51a71194647080948c8f3e0c27144338b5a10ca2a4c5491df118f611882688c6b006446e46058c0a011c033462f85e217ca302c28d0976136a2f1ccf51a9916f66608cfd0452358a2d1cb431a45166625690348b1b37f424c45738a360fe22b5c295130d15661508990886325dc58a41818862060221cc5ad087115262968e248a8f112421e89f487eb0fd479a45418a12))))) (q (q (q (ReplayFast.packedGroup 6 0x356a126cc7b076a31f209dc13b073905ce2838172842f428c7a2400f803e003c10b824c910f135c1004883907612fc0e2475583da1d52440c4bd10ff12c426d487d83da467243dc4e3143e075a43bc4ad005a07b40df482580723772174c1f50fa105760ae82e90f9920662118f89199632246c284af1b1d027605b809d106114ee01481cf04bd0d3628490ce857f0afc11e42fb86220bec0eb418186fa287c03581d6825f3e2487040af9fc60c042ee853b015e3f8c237830102c23c7c856861f011e04b409785db02fe20f42ee8cdb1c1206041a683fe8a77159420f434d8aca158c20f834d0a751aae355833a8e8f206441287468c0f07e43e840af812602ba181c28d1e5102be777837b06e2057c040883d0bba3c7c5b388770076004c28d83ff060642fc1a68607015d21de0af8fe30bba0f3420f4875950629dc47b90a1151520ee0ef87d113710fce1f981888f4b24c43d28415053620ea439c0390fa237840fc48718526348a0b7c16d02d205bc08a486f832a10342b682a11f892016150880480c7018c3e84513882a065c28981208da31b4477f486d9f561302435c37d162d21a61be8b5090cf0a84691486594ce25622dbc94f0b6d218e2b2849290c3346c6598d251a560efc19b445b8962116a42fcdc501692176035802690b70ea438c46498722192423885f72101019e0339059080e107c5ed430f84820c3a42cc02d1f51215e1d0833690ab0b1441343298c260ca2429d18f0f92315a428d0fd13f50fbe1f78420843f13c410f484f962a0b5c4fb4839909e2a2441c89ca909f2a248218a76909b27ec58c8b4d09722d6a425cb1713f22d2c25c8b58909301dc6da41eb805607aa32ec5c30cba35a2423cd630b8235923c8c791150121162758cf68b2325cc2c84843937627ec26889f8835f13ac0d747578eae080214acb0f15be0a5459f4841a10a09ca0d9c1b300aa00a241fcb1721fe2d422bcc57907fd18c66278ce3007e34b462786311a6920f62fa8f3c8f4f081c2db47a38f4e1e8c4fe82d313c91e9e3d38a8e8b7716ec51d4839887e2a1a3bec8390ef920ee57789e108862ba241cc5bb01fe1f622ddd08316a1148629085ba8e4f0afc3934831857e20c40c98914906f351c41aceeb198920ce10a823290630afc393898a905f273454d82d514e118fe35a863e8e4f066c393482d85b23bd2413cd431dd63302412c3bf07523562411c8d112591eee228845508ae2d7a3b8cd2d18ea0f0469947479aaa0ebc6b24061a01a09ca003c633000e01822ecd0b50ee203ea0d6c5c1035909c61188270857b01ec15e45b38c3e17621c2c3850f75101615084048157118405543938b660e4a069c1b701a51d06009837d110d175e14987408ba703143a345758bfa15d21efc5d307bd1176258845c835b12940d6436786ce175a3d2c7a5140a283421e8a008dd3024c7d140f58dd22aaa077c0f501de00a23d2c7a5089210fc5b548218392419a2efcf7103a617f42ef45798bde15e226ec9b909ba0712217c42f04b1207e14482870bde43ba2d0c25f027207721f5c5a103b9056e06a857282ab056c0aa831683030fb41f58180903b330419b8d428b5b04ec2d6479da16a43643ce447f88fe3e92405c3bf1dd50f3e6308fd918ed0e7e1e7881d073d11fe748880b22aa11fc82f475b88323d82204c75b103e10244b6481f8eb62b0c562481d92f60f5a40dc17f06dd1e963d28b70903334fc6a483ab1a85205e89483ad2259205601780331869204e02084b307b20a0a408cecb1bca3e92407c90b1a752036663890b1a91202e74891550a9644c412248099982242c6a14759962e2d6416d89f881571d64306861716e5029e05380aa8853035c2144807999e335a1ccc5a907312016675835c8ff71fec1f3452789a2149a401c4d11c21200609a84348fff00348b847fd948a03fc51740439ba6010a2bcc5f70bfa17fc2bc40858a9e02141ce47f99d563a3a3d1c2d105ba2bfa2d6c5ad086d1e7e23d84fa8f1b1e7c3d143978f1a0e5c59282dd13d90e5e16c82d7140d0db688b839709350ba61b682e88f1333940218d3a8e0309f40c482e9014e00a230ec61d0e01121e2238ff280f301e42434011802240fa34bc6970f111fde1df85bf08bd1c061be80130e0118ae3158dfe8fdf026436c41d786f2075a3d3c9cb05aa29ba3c0cd391a6e16fc699401d8336007222fc7a70679075e0fb845f03ae108483381c50f950ca60cb832888bf07dc22f47119dae1e04805445f88be1c4484f877c88bf1fdc50c81ff0c4638540bc845f0e220df43f747f7a34a188c1b987111a4610841ec8e15033e0df468d8c4d19c234a40178e270d4e189c6ed8d1d135639523fad0c716291fce49182a111b11fc659f899305422c3a3f7c941147623ac51f8a1d11de38f484647af91ea240415088d28dbf1b7c16c8919059624423d3cdf302a11e962218b688e2310040fb81d783ae009c69183f7a34a1ee20ebc37903ae0fda2dbc7a51a35075e1bc81d688071ebc4d0899305462c7a1c9c21521d5083e1358fb704e5075e01391a50f72348c736840316863e2401391a51e22456c1be81c5143e12fc0ea81d70962145487a839107261e9c120820f0a621fbc17f82fd0b6e069c09f871105dd1fbe139826b01f2097c2be85151ee2095c00f85a08b1b12a42c681bc8ee3) (q (ReplayFast.packedGroup 6 0x1e165f68c33177a00d435546ef8ea61e14226cbed177e2e645bc844d1ed23f04377804b1756189c1a48bb28f0b2fb401a86ab17522e5c7da82e9058e012c5e2822518363f747fd83488ea71d4c0618b7e8ea72f4c5f68be90ea600bc5f68773183e1aae25586aa8efb37ec6f446ab8d5611323b9c9b106ad1d5e22b84510f760e445ae434988ae11541a4470d877645d2354c4ab205237c435484790e191d4e1df8be28e0f40a46fd8f9e8e031c045bc81f317791c060f781ed17251bc61df83c517491b5e22b845522c51aee35d83568d0f1f4443d45d98332252a0a3c19302520b4405a8119028d174e27c82d91d39173627c8e96848b028c0e49193048a030c3a945cb8806208414a45bb89522f1a2bfc1f7004d091e0e682468a4f3d1c0168fb889a7290c5238a2f214223b2033c06709a5092603382488a3b019c445415580ce05520aec06702b90fce03383f280f3019c03c445d80ce1d5a22cc0670bb110a60338428888b019c380443b80ce1ed206bc06701ad10ae03387cc87bf019c1ef43d380ce0f4a208c0670ba5076e03381da87bb019c28e43db80ce11721d1c06708b10e26033843a870b019c215438380ce10421b2c06707b90d8e03383da868f019c1d1432580ce0e2218dc0670705036603380d8862f019c19242ef80ce0c5a067c067019d0b8e03382ee8313019c0c4428180ce11b42d48493070621fa13ecf6d07221bc20b0c06702a61e2c0ac827c826744a441340fd8b7602ac5208a3d147e0e1418d88eb033615fc0cf8365144e0b8c0998e2b0df61bf434386830e3a1c1c80985290a4e179c2f28a33068e01a405685510aaa160c5108363146a03f407b86d7050104ce1718133033e11140b080f7146915fe18d88eb070a28fc51e8a410b7602ac22888430f0a18e438f86f70df21ca43438a27060e167416a85cd0b9615fc2904687942a0b8471f8a1c86370e1451f8a3d148216ec05584511cda250404488430f661bec37b86450e6608bc50e85090efa0b7c0348a210f961a1c2b78dc906361dca3beca41144e1f0c2bf8a50870b28b451f85bb0a7e25021b2ca3f148216ec1b28a2d059e3c344a043658b7629048db8843147a0d9450e8e99012628521b2c5bb148246dc42180890b7629048db8843033e23ac1bf919900ce02b42dd819b148246dc42187e70f921c1c1698f63147204d4400808f195e02041b24247848e0e123b7c76f0ef91e060ca8f248efb272c3c787908ef31f645164773831641c238bd0230e2e04023b0c2a121b51d7e17388328e830e9477547358952128c6b344ad9b3a3e42003c4ad000d063e0c788e51045019e0338b9a8e4f150c78246d387d23efa318c7790c6119768ac88e6829305a437c864b0291192682686fb0e66105430990750ade41bc49345278a4e1cd450e423f8a1208fa220c611088118166268d1b1a3a349c1c3902a8c0737bc14940078062166432080070cc50b1e03382c6865f019c197421f843e3cb2249c61f0925180620c86488487090c30042bd9062118439340db81b60af22ffc03b012a12360ac80670919168600b85a089bb38343ed43e38186181219fc1df09b90096012879c8087010c36941378e823bbc75f837106e62d642fc8801026e2d44306837507020e442ff8921168a0dbc0cd833f07c6266a2ffc08f014d17ee1468f668beb1be432591848b47132c100418f831606340c788d6898b1df469344b5a2de1f4224bc5091e610fee89c820087df1ee43c6435387f60fe4262835286a3077c3e843138842168a188c3110c26185458a431196a6186c58c409d83363b8c04e4021804207fa186c11f03da2162088c7df03ad01be28d85788017019c1868077002e01bc16383c907420c44130811105ea0c4c1f7841906e20d4410385bd21a21ddc2f1854719a200bc0208cb1197a002c65d43ef879a0c440af811120120c34033807304c20bd400b8077058e10840d38def0ebe0fbc1b7837f0492075a189c311061a044417a815f04c20b2401d80130792005c3c18401062610846f7894f10710c4e188811105ea0b241bc837110e90446033830d00ea01cc188815f04c20b2401d80130792005c3c18077058e0f340708313096a04446f7842106e238bc43a41118222125a25ac37903ae10846f782499d26092444381dc86270c440af830d0076004c1e480170f0601dc18983790fa50c4e186831102be00ec00983c9002e1e0c03b83130742081c4258761109a151c1509039106d0c4e717830d062200ec0af80130792005c3c180770fa50c46186803b00260f2400b878300ee0f3407083110bba0c4c6da8e39092f272c5478a89058a2a1c3068fe88627177400980170f0621243b9431181020c3607b8f4a85f742d47a542b58f02197442341878dbe240a0bdc10b050d019e5e880670f422eb45f5880b17c1019e0bd806716ee0c441868bcb0fa22eb45f28b7d127612d415a417b80ce17ec2fa83130fa20bec271406796ee070c0c3889302f60f342588b77038617fc01d81f701f6019c21180af1e29061e06181f682f7099c0bd88930c0617d40c38497107a45ea0c3c40717b505ee5ed81870bea05ec2ff83cb07f611c45a14893a12a2dda07dc03b01f622460618634911f23740248606911718d446e84231f46011c02281a109191f961be87e512a9093612683c1077a) (ReplayFast.packedGroup 6 0x29c05f86450d061ccc3c081212046071c080906b20de00fc01585390786127c2ad805f0e5502fe47a869d03d1029e14d8103082a410c739851305921bec07080a680fb15bc14d8415032e1cf483e88f9139603dc03e88fd087a410c73982c90df6029e34187330e2d01f614d841520fa272c0cb856f0e7a23e409a80a7086e407c03e838111f61d1473940a78b6a23cc1678f0c80fb105483e89cb026a10dc80f838111f6153419385c321da1b82027c04f16aa27dc2258b3a809f1f042b38b40804b0f1c7df400989620d1c24d400582ae0572000c00917ba000401283ab096212f426d80a700020df40098025097a0eac258845708a611441bc837308662d82000c001009e3014000804f183200140d58bb2809f0014004804f018a01f46148bb9019e309a03ec0c5009e01f405f8c2d184a30840028bff0eaa2e9c1d58505075d02fe03e80c5009e00140678c1f017e30ba067cbd9075213b203ec0c5009e00141d5845708a611545de8bb7177601f41d48b9900760f345958879166e2ce41a58782818b001402b800908aa03145dc8bbd175e0fa418481f3019d0316004800500ae03142af83090839033e0fe8a36819b0f1c36940c599a2013e0028057075611540278c0f17622fd460681f1018a30241e383e90da60c241cd81fd1786041c5f78277144503166078005176207c42518bf5018a303c0028bb11e8e196c36780cd0a79031608c80cb075a1902053c3ab08ae11541e383e9165a0dc420d4005800200145c28fc917ed0016002800900020eac0538b8f17122de43808b911ac2198c357871910b60e841e08b8d16ea150c72940a7800a029c00480c5177207bc0ce8009183a0d5c61540c580020eac7e480c51746031e1e68fb50e0e1ffa062c0a7000200147e48bb307ca198c35780c50782305a062c0051c8e029e0008c191f922e4a002c001170e30145d8804b000a3ed43628ba117ea19941f28c0e813f1d2423f407d876239ec195404f9816002603e804f00122f4c1de80e10802114c22a846716f245a44cb8993132a0e445db407d809e2dfc0048bd3077a046c20b404f9f9200960008bd480132f4c2008001075600242a18b9d00760f2c72e8025009e01f41b2809f07e2300c0af90d880fb0eac1e585431cba01f4009803b009e436423881610bde178204fc3ab0796150c72e800108ae01dc132836507e22ecc5f88bc90416304a027c1a121b100961d583cb0076013c012815921b1013e1d583cb0a86397403e801301aa2d9c01d800100e6029c0148757009e0ed460b402587560f2c01d802502a64362012c3ab0796150c72e807d002600ec200800108a206241f9810d07e2146c012832f1766305c8cb815f17920ed46018227152501f606a803b21b21f3c0a9815900fa027c0868188817f1aec8e4405380962372004cb9d00020eac22680c5096202fc38c86a70d661b3c029837d001244d460a400988ae114c22a838b0662002423d835f17ad014e02980bf868202fc08f83a517f5014e00983ab018a12c41a080bf023e113401d800108a6114438c86a70d661b3c0638c15097a014c26d8e550b5a0ddc5a440c788ae114c22a838b0662002423d835f17f103161a080bf023e0d0c5ff40bf88020d0c22680bf018e0e941a440bf81860df401d800107562e4c5c484b1018a02fc25e80cf09be07dc1b58811204206ca063c035018e0d62029c01700a5031e0008f690096031c60a435997161dcc5cb405380a6013c7e885fe818f004c01d8ded0002115c22984550e321a9c35986cf0716002406383590052012c6094349800230545bd8b8c8683113401a83490682105e22a84510dca1c621a4c45508a20e941a48416889b11542288bb7074a11345bc802f0692105c08f8bae8693114c22a86e30dce1b3c3568fcb06610d0e1a18349089b0004061917317650d261a1803b06920d443a0434980023e3c60a434387560d0c5c683a516f21c6435386cf019a09945c0434389421154228802f06860cec35686e7082e047c2768bae86870e941a0c3b51845000e17a8e40800300040018b870dae1adc35f8005889a3042001c0010756304460383570d7a1ad41a48f9f178640c46074001800212840018f9e8003000435b86270d7e1a9c7ea8bbf06ae1802000c45708a6115436b834906860d04002800108e60ce435386b306b22e2c25a83ab177a40c45d540038c4e000c35386019faa2ed229ec3ab174209945f743af84ca2fca0cec19d0d8909f630085ef0bda09f21c7c4b10a620c6c27040cd8a7a03341c743ab97da0eac1d78c1117621aac32d887717e91aae359844d86ae301a1d7c3af07562fb41df8c2f1776113432d86b306ae307a226c87717f90ebe1d783ab005e11345f684ab06761ac433288770d561bbc61746ab97da1aac600444d97da2eec3558bbe875f2fb4608844d18190eae5f683af182230341d5844da2ce301a1d5c3af170e30343a98bed076e0f0c1d58c0b17421df460443af8ea62fb422683bf075e1bc43868b9118461df67b488250e0f011c022848c889b11346178bbb006a1bbe3b98c1e889b2fb422680330d562e5c5f680330d561d4c3778c3305d22f1401b870718361df41a447078ea63c2a377c03717da00cc35587071e16306a226c7530dde1e143c6803508991e365f686ab0e0e2ea45cb8b7b1835))) (q (ReplayFast.packedGroup 6 0xf5c1e8849b072213c417185690afa02142b283a110a9021603a8b4300a60f441c883d70aa2132c1be80851e721d941498311057e1a7435087330dfe162c5a9892316b624f45a6400580a6135c26c807506fa004c0ef85310a5e01dc1d083d309360de45a185750b620e8c41382c51686024c040808f0f0e146c44680051b6901de1bc8f8880eb014c0ef876880cf019c02981df1686357c03a837d0a3e357c65f806d0e1d019e02981df06fa147c0338d5f197e01b4387807589d2353a033c06700a60dcc03a406780a6019c03b810d06fa3da40fb407780a613641be801307fa15d403b805307fa13641fc80d506fa004c2fe85ef09ae03241b680f7071103261be801300a60fe40ef8f89074206a41e5862b1e9608940d3407580ce40dc0fb402b920223c401588fe80a7037c064805309b2135c0ef837d0026147c298852f00ea002406284e701de04fc61d8cc518c2129c1e0833b08be1ac42dc86430f5a32f406580d1196503be2738cc11ac6358432f8713026605442dc87ac81bf077c1be80df01de16f46608d63045a34cc7ff8c81104d054e6b482291a0503be077813fa2de0322077c0c900a6147c61d8cc5198e00bc3fb847b0035037e28f80530192037c0778c3b198a331c01784991be605b2077ccc101bf077c48580c99a8e014c26c84d703be147c6a18cb718a212a401680ef01be13f40de84eb0cbe33cc38984750b8a34b411880c881bf077c6a18cb700a6314401680ef0952136426b82250eee08b469681bf01930df47ff8c77196e12a46a180130a3e196c32f86790d9e1c4c09f84fb0b721eb4131805f1a7e344c0648fd30886037a09fcc7708f6139c24d900b0a8a150c1548d130192094a077ccb709520df428f8d490b7e16343bb822d1a5a3ffc63b85990cc2197c38a87130f3e1cba075c02d187103a669f8eeb1979037e39880eb196d034608c80e8815b3ce414940979a3632cc695848f18e5025606f826e80a7014c0c0837d012e23840098037012a0b1c46e851b04e60114215405386fa18d4470852f0a6206040fa84d909ae004c8d2805311ba011c04b90670706126c579851d08320f2407b83ff027e15d413d8832812f0de42104075879a0f6c133861c80e7002c17d406781de019c039837906fa26ac0e78b43234a21c2039c06706fa004c039874d012d01ce0fa807300ee09240338ecb00ee01d41bc867280eb077c33f910a80cf07d4033817702f201d4056807704923d9c1b9828c815b00ec1be8013005203541b9835280eb019c0ba80ef0076136426b837d0026005c0e78055135617842b984390aea2d9c118867d04d5019e077803b09b207d426b837d002602b40be817f01a201d436d8067036600a40d482ad0ebe10ea056c03b06fa004c1ee80ad00e601dc1b2810f049102b61ee851b01a600a40c48def01aa0c94056835281df135c077809302b503be0ac815307ba0df4009808101de025a0adc15302b200ec1be801302b6082c3a7810f0889082e23f830f1f49056e0ac815307ba0df40098f6702b61454192409783be0df4203910b00db089404b806d0cfd056e01d8f6703ba40840ad8028830340c410583a10302077c12c8ff5042a0de421090670b6e0a4c3bd4215841609640498181232a08cc7fa84d706fa004c298852f06f2002410a82bc84b30df447084b10416060412c82fd09ae004c2b082e705e2126c1bc82bd827e23720d3c2c5103904fe00c81a708420bbc2d8813e84b30df41104227951e11f45374221802600dc470904b063e0bbc31a8028830312c40c0420b86f2108a0e8c1d1083d05b6255911282d301dc7b741158336184c02e84150546433c77681250bd205b40b4811483ff37cc13f41f398a20cdc61d41ef805a16ea0f4c235071a14620d5c0850355071e6308c7f045a31d20d5c7d122ba024c057819da212009a05dc05f052a349405d8d1f16023482000c0010a41058600084e482bb0004790415780021952091c0010ca5046e00085ea820f000438440cf80021c12042d15d0aca033c04285330602187204ec15f1b69025e0af856a810b022400983011e3e021480c80a701260c0478f8e5b019e3d14762915d0ac6336c12c85a709e502160428e33012602bc044894f0026025c0ac815301da02043c5831707ba07da04bc1df103102161808f1f22ba38cc04b903b1cb6096c132877b052a017c7778084812f0c0478f80cf0126046c8ae8301011238cc05782bd0126025c04e8d331a3234b42188295076a43fa04ec55105963e2404e80ff020e2b5c4c141078a7e25c204ecb0513522b5204bd15d0602024c0448e33015e440c08381c30ef610c482e88d50286185c04e80970a2e1d2a083d103057a1cfc083843120ba41cc0a186170dfa02746e1809b016a015c3348123195e03d454f907512c5048e440820082430f64302411b9e8a3b146da4107a212348a067c301215903160628767196d031601a803118ed02fe0238f6880f301e411040a781021e2a02fc8170daa44a201fc0af084500ae30988d3082a065c081829b005600fc37d8ee700be240c71989cb1d0e10fc47c88fd00fb16a42e4405f9dce15bc39e87b3087a23e44e588fd026a060a01fc56f0536040c30984150c8a1a0c3998123038e41ac83780570386132c0ff88e8805715bc14d81030c2610540cb88f500fa) (q (ReplayFast.packedGroup 6 0x18d43cb86e8815306244cf40718b523d4a037c02d1c02078a01fc1931df9003e0bf8005058a00fc04084bf01da12c4851846d08de03d40378071001e16ac22d83cd084e3dbc3a8407180de00fc040817f000a12c4851918d0266091a037c4b102fe0014076918d007e167c04084bf0a960834054806f03ee3da431e863504bd01be258817f000a00fc04084bb042d00fe162808102fe03b40098133050212c4037803f034e10bc0be846d086a043201fc2c506e205fc00282cb01da00fc2658b3316ae248c1498ea1163101be0bf8005231a12c407682c506e20f7c099856503a201bc2b280af04d211bc01d821c80df3c7412f908b01ad00fe16582c502fe001407680130962428c09980810502220401f84190af23ca4245817d02ee06141ef80af0c3e13fc78e842900de42d47d680ba80df05fc0028881096203b40098133050215e40bb817d1e5201bc01b845c807f0b1401f837100e100fe1628081050200fc05781a1084e11b4400810c80e30b2c07684010aa2132c038818f161a15645a3407180e2069c165817f000a03b420085510996063c149858f168e1cdc58b871d057d069e04084bf026603b400984b104aa1faa038c2cb02fe001407684010aa2132c20f818f034e184415f871b0e461ccc35185890ada15945888eb7100a01c20d3cb170c2a2d1c0d382a10ada26920d3c5890e761a8c11e81a706390b2e71782c4857f141c15f42c5850205fc002888101da004c25890a302660dfc1b781850af21082140c4b10f5a0f1c16582ff02fe001444080ed21460a042a782c4827f04fc632428185020dfc40d8f3285970f1c25887ad02fe001407682cb23360f7c11c9068859706ac008417f82fe12c443d40ed86fa12c4076403f879a00fc24542c596ce09a20d3c1a7059a2c1c15089808583142415fc6110a550af60f68cd081af11bc06b42b79bfa0702154c40110b909c632286dd0e66046e08b8ec10082046a0b2c19b0581000e2d480028237183c182914707ce21bc2b6849f1f8612cc2a9870b0c52189c32c8165065a142c08d410b8742042c4c6424da1f2272a0fecaa901fe2ad20c4c9870da225f20a7c7750ed5014e12680531a85051e6d483c1193504ee225814e803b10f400e4123889207f208bc1950ff63df206cce2f01b2108408b837d16b2048c3db8a40824708bc31785f301b2108408b81a305be048c08782a882472aec5478aff070a0814677411786fa2d6414d8ae70c5e03741179067210e37bc54789fd1576070c57f87a3049e150409482051e9902e65aa84150172249409d80d98c5e2a3c691829b15ce08bc03485f315762bfc102827119f502e65aa841501722c6c15080fe81732d5420a8197028e2d648a181150dfa1c0c5208d231b861a8c14d8ae701b201a423489fd15fe2aec18381290132048c08b80b8828f2d5420a8189209a1be437e864b1b860aa479c8d2313fa01a48d28aff028e2a3a154cb550cae2b9a0c4cb55082a290402e80b100d6314a09dcb55082a219c58d40d9899e037458d40638312036409d4047808a011c00c801700c617fc11288570dd10a7e5ab82a1162d07ae2848e9c83cf0df482a415f9eae3bb2096c2a10206079c08087811f3a07ac7c840a78aca16ca014c15f025a029a00ac02903960052017c02f006a30ea0a9c153198d0456268811484fb00342ef427b8c22200a079c61901e503ae01a80ea84b306543b04257883209f2129c7d110a509263ad83d6843b1ffc22c41b7836e14ea000c5230001007e00f85a0842b0c5426e420b84aa0a1a104c7c51d3907f67b9871f02d61ce437c41ef9cb60abc2bd857706cd05262239089029211920ecc2730076311a0e9c2dd0322112427c85cd0bca39e20dfd0b904d906ce3e38d228047026476791430996008c37b41a98132066430c913b10da1a6426580239c3e008c0fe41a794120a8449a41a5800a08020c0c6150c2229f20bfc18109c505c601a833c82db0804002815d89621d420abc1570cea08220adc3a1190239943a34159a1aa05c44f64095812a00648a981df056d02560ac8c73012a360a0acc4bf0101054601a8814827f00cc01886b88267122424080ee821b391418d410b8736419c77c40f5863603ba079c6150c1e2dca077c4e1000a136a076c0c30ea102b627481ee814b331c7ec8d48813b12f4040c87f000a3a8a03cc3c50d510026056800900f208041be8013006e02044e485c6811f07e47e0820080f33ce43dc40098126001479c80ef0fa2075c14f80090bf2145428784c3214e0874085804d011d00260028f39053e03bc3e881d7097e00240ec80170216013403c82550436023e2158db480f300143e881d7097e00240ec80ef021601e414585f7011d002600287d103ae03bc00480790bee0a14047c005071e09ba004c00501de1f440eb81d30012375c052808f04ad0026004853105c5002600287d101de01e40eb84bf06fa004c2f684f10012173c3884079800a1f440eb915b097e03bc1be8f3901ee03b407985810126217414f8423083e02740d0810f092a01e2077c0dd1cad037e0e7817a81a303d44af8f48819713e441640c9860e04a40ae4085834a385203ac7d118ad019e42f908c80a7093463b83b91a810016002837900cd001603a807700ea014c1bc8b43000a135c26c837d0026077c298852f07a6) (ReplayFast.packedGroup 6 0xa4c06c80c301da0a7c15085090c222bd41028e990f5616a45898ec30d221a3433a81070a8215b40e19067162103b658c8b571572058c57e40d9930e266c0b1897c818743140d5876c8177248c55c87ef13f502ae3dc8293039202ac122827d11ba07da055c293048a07243ae40a38cda0a4c0e4846100420914045cf5b06fd008614987b9015619b4051808b000a0df41bc83730fea2d0c3b180210816070c3fc40ab800a41e2051c3790fea0c4458c808b162215b44c3840d06fa244c185809906e6388c33d904d161a049c1c086f70a1a1b24067842d0b2a43ca045c37306fa022c3f982930f722084336906703861d8c74786770c7640ca045c7b905262084336837d16320dcc04583790fe9022e489906703862c342fd8e8f080219dc37f908c810f003c137407b8156021c03d837b01860674055808706f644240558f8100f6022a043c07b0156021c17f82f506f6030c1be80270802138c21080a304c237bc72b84c4814702ac03d80c3010e0bfc013837b0dd6108c21082eb01120f5483483ed0821022e3dc837b0156348c3eb8f88810f022c055807b0186009c1bd9123084501ee045837b00f6079c3c3811f0eca022442882d71d721a8437f80ab1f12159430c8b43080224cc0438e2b232241440da904d132d021e1bd807b0f0e047c3b2808910a20b5c07682030156021c5a987f5014501ee08f808906f60df405d807b0d8220fa03dc07b017603b4101808906f6047c055808701b22d4c4278b150147028c1ba817e814726640518245049608dc57040d980f603b4101808906f6047c49980ab010e41cc07f86fb0d0603640fe80a3048a092c0e185d681b341cc37b8e1f01fe3c3c06c407b823e05f40768147040602241bd811f126602ac14987f5218a091483990ff04361bdc57a807b0d163b0c7998b12828f03b4101808906f6047c49980ab05261fd4122900720e619b40e184970ded03b60a380ed06f6081c3c3414781da0dec0a3867306ea0a320a3c11f052503b605580871d6602241bd811f1266077c06180b10176051c076817320e603fc37b86fd1c3e1b1c38e81fd163227ac4c387dd0582132c1ba8b0d15da3b647878e8f15ea0cd411581c305d6422431841738156021c759811f06f62c541bd811f03fa0df41bd8089023e24cc10a869f0e3a1a6470f86a10d961a7432281df0156030c05884c109962d4c4cc89f7109e0dd40bf8b2f040a3b647478af9066a070c17584130c6103b61bd837d16a2047c0764147823e05f405580871d66047c33680bb01120dec08f893301560a4c3fa82af20e6431437b90ff1c3e0dd457a8aed161902ee08f837b0175047e84d80aa81b30dd458640ab81160dec055837d16a202ac06c808906f6047c11785f305be3b140c0866f09f234a40f18a2912fe0a8c582411f86f6063c1ba837b072e069a055c11f015605cc0a385f3045e022416f81d2828f05cc06c837d147a191c41d40ab811202ac0c2814713f906161be81a1164d051e04480ab06f624cc08f81470312267a0a3c37d057211ac38186a3205e2c6a055c11f01b22904117808906fa02ac505893713ba28340cb81848157267c11781470156062620a8b5a828f08bc1be8b73042e19240348af0815706441be80ab08d61bf438e818906ea051a0c4c44116b5047e08f8a8e830b134420a834c823f047c04489cb0e3e1c0c3518eff13be29da08fc0d90112272c38f87030d463bfc37e871d236e0df45458a1114da08bc539827b14ad036604481890346273c0c2811f139603648db8a6e81b3257406c8a9c823f06140c481a3139e08bc7628089041a085c10e893713ba27a40cb811e843b068c11789cf042e267c10e8b0b01b3105406c421d8322087208fc509040a047a10ec375028e047c1028aba823f030c6248cef023e168c867421786fa2dcc4d98acf1612413437b8e1f06ea2bb45b1420d86fa074c106893504122602106c37d041a27644f38a09209a1bdc70f837515da27fa106c20906fa2bea104c71f0df2192c2248e9e83a7074c3f6820906ea1f52104d0130e421bfc0e9904d13f506160c481a3139e0dec57c8189034608bc4e78ec50be60604337837b06fa078c6778205030a34a20f1c37b156a0dec061837d1d3208144d6905316da312467d829b02321084575904918d506261bd817310d20dd41bd808902e60e5c0c481a792662c541bd8e9d0a0e2cba0b9c18901120dec49981a703c60dd4106820913960b640b989f0841b1a5c0b98b348413112416d820883c727ac53b81d31635069e1be8089034d06861be8a8b03422d620d3c86b16b20df40d08a8a831f155c544418986f60df40c4818f09f22d44044837d162e068616c8f2f089227e20c7c66f0fca022434b8b1b1e1a2d6a0c4ca8f14ee02244e5837b1dfe1a8437f871f1511061627c8ac883030dec544417f86fa266458a8ab516a22cbc710835c82fb0dec07687f4828f141c2848abe821b18640c08a7e8203080451f40f586321a74399810081df047c15340d38076034a076c37d16ae2c5c06bc53f133502ee61f879880c3138c0ef84b101de12fc25d8881194a02ec112800f1a461d4401b808307c6178406b82690a920f4403085b91fca0a5440383a721ba16ec27481471b35035e007822507be1e5c1ed40bb896202ec002868681770894007815d0186)))) (q (q (ReplayFast.packedGroup 6 0x19e05a80a100fa01ec42e840100ce27dc473865d0c1a3fbc1b989f080cf02d403d8067123e0824034890e80cf01f405a80670246055a05dc07b11d626ec51d8123142902d603e80b50176426c4cf40bb80ce0a8c84d8b5a8143019c03e83f680cf019c06183950042261c010806701860e5458a807b1226028403e8a2d00ba02ec58c40c380ce008403e807b018628b44898b15130e01740d58b1b0c1a0dcc58682a91fdd030e79c806681732d6c05c899e80cf019c03d899900fa28ec48f805d00d63132033c07d00ce27ec03d88e70336197405d892e80cf029c8d280668177413437e8dc302bd019e03e80a70c46019c03d80bb11b2248c034885d121e108c10482d1124a3ff4431891c80cf01f403d82a900fa02ec09180a70c46019c061899d211a1bf46e1852506e62642061c07d00ba02d684d8a4080cf048c0c88067016a2d6c4ce8dc302921bf459f846510c606d205dc07b11ee1e1c4aa8a8d231e184c776816f0249029e03d802102b2244c03e8a2d130e01740538de30111029e0108987162a370c37e904d16310086010807b014e008403e800506f228ec4cc80b7853a39f2053c379123d008601080ff08c22d0c1b980a680430c5401040a7880217ea050c193130d02261b98b0c80fb00140d2404f809e356a00ecb5701122c5c30a807d13f2007459e899b023e41fc0738405095a31cc5a2810315c6421c6f78afb04c2099416682ed1af20efc6c040899336022471c807d016e0bd45ac4089811201f44fc8b57003a2cf45a88447032204f437c864b1336039c14d8ae300d22bec09484b71cd62d64168862121c62a2a044ce2f16ae007459e8b51081e438203ecb57003a2cf44cd81ab16b2155403e811f05362b8c179919900d238e45458afb1da22d4203ecb57003a2cf44cd907f03562d642aa8d23083e108c0448e39162e06547e2807d0ade0b3c571908715f5022600e899b20fe348c211841f03562d645ab82c900fa38bc58b407d87b2007459e855513360c640ca8b4701ea1a642658ae31c3e419c0e1837116620a347478ab703921f44302401d8142030c8af80bb01122a2c00e89f916b20b740538b510c1a01f47568b4a817702ec4cd4089803a27e40648afb01ae2d6416a808881af426c06140c981860b8455b80a100d22b8c0648b5906420c2c03e8b4b003a27e40538b510186068c490899b0132040c05d8ce68193159417240a18592022603e8b4b003a27e40538b5113363ff45ab401d803a06ac5ac401d8112024c54580a716a2266c0cb807d169610f42cd80c3033e248407b82f3084e414c57d801d05a61bdc050868b0aa206fa061c0c3014e2d4403e8b4b16b210f458b884b01262a2c16c90551ccd030e0d580a716a22c5c30d807d169627e47e6812b0f62030a05dd053014f02ec4fc80a7162e03245ac90bb06f624841b88b3101361b6406140c9814e2c5c05d811b133502ee05d8089124102ee1b880a7162e047c85d8b310163026c2ec40a7a0c201f488e8b4b13f203648598b5880fb02c403e8b5901ae1d6405d407d819201f42d480a6819301f412b8b45059203245ac90b31336041458b8b57023e42ec206886f04b212b42a8869d01c2255c1ea40c9859202ee05d80b101ae01f412b80c91689035e03e80b7133502c605d807d04ae2d14057813516b202c4164818301932d5c304899b032622144448b17023e44ec0a6869d0d46017413840b1815e2d6471c809302ce2c5a03ec0bb01620dfc03e8b5916a204dc29689f9236e2bea03ec0c900fa2c5a064cb5101ae2d5a061c7d7151502ee03d8920816f27e40c5911d025a2cf406c8b4b04ae2d141bd81051242030c05b86370dba02ec0648afa825b27e454582dd03160dec1b889211662026c745813a8237065430785b9062a1d6418e86a10c9e1bfc4fc813b167a05cc4fc84b9062a16e442581950c1e1d6418e86990d161a7439986830dba1914351888511120e8412b8b4516ae0a7c0a6811b064e103402e8381025a26dc12882b315f505ce5a8827916ad059e54582d90c1e030c525416387ae0fa41ea40a9815224ba0b0c7cb052e0a620abca3b0fc226620a3c2751f49041e0ff833c800b0df40358005111d03b63de8fbf0575036606c837b124103665458443025606348a7864d1b8602dc061c09b06e22cc205dc257168a26dc4cd90ab16ad010e05582930a8e19b461f811f0a1202ec06c87ab035603b4061804305423e2c436897d125e161c6cf90ff0fe60dec3fa404384ea261c4f5818b15ea08140948107049e0ac434786910dba19d411d8f0f0386010c83383e71621041e1028def162204140838099024f01ec48941078616055a076c0d90f560a4c1758f1f1cb5036608f80ab187e02ec308866d0a120c2c06c82930b723a6427c80ed15ea421c8538b1113d61a5c2b68ec71626166c2218e43020d03b608f84f9015602ec3368e9905260a8416c8ec912fa429c49740bb8cda047c2848b19133a065405d85d30f5502ee4ce8b19032a008485d811f052606ac4fd80bb205e1a8437f837b0fea41cc340840116863e247a081b481b302ac14985f70b2a19b461f80d9210e09542d582890f56070c08f84f901da2c644ce819505b207aa08fc02121ad03b630484f901da0b64338816703d503b6284830b162215b40b040d98cda0c2c61f85950042) (q (ReplayFast.packedGroup 6 0x28e11281ab001606846408011000e031486f85bd02a6035c00d85350a6e01b41ce83e900e219fc0ac8ff921a101b665e822919f1002e00385b9044a0e842b291231cd20bac05183d90172063c86f85bd02a600bc19e801b0d4e1ab423c85390c4e1c5423b819102c6002c130806d0b0a343a0c8d0d11cc6178a0c7c22501923b140cf861f02c6047e657803c8173448c112819c814702e405187e3168601b205cc4210147159430f85d50b4a124c0d58225073e060c00880290491026666080c518c232dc61d8cc319720f041c3833c80e701cc04c87aa80e701cc5aa8e2f00e62d54058801d1636047c4fe80a323122cd2051c07306e22d5204cc0731c5e2d52039c46100e602e404c407395ce2d6c23080a3157601cc0e19075133d028e23080a30173100405c40a3803a050c08f4099823e00745ad908d0e061a8c37b8e1f0336028c706818f1636132c2688a4108d22aec04c9095047d028e08f801d16b6028c08a899e8147047c00e8b5b211a1bf438e86f71c3e29040518099047e03cc16040a3957611a405140b1835602c45ad40f389964252058d06103562c6c1b881ab01e6064408f82a101622cd20c8c1ab133d061e2f7816e8303330400384a918aa00b411281bd0cc61abc3528d4282bb42746914005800a057200ec005003901ce002807280c30014030417d800a28f20b8c00507f505ae0028a8a81e700140794165800a1d420b0c005032d03f600280fc82a300140b54149800a46320a0c0050ef104be00287c88257001419f4129800a0f7a080c00507c5038e002817c81b300144b540c7800a2b32060c005154901f60028ac880ef00144ec406f901e32e2035c5c11a69019e62d85bf18a9018e02b81f10201013e00284e2807b00140a44035894e37d419e4033800e12940198c51005a350c2df8d3d01b23e84679822d033e34b2019c007094a00cc1df8035005e070433186af0d4a315201ac04f000d00ce002802f0066001c59e8035007a3f64027c22d0b7a067c699403d82e2006c2df8fd90d5a14d411286f31cca018c2128141089d00d60178007007a006c01a8fd90a6e33e4116819f1a5d00f60038d5518aa3f6427c80c11a4900ce1d083c9006600f47e8800a807b001c2a88d431a7e16fc29b81511a3500ce1e483a1000e12943e881df1dd6350c69f85bf0a6e156c3968665001608940dd4007809e35a40198c59000e031c01e404f806631643e881df198a351c77583bf1ac500f66af8d47007a0ed46b1403d800a34a401e8d69198a00cc62c804f096220d40f080e319d9013e6628d6714a63e5201ec3bb198a00cc62c83511dd500ce6948d47057a3312003c04f1abe31fc0198c591a52046466281ed00ce001c6b3820107ca05943308d4d0d12415c6de8275054a0c540554007806631640f68c7f0232003c6b489c7000e0ecc01e80411aae37546a64067998a3164676806f0556089439a806b1b11013e0198c7f18b234a46a3887d198900ce63f80331abe351c3e881df233a3312019c0330d62199463f8cc5009e003c6b483510b31013e6628c7f1ace0f9469440339a8e31fc0198de91ad2003c6b3849d067100260078272800b00140044021830e060409482cf02550026004807d00420582004c1d7009e12fc00483a11a3604cc0408cb31fb201f41128207004e002c2ae404f83ae01f401081611b7a0de409083128013019c004837900ee108c027400980120de409740298052018a0c7cdad20e6179c2c8418d889217d4744408b85ce022a050c0370141043628f810c822f0a8408b4017802e09f20b5c4e3031d05960f88526825b06440c6812c82a3363465b8d4918a2156c6df8876827f1d0c0b58164817702ec52040eb9d1a07ca069d19501a5022e2d78393024901ee0a880eb027d00ae03d802a80e701ec045406380f601ca009c01300c505a603d8168834301ec17d419f80f63ffa0cec07b0441023e03d808e832f01ec269406d80f601b205fc07b017d0656009878a801701ec005418780f6061a0c9c07b111d063e03d8252831701ec0d84189802610ba008c07b0021061603d87ae830701ec4d5418180f61b7a0bfc07b231d05f603d891a82e7004c2f0416f8026171a0b3c07b11b9057e03d88ee82b301ec7b7415780f63d2a0a6c0130a35052603d837e827b01ec46f413b80f623e209bc07b120504b603d88fe825701ec47a412980f623ca092c0130935048e03d88e2823f01ec492411b80f623aa088c07b11ed041e03d8904820701ec47640f580f6248a072c07b120d004e03d801281b308a415b827e81af31ac6308c7f04520f3a064d00b09de1c42061cd1b196e07b462840b5998e07b462d406b801e15fa023c07b10e50056053900f002a001403d806b006e223c0fa84b107c60a4a00ac0a700f601ac0ef863511c2004c6918cb31a4a346c1da8037111e3f2446e8015096204cc1568337080e1e9c112821f008e44ba00ac00500f618d4470806b002600dc44790c90029029e03d800f111d028603d8650806b00d42df83bf020d022603e801c80cf019c6ff912700fa019c2ee8dff0fa2039480480210221019e2b1837d0026144403e800510f614ca010c3790142008403e807b10ba10040338a2d12262c5405389870356017458d860d1fde0222033c6231c3a028405a806713962a248db806914dd) (ReplayFast.packedGroup 6 0x2aba019c03300e5014e019909b12de017450e80570066426c32b8aa300ba014c50e4057a13600cc0018a608067041c01980dd00ad01660018a5e80af1184044840900ca015c55580c70066066c02c8ac7087a166c065809314bd022602b8aab018e00cc02e8a1d090a43fc06882cf05b22a9c52f82550426052c06f819480af015c044807d012600ca044c0330a7e024c04b407d8006296203bc05d0112287202bc0dd006700cc4e940538122014a019c0331d522aa2019c05d089216e401980a500ee01f46e3805703010296052807d0c72118c52b407d81b2030420a834e8067017450e846105be01a403e8033014b031c31c8a5e8067000c019894c80fb01a416f90e3046617b42f889cf02ea05e4161825b007a0dbc7d2916d03ed01760ef805c80eb0dbc01e405d80ea259450e805d020d01d605480a505e201d203bc0c701ca276c5538ad10336016a03ac07d015201d405287d100ee3f9405780ad186d02be052832102ee0c8c2f787d1189a11840128c5300ca10247b68c990f4a3152056cc4f028a315203bca1d00ee048c494811513b501f672880a480eb01d417880a480eb029471c807d143a2b2c268804f00e902a60018a5a814b041c0518a1d12ca1f4405b409780062532035cd23004a31ca033c5070d85018e137824f04e60ccc17380a8808f04744aa403386522952017c073003a00bc26880fc805f3a540359140804b00cc0238033137208040018025079a202451a8fed005e38bc3dc402f8006285451d8447012626ea012c003004a00cc4dc886100ce242c4068c510b06018a012c02f006626e41008cc11876019c1e68cb7205628d435383a90c4e32f406a8727004a204c65c402f800e3a0401740678066011c0198003198626e44858d448067025c0198007001e019a019c097000e003c001802f006634ac62d80b5015a3542019c00f000e025c019802f8006330465b8cc719760efc0178dd8812f02fc7da8045091a025c3e881df007a0d84003800f1b1a000c07d8825074203a441380a50a6e16fc2ad87250e5a1acc332862d037632ea04bc097000e003c008807300cf44f40338e8103da000c40685bf1011025e003800f000600443e881f5017e3ed471781df1bda218409980af0ffe0e8405288270b7e025c1438255002e0984111879504661dba057c0b102aa0ad2053c12d12b2254434a846a80bf257402f81368147028c516812700ba261a051c7d10282013c62b409b8c2e04fa01fc941146600fc08d4099844e2a22042c48302e1017e0b58a9d1436045454d405b8e3e1be4394864b0dee1a2c224859d05aa0acc25b835b049e03842a882f104d9016609a8f548083066411e869d0e661b74322840d020a3b048a3886f022e0c9c089804100b613341a2863f1bcd00c604d85070c32066418286a10d321a7c31d86cb0e3a378c1b4852900b212cc27b84f50d0a13542cb870b019e189c2b882828053142433b87210dea03cc29540138b864502008c0290062026420f80110bba003c237861f0bb616942d38f1f0472251c1b890b3015e029c1198fad010602440a6801303ca07ec88d814e802710ec8aa824100260ffa014c61f08e205e401880110bb616942d38f1f215a08e44a385dd06e2089404c80291f5a092c00a91550212101c88580610abd00a60188233002300c430f85dd0bb6158c2d380850022000c05140118062187c11c8099015e060c00880290166000c02f8a84814700c471c8099129e0572042c0b90132187c0c481d121dd00c604c80af019242cc04280d7019a00c404c861f20ce107c0518263103d0336859808501321fc2042c099015e03240428c7281930bfc0d04085815e026417f8003049900c6018861f0baa169424980992242000c0ad8a8480630334133803103be0322018c0310c3e021414940d785fe01c2066c0310c3e36f406685d10252076c17c801921660dc41338e570132038c09080ec819b187c042803106e2187c2ea85a509260264890800302b629e4097813b152205ac1488ea08063026430f803102ee043c20f8470806300c414582630132124c2a790b306e20c0c20f84071a46448402140c998e6349465984af1a3500c673485b905fe0bd41338003000e010c6398cb300623e8468f40998aca02bc04c91210021026604c85dd05fe032407c80cd000607e40a840cd800620ec50a8201009237aa064d0b3009e077c001804310c102e60018150814717541cc898c8133187c249900907aa0d8c12440978d9a1ea44da40718006253a029c05305e24652036c00302d5014e0c390e2801735042c28d488007001c001807309f20072001c1ab044a060c0b3806d0356089400581a10022001c038805300be003c8cd8fbf019a000c1ec8099045a1dc48bb82011cae1812038c06d0ac604ac11281ab0016068403881c7104e025c0a78145040226fa04bc06d0ac60592038c06d0ac60b2417a812b02e2002c112802702c2100c20083710ff901b611285dd05d601b473480c90c3e3b1408f81ab00da089400581a102d21774175900b090212247628c8105ea060c1aa85cb0256025a036c2250356002c0d0801100e2001c06290df0b7a054c00d85350a6e39640364071844a06ac00581a11902004400383d90146031486f85bd02a60cf400d86a708f214d429b862700da06441ce807102b1))) (q (ReplayFast.packedGroup 6 0x94017801900560edc2648ecb00aa00ec13082e705e237bc04f801f04860fac07882948017001413082f1003e0fd414940058082002c03080050102027400780370976020c0b980151685002e01a807b044a00c400c8007190200ac005801a806b0104139823104de0ba4173810b044a00c40628007108a002c01a401b803611ec01a402d803e00cc01680190b0600c406280788083064c100403f803a03d40d48b18802720ec009400b80163a02000c0ab000100f681e8000807311a400040338016330a018c00b196d00be0058cbe805b002c630402b80163302013c00b1961008e0058cb48043002c61d401f801632ca00cc00b198d005e0058ca8801b32e4005c03d0026005c10081f7097e0034005808104d5002e00b8201003e006413380030016077c00b80ea803f003401280868017001c00b8201003e0034135800b046a000c0108019033e009a005c0170402008400f801703ee077c668802d1dca198434486630c66000c01181470015009e0ef8cd1005a3b9432d866b09521da47f68cf3035e0c32005c7691fda002c07740238ed23fb47d8806e8043009400c401f802e001200cc017001a05b4137400d807a004c00f800d0056005c0fb81cd0392008413285450962049400c8211225602543498070804300ac1398021001a005c0fb81cb004604e40ca81568047003400b81f7039200ac042820e804300ac006801703ee072c0694009804a002200fc013002e080200cc25d024a07a410c87bf1e110036006802b002e007c0498027004a006200fc00d0056007c1328021056a02c2010c00d003e005c10081f7097e00840ee804d00a21232010c00d0056394400f809300da03dc1328025002e06ac0018001235a164c6988d230042008c3cd401f802e0804015800304e6003c0238017040200ac13984b103ee12fc006808d003e012406d8232803f0a1403f816e801b000c0158017001a007c7178041002609cc0e28033004a075424884c6803f00ac006801f04ca000c01f81d922c200ca00fc00d005600660208272801b00ac00b820103ee12fc01784b10d26005c01782650402003c0fb84bf0a8a12c40928003005600c40ee801f001a00640db8833008d00c600181df002e00bc132807b0372197c389820103ee12fc2a284b1024a139c007824f04aa00c44e58007023a12a44a989510da21402018c017007207da017c02b002e07dc01780311f4a0c8c2f8832102f238bc03a4031805609cc012802f22be38bc00b81f7000201a40e780d300061e1c0228d30805f00ac1398017040207dc25f802f03ba1ffc1d081df000600ac018402f805609cc012801703ee077c0018001235a073c6c681bb0cc61abc069806d005e00443b78c4f1a5a34c44d38d38805f000c086802f0f0e0614014879a809307740458019225501160b580170316008c41740398122020c01c402b84c2098c0154041802e004c4dc88831d4500f60018f85006500e6142816e8067005c061402b807200cc0018d1b18ee0464015403980063e12019c01718a100ae4aa82f105fe018a00bc017058e00aa00bc093002d00c677580071a9206b43ca401780563ed4024860706a200c409980bf1bda1ffc1d08eeb1a364474149817b002e082c1308223046500c60158fb500960114012803901261ffc01e83a11bda08941b785fd111a1e4a017c7870f3100ae0c9802b04e606741a88013000600ac6c681bb0cb6199c0a4889103ea2bcc13a90671f36000c3c48c81066d00ae1a88013000607d40078015005e3f2401e8f5b000200c4019878702d621940a1802a8067020425d8ded00c200dc4464031896200dc080402f86a2000c68d81b3066d004e01f8e2f0026010405d894102be004c01f804102fa28ec08d807313761c7c02d8031144d004e08d8003142a00cc01f804105ee013c00980fd1a69004e01f82f70066013c020817d147e39b451d807301fa004c0174033807e1894019403f82fa25040518053147e133c350863b06e200fa029c04107de000c0298093142d014e05189410a7e28fa020c1ab128205f40208a3f082a015c09e91430e061a8c267805280af010402b909b128228fc20a817d014602e424287d7090e040a02bc941147e0a84029d09b0145010600889411386000c50b87d7148a039c020909b0efd010600880bd00d500ce0018a1480630b8471f80008053450c37f80288003015c7178aa912ca000402b8011157500060198ab5000212e402c4001806201dc0838619060a017403282a1099e1a7434c869f0e661c7403380530ada21bc0209147000214a2033c00314ba024c4eb405d9566041c03b8eff00622ae4150869d0e661a6416d8619060a0dc4029856d10de451c00083e1155900c603b810700ba2abc02c8eff0dda1a7c414882b0e3a0dc40188abc80b301644e940658006297c04989da80b3000c0498a5a80af00cc55a405384ae2ac2019c053006500c6018806680a706ac0838059155e014c063896d13b6039c223809a80a7016455781ab00ae041c309805313a2258c22380e7027d016602b805900a61f5c03e405980ae44945554057862a02244b680590356276c03280d103de2a9c738805680cb022402c82ff01fe448c0324089835614fc49481070a7e025c04487d700c9022629f809701b243fc24282cd12be07bc4b040578fae) (q (ReplayFast.packedGroup 4 0x1c06e8009002600b41004001803a000c00382f50002006c30b8011002e00d420a8657005200e400c4001800200160018027005d0006003800305be0bcc01582f50802008c0018005009e1f440004005800e000c00e860b002a100416f802504de093c179802b006e003c01880050402132c281800b031a007a002c007004a2244420814900090056210840120ce15f408780210fa20ba4002400f8006007400a8463001d008e2a880328043000c010801d000600f4014800a8043008c0104001800204c201bc001014d00d6000805e8067000404c4031800204b2016c001014100ae00089ca804f00043c34023800205fa00fc00114c5006e0008a9a80330004535401780022a7200ac00114e50046000895c801f000454c400d80020442005c0011511001e00f80010085001601281df00590006000804f002500060008011000a00940038fe5044a1594132869b0fd2180c8614007a24200060008073056a000400580730046077c1ed800707421714413400b811e0012000c00504ce002c0078019000a009401782c903be09841788027003e14e42c2800d05d200fc000400d8032007c2c2800d006600c425983bb051d003e00282670032005c0028025005e098401381f7003e09dc05f8585050e2b92005c00b04ce0012005c00b000a) (ReplayFast.packedGroup 0 0x471780068003000c0068001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22894 : (runProg 6 (evenMask 217) (s22894,get4 s22894 0) p22894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u118 := (R u104 (R u102 (R u70 Z1966 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4284,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5185 u124 124),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2242,(R (R Z6487 u92 92) u118 118),Z2242,Z2242⟩,(R u127 Z3260 127)⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4574 u36 36) u100 100),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1364,Z5372,Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3572⟩,⟨⟨(R u15 Z517 15),(R Z4797 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1545 90),Z5688,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2778 u38 38),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3763⟩,⟨⟨(R u79 Z749 79),(R Z4999 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,Z5979,Z2083,Z2083⟩,⟨Z3080,(R Z7642 u92 92),Z3080,Z3080⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1074,(R (R Z5237 u36 36) u100 100),Z1074,Z1074⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6619 u101 101),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z331 79),Z4646,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1413,(R Z5441 u124 124),Z1413,Z1413⟩,⟨(R u49 Z2544 49),(R Z7161 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3618⟩,⟨⟨Z588,(R (R Z4865 u36 36) u100 100),Z588,Z588⟩,⟨(R (R Z1653 u88 88) u92 92),Z5747,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2860,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2860,Z2860⟩,Z3831⟩,⟨⟨(R u79 Z788 79),(R (R Z5040 u76 76) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2136,(R Z6131 u98 98),Z2136,Z2136⟩,⟨(R u63 Z3139 63),(R (R Z7765 u98 98) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5276 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2354,(R Z6759 u82 82),Z2354,Z2354⟩,Z3417⟩,⟨⟨(R u70 Z390 70),Z4708,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1495,(R Z5492 u124 124),Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3666⟩,⟨⟨Z671,(R (R (R Z4927 u36 36) u76 76) u100 100),Z671,Z671⟩,⟨(R Z1786 u36 36),(R (R Z5773 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2943 113),(R (R (R Z7526 u24 24) u88 88) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩,⟨⟨(R Z889 u26 26),Z5068,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2154,(R (R Z6238 u24 24) u88 88),Z2154,Z2154⟩,Z3195,Z4142⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4508 u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1320 90),Z5326,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2454,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2454,Z2454⟩,Z3493⟩,⟨⟨Z459,Z4752,Z459,Z459⟩,⟨Z1528,(R (R Z5613 u36 36) u100 100),Z1528,Z1528⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3724⟩,⟨⟨(R Z720 u110 110),(R Z4954 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨(R u90 Z3001 90),(R (R Z7560 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3986⟩,⟨⟨Z972,Z5123,Z972,Z972⟩,⟨Z2204,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2204,Z2204⟩,(R u63 Z3233 63),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4296,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z5190 u124 124),Z1046,Z1046⟩,⟨Z2248,(R Z6547 u98 98),Z2248,Z2248⟩,(R u63 Z3265 63)⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R (R Z4579 u36 36) u100 100),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1389 u92 92),(R (R Z5378 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2530 113),(R Z7113 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3585⟩,⟨⟨(R u79 Z551 79),Z4827,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5706,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7479 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u79 Z757 79),(R Z5004 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2104,Z5995,Z2104,Z2104⟩,⟨Z3092,(R (R Z7651 u92 92) u98 98),Z3092,Z3092⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4361 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,Z5254,Z1083,Z1083⟩,⟨Z2303,Z6679,Z2303,Z2303⟩,Z3320⟩,⟨⟨(R u79 Z343 79),Z4660,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R (R Z5454 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3633⟩,⟨⟨(R u15 Z621 15),(R Z4906 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z5752 u124 124),Z1659,Z1659⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R (R Z7510 u24 24) u88 88) u92 92) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3847⟩,⟨⟨Z811,(R Z5047 u76 76),Z811,Z811⟩,⟨Z2141,(R Z6163 u118 118),Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R (R Z7808 u101 101) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1179 u88 88),(R Z5296 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2364,(R (R Z6779 u24 24) u88 88),Z2364,Z2364⟩,Z3451⟩,⟨⟨(R u1 Z414 1),Z4720,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨(R u113 Z2636 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3684⟩,⟨⟨(R Z693 u6 6),(R (R Z4935 u76 76) u124 124),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1791,(R (R Z5779 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2953 113),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩,⟨⟨Z948,Z5072,Z948,Z948⟩,⟨Z2166,Z6315,Z2166,Z2166⟩,Z3199,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4516 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5350 u124 124),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R Z2478 u40 40),(R (R Z7049 u82 82) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3505⟩,⟨⟨(R Z483 u26 26),Z4768,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1532 90),Z5643,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2706 49),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3733⟩,⟨⟨(R u15 Z731 15),(R Z4962 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),(R Z5864 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3018,Z3018⟩,Z4002⟩,⟨⟨Z979,Z5137,Z979,Z979⟩,⟨Z2217,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2217,Z2217⟩,(R u63 Z3245 63),(R (R Z4216 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4306 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,Z5196,Z1053,Z1053⟩,⟨Z2255,(R (R Z6563 u98 98) u118 118),Z2255,Z2255⟩,(R u63 Z3269 63)⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z4586 u36 36) u100 100),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1399,Z5390,Z1399,Z1399⟩,⟨(R u113 Z2534 113),(R Z7124 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3594⟩,⟨⟨(R Z562 u76 76),Z4848,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2837 127),(R (R Z7490 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3810⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2110,(R Z6015 u110 110),Z2110,Z2110⟩,⟨Z3096,(R (R Z7684 u92 92) u110 110),Z3096,Z3096⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1110 70),Z5264,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2340,(R Z6697 u110 110),Z2340,Z2340⟩,Z3352⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1468,(R (R Z5467 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u113 Z2569 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3641⟩,⟨⟨(R u79 Z646 79),(R Z4916 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5765 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2902 104),(R (R Z7517 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,(R (R Z6195 u82 82) u98 98),Z2145,Z2145⟩,⟨(R u127 Z3164 127),(R (R Z7844 u110 110) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4484,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u26 26),Z5309,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458⟩,⟨⟨(R u65 Z437 65),(R Z4733 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1508,(R Z5508 u124 124),Z1508,Z1508⟩,⟨Z2665,(R (R Z7252 u82 82) u98 98),Z2665,Z2665⟩,Z3701⟩,⟨⟨(R Z697 u6 6),(R Z4940 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1813 u100 100),(R (R Z5783 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,(R (R (R Z7545 u24 24) u88 88) u101 101),Z2965,Z2965⟩,Z3885⟩,⟨⟨Z952,Z5091,Z952,Z952⟩,⟨(R (R Z2184 u98 98) u110 110),(R (R (R Z6362 u24 24) u88 88) u98 98),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,Z3210,Z4168⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4538,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5359,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2503 u110 110),Z7081,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3536⟩,⟨⟨(R u90 Z495 90),Z4786,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1537 90),Z5651,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2744 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨(R u15 Z737 15),(R Z4979 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5871 u124 124),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3030 63),(R Z7596 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4018⟩,⟨⟨Z986,(R (R Z5149 u36 36) u100 100),Z986,Z986⟩,⟨Z2230,Z6415,Z2230,Z2230⟩,(R u127 Z3250 127),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R Z5206 u124 124),Z1064,Z1064⟩,⟨Z2269,Z6591,Z2269,Z2269⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z308 15),Z4632,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1403,(R Z5413 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2538 113),(R (R Z7135 u98 98) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3614⟩,⟨⟨Z579,Z4858,Z579,Z579⟩,⟨(R Z1628 u24 24),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2850 127),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3827⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2130,(R Z6103 u82 82),Z2130,Z2130⟩,⟨(R u63 Z3126 63),(R Z7729 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4432 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5272 u36 36) u100 100),Z1142,Z1142⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6738 u98 98),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3395⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4694,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1481,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1481,Z1481⟩,⟨(R u113 Z2621 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3649⟩,⟨⟨(R u79 Z658 79),(R Z4921 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5769 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩,⟨⟨(R Z885 u26 26),Z5061,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2149,(R Z6215 u82 82),Z2149,Z2149⟩,Z3177,Z4128⟩⟩,⟨⟨⟨Z146,Z4498,Z146,Z146⟩,⟨(R u90 Z1265 90),Z5316,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3467⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1515,(R (R Z5598 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2686,(R Z7286 u82 82),Z2686,Z2686⟩,Z3716⟩,⟨⟨(R u70 Z708 70),(R Z4948 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1893 u38 38),(R (R Z5787 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2989 u26 26),(R (R Z7556 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z3976 u76 76)⟩,⟨⟨Z966,Z5099,Z966,Z966⟩,⟨Z2189,(R (R Z6379 u24 24) u88 88),Z2189,Z2189⟩,(R Z3226 u110 110),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4562 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨(R u49 Z2515 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3553⟩,⟨⟨(R u90 Z505 90),Z4792,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1541,(R (R Z5668 u36 36) u100 100),Z1541,Z1541⟩,⟨Z2768,(R (R Z7405 u24 24) u88 88),Z2768,Z2768⟩,Z3759⟩,⟨⟨(R u79 Z744 79),(R Z4990 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5963 u82 82),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3061 127),(R (R Z7633 u92 92) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4026⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z5154 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2237,(R (R Z6463 u92 92) u101 101),Z2237,Z2237⟩,(R u127 Z3254 127),Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z5187,Z1023,Z1023⟩,⟨Z2243,Z6499,Z2243,Z2243⟩,(R u127 Z3261 127)⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z4576 u36 36) u100 100),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1366,(R (R Z5374 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7101,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575⟩,⟨⟨(R u15 Z518 15),Z4798,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1546,Z5702,Z1546,Z1546⟩,⟨(R Z2779 u38 38),(R (R Z7410 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3764⟩,⟨⟨(R u79 Z750 79),(R (R Z5000 u76 76) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,(R Z5982 u92 92),Z2084,Z2084⟩,⟨Z3086,(R (R Z7646 u92 92) u98 98),Z3086,Z3086⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4348,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,Z5241,Z1075,Z1075⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6659 u110 110),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z334 79),Z4648,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1414,Z5442,Z1414,Z1414⟩,⟨(R u49 Z2545 49),(R Z7163 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3619⟩,⟨⟨Z590,(R (R (R Z4866 u36 36) u100 100) u124 124),Z590,Z590⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5748 u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2870,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2870,Z2870⟩,Z3832⟩,⟨⟨(R u79 Z792 79),(R Z5043 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2137,Z6135,Z2137,Z2137⟩,⟨(R u63 Z3140 63),Z7786,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4464 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5285,Z1168,Z1168⟩,⟨Z2358,(R (R Z6765 u24 24) u88 88),Z2358,Z2358⟩,Z3420⟩,⟨⟨(R u104 (R u70 Z392 70) 104),Z4712,(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1496,Z5495,Z1496,Z1496⟩,⟨(R u113 Z2633 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩,⟨⟨Z677,(R Z4930 u76 76),Z677,Z677⟩,⟨(R Z1787 u36 36),(R (R Z5775 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨Z917,Z5069,Z917,Z917⟩,⟨Z2155,(R Z6255 u98 98),Z2155,Z2155⟩,Z3196,Z4144⟩⟩,⟨⟨⟨Z173,Z4510,Z173,Z173⟩,⟨(R u90 Z1321 90),Z5340,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2475 u40 40),(R (R Z7041 u82 82) u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3495⟩,⟨⟨Z460,Z4753,Z460,Z460⟩,⟨Z1529,(R (R Z5614 u36 36) u100 100),Z1529,Z1529⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7309 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3725⟩,⟨⟨(R u15 Z726 15),(R Z4955 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1989,Z5836,Z1989,Z1989⟩,⟨(R u90 Z3009 90),(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3992⟩,⟨⟨Z973,Z5127,Z973,Z973⟩,⟨Z2211,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2211,Z2211⟩,(R u63 Z3234 63),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,Z5191,Z1048,Z1048⟩,⟨Z2249,(R Z6551 u98 98),Z2249,Z2249⟩,(R u63 Z3266 63)⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R (R Z4580 u36 36) u100 100),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1390 u92 92),(R (R Z5379 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2531 113),Z7119,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3589⟩,⟨⟨(R u79 Z555 79),(R Z4836 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5707 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2820 63),(R (R Z7484 u110 110) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3793⟩,⟨⟨(R u15 Z759 15),(R Z5008 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2105,(R Z5999 u101 101),Z2105,Z2105⟩,⟨Z3093,(R (R Z7674 u92 92) u110 110),Z3093,Z3093⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4363 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1085,(R Z5256 u124 124),Z1085,Z1085⟩,⟨Z2304,(R Z6683 u118 118),Z2304,Z2304⟩,Z3323⟩,⟨⟨(R u79 Z344 79),Z4664,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,(R Z5462 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2549 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩,⟨⟨(R u15 Z622 15),(R Z4909 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5761 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7511 u24 24) u88 88) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2142,(R Z6171 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R (R Z7814 u101 101) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4474 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1180 u88 88),Z5303,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2367,Z6782,Z2367,Z2367⟩,Z3452⟩,⟨⟨(R u1 Z415 1),(R Z4724 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1502,(R Z5504 u124 124),Z1502,Z1502⟩,⟨Z2647,(R (R Z7233 u82 82) u92 92),Z2647,Z2647⟩,Z3686⟩,⟨⟨Z694,(R Z4936 u76 76),Z694,Z694⟩,⟨Z1809,(R (R Z5780 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2955 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩,⟨⟨Z949,(R (R Z5078 u36 36) u100 100),Z949,Z949⟩,⟨Z2172,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2172,Z2172⟩,Z3200,Z4158⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4522,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5351,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R Z2479 u40 40),(R (R Z7068 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3517⟩,⟨⟨(R Z484 u26 26),(R (R Z4774 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),Z5647,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2707 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3735⟩,⟨⟨(R u15 Z732 15),(R Z4963 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2009 104),(R Z5868 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3019 63),(R Z7567 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4006⟩,⟨⟨Z980,(R (R Z5138 u36 36) u100 100),Z980,Z980⟩,⟨Z2218,(R (R Z6398 u24 24) u88 88),Z2218,Z2218⟩,(R u63 Z3247 63),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4308 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1057,Z5197,Z1057,Z1057⟩,⟨Z2258,(R Z6571 u101 101),Z2258,Z2258⟩,(R u63 Z3270 63)⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z4588 u36 36) u100 100),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1400,Z5399,Z1400,Z1400⟩,⟨(R u113 Z2535 113),(R Z7131 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨Z568,(R (R Z4849 u36 36) u100 100),Z568,Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5712 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2840 127),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3813⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2113,Z6019,Z2113,Z2113⟩,⟨Z3097,(R (R Z7693 u98 98) u110 110),Z3097,Z3097⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5269 u36 36) u100 100),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6703 u118 118),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3357⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4680,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1470,(R (R Z5468 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642⟩,⟨⟨(R u79 Z647 79),(R Z4917 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7518 u24 24) u88 88) u110 110),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2146,(R Z6199 u82 82),Z2146,Z2146⟩,(R u127 Z3165 127),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4490,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),(R Z5310 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6801 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R Z4735 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,(R (R Z5588 u36 36) u100 100),Z1509,Z1509⟩,⟨(R Z2670 u36 36),(R (R Z7267 u82 82) u101 101),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3703⟩,⟨⟨(R u70 Z702 70),(R Z4941 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1814 u100 100),(R (R (R Z5784 u36 36) u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2966,(R (R Z7552 u24 24) u88 88),Z2966,Z2966⟩,Z3886⟩,⟨⟨Z960,(R (R Z5092 u36 36) u100 100),Z960,Z960⟩,⟨(R Z2186 u98 98),(R (R (R Z6363 u24 24) u88 88) u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3216,Z4172⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4548 u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5361 u124 124),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u49 Z2509 49),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3538⟩,⟨⟨(R u90 Z502 90),Z4787,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1538 90),(R Z5652 u124 124),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2750 u101 101) u118 118),(R (R (R Z7401 u24 24) u88 88) u98 98),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3746⟩,⟨⟨(R u15 Z741 15),(R Z4980 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5872 u124 124),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3031 63),Z7622,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4020⟩,⟨⟨Z990,(R (R Z5150 u36 36) u100 100),Z990,Z990⟩,⟨Z2231,Z6439,Z2231,Z2231⟩,(R u127 Z3251 127),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4330 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,Z5207,Z1070,Z1070⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6595 u118 118),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z309 15),Z4634,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,Z5414,Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z7147 u101 101),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615⟩,⟨⟨Z580,(R (R Z4861 u36 36) u100 100),Z580,Z580⟩,⟨Z1629,(R (R Z5716 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3828⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2133,(R (R Z6114 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u63 Z3127 63),(R (R Z7743 u98 98) u101 101),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4440,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1151 u24 24),(R (R Z5273 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2349,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2349,Z2349⟩,Z3397⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4696,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1482,(R (R Z5472 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7207 u24 24) u82 82) u88 88) u101 101),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨(R u79 Z659 79),(R Z4924 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),(R (R Z5770 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2930 49),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3864⟩,⟨⟨(R Z886 u26 26),(R (R Z5063 u36 36) u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2150,(R (R Z6219 u82 82) u110 110),Z2150,Z2150⟩,Z3182,Z4132⟩⟩,⟨⟨⟨Z152,Z4500,Z152,Z152⟩,⟨(R u90 Z1267 90),(R (R Z5317 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6805 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3488⟩,⟨⟨(R u65 Z449 65),(R Z4747 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,Z5600,Z1516,Z1516⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z7288 u82 82) u110 110) u118 118),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3718⟩,⟨⟨Z709,(R (R Z4950 u76 76) u124 124),Z709,Z709⟩,⟨(R Z1894 u38 38),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2990 u26 26),(R (R (R Z7557 u24 24) u88 88) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3978⟩,⟨⟨Z967,(R Z5100 u124 124),Z967,Z967⟩,⟨Z2197,(R (R Z6382 u24 24) u88 88),Z2197,Z2197⟩,(R (R Z3227 u110 110) u118 118),Z4186⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4564 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z5369,Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3559⟩,⟨⟨(R Z507 u76 76),Z4793,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1542,(R (R Z5669 u36 36) u100 100),Z1542,Z1542⟩,⟨(R Z2774 u38 38),(R (R Z7406 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3760⟩,⟨⟨(R u79 Z745 79),(R Z4991 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5970,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3062 127),(R (R Z7635 u92 92) u101 101),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4028⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5155 u36 36) u100 100) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2238,(R Z6471 u92 92),Z2238,Z2238⟩,(R u127 Z3256 127),(R (R Z4274 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4290,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R Z5188 u124 124),Z1025,Z1025⟩,⟨Z2245,(R Z6535 u98 98),Z2245,Z2245⟩,(R u127 Z3263 127)⟩,⟨⟨(R u70 Z284 70),(R (R Z4577 u36 36) u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1382,(R (R Z5375 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R Z7103 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3578⟩,⟨⟨(R u15 Z519 15),(R (R Z4803 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5703 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2806,(R Z7452 u98 98),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u79 Z751 79),(R Z5001 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2086,(R Z5983 u92 92),Z2086,Z2086⟩,⟨Z3087,(R (R Z7647 u92 92) u98 98),Z3087,Z3087⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5243,Z1076,Z1076⟩,⟨Z2295,Z6663,Z2295,Z2295⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z340 79),Z4652,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1415 u26 26),Z5451,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2546 49),(R Z7165 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3620⟩,⟨⟨Z591,(R (R Z4867 u36 36) u100 100),Z591,Z591⟩,⟨(R Z1656 u88 88),Z5749,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2880 u40 40),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3842⟩,⟨⟨(R u79 Z794 79),(R Z5044 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2138,(R Z6155 u110 110),Z2138,Z2138⟩,⟨(R u127 Z3151 127),(R Z7793 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4466,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1176 u88 88),Z5294,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,(R Z6767 u92 92),Z2360,Z2360⟩,Z3434⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z4716 u124 124),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1497,(R Z5497 u124 124),Z1497,Z1497⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3670⟩,⟨⟨Z690,(R Z4933 u76 76),Z690,Z690⟩,⟨(R Z1788 u36 36),(R (R Z5776 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨Z922,Z5070,Z922,Z922⟩,⟨Z2156,(R Z6287 u118 118),Z2156,Z2156⟩,Z3197,Z4146⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4512,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1324 90),Z5341,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2476 u40 40),(R (R Z7043 u82 82) u98 98),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3496⟩,⟨⟨Z470,Z4757,Z470,Z470⟩,⟨Z1530,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1530,Z1530⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z7310 u24 24) u88 88) u98 98),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3726⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1990,(R Z5858 u124 124),Z1990,Z1990⟩,⟨(R u90 Z3010 90),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3998⟩,⟨⟨Z974,(R (R Z5128 u36 36) u100 100),Z974,Z974⟩,⟨Z2212,(R (R Z6390 u24 24) u88 88),Z2212,Z2212⟩,(R u63 Z3238 63),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,(R Z5192 u124 124),Z1051,Z1051⟩,⟨Z2252,(R (R Z6555 u98 98) u110 110),Z2252,Z2252⟩,(R u63 Z3267 63)⟩,⟨⟨(R u70 Z290 70),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1392 u92 92),(R (R (R Z5380 u36 36) u100 100) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2532 113),(R Z7120 u101 101),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3591⟩,⟨⟨(R u79 Z556 79),Z4838,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5709 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2826 63),(R Z7485 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨(R u15 Z760 15),(R (R Z5010 u76 76) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2108,Z6007,Z2108,Z2108⟩,⟨Z3094,(R Z7677 u92 92),Z3094,Z3094⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4364 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1094,(R (R Z5258 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2313,(R Z6691 u110 110),Z2313,Z2313⟩,Z3324⟩,⟨⟨(R u79 Z346 79),(R Z4668 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1464,(R (R Z5465 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R Z7197 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3637⟩,⟨⟨(R u15 Z634 15),(R Z4910 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7512 u24 24) u88 88) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3162 127),(R Z7835 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4476 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,Z5307,Z1181,Z1181⟩,⟨(R Z2369 u38 38),(R (R (R Z6794 u24 24) u88 88) u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3455⟩,⟨⟨(R u1 Z426 1),Z4726,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z5506 u124 124),Z1503,Z1503⟩,⟨Z2652,(R (R (R Z7234 u82 82) u92 92) u110 110),Z2652,Z2652⟩,Z3688⟩,⟨⟨(R Z695 u6 6),(R Z4937 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1811,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2956 113),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩,⟨⟨Z950,Z5084,Z950,Z950⟩,⟨Z2178,(R (R Z6358 u24 24) u88 88),Z2178,Z2178⟩,Z3201,Z4160⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4526,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5352,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u104 Z2497 104),Z7071,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3524⟩,⟨⟨(R u90 Z491 90),Z4777,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1535,(R Z5648 u124 124),Z1535,Z1535⟩,⟨(R u49 Z2719 49),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3739⟩,⟨⟨(R u15 Z735 15),(R (R Z4964 u76 76) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2010 104),(R Z5869 u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3024 63),Z7583,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z984,Z5144,Z984,Z984⟩,⟨Z2219,(R (R Z6399 u24 24) u88 88),Z2219,Z2219⟩,(R u127 Z3248 127),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4310,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R (R Z5198 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2261,Z6579,Z2261,Z2261⟩,(R u63 Z3271 63)⟩,⟨⟨(R u70 Z294 70),Z4624,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1401,(R Z5401 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2536 113),(R Z7132 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3596⟩,⟨⟨Z569,Z4855,Z569,Z569⟩,⟨Z1606,(R (R Z5713 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u127 Z2841 127),(R (R Z7496 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3823⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2116,(R Z6022 u118 118),Z2116,Z2116⟩,⟨Z3124,(R (R Z7708 u101 101) u110 110),Z3124,Z3124⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5270 u36 36) u100 100),Z1129,Z1129⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6731 u82 82),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3392⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z4688 u124 124),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1471,(R (R Z5469 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644⟩,⟨⟨(R u79 Z648 79),(R Z4918 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5767 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2912,(R (R Z7519 u24 24) u88 88),Z2912,Z2912⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5056 u76 76) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2147,(R (R Z6203 u82 82) u101 101),Z2147,Z2147⟩,(R u127 Z3166 127),Z4122⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4492,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1262 90),Z5314,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3464⟩,⟨⟨(R u65 Z441 65),(R Z4738 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z5594,Z1510,Z1510⟩,⟨(R Z2671 u36 36),(R Z7278 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3704⟩,⟨⟨Z703,(R (R (R Z4942 u36 36) u76 76) u100 100),Z703,Z703⟩,⟨(R Z1815 u100 100),(R (R Z5785 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2977,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2977,Z2977⟩,Z3954⟩,⟨⟨Z964,Z5094,Z964,Z964⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z6367 u24 24) u88 88),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R (R Z3224 u110 110) u118 118),Z4176⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4550,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1341,Z5362,Z1341,Z1341⟩,⟨(R u49 Z2510 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3540⟩,⟨⟨Z503,Z4788,Z503,Z503⟩,⟨(R u90 Z1539 90),(R (R Z5653 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2755,(R (R Z7402 u24 24) u88 88),Z2755,Z2755⟩,Z3756⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5959,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3056 127),(R Z7623 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4022⟩,⟨⟨Z1006,(R (R Z5152 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2235,(R (R Z6455 u92 92) u98 98),Z2235,Z2235⟩,(R u127 Z3252 127),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4332 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1071,(R (R Z5212 u36 36) u100 100),Z1071,Z1071⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6611 u101 101),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z320 15),Z4636,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1411,(R Z5417 u124 124),Z1411,Z1411⟩,⟨(R u49 Z2542 49),Z7158,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3616⟩,⟨⟨Z581,(R (R Z4863 u36 36) u100 100),Z581,Z581⟩,⟨(R Z1630 u24 24),(R Z5730 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2855,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2855,Z2855⟩,Z3829⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2134,(R (R Z6115 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u63 Z3128 63),(R (R Z7757 u98 98) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨Z88,Z4444,Z88,Z88⟩,⟨(R Z1153 u24 24),(R (R Z5274 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2351,(R (R Z6752 u82 82) u92 92),Z2351,Z2351⟩,Z3399⟩,⟨⟨(R u70 Z380 70),Z4700,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1490,(R Z5486 u124 124),Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3663⟩,⟨⟨(R u79 Z660 79),(R Z4925 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),(R (R Z5771 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7523 u24 24) u88 88) u98 98) u101 101),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨Z887,Z5065,Z887,Z887⟩,⟨Z2151,(R Z6223 u82 82),Z2151,Z2151⟩,Z3185,Z4138⟩⟩,⟨⟨⟨Z158,Z4504,Z158,Z158⟩,⟨(R u90 Z1268 90),Z5322,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6818 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489⟩,⟨⟨(R u65 Z450 65),(R (R Z4749 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1520,Z5607,Z1520,Z1520⟩,⟨(R Z2695 u124 124),(R (R Z7293 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3719⟩,⟨⟨(R u70 Z711 70),(R Z4951 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1896 u38 38),Z5819,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2991 u26 26),(R (R Z7558 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3980⟩,⟨⟨Z969,Z5101,Z969,Z969⟩,⟨Z2198,(R (R Z6383 u24 24) u88 88),Z2198,Z2198⟩,(R (R Z3228 u110 110) u118 118),Z4188⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z4568 u36 36) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1357,Z5370,Z1357,Z1357⟩,⟨(R u49 Z2524 49),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3560⟩,⟨⟨Z512,Z4794,Z512,Z512⟩,⟨(R u90 Z1543 90),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R Z2776 u38 38),(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3761⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5974 u24 24) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3063 127),(R Z7637 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4030⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R (R Z5156 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2240,(R (R Z6479 u92 92) u110 110),Z2240,Z2240⟩,(R u127 Z3257 127),(R (R Z4276 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4294,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1037,Z5189,Z1037,Z1037⟩,⟨Z2246,(R (R Z6539 u98 98) u101 101),Z2246,Z2246⟩,Z3264⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4578 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1388 u92 92),(R (R Z5377 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2529 113),Z7106,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3579⟩,⟨⟨(R u79 Z550 79),(R Z4811 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5705 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),Z7478,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2087,(R Z5991 u98 98),Z2087,Z2087⟩,⟨Z3091,(R (R (R Z7648 u92 92) u98 98) u110 110),Z3091,Z3091⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4356,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1081,(R (R Z5248 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2300,(R Z6675 u110 110),Z2300,Z2300⟩,Z3318⟩,⟨⟨(R u79 Z341 79),Z4656,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1418 u26 26),(R Z5452 u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2547 49),(R Z7169 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3632⟩,⟨⟨Z618,(R Z4905 u76 76),Z618,Z618⟩,⟨(R (R Z1657 u88 88) u92 92),Z5751,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7509 u24 24) u88 88) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3843⟩,⟨⟨(R Z810 u76 76),(R (R Z5045 u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2140,Z6159,Z2140,Z2140⟩,⟨(R u127 Z3152 127),(R Z7807 u101 101),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4468,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1177 u88 88),Z5295,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,Z6776,Z2361,Z2361⟩,Z3437⟩,⟨⟨Z406,Z4718,Z406,Z406⟩,⟨Z1499,(R Z5501 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3680⟩,⟨⟨(R Z692 u6 6),(R Z4934 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1789 u36 36),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩,⟨⟨Z941,(R Z5071 u124 124),Z941,Z941⟩,⟨Z2165,(R (R Z6294 u24 24) u88 88),Z2165,Z2165⟩,Z3198,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4514 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 Z1333 90),Z5348,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2477,(R Z7048 u82 82),Z2477,Z2477⟩,Z3498⟩,⟨⟨Z472,(R (R Z4758 u36 36) u100 100),Z472,Z472⟩,⟨(R u90 Z1531 90),(R (R Z5616 u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2700,(R (R Z7315 u24 24) u88 88),Z2700,Z2700⟩,Z3729⟩,⟨⟨(R u15 Z728 15),(R Z4959 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2001 u40 40),Z5863,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3012 u124 124),(R (R (R Z7564 u24 24) u88 88) u118 118),(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z4000⟩,⟨⟨Z978,Z5135,Z978,Z978⟩,⟨Z2214,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2214,Z2214⟩,(R u63 Z3241 63),(R (R Z4214 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1052,Z5195,Z1052,Z1052⟩,⟨Z2254,(R Z6559 u98 98),Z2254,Z2254⟩,(R u63 Z3268 63)⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1393,(R (R Z5381 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2533 113),Z7122,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3593⟩,⟨⟨(R u79 Z557 79),(R (R Z4839 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5710 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2834 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3799⟩,⟨⟨(R u15 Z761 15),(R Z5011 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2109,Z6011,Z2109,Z2109⟩,⟨Z3095,(R (R Z7678 u92 92) u110 110),Z3095,Z3095⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4368,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u6 6) u24 24),Z5261,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2318,(R (R Z6695 u110 110) u118 118),Z2318,Z2318⟩,Z3326⟩,⟨⟨Z349,Z4672,Z349,Z349⟩,⟨Z1465,(R (R Z5466 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R (R Z7198 u82 82) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2891 104),(R (R Z7516 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5052 u76 76) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2144,(R (R Z6187 u82 82) u92 92),Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R Z7839 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4482,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R Z5308 u124 124),Z1235,Z1235⟩,⟨(R Z2373 u38 38),(R (R Z6795 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3456⟩,⟨⟨(R u65 Z434 65),(R Z4732 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z5507,Z1504,Z1504⟩,⟨Z2658,(R (R Z7251 u82 82) u98 98),Z2658,Z2658⟩,Z3697⟩,⟨⟨(R Z696 u6 6),(R Z4939 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1812 u100 100),(R (R Z5782 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2958 113),(R (R (R Z7541 u24 24) u88 88) u101 101),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩,⟨⟨Z951,(R Z5086 u124 124),Z951,Z951⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z6359 u24 24) u88 88),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3203,Z4164⟩⟩,⟨⟨⟨Z194,Z4534,Z194,Z194⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5353 u36 36) u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u104 Z2498 104),(R Z7078 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3527⟩,⟨⟨Z492,Z4780,Z492,Z492⟩,⟨Z1536,Z5649,Z1536,Z1536⟩,⟨(R u113 Z2739 113),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3742⟩,⟨⟨(R u15 Z736 15),(R Z4965 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z2029 u101 101),Z5870,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u63 Z3025 63),(R Z7591 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z985,Z5147,Z985,Z985⟩,⟨Z2224,(R Z6411 u98 98),Z2224,Z2224⟩,(R u127 Z3249 127),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4320,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,Z5204,Z1063,Z1063⟩,⟨(R Z2264 u36 36),(R Z6587 u110 110),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u63 Z3272 63)⟩,⟨⟨Z300,Z4628,Z300,Z300⟩,⟨Z1402,Z5412,Z1402,Z1402⟩,⟨(R u113 Z2537 113),(R (R Z7133 u98 98) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨Z573,(R Z4857 u124 124),Z573,Z573⟩,⟨(R Z1627 u24 24),(R (R Z5714 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2847 127),(R (R Z7498 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3826⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,(R Z6023 u118 118),Z2121,Z2121⟩,⟨(R u63 Z3125 63),(R Z7719 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4428,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1141,(R (R Z5271 u36 36) u100 100),Z1141,Z1141⟩,⟨(R Z2344 u110 110),(R (R Z6734 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3394⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4692,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1478,(R (R Z5470 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645⟩,⟨⟨(R u79 Z657 79),(R Z4920 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5768 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3862⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5057,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2148,(R Z6211 u82 82),Z2148,Z2148⟩,Z3175,Z4126⟩⟩,⟨⟨⟨Z141,Z4496,Z141,Z141⟩,⟨(R u90 Z1264 90),Z5315,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6803 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3465⟩,⟨⟨(R u65 Z446 65),(R Z4740 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,(R Z5596 u124 124),Z1514,Z1514⟩,⟨Z2680,(R (R Z7283 u82 82) u110 110),Z2680,Z2680⟩,Z3706⟩,⟨⟨(R u70 Z705 70),(R Z4945 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1892 u38 38),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2988 u26 26),(R (R (R Z7555 u24 24) u88 88) u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z3974 u76 76)⟩,⟨⟨Z965,Z5097,Z965,Z965⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R (R Z6371 u24 24) u88 88) u101 101),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R Z3225 u118 118),Z4180⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4560 u36 36) u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1343,(R (R Z5363 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u49 Z2511 49),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3542⟩,⟨⟨(R u90 Z504 90),(R (R Z4789 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1540,Z5662,Z1540,Z1540⟩,⟨Z2764,(R (R (R Z7403 u24 24) u88 88) u101 101),Z2764,Z2764⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R Z4987 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2064 104),(R Z5962 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3057 127),(R Z7629 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4024⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z5153 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2236,(R Z6459 u92 92),Z2236,Z2236⟩,(R u127 Z3253 127),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4340,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z5236,Z1072,Z1072⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z6615 u101 101) u110 110),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z328 79),Z4640,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1412,Z5432,Z1412,Z1412⟩,⟨(R u49 Z2543 49),(R Z7159 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3617⟩,⟨⟨Z585,(R (R Z4864 u36 36) u100 100),Z585,Z585⟩,⟨(R Z1631 u24 24),(R Z5736 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2859,(R (R (R (R Z7504 u24 24) u88 88) u92 92) u101 101),Z2859,Z2859⟩,Z3830⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2135,Z6125,Z2135,Z2135⟩,⟨(R u63 Z3137 63),(R (R Z7761 u98 98) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4452,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2352,(R (R Z6754 u82 82) u98 98),Z2352,Z2352⟩,Z3413⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R Z4704 u124 124),(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨Z1494,Z5487,Z1494,Z1494⟩,⟨(R u113 Z2624 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3665⟩,⟨⟨Z669,(R Z4926 u76 76),Z669,Z669⟩,⟨Z1765,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2940 113),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩,⟨⟨(R Z888 u26 26),Z5066,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2153,(R (R Z6227 u82 82) u118 118),Z2153,Z2153⟩,Z3194,Z4140⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4506 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1287,(R Z5325 u124 124),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6826 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3491⟩,⟨⟨(R u65 Z452 65),Z4751,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1527 90),(R (R Z5610 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2696 u100 100),(R (R Z7307 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3722⟩,⟨⟨(R u70 Z714 70),(R Z4953 u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R u90 Z2998 90),(R (R (R Z7559 u24 24) u88 88) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3982⟩,⟨⟨Z970,(R (R Z5117 u36 36) u100 100),Z970,Z970⟩,⟨Z2203,(R (R Z6384 u24 24) u88 88),Z2203,Z2203⟩,(R (R Z3229 u110 110) u118 118),Z4190⟩⟩,⟨⟨⟨(R u70 Z281 70),(R (R Z4572 u36 36) u100 100),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1361,(R Z5371 u124 124),Z1361,Z1361⟩,⟨(R u113 Z2525 113),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3561⟩,⟨⟨(R u15 Z513 15),Z4795,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1544 90),(R (R Z5671 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2777 u38 38),(R (R Z7408 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3762⟩,⟨⟨(R u79 Z748 79),(R Z4998 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5975 u24 24) u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3073,(R (R Z7639 u92 92) u110 110),Z3073,Z3073⟩,Z4032⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5169,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2241,(R Z6483 u92 92),Z2241,Z2241⟩,(R u127 Z3259 127),Z4282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22894 ok22894)
