import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s21834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298239956233342550032) (lf 57349) (lf 57349)) (node (lf 129205167055019) (lf 8855446067257749012544) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893157006) (lf 9002839851673342902292) (lf 13893157006) (lf 13893157006)) (lf 14020088509751603462204)) (node (node (lf 1171471) (lf 1117015860944044056) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 108858027065356) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211594469526) (lf 1062940778772693030) (lf 118211594469526) (lf 118211594469526)) (lf 3162419)) (node (node (lf 12282159239) (lf 8264979106917989695528) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 738665108900970504) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 134148203872304) (lf 1892581) (lf 1892581)) (lf 3211625)) (node (node (lf 12953329821) (lf 9150593962542034059310) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 115454224236556) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 1099008059235991656) (lf 7584210991) (lf 7584210991)) (lf 9297861653864642740240))) (node (node (node (lf 872488965) (lf 1008898681950502936) (lf 872488965) (lf 872488965)) (node (lf 7315218445) (lf 8265123242996786741326) (lf 7315218445) (lf 7315218445)) (node (lf 102158438002440724053245970) (lf 765702099828031524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 909407)) (node (node (lf 44531361898505) (lf 954848888547082268) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538930286613) (lf 90166933577764) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 93465468076074) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375425)) (node (node (lf 14698127515) (lf 9298086847040151207976) (lf 14698127515) (lf 14698127515)) (node (lf 103366643761306) (lf 1062924286098276360) (lf 103366643761306) (lf 103366643761306)) (node (lf 7852564549) (lf 882806687403638840) (lf 7852564549) (lf 7852564549)) (lf 3375481)) (node (node (lf 92370051022980) (lf 1008919572671742004) (lf 92370051022980) (lf 92370051022980)) (node (lf 14430036103) (lf 882808885621522444) (lf 14430036103) (lf 14430036103)) (lf 16443662547) (lf 7822203192758487072784))) (node (node (node (lf 4764803079) (lf 864791188308672536) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 8855446078252865290324) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 8117369123332002562084) (lf 5704933397) (lf 5704933397)) (lf 3285391)) (node (node (lf 5570453523) (lf 8265069172313467502620) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 990899676537126980) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 1098976173398310960) (lf 8389402717) (lf 8389402717)) (lf 3391821)) (node (node (lf 121506840682645) (lf 9150593959243499175976) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575901) (lf 765702099425329164) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 8707746011679214305340) (lf 15503777959) (lf 15503777959)) (lf 1008898681950502947)) (node (node (lf 8486322024707295297670) (lf 8043645207327418089526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1062960569982205964) (lf 981897982089117834) (lf 981897982089117834)) (lf 139104664576213) (lf 7084387473004291375120))) (node (node (node (lf 9740061028098951421956) (lf 1008919572671741976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4362477609) (lf 9150666047623862812768) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206597) (lf 882795692287361060) (lf 134705007206597) (lf 134705007206597)) (lf 3326229)) (node (node (lf 83418980732527781374738436) (lf 9150368779262130241576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772715033) (lf 1062970465587028060) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520916) (lf 909834881834975280) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3227993)) (node (node (lf 1319055) (lf 8855301942174068244526) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 91266444738572) (lf 532543) (lf 532543)) (node (lf 893035) (lf 8117513256112264724548) (lf 893035) (lf 893035)) (lf 783705503086870544)) (node (node (lf 57727112224777) (lf 7822347334334842257472) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628113) (lf 6789167512429386874900) (lf 7315628113) (lf 7315628113)) (lf 8121032761) (lf 9298086833846011674640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 9298276011418640646208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192783) (lf 9002893894868871446548) (lf 62128917192783) (lf 62128917192783)) (lf 16980484317)) (node (node (lf 5301739535) (lf 7084306414808068325404) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 6980100108) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967255) (lf 8707691956389057855526) (lf 8120967255) (lf 8120967255)) (lf 3408183)) (node (node (lf 31337759285257) (lf 7822284270745919422504) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 8707601867903835865096) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 129749620686896) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 1008911880453062800) (lf 1080963973643681844) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953940565910645915652) (lf 134148203610124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129722695761) (lf 7084306408210998558736))) (node (node (node (lf 2483134469) (lf 864786790262095896) (lf 2483134469) (lf 2483134469)) (node (lf 4094042125) (lf 8855446074954330406990) (lf 4094042125) (lf 4094042125)) (node (lf 118211795902611) (lf 8707628904894762926116) (lf 118211795902611) (lf 118211795902611)) (lf 2072801)) (node (node (lf 44533509398537) (lf 1134992876326256668) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 5369225264) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 6936804527508742930474) (lf 120410684874907) (lf 120410684874907)) (lf 3506497)) (node (node (lf 14698373275) (lf 9150539916047970631720) (lf 14698373275) (lf 14698373275)) (node (lf 4362575931) (lf 8707709954294892953608) (lf 4362575931) (lf 4362575931)) (node (lf 15906676933) (lf 8707746009480191049784) (lf 15906676933) (lf 15906676933)) (lf 3219847)) (node (node (lf 1368103) (lf 1080980466318344244) (lf 1368103) (lf 1368103)) (node (lf 13289160840) (lf 945859281344233484) (lf 13289160840) (lf 13289160840)) (lf 2007157) (lf 9150368766067990708240))) (node (node (node (lf 11208302727) (lf 864793387331960856) (lf 11208302727) (lf 11208302727)) (node (lf 11745411214) (lf 9298239993616737894484) (lf 11745411214) (lf 11745411214)) (node (lf 7852499029) (lf 828752496758816804) (lf 7852499029) (lf 7852499029)) (lf 3211529)) (node (node (lf 14161191059) (lf 9298113862040845713436) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 945864779774967878) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820701) (lf 101160438923312) (lf 6241820701) (lf 6241820701)) (lf 3440975)) (node (node (lf 990895282853224602) (lf 9298275998224501112872) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107765) (lf 882795691481792524) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642281) (lf 1062952873400860732) (lf 66528037642281) (lf 66528037642281)) (lf 136347495456820)) (node (node (lf 22542605918217) (lf 8265096208204882935862) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787979) (lf 129749620490252) (lf 6241787979) (lf 6241787979)) (lf 9298276040563618513108) (lf 7822284257551779889168))) (node (node (node (lf 11342585993) (lf 963886874261880856) (lf 11342585993) (lf 11342585993)) (node (lf 7583834161) (lf 666607518017028104) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269653364932) (lf 90166933454884) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3522845)) (node (node (lf 85771907383428) (lf 954855485616848936) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542169) (lf 1099008059235991647) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 1062957271447273520) (lf 778331) (lf 778331)) (lf 3391835)) (node (node (lf 87971266216078) (lf 8043708253324154880046) (lf 87971266216078) (lf 87971266216078)) (node (lf 35738222010417) (lf 846770192460890124) (lf 35738222010417) (lf 35738222010417)) (node (lf 1024109) (lf 1062957271447568452) (lf 1024109) (lf 1024109)) (lf 864770297587499024)) (node (node (lf 57728185999369) (lf 8855365002464456196160) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241689613) (lf 828743699055116308) (lf 6241689613) (lf 6241689613)) (lf 8389615731) (lf 9150539902853831098384)))) (node (node (node (node (lf 1335429) (lf 92362466721816) (lf 1335429) (lf 1335429)) (node (lf 4094042155) (lf 8855392031758801862734) (lf 4094042155) (lf 4094042155)) (node (lf 6510223377) (lf 9003001981259928535060) (lf 6510223377) (lf 6510223377)) (lf 139104664527037)) (node (node (lf 13892722831) (lf 8264898035527627112476) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 945837291984273428) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510256153) (lf 1062940778772955174) (lf 6510256153) (lf 6510256153)) (lf 3277113)) (node (node (lf 3825410057) (lf 8855301938875533361192) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 8707610875103090622472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 8117414167024857743410) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 1351843) (lf 1116994970222805044) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 846777889042399244) (lf 1630279) (lf 1630279)) (lf 13577312605488510992432) (lf 8855193839290336739344))) (node (node (node (lf 4630814725) (lf 1116988373152940056) (lf 4630814725) (lf 4630814725)) (node (lf 7315365925) (lf 9298239990318203011150) (lf 7315365925) (lf 7315365925)) (node (lf 120410953375891) (lf 882795691481890852) (lf 120410953375891) (lf 120410953375891)) (lf 2040001)) (node (node (lf 87970662170760) (lf 7822284264148849655836) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987297813) (lf 6980100144) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410617757850) (lf 846770195413827626) (lf 120410617757850) (lf 120410617757850)) (lf 3260741)) (node (node (lf 85835946946058649289785356) (lf 8855401018067335692328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 1062924286098735112) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369543845) (lf 101162049732664) (lf 15369543845) (lf 15369543845)) (lf 3441021)) (node (node (lf 100617059377319) (lf 1117010363385823284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1605768) (lf 1098981670956531724) (lf 1605768) (lf 1605768)) (lf 66528305913909) (lf 954842291477315600))) (node (node (node (lf 11208417415) (lf 963875879145439256) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 9298140915524447191126) (lf 3288719377) (lf 3288719377)) (node (lf 7852433429) (lf 7231970443788607258660) (lf 7852433429) (lf 7852433429)) (lf 3408145)) (node (node (lf 14161240211) (lf 9298140883638609985564) (lf 14161240211) (lf 14161240211)) (node (lf 100617260679318) (lf 1098987168514957382) (lf 100617260679318) (lf 100617260679318)) (node (lf 139103322218715) (lf 1098979471933243440) (lf 139103322218715) (lf 139103322218715)) (lf 3244369)) (node (node (lf 270359) (lf 1116988373152989230) (lf 270359) (lf 270359)) (node (lf 139101174472891) (lf 90166933094412) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860044840) (lf 1098981670956892220) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 963883580894396494)) (node (node (lf 57727649128487) (lf 8265006138411358617658) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315480645) (lf 1099008059235991564) (lf 7315480645) (lf 7315480645)) (lf 1135041812513980628) (lf 9150449830861283524624))) (node (node (node (lf 11476885643) (lf 981902372551442456) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 1062924286098661384) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 1062939679261524004) (lf 1761367) (lf 1761367)) (lf 3309861)) (node (node (lf 954848892909928580) (lf 1116985074618105896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 74770012012552) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321745) (lf 111056043720752) (lf 6510321745) (lf 6510321745)) (lf 3408225)) (node (node (lf 6509830173) (lf 7896161322331974303790) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238511067168) (lf 1062942977795899404) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1135039063399416036) (lf 8707854105766852788298) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 1116971880478343184)) (node (node (lf 101716168319113) (lf 8855392024062220468288) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285399777292) (lf 81370840170516) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 8255135803) (lf 9150548910053085855760)))) (node (node (node (node (lf 1335435) (lf 927833887449874456) (lf 1335435) (lf 1335435)) (node (lf 2885984269) (lf 8265105228598277226574) (lf 2885984269) (lf 2885984269)) (node (lf 1728595) (lf 7231871364596804927524) (lf 1728595) (lf 1728595)) (lf 1007735)) (node (node (lf 13892706439) (lf 7084333436405832597532) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 1098959680724262932) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054145634328) (lf 846770192460939306) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3440955)) (node (node (lf 6107389979) (lf 8043708250025619996712) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 882780298319101960) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258181) (lf 846777891995222072) (lf 7047258181) (lf 7047258181)) (lf 3277173)) (node (node (lf 1351717) (lf 1080969471201902644) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 990893079265738764) (lf 14430101703) (lf 14430101703)) (lf 1974508) (lf 6715398548333900709904))) (node (node (node (lf 11074183301) (lf 117653515960344) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865974057385996) (lf 8855401042256591503444) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1744981) (lf 90166933192740) (lf 1744981) (lf 1744981)) (lf 1135043461647171776)) (node (node (lf 87970662170760) (lf 9298023790048298139676) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 882808887433527356) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 828760191729549360) (lf 53332555816989) (lf 53332555816989)) (lf 3211591)) (node (node (lf 85837127663781805736230924) (lf 8855419032465845207080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 828743699054886924) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 8707854095871248138296) (lf 7986815079) (lf 7986815079)) (lf 3383707)) (node (node (lf 100617059360903) (lf 1117015860944044084) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 107759119400972) (lf 120410416439435) (lf 120410416439435)) (lf 112434528969722038816768052) (lf 1134986279256490000))) (node (node (node (lf 22541666230281) (lf 1116998268757737496) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688745) (lf 9150666042126304673878) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 8117414159328276348964) (lf 121510330785941) (lf 121510330785941)) (lf 3178773)) (node (node (lf 46731190542357) (lf 7084333443002902364200) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136309) (lf 115455701016658) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766813) (lf 103361072824368) (lf 139103053766813) (lf 139103053766813)) (lf 3293523)) (node (node (lf 778267) (lf 7600923345159537033262) (lf 778267) (lf 778267)) (node (lf 138551351550138) (lf 91262686642188) (lf 138551351550138) (lf 138551351550138)) (node (lf 15772246187) (lf 8707773037675025088580) (lf 15772246187) (lf 15772246187)) (lf 1008923975214694486)) (node (node (lf 26940786647049) (lf 8265069188806141919290) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315480589) (lf 6936714443421567451156) (lf 7315480589) (lf 7315480589)) (lf 2039929) (lf 8043708236831480463376))) (node (node (node (lf 1946296333) (lf 1008926169741606936) (lf 1946296333) (lf 1946296333)) (node (lf 32439284424723) (lf 93464864047116) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430126278) (lf 828753594659766310) (lf 14430126278) (lf 14430126278)) (lf 3326247)) (node (node (lf 3691175955) (lf 8264961092519480180776) (lf 3691175955) (lf 3691175955)) (node (lf 66524279021593) (lf 74773770108936) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 115454224498736) (lf 843877) (lf 843877)) (lf 3539297)) (node (node (lf 4362346513) (lf 9298113871936450363438) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 107756703318028) (lf 565315) (lf 565315)) (node (lf 138554573168868) (lf 129749620686928) (lf 138554573168868) (lf 138554573168868)) (lf 7822122127965194256400)) (node (node (lf 101166412497032) (lf 8265105220901695832128) (lf 101166412497032) (lf 101166412497032)) (node (lf 113813078204559) (lf 9002812830075578630164) (lf 113813078204559) (lf 113813078204559)) (lf 14020088513050675347548) (lf 8855446040869469945872))))) (node (node (node (node (node (lf 286725) (lf 9298275985030361579536) (lf 286725) (lf 286725)) (node (lf 129204361715851) (lf 9150593972437638709312) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510223439) (lf 8707709960891962720276) (lf 6510223439) (lf 6510223439)) (lf 16980549869)) (node (node (lf 1140973579) (lf 1135030259721961496) (lf 1140973579) (lf 1140973579)) (node (lf 837769598262853778) (lf 111057050353676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510272597) (lf 1098969576328527910) (lf 6510272597) (lf 6510272597)) (lf 3375413)) (node (node (lf 14429642887) (lf 8855274917277769089064) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184553) (lf 6789140484234552836104) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 1062964968028782640) (lf 1925349) (lf 1925349)) (lf 3260777)) (node (node (lf 15100813469) (lf 9150666020136072118318) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 120952453464076) (lf 1663171) (lf 1663171)) (lf 7449731119) (lf 6420223621556246741008))) (node (node (node (lf 1409359877) (lf 1080956277062172696) (lf 1409359877) (lf 1409359877)) (node (lf 4094042149) (lf 8855419053356566134862) (lf 4094042149) (lf 4094042149)) (node (lf 102158438020455122562727954) (lf 6789167521225479897124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 14093861976347205419070)) (node (node (lf 26939175837705) (lf 1008892084880834588) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524332597) (lf 1062939679261450276) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 1062942977795948586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408193)) (node (node (lf 12550627475) (lf 7896161319033439420456) (lf 12550627475) (lf 12550627475)) (node (lf 102816283967642) (lf 828737103596027912) (lf 102816283967642) (lf 102816283967642)) (node (lf 7852564517) (lf 7748515317645549535288) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 125355601207458) (lf 1117005965339246644) (lf 125355601207458) (lf 125355601207458)) (node (lf 8486466157489704943750) (lf 891816085010481164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16443662515) (lf 7895990169053459496976))) (node (node (node (lf 4765048839) (lf 981884780365135896) (lf 4765048839) (lf 4765048839)) (node (lf 96218677297294) (lf 9150593983432754987092) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158341) (lf 9002812838871671652388) (lf 64327135158341) (lf 64327135158341)) (lf 3318163)) (node (node (lf 10134659219) (lf 9150512887853136592924) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 107759119622212) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 846777889042399280) (lf 6510321693) (lf 6510321693)) (lf 3490125)) (node (node (lf 121508719730837) (lf 9298167911833444024360) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389140541) (lf 90163174998028) (lf 8389140541) (lf 8389140541)) (node (lf 62129454243881) (lf 9002893916859104002108) (lf 62129454243881) (lf 62129454243881)) (lf 1008898681950724136)) (node (node (lf 1384489) (lf 8855301946572114755638) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 115454224498700) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139104933028069) (lf 8855274904083629555728))) (node (node (node (lf 11342520455) (lf 1080977167783411736) (lf 11342520455) (lf 11342520455)) (node (lf 3288670225) (lf 9298240000213807661152) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 882795693897973796) (lf 121510330671253) (lf 121510330671253)) (lf 3424537)) (node (node (lf 83418980840614172431630340) (lf 819747494782468136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136297) (lf 1098999263142862940) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520860) (lf 107757508788272) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277145)) (node (node (lf 1269911) (lf 9150449847353957941294) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 1062940778772611084) (lf 516155) (lf 516155)) (node (lf 8389533805) (lf 9002956971651933814852) (lf 8389533805) (lf 8389533805)) (lf 79168327057424)) (node (node (lf 31339370061833) (lf 7896134310629814681664) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241787917) (lf 6936741465019331723284) (lf 6241787917) (lf 6241787917)) (lf 13872496543863466164280) (lf 7896161305839299887120)))) (node (node (node (node (lf 1106053) (lf 1080949679992307736) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 7896161339924160348238) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 81370840432660) (lf 53331750412305) (lf 53331750412305)) (lf 16980484285)) (node (node (lf 5301985295) (lf 7822176177757792567324) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 129749620613132) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510272537) (lf 8707709970787567370278) (lf 6510272537) (lf 6510272537)) (lf 3424567)) (node (node (lf 1677893641) (lf 7896071247040891846696) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261800) (lf 747672308155727880) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990887) (lf 134148204068912) (lf 1990887) (lf 1990887)) (lf 3375473)) (node (node (lf 303139) (lf 1116992771199516724) (lf 303139) (lf 303139)) (node (lf 15369674949) (lf 828760191729549324) (lf 15369674949) (lf 15369674949)) (lf 62129722695729) (lf 7600815242275805528080))) (node (node (node (lf 4630618117) (lf 954858784151683096) (lf 4630618117) (lf 4630618117)) (node (lf 7315365937) (lf 9150593980134220103758) (lf 7315365937) (lf 7315365937)) (node (lf 133605361361107) (lf 801730896981262372) (lf 133605361361107) (lf 133605361361107)) (lf 2072769)) (node (node (lf 82209907429036952849072140) (lf 7084387479601361141788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538661720085) (lf 6375997488) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960977617098) (lf 828755795293700138) (lf 120960977617098) (lf 120960977617098)) (lf 3522881)) (node (node (lf 33537050976269) (lf 9298113868637915480104) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 882780300735184904) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 9002893914660080746552) (lf 15906676901) (lf 15906676901)) (lf 3375485)) (node (node (lf 88859811120685952419553314) (lf 1117009263874179124) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13289160840) (lf 990895278289027084) (lf 13289160840) (lf 13289160840)) (lf 68727329415221) (lf 9297942718657935556624))) (node (node (node (lf 13355786375) (lf 1135009369000722456) (lf 13355786375) (lf 13355786375)) (node (lf 96218677297294) (lf 8265123247394833252438) (lf 96218677297294) (lf 96218677297294)) (node (lf 6241820693) (lf 828752498369429540) (lf 6241820693) (lf 6241820693)) (lf 3293449)) (node (node (lf 12013723795) (lf 8043744272225569259548) (lf 12013723795) (lf 12013723795)) (node (lf 101167352135846) (lf 990900776048754758) (lf 101167352135846) (lf 101167352135846)) (node (lf 68725718556701) (lf 990893079265738800) (lf 68725718556701) (lf 68725718556701)) (lf 3457359)) (node (node (lf 990895282651873428) (lf 864786790262145070) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810909) (lf 891802890870751244) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044900) (lf 1098981670956695612) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 136352529055796)) (node (node (lf 57727112241189) (lf 8265105215404137693238) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529803) (lf 1062964968028782604) (lf 7315529803) (lf 7315529803)) (lf 1135043461982863588) (lf 7896071233846752313360))) (node (node (node (lf 756683911430455428) (lf 1008922871206674456) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703057) (lf 945830694914506760) (lf 7583703057) (lf 7583703057)) (node (lf 990909030104334484) (lf 1062939679261327396) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178789)) (node (node (lf 954848892909928580) (lf 963862685005807656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 738665108095467528) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 1098986069003108400) (lf 778327) (lf 778327)) (lf 3490139)) (node (node (lf 1318945) (lf 8855364992568851546158) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568176) (lf 882798990016725004) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104396091627) (lf 1098986069003403332) (lf 139104396091627) (lf 139104396091627)) (lf 963849490866044944)) (node (node (lf 101716168335525) (lf 9150512907644345892928) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315431437) (lf 846758097833033748) (lf 7315431437) (lf 7315431437)) (lf 8389615723) (lf 8043744265628499492880)))) (node (node (node (node (lf 1138823) (lf 819747494782369816) (lf 1138823) (lf 1138823)) (node (lf 3288686605) (lf 9150539936938691559502) (lf 3288686605) (lf 3288686605)) (node (lf 7583965201) (lf 1062930883168501780) (lf 7583965201) (lf 7583965201)) (lf 139104664395965)) (node (node (lf 11745222795) (lf 8855193845887406506012) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834789) (lf 990873288258060308) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120868889) (lf 1098969576328790054) (lf 8120868889) (lf 8120868889)) (lf 3309881)) (node (node (lf 84626873552489231146975240) (lf 9150449844055423057960) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 6789167505832317108232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 9002857882564526833714) (lf 1876069) (lf 1876069)) (lf 3539313)) (node (node (lf 1368227) (lf 1135009369000722484) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 882806686598234124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13577312605488510795824) (lf 9150341744470226436112))) (node (node (node (lf 10000343173) (lf 100059182432280) (lf 10000343173) (lf 10000343173)) (node (lf 7315169293) (lf 9298276019115222040654) (lf 7315169293) (lf 7315169293)) (node (lf 8929188018558074372242) (lf 891802890870849572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1974497)) (node (node (lf 87970662170760) (lf 8265006121918684200988) (lf 87970662170760) (lf 87970662170760)) (node (lf 93091568025198314593337380) (lf 129749620613168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 8707709972986590625834) (lf 1810525) (lf 1810525)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 9150548923247225389096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 738671705165299724) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820014244) (lf 1062950674377605176) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506557)) (node (node (lf 96218610196615) (lf 1008926169741606964) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 909834881834975244) (lf 1663051) (lf 1663051)) (lf 68727329300533) (lf 1008885487811067920))) (node (node (node (lf 13356032135) (lf 981890277923356696) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 8855446079352376918102) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 7305757420083579682852) (lf 64327135043605) (lf 64327135043605)) (lf 3457297)) (node (node (lf 14161436819) (lf 9298167905236374257692) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 111057654505546) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 882808885621522480) (lf 123709890977949) (lf 123709890977949)) (lf 3162451)) (node (node (lf 778273) (lf 8855256906177794457646) (lf 778273) (lf 778273)) (node (lf 139100906021021) (lf 1062939679260966924) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860028456) (lf 9003074060844199149628) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 1008919577168183374)) (node (node (lf 57728185999399) (lf 8855301948771138011194) (lf 57728185999399) (lf 57728185999399)) (node (lf 5033730061) (lf 738671705970737172) (lf 5033730061) (lf 5033730061)) (lf 1135043461982748884) (lf 9298023783451228373008))) (node (node (node (lf 13624369291) (lf 1008923970718318616) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446929) (lf 1098953083654496264) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151175) (lf 1098968476817358884) (lf 5839151175) (lf 5839151175)) (lf 3326245)) (node (node (lf 116558702747780) (lf 1134999473396023336) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953443865) (lf 828737101985054728) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600452128) (lf 990902974870536240) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473761)) (node (node (lf 2214797329) (lf 8265096203806836424750) (lf 2214797329) (lf 2214797329)) (node (lf 106115557171361) (lf 97859890708492) (lf 106115557171361) (lf 106115557171361)) (node (lf 131957302051044) (lf 1062964968028782672) (lf 131957302051044) (lf 131957302051044)) (lf 6198808649475800924176)) (node (node (lf 101166412513444) (lf 9150539929242110165056) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523139655) (lf 1062930883168043028) (lf 44535523139655) (lf 44535523139655)) (lf 2072701) (lf 9298122862643030704144)))) (node (node (node (node (lf 1335443) (lf 954855485616750616) (lf 1335443) (lf 1335443)) (node (lf 7315218469) (lf 8855401038958056620110) (lf 7315218469) (lf 7315218469)) (node (lf 50033618231379) (lf 747687703466000420) (lf 50033618231379) (lf 50033618231379)) (lf 1007727)) (node (node (lf 13892968591) (lf 8855220867485170778140) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 882795693293994020) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549304248285167640) (lf 909820588183650346) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3506491)) (node (node (lf 10537361555) (lf 8265069178910537269288) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 74772159791112) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 8707709980683172020280) (lf 7047258149) (lf 7047258149)) (lf 3309941)) (node (node (lf 3557105701) (lf 1116998268757737524) (lf 3557105701) (lf 3557105701)) (node (lf 15503843527) (lf 101162049536012) (lf 15503843527) (lf 15503843527)) (lf 7852679251) (lf 6862972500923845558288))) (node (node (node (lf 13221666949) (lf 123151745187864) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865974057336844) (lf 9150548947436481200212) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 6241820755) (lf 1062939679261065252) (lf 6241820755) (lf 6241820755)) (lf 3162371)) (node (node (lf 10738606216) (lf 7822347314543632957468) (lf 10738606216) (lf 10738606216)) (node (lf 93696104730989123407855654) (lf 990895278490615868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 846774590507466800) (lf 8389369947) (lf 8389369947)) (lf 3260743)) (node (node (lf 103914386186389) (lf 9150566937645734903848) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575925) (lf 846758097832804364) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 1062950674377801784) (lf 7047274567) (lf 7047274567)) (lf 3539327)) (node (node (lf 127005875364007) (lf 1117024657037197364) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 1062957271447273484) (lf 129206509461643) (lf 129206509461643)) (lf 112434676543674628493180980) (lf 7084369458605781860368))) (node (node (node (lf 9740061023700435124228) (lf 1135012667535654936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622097) (lf 9298239994716249522262) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319301) (lf 846766896878944292) (lf 134704470319301) (lf 134704470319301)) (lf 3195157)) (node (node (lf 46732801155093) (lf 7600842277067709333544) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558569) (lf 1062964968028889170) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890928797) (lf 1062952873400696880) (lf 123709890928797) (lf 123709890928797)) (lf 3424599)) (node (node (lf 778263) (lf 7822284274044454305838) (lf 778263) (lf 778263)) (node (lf 1135012671898730652) (lf 828753594659684364) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 129758144315562) (lf 990899676335702084) (lf 129758144315562) (lf 129758144315562)) (lf 1008923977362178134)) (node (node (lf 57727649128485) (lf 8265096210403906191418) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241787973) (lf 8707601874500905631764) (lf 6241787973) (lf 6241787973)) (lf 8121131113) (lf 8265069165716397735952))) (node (node (node (lf 1946296333) (lf 1117012562409111576) (lf 1946296333) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 97862910623756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211594469526) (lf 882796790993518630) (lf 118211594469526) (lf 118211594469526)) (lf 3391789)) (node (node (lf 5838921751) (lf 8855256902879259574312) (lf 5838921751) (lf 5838921751)) (node (lf 94300641405253634983526424) (lf 1062924286097981448) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 942181) (lf 120952453726256) (lf 942181) (lf 942181)) (lf 3162467)) (node (node (lf 6509830161) (lf 8855401021365870575662) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 108856349163532) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 134148204068944) (lf 7584211051) (lf 7584211051)) (lf 7895909104260166680592)) (node (node (lf 1400875) (lf 8855401031261475225664) (lf 1400875) (lf 1400875)) (node (lf 13893189830) (lf 6936804515414115024916) (lf 13893189830) (lf 13893189830)) (lf 14020088513050675347516) (lf 9150593946049359642640))))) (node (node (node (node (node (lf 155655) (lf 756690501989793816) (lf 155655) (lf 155655)) (node (lf 837765199679471754) (lf 9298167925027583557696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965263) (lf 9002857866071852417044) (lf 7583965263) (lf 7583965263)) (lf 16980549853)) (node (node (lf 1140973575) (lf 1117024657037197336) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620322978) (lf 115455096930316) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120885333) (lf 828753596270444582) (lf 8120885333) (lf 8120885333)) (lf 3424565)) (node (node (lf 14429905047) (lf 9150422822457658785832) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261814) (lf 738665111048454152) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 1062970465587003440) (lf 1990885) (lf 1990885)) (lf 3309929)) (node (node (lf 12953329809) (lf 9298239972726016966702) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 6979715084) (lf 1728707) (lf 1728707)) (lf 1974385) (lf 756683905725431824))) (node (node (node (lf 2483101701) (lf 1116985074618007576) (lf 2483101701) (lf 2483101701)) (node (lf 3288637453) (lf 9150566958536455831630) (lf 3288637453) (lf 3288637453)) (node (lf 120410953392339) (lf 6936741473815424745508) (lf 120410953392339) (lf 120410953392339)) (lf 2072825)) (node (node (lf 44531361882121) (lf 1080949679992504348) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 91266445205542) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357895706) (lf 1098971775351783466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440961)) (node (node (lf 14698111123) (lf 8265096200508301541416) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 828737105206640648) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 8117450199120411656248) (lf 6778560549) (lf 6778560549)) (lf 3539321)) (node (node (lf 1026913085091496068) (lf 1135020364117164084) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13356277897) (lf 909830483788398604) (lf 13356277897) (lf 13356277897)) (lf 16309182643) (lf 8264925050528321617936))) (node (node (node (lf 9597689991) (lf 1080963973643681816) (lf 9597689991) (lf 9597689991)) (node (lf 11745444006) (lf 9298167936022699835476) (lf 11745444006) (lf 11745444006)) (node (lf 64327135158293) (lf 6936804524210208047140) (lf 64327135158293) (lf 64327135158293)) (lf 3350935)) (node (node (lf 10403094675) (lf 8265096193911231774748) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1062957271447494724) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 882806686598234160) (lf 68725987057693) (lf 68725987057693)) (lf 3359055)) (node (node (lf 846764701413228692) (lf 9150666016837537234984) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311901) (lf 828752495148040204) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500754985) (lf 8707773033276978577468) (lf 66527500754985) (lf 66527500754985)) (lf 136347495333923)) (node (node (lf 26940786663461) (lf 9150449851752004452406) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 120952453726220) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 139104933028053) (lf 9297996761853464100880))) (node (node (node (lf 9731907717) (lf 1117005965339246616) (lf 9731907717) (lf 9731907717)) (node (lf 7583703081) (lf 9298276037806919712880) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206549) (lf 8707745998485074772004) (lf 134705007206549) (lf 134705007206549)) (lf 3391773)) (node (node (lf 117108525670547) (lf 864783491727261736) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136281) (lf 129749620686943) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232471708) (lf 990899676335603760) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3342681)) (node (node (lf 1269903) (lf 9298023799943902789678) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 93461709930508) (lf 516151) (lf 516151)) (node (lf 8389533805) (lf 8707854102468317904964) (lf 8389533805) (lf 8389533805)) (lf 819734300642705424)) (node (node (lf 57728186064937) (lf 8043708263219759530048) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315529741) (lf 765693305882492948) (lf 7315529741) (lf 7315529741)) (lf 16712114361) (lf 8265096187314162008080)))) (node (node (node (node (lf 1138821) (lf 1116978477548142616) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 8043735292514105196622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 1062930883168305172) (lf 62127843434513) (lf 62127843434513)) (lf 16980353213)) (node (node (lf 9731956875) (lf 7895963154052764991516) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 134148203995148) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120885273) (lf 882796793409601574) (lf 8120885273) (lf 8120885273)) (lf 3522871)) (node (node (lf 3825410069) (lf 8043645199630836695080) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 7231871349203642138632) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1099008059235991600) (lf 1990891) (lf 1990891)) (lf 3408241)) (node (node (lf 319523) (lf 864793387331960884) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 846774590507466764) (lf 14295801989) (lf 14295801989)) (lf 62129722499121) (lf 7895963147455695224848))) (node (node (node (lf 2483200005) (lf 1008901980485435416) (lf 2483200005) (lf 2483200005)) (node (lf 7315267597) (lf 9298167932724164952142) (lf 7315267597) (lf 7315267597)) (node (lf 120410819158163) (lf 828752495148138532) (lf 120410819158163) (lf 120410819158163)) (lf 2040049)) (node (node (lf 82209907429036952849072136) (lf 8264979100320919928860) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64325524299813) (lf 115455096930352) (lf 64325524299813) (lf 64325524299813)) (node (lf 120960977617050) (lf 9002839863767970807850) (lf 120960977617050) (lf 120960977617050)) (lf 3547567)) (node (node (lf 51129237020685) (lf 8043744278822639026216) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 990866690986868744) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 909828285167910968) (lf 16443547845) (lf 16443547845)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 1008923970718318644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13289160840) (lf 103361072824332) (lf 13289160840) (lf 13289160840)) (lf 68727597867093) (lf 819734300642934800))) (node (node (node (lf 11208351879) (lf 927847081589604376) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 8855419057754612645974) (lf 3288719401) (lf 3288719401)) (node (lf 7852433477) (lf 8707691955289546227748) (lf 7852433477) (lf 7852433477)) (lf 3326217)) (node (node (lf 14161207443) (lf 8265105201110486532124) (lf 14161207443) (lf 14161207443)) (node (lf 101167352135830) (lf 108858631249990) (lf 101167352135830) (lf 101167352135830)) (node (lf 8389369885) (lf 101162049536048) (lf 8389369885) (lf 8389369885)) (lf 3490127)) (node (node (lf 990895282853224596) (lf 954858784151732270) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8389107741) (lf 909817289648668684) (lf 8389107741) (lf 8389107741)) (node (lf 13282160193960349040680) (lf 9003002003250161090620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 927847087293972544)) (node (node (lf 31339370061863) (lf 8855401025763917086774) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436432397) (lf 1062970465587003404) (lf 5436432397) (lf 5436432397)) (lf 1135043461982863572) (lf 8265006115321614434320))) (node (node (node (lf 11476787339) (lf 1080980466318344216) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 990866691188293640) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098995421161226388) (lf 1098968476817162276) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195173)) (node (node (lf 116558702747794) (lf 1008898681950601256) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339638497305) (lf 747672307484426248) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 108857020432432) (lf 778319) (lf 778319)) (lf 3539291)) (node (node (lf 2214830097) (lf 9150512897748741242926) (lf 2214830097) (lf 2214830097)) (node (lf 11806208975238779568160) (lf 93463857414156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104396091621) (lf 990902974870585418) (lf 139104396091621) (lf 139104396091621)) (lf 1008885487810838544)) (node (node (lf 92919941079177) (lf 9298086860234290741312) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315628045) (lf 882786895388868628) (lf 7315628045) (lf 7315628045)) (lf 8389615707) (lf 8265105194513416765456)))) (node (node (node (node (lf 1204359) (lf 837761893560287256) (lf 1204359) (lf 1204359)) (node (lf 7315267627) (lf 9298113889528636407886) (lf 7315267627) (lf 7315267627)) (node (lf 62128917192721) (lf 747687701318516772) (lf 62128917192721) (lf 62128917192721)) (lf 139104127525053)) (node (node (lf 13892706443) (lf 9150341751067296202780) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834773) (lf 81370840555540) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967193) (lf 1062940778773151782) (lf 8120967193) (lf 8120967193)) (lf 3359035)) (node (node (lf 3959660571) (lf 9298023796645367906344) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 6936741458422261956616) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 9003001997752602951730) (lf 7315726437) (lf 7315726437)) (lf 3178869)) (node (node (lf 1400995) (lf 954868679756480564) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 909828284765110284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13577312605488242360368) (lf 9297915697060171284496))) (node (node (node (lf 11074084997) (lf 105557411659800) (lf 11074084997) (lf 11074084997)) (node (lf 7315365901) (lf 8043744303011894837332) (lf 7315365901) (lf 7315365901)) (node (lf 8929206032956583854226) (lf 909817289648767012) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1974465)) (node (node (lf 9731948680) (lf 8855301932278463594524) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593337364) (lf 990889780932476978) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321755) (lf 8707746001783609655338) (lf 6510321755) (lf 6510321755)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 9298122875837170237480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 765693303332175884) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 1098979471933440056) (lf 1892455) (lf 1892455)) (lf 3539325)) (node (node (lf 127005338443943) (lf 1117012562409111604) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 107757508788236) (lf 6107553867) (lf 6107553867)) (lf 68727329169461) (lf 1080943082922737680))) (node (node (node (lf 1122313) (lf 1008911876090232856) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 9150593984532266614870) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 7453331372673524531236) (lf 121510330785989) (lf 121510330785989)) (lf 3490065)) (node (node (lf 1220629) (lf 9150666010240467468316) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1098989367538212938) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766869) (lf 103359462211632) (lf 139103053766869) (lf 139103053766869)) (lf 3195219)) (node (node (lf 221207) (lf 9150404811357684154414) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 1098968476816801804) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726091) (lf 909834882237677636) (lf 15906726091) (lf 15906726091)) (lf 1008919579315667022)) (node (node (lf 57727112241161) (lf 9150449853951027707962) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628107) (lf 6567779561946705330196) (lf 7315628107) (lf 7315628107)) (lf 8121147447) (lf 7822347307946563190800))) (node (node (node (lf 13624500363) (lf 1080981565829988376) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 81370235961356) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 9003074047650059616292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162407)) (node (node (lf 1237015) (lf 7084369471799921393704) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 846751500762972168) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304993) (lf 111057654333488) (lf 15101304993) (lf 15101304993)) (lf 3490145)) (node (node (lf 4362346521) (lf 8855392014166615818286) (lf 4362346521) (lf 4362346521)) (node (lf 12953559225) (lf 101158828245004) (lf 12953559225) (lf 12953559225)) (node (lf 138554573168874) (lf 1062970465587003472) (lf 138554573168874) (lf 138554573168874)) (lf 6420169578360718196752)) (node (node (lf 92919873962120) (lf 9298113881832055013440) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929465358) (lf 1098959680723877908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727732084829) (lf 8265123208911926280208)))) (node (node (node (node (lf 7158066364012550996100) (lf 963862685005709336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093992973) (lf 9150548944137946316878) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222141603906) (lf 747687705076613156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1007711)) (node (node (lf 1187857) (lf 837755296490618908) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 945846088077295652) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 93463857463338) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 10537361547) (lf 8855364989270316662824) (lf 10537361547) (lf 10537361547)) (node (lf 103366643826858) (lf 990866690986606600) (lf 103366643826858) (lf 103366643826858)) (node (lf 7852630117) (lf 9002857885863061717048) (lf 7852630117) (lf 7852630117)) (lf 3342709)) (node (node (lf 88255274414891845003001860) (lf 1135012667535654964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 1062950674377408524) (lf 13893165191) (lf 13893165191)) (lf 7852679219) (lf 7084333429808762830864))) (node (node (node (lf 13221798021) (lf 131948911951896) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 9298122900026426048596) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933445) (lf 1098968476816900132) (lf 5704933445) (lf 5704933445)) (lf 3187075)) (node (node (lf 3422724115) (lf 7896134290838605381660) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 909834883244310596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 97861903990832) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 121506572230805) (lf 9298140890235679752232) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 1062930883167813644) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 9003074058645175894072) (lf 7047274535) (lf 7047274535)) (lf 113260637044760)) (node (node (lf 8486285992611741450374) (lf 1135039055815114804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768011) (lf 111056043720716) (lf 129207314768011) (lf 129207314768011)) (lf 139104933028083) (lf 8855256889685120040976))) (node (node (node (lf 9740061028098481635332) (lf 963883575726948376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 9298276023513268551766) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 8707709969688055742500) (lf 117112149942421) (lf 117112149942421)) (lf 3277077)) (node (node (lf 46732801187861) (lf 8264925063722461151272) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 1098993765584724050) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 1098981670956531760) (lf 139103322218653) (lf 139103322218653)) (lf 3178841)) (node (node (lf 1319067) (lf 7896071250339426730030) (lf 1319067) (lf 1319067)) (node (lf 138551150198940) (lf 846767993437601804) (lf 138551150198940) (lf 138551150198940)) (node (lf 1941613) (lf 107759119499332) (lf 1941613) (lf 1941613)) (lf 1080981569252753494)) (node (node (lf 31338833158153) (lf 8265105217603160948794) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529797) (lf 9002749779680795328532) (lf 7315529797) (lf 7315529797)) (lf 66528306077753) (lf 8855364976076177129488))) (node (node (node (lf 139277) (lf 1135026961187029016) (lf 139277) (lf 139277)) (node (lf 92487031319405306755432466) (lf 103360468844556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430126230) (lf 91264834207782) (lf 14430126230) (lf 14430126230)) (lf 3457325)) (node (node (lf 12282159251) (lf 9150404808059149271080) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 666607517010395144) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 6979977264) (lf 942183) (lf 942183)) (lf 3195235)) (node (node (lf 6510092321) (lf 9150548926545760272430) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 111055640854540) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 1099008059235991632) (lf 7584211047) (lf 7584211047)) (lf 8264843985735028801552)) (node (node (lf 3959808043) (lf 9150548936441364922432) (lf 3959808043) (lf 3959808043)) (node (lf 113813011087502) (lf 828743700665794580) (lf 113813011087502) (lf 113813011087502)) (lf 14020088513050675216444) (lf 9298167898639304491024))))) (node (node (node (node (node (lf 286739) (lf 85765396856856) (lf 286739) (lf 286739)) (node (lf 1053944579064422562) (lf 9150666030031676768320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465169) (lf 8117450179329202356244) (lf 5436465169) (lf 5436465169)) (lf 16980549821)) (node (node (lf 3154255887) (lf 1135043453861691416) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 120952655151116) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5839167513) (lf 828753597881057318) (lf 5839167513) (lf 5839167513)) (lf 3359031)) (node (node (lf 963870385950048390) (lf 7600923341861002149928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 738665112659066888) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 1098999263142838320) (lf 1876131) (lf 1876131)) (lf 3342697)) (node (node (lf 15100813457) (lf 864791188308672564) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 129749620228108) (lf 1613893) (lf 1613893)) (lf 62129856946281) (lf 6715371526736136437776))) (node (node (node (lf 4630585349) (lf 1134999473395925016) (lf 4630585349) (lf 4630585349)) (node (lf 7315267621) (lf 9298140911126400680014) (lf 7315267621) (lf 7315267621)) (node (lf 133605092925651) (lf 765702101975515172) (lf 133605092925651) (lf 133605092925651)) (lf 2072817)) (node (node (lf 44533509398541) (lf 1116978477548339228) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 107758515421232) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 6936777505910978658346) (lf 121510733439179) (lf 121510733439179)) (lf 3473729)) (node (node (lf 14698111115) (lf 8855392010868080934952) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026805) (lf 8707691939896383438856) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 882806689014251576) (lf 16443613413) (lf 16443613413)) (lf 3187075)) (node (node (lf 125355399856260) (lf 1008922871206674484) (lf 125355399856260) (lf 125355399856260)) (node (lf 1622212) (lf 103359462211596) (lf 1622212) (lf 1622212)) (lf 134156727763122) (lf 8855220860888101011472))) (node (node (node (lf 10134560903) (lf 1116992771199516696) (lf 10134560903) (lf 10134560903)) (node (lf 11745443982) (lf 9150666041026793046100) (lf 11745443982) (lf 11745443982)) (node (lf 6241820741) (lf 7231952429390097743908) (lf 6241820741) (lf 6241820741)) (lf 3178761)) (node (node (lf 12013707411) (lf 8855392004271011168284) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1098986069003329604) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 909828284765110320) (lf 8389369941) (lf 8389369941)) (lf 3408207)) (node (node (lf 990879889489084564) (lf 9298239969427482083368) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094074909) (lf 846766893925957644) (lf 4094074909) (lf 4094074909)) (node (lf 62129454227497) (lf 103361072988220) (lf 62129454227497) (lf 62129454227497)) (lf 136350381572148)) (node (node (lf 31338833174565) (lf 8265069186607118663734) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 6979977228) (lf 5436432453) (lf 5436432453)) (lf 136905641205973) (lf 7600923328666862616592))) (node (node (node (lf 11342520453) (lf 1135020364117164056) (lf 11342520453) (lf 11342520453)) (node (lf 4362477585) (lf 74773166129160) (lf 4362477585) (lf 4362477585)) (node (lf 134704470204565) (lf 9002893903664964468772) (lf 134704470204565) (lf 134704470204565)) (lf 3490077)) (node (node (lf 117108525670533) (lf 927833887449972776) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542185) (lf 134148204068959) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 107759119401008) (lf 794719) (lf 794719)) (lf 3359067)) (node (node (lf 1237135) (lf 7822347324439237607470) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 828755793682972684) (lf 516143) (lf 516143)) (node (lf 925805) (lf 9003002007648207601732) (lf 925805) (lf 925805)) (lf 837748699420622864)) (node (node (lf 57727649128457) (lf 8265069192104676802624) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628101) (lf 801722100888240148) (lf 7315628101) (lf 7315628101)) (lf 16712106168) (lf 8855391997673941401616)))) (node (node (node (node (lf 1204357) (lf 783718697226534936) (lf 1204357) (lf 1204357)) (node (lf 3288686629) (lf 8265096221399022469198) (lf 3288686629) (lf 3288686629)) (node (lf 7584096337) (lf 1098959680724140052) (lf 7584096337) (lf 7584096337)) (lf 139104664527069)) (node (node (lf 11745239183) (lf 8043537106642709839900) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 909808494965243924) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967253) (lf 91266445082662) (lf 8120967253) (lf 8120967253)) (lf 3178809)) (node (node (lf 3825475609) (lf 8265006128515753967656) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 747672311913824264) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 8707691962986127622194) (lf 1925283) (lf 1925283)) (lf 3457393)) (node (node (lf 417827) (lf 1008908577555300404) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 1062947375842476044) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129454063665) (lf 8264898028930557345808))) (node (node (node (lf 4630683653) (lf 1080959575597105176) (lf 4630683653) (lf 4630683653)) (node (lf 4093943821) (lf 9150666037728258162766) (lf 4093943821) (lf 4093943821)) (node (lf 133605361377491) (lf 846766893926055972) (lf 133605361377491) (lf 133605361377491)) (lf 2040033)) (node (node (lf 82209907429036952849055752) (lf 9297996768450533867548) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325524299797) (lf 120952655151152) (lf 64325524299797) (lf 64325524299797)) (node (lf 120960977551514) (lf 7231970447087142141994) (lf 120960977551514) (lf 120960977551514)) (lf 3195205)) (node (node (lf 51131384569877) (lf 8265105207707556298792) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124085) (lf 74773770665992) (lf 4094124085) (lf 4094124085)) (node (lf 16443547813) (lf 8707773031077955321912) (lf 16443547813) (lf 16443547813)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 1080981565829988404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1622152) (lf 1062952873400696844) (lf 1622152) (lf 1622152)) (lf 68727597867061) (lf 864770297587728400))) (node (node (node (lf 13355835527) (lf 954868679756480536) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 9150566962934502342742) (lf 4362477615) (lf 4362477615)) (node (lf 5704818709) (lf 9002839860469435924516) (lf 5704818709) (lf 5704818709)) (lf 3375377)) (node (node (lf 12013756563) (lf 8265123215508996046876) (lf 12013756563) (lf 12013756563)) (node (lf 101167352037526) (lf 1062958370959122502) (lf 101167352037526) (lf 101167352037526)) (node (lf 123709890978005) (lf 1062950674377408560) (lf 123709890978005) (lf 123709890978005)) (lf 3539279)) (node (node (lf 270363) (lf 1080959575597154350) (lf 270363) (lf 270363)) (node (lf 106115557187741) (lf 90165322481676) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196222757368004648) (lf 1062952873401057340) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 954876381639639118)) (node (node (lf 26940786663433) (lf 9150666024534118629430) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241738821) (lf 129749620686860) (lf 6241738821) (lf 6241738821)) (lf 1117027414004498644) (lf 8855301925681393827856))) (node (node (node (lf 13624270987) (lf 1117009263874179096) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 74773770788872) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653250196) (lf 9003001990056021557284) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260709)) (node (node (lf 116558232961156) (lf 1080956277062271016) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119913) (lf 765686706262343688) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 1062958370958917680) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 4362346525) (lf 9298086850338686091310) (lf 4362346525) (lf 4362346525)) (node (lf 11806208975238779502624) (lf 93465468026892) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1135039063399416036) (lf 1062960569982255178) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 1080943082922508304)) (node (node (lf 101716168335497) (lf 8265096213702441074752) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802479628) (lf 81369229557780) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 8389615675) (lf 8855401004873196158992)))) (node (node (node (node (lf 1204363) (lf 864783491727163416) (lf 1204363) (lf 1204363)) (node (lf 4093992997) (lf 8043744299713359953998) (lf 4093992997) (lf 4093992997)) (node (lf 12396716473473078771728) (lf 6789149506826970382372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1139544861982818492)) (node (node (lf 11745222791) (lf 9297915703657241051164) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299827) (lf 1062930883168428052) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549304248956272724) (lf 828755793683021866) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3391803)) (node (node (lf 6107144219) (lf 7822347321140702724136) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 828737101985349640) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 846777890384609336) (lf 7852597349) (lf 7852597349)) (lf 3195253)) (node (node (lf 1466531) (lf 1008911876090232884) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 101160438923276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13577312604388730732592) (lf 783705503489703952))) (node (node (node (lf 13221568645) (lf 116553870114840) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865974057386020) (lf 8265105231896812109908) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 8929206034056095482002) (lf 90165322580004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1843393)) (node (node (lf 10738606222) (lf 9150449837458353291292) (lf 10738606222) (lf 10738606222)) (node (lf 1499191) (lf 101162049855544) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1098971775352045610) (lf 68725987057755) (lf 68725987057755)) (lf 3162439)) (node (node (lf 85837127663780156267462668) (lf 8265123222106065813544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 81367081844748) (lf 8389107771) (lf 8389107771)) (node (lf 7449944167) (lf 9002956965054864048184) (lf 7449944167) (lf 7449944167)) (lf 3359103)) (node (node (lf 127005875314855) (lf 1080987063388209204) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 990899676335603724) (lf 129207314800843) (lf 129207314800843)) (lf 112434676557187077582389332) (lf 1116971880478572560))) (node (node (node (lf 13745036271623) (lf 1080969471201902616) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189333009) (lf 9298167937122211463254) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206611) (lf 846766895268331556) (lf 134705007206611) (lf 134705007206611)) (lf 3522833)) (node (node (lf 29139004497941) (lf 9298239962830412316700) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 990907373118521426) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733455517) (lf 990895278289027120) (lf 121510733455517) (lf 121510733455517)) (lf 3277139)) (node (node (lf 221199) (lf 8855274920576303972398) (lf 221199) (lf 221199)) (node (lf 105565801365660) (lf 765703198936973324) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906726059) (lf 8117477227315245695044) (lf 15906726059) (lf 15906726059)) (lf 1135020366734786638)) (node (node (lf 31339370061861) (lf 9298023806540972556346) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241738765) (lf 6789140490831622602772) (lf 6241738765) (lf 6241738765)) (lf 7986667575) (lf 7896134284241535614992))) (node (node (node (lf 909820593553129611) (lf 1117010363385823256) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 32439284441139) (lf 90166329114636) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 6936741474914936373286) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 3691192343) (lf 7600878305864728363048) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 990866690986311688) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101296800) (lf 1062960569982206000) (lf 15101296800) (lf 15101296800)) (lf 3514795)) (node (node (lf 6509830169) (lf 9150539919346505515054) (lf 6509830169) (lf 6509830169)) (node (lf 106115490054304) (lf 103358119936012) (lf 106115490054304) (lf 106115490054304)) (node (lf 138554371817700) (lf 1098999263142838352) (lf 138554371817700) (lf 138554371817700)) (lf 7084252365015470014480)) (node (node (lf 101166412513416) (lf 8043744292016778559552) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 6936777493816350752788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329366109) (lf 9298140877041540218896)))) (node (node (node (node (lf 1089541) (lf 981877083783626776) (lf 1089541) (lf 1089541)) (node (lf 7315365931) (lf 9298122896727891165262) (lf 7315365931) (lf 7315365931)) (node (lf 102157552558725185994768402) (lf 8707610890496253411364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 974943)) (node (node (lf 26939175854089) (lf 864776894657495068) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538930286629) (lf 990882084351082532) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 990885382684278826) (lf 51133398278219) (lf 51133398278219)) (lf 3350935)) (node (node (lf 12550643867) (lf 9150512894450206359592) (lf 12550643867) (lf 12550643867)) (node (lf 103366643826842) (lf 74773770403848) (lf 103366643826842) (lf 103366643826842)) (node (lf 7315693605) (lf 7453367412465659838520) (lf 7315693605) (lf 7315693605)) (lf 3252619)) (node (node (lf 125905424130181) (lf 981897974504865844) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909063) (lf 1098979471933243404) (lf 15503909063) (lf 15503909063)) (lf 7718199347) (lf 7600842263873569800208))) (node (node (node (lf 2617319431) (lf 136347495333912) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 8265123246295321624660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433491) (lf 6936777502612443775012) (lf 7852433491) (lf 7852433491)) (lf 3219847)) (node (node (lf 5570207763) (lf 8043708243428550230044) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 945863680263340100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 1062947375842476080) (lf 6510321749) (lf 6510321749)) (lf 3342663)) (node (node (lf 103914654638229) (lf 8855446054063609479208) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 747687700647411724) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 8117450201319434911804) (lf 6912794663) (lf 6912794663)) (lf 927831143905607708)) (node (node (lf 8486322021408760414342) (lf 1135043453861691444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 990902974870536204) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 136905641320661) (lf 9150404794865009737744))) (node (node (node (lf 9740061028098951421958) (lf 981897974504865816) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695688721) (lf 9298167939321234718810) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 9002857874867945439268) (lf 134704470319253) (lf 134704470319253)) (lf 3293461)) (node (node (lf 83417800140907063963435012) (lf 8855220874082240544808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 120953259155548) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 891820483057057840) (lf 139103053717661) (lf 139103053717661)) (lf 3211609)) (node (node (lf 1319063) (lf 8265006131814288850990) (lf 1319063) (lf 1319063)) (node (lf 138551351550108) (lf 91264834125836) (lf 138551351550108) (lf 138551351550108)) (node (lf 68727060930667) (lf 1062957271447371844) (lf 68727060930667) (lf 68727060930667)) (lf 756683904919994384)) (node (node (lf 57728185999397) (lf 9298167921729048674362) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436383245) (lf 747678905225494548) (lf 5436383245) (lf 5436383245)) (lf 8121131065) (lf 9150512881256066826256))) (node (node (node (lf 237581) (lf 1080987063388209176) (lf 237581) (lf 237581)) (node (lf 102816619585683) (lf 107758515421196) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430027926) (lf 91266444820518) (lf 14430027926) (lf 14430027926)) (lf 3359023)) (node (node (lf 14429642899) (lf 7084387486198430908456) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 6125057697579801018376) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 129749620490288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178857)) (node (node (lf 10805813393) (lf 8855446057362144362542) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 5369102348) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 9003002015344788996178) (lf 7584211023) (lf 7584211023)) (lf 8855139796094808195088)) (node (node (lf 102816082649227) (lf 8855419045659984740416) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893189774) (lf 8707691946493453205524) (lf 13893189774) (lf 13893189774)) (lf 14020088513050138345532) (lf 9150666003643397701648))))))
set_option maxRecDepth 524288 in
private def p21834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd841b5437d86fa10821cac37b072910761be841c883f0df420f44a589d212921fac4ed07e9128627484a08d571ab4355469d8d5a1a72346c6ad0d19195e35686568ccf1bdc33346c38dee1b0a366c6f70d991a7e37b86ea8cab1bdc32a46738d3e19ca326c69f0c991b6637786d88e1f1c4438746cb8e221b2a33ec7110cf91a1639186848db71c8c36d47098e5e1cb2374c72f0dd11b0639786c08d2f1cbc34b467b8e5e19ea37dc7390df51b9e39c86e68d8b1ce436246958e721a52343c7390d0d1bf638487188dc71c2437146918e121a42368c71f0da11b7e39486de8c771c9c31d40098e4e0022369c7270da5188e39d86228df71cdc31144ff8dfa13fa31dc6fb09fd002631d80089c4700ec231838e86230d8c188431386c60c4a251c4e9094511d6275847487ef13b41fb442386fa108a70ac37f1c2938160c98e049c170dfc7054e09870a38226e8c5411ba137360bd8dcc9bbb06146ee4dc186c637026d8c37b1b61388626c8da6834306440d041a38322068a102c195040908260ca8208840f0654103438f86fe0e3a1e0c38307810efe1c183be8ba7065c2e941bf832606fa0e0c1930381082e0ca820a8507065c1414287832e0a1a21bc385086d0a160cb82848513065c144420d832a08321d1c38107450f0e1c183c2878b0e0c1e24435870a10d2709c3811c2537de0ca8df6834b14bc0d24dbf832e36fa36bc03b0dad387e06c89aa809b01340de46638e46198a70ec15702611a2e391868a9c3716e41c486b30e35386632f871a9c2f013404b81bc9c2b14a41c74e1380a615041d14097812e024c00e438986f20e22708c26304ca1f3a707c08f049119a635686689083124c247848510e5046e08d801c85c70b8c420881705be204a420c2f705ca23d2171c2f905c60bd44204de5809200cc0354de38a62378a4e2c379005e038c6f28388908f27144234e0d873e11fa4e2c9c505e60b7447e49c592260b844e24e0b807a0e3a423c847104a0b6c42c4e09819210d2703c01500d5381602481be84f7063c13d4e0384be258a700c22b046a2d0a219c385019210ca6ffc385086537f629d80410a9e01746fdc7050c971bbc3254df9823e05226fbc55900ea082a6fac5af0bf936160c08376834f064429781a6843f087c6c28b69042a2eba6c2cd8504222dc210fcb6516ee087c5c34cb3845232ca6f9c5190a9d367e239849a962704440858b388e1b26ec4da870d137d0f5658983d5176e0f445e643d596260f541e78bba977f06440f582cd03810f561ea8b1397822efc1f38bb2930f2c4c0858be09067367c4198df3130e0bdc4c54df385ba0b944cd48339b3e20fc41982df106937c601c80e89bdf079c0e78b6096232c4459081d1166137b663d81d519cd37ae1eb83d31ac91ace37786b29bd314bc2e5465f8dde197a6f3c5270c22172a6f2c6b50cc31a7c3304de3807a36ea6d2c5411b49378604883fe9bbf16041b3825f010e08fa386c5ed0ac612ec2ff85930e5a1cbc3864ddd811e02da1b7c36102fa0d0c1b74ddb8b0237662b285929b9b139c20a84f28d03061c6e640bb8e4e1a0205ac0bb02c202d20d2c191007206926ebc25904de1e726eac0910165374e28885bd0add0af61b282bc9b870d846e1404f8702013c04d83a29ba30b046d2467f8e7219fa6e7c6f10ccb1cbc33246b789ce15fc1fb85950d6e1b126e6c08f017106f60c981bc9b4b064c6d24d5599fe0f446784bb59b9a357c5da8d549b9b37341e983d1179137366b783eb17792ed61ec83d11769372e04d83fe9b930e0412483ff00a60e8a6e3c42b095935d66ba8d5f07d22f226bac3e707da2ed25afcc9107d62d7a6adcbc51aea0fac6ad4dc58d521bd637b86f49b8705f41b84dc18be204641884dbf8b4a034c143414d811e0614058414b829605740a64dbd8a3606726d8c53f00860e5a6ccc66d0c931ca43244aeb820a0b3232ec10508f903ce33787090cb903b6079800f01d91af635e8227044a2bea35ecaeb045a2c22321c3830c8519e606180e88c87156403a83c28c7f145c324864b0c7e190c38b87050b7213f42a740c3818a030c0b446759b6219d2322c1971b3102863228678813f1bbc35e4021813e028401046b78e721c2a010c02116fd18f631e86b69b7706440d240038006000429e81ac9b731adc6d8c7270dfd1b5e1bf8db08c83190436b47018c7e1c026dbc54f09fa16da35cc63f0d7136d62ed8b889b6714c46d64db18a5a119c1c74daf8e4e19d26d6c191034d36ae29e854e9b531bcc329c7110ca515e607f8103003915d62bc85030ae9040608080fd0039369e09084ac9b4b014c0df4da38d2a1ce43954da186c20dba2e9c0c7050d17362e985050b99367e6cf8da105e20b644204da19b3e271416b88589b3f0bac16a82e9108d328e6ce8b650466328a6cec227044a083c5b84221968630ec1108c2098eb31d461e822d16a932ce1168213196521de248848f090621da6cdc58f0b1a34ea6ccc0c70b460a1a6cbc15f02c60522697cd971a5e0fac68f4d9787b20f4c6944d9582c205940a44d9385820c12140c1930a160a040e04d91971a2d1c14d8bb09b1b3634151829f1879363e08f831e9b1b30b41568cd09b17362c2c6858919b1362e66d858f1a9d3626026805102d1361e12e82730f51361611a822b043e2d926c1c17d06d9) (ReplayFast.packedGroup 6 0xcc731c0c701dd02063158635010139867308e630c56266c1348dde9cd701a43404d559aaa338a734c5031ccf14342e74e658a5e068a731ce61114e00243158cd50682266a730c8a7001226fc03f834d174d397e01a852b1b5939761ce84008dd31ba43784e5b9b4204d472cc6670d5100863db80211cb2266a327c64f07113966133807d16fd00863db862b0c6a26fc4dd826b004106e60dc827f003908fe08a823e9caf07bc124423f867208fa363c6e90d8d395638585929ca7047c1904e518aea336a6e9c9bb001218dc4cd84dd137e15d42b3834319b50f3e5c18b79079e2df26dec3b50b060fd2679c1811bf126c601c8dac9317153c380866c8e9318dc4dc47458e8a0fa41eb8ce08e8b33941e98cf28d3f0d146d04543898a0e4a11fc5ef0625002611f8e270011020e1128b6c8013002404182798c6626e2041cbbf001218cc041423b9b4207f62ff80858e121a8a041c7b7137202140418267133502be0d882cf02ce0922042c0af010a26fa057c62700110216041899b02f60c942608e16810705ec6de832506aa0d3c34f89be801308fc4dd85430db626ec041800904d2266a004c08300121edc4dd82531bba2542041c5430c5202064dd89bf004315d42b18cfe801326ec13589bb1b7a08fc0e183250e921d144d8835506a6266c4c881790ace01f46d081fd1c7e1aa435086a30d4e25440408157010a020c32a86950cf61c3c05782390476164c2cb802103f6062c30d824b0cd60c440d8800904f2262a4d8c9bb137e158c2ba807d170d150e4dd8dbd064a26e420789b106aa0d4c4cd817d04d2368470b86a709661c3c2b384b50b2626d42bf85810242150c25749b1937e26e44dd84c11ba636f4192834f1361374e4cd817d064a09a470b4d839b0637326decdbd1c9e36f46ef840f1b7a374c6ef4e0180d202e26e9c8a702e236f41928e0104d2266c1a88991022a130c03f8dd29c03229c7008dbc9c9f18a44dc4e4d80f22dfa725c1571c7d377e31389ba8cff0674327c6730d6907f6135808703fa02ac6ef867f0c9d12962f883b5094938b608082ce9b7b26fc4538e2d13720d7c6de86351375392604880b69b7b131411f83250ca61edc0c28dbd0812268c723c0691ba936f619284c50ca61edc2b28171047e0e4c37886f30e121c3c2ff861b0b26094c4a880690299194e0b8841504d601e46e68dbd0de6055c32980aa9c8b12c4257842509c938b63198e2c9c872d3c5b6820f16fd390600782869c7f368471580aa9c5b26fc4dd85631c5a229c2ba807f179138f67188e3b8e26164a71cc5ff1c5f19a439a4e2d847e1b6c31989ba9c4f01a405a46db882610143db89a300d217ae0c38dd4847f08fc3138e270bd626e436d899b02fa26fc47883250982098470b42c984fe0b22713c5eb13722efc2f589b91bb7100c4d1809108020e6471749b1932217bc71686388e3f0e6c288470d809206f236dc635047d1a7e4c885ef0c7313042b486199b060e4a2f5c633047d17a629581a28a8f048425740b382ca02ca20dc5ed094908fe4dd88f1064a106c4dc840f047e0994306862b1c02266c453817d1c2e0d4c6d084b50d4e26d42b3870f0242164c257857f0b02150e6fb89a312a211d604d8246847f26ec4dc840f064a26fc31c8563098211d41c98dcd029e05c43db88a7069e264413285ef047e17fc4a8872b011e091c34a871e88eb0c9437886f30e121c3c2ff861b04ca164a20dc9bb11e20c943148637137e266c2b1826f08ea060c20d87b702f2104c6d086a30d4e1c2438785930c3617fc250c4b309ed106e47889bb0c5218dc23a83250942060c4dd88f1133609bc27b89bb137e158c269870d0afe268c04883ff08020ecc1cc841b1361128647889bb0c5218dc23a8183137e158c1928405134602441ff840107660e644d884f7083712cc26984db136a26ac2f6841b0bfe128434f873288eb266c13789bf0ac60c943a48745114e0d6c2668e310d4a1a8c35386db0e121c3c30085ff0c32186c2f585ed0bd2164c2c889b5082610142a1854702521edc4d1863b030e0244200871502d20e441cc85b901ea26c421f84749b7b05c4713423f8bde376c2c081fd0e1619fc34a8dbd047d38de09484ae9c6b03640994e3382e20e4a718c16f1b4138be4d8848b107d3806192817109860e4c70b86f1133619947004e2d82ee20fa715c6550d5138862128e208cfb368411d867d0d4d38a601a8dba9c4f37346e781349c4b023c1234e179b4237166e283929c231c3c2ca4e0186a2264403f8115026937ae67283df1705375e1ee8b789ba704d46e783928e271aac3894dbd82ae0c4a6dbc6410d61360e2ff87090de1356e0ea8c38977f10443db4847808a011c0b4473b8156164c32b87128e73004c03547378a42386a397c39908fd1cb604480ac8e5300d40d047279bc60ec2391c70f0b251c7e0fd83128e33034c2d282888e231c2430046f7977e06f2377c5271ba51bae28b8db68d6f064c70b46ad9aea356a279c4090d6d0e5e1308e1086e30f646f5423184623802171c2e3108d09c61388dd68317062c6de436786c20dc211fc367047d0e4e27384f286cb0dec1c9430f86f60e5a15fc365057d06be0c681ae835706340d541ad831a06b215dc365057509f61b1830e833b062c0ce418f831e09f2210c3611b050db61b0836c86d7)) (q (ReplayFast.packedGroup 6 0x15fc0bc840d06ce38443534f198a1a15da0d2c1f103493c5e06484369e2b12344d64df1818e37c2789c52b1c513c46158819c9e1f14ac4d84e5b8aaa0efa725c4cd082601ec0b6834504e6392c72d474582520c821e7c745079d3c360c9819103e53c2e010854c9e1317840e9854e81670574059428185820a041434ebf9d7e3af2756c5171d593b9e32f86d91dce038a34bc69706213c1e18a82c105053c16160831e9e07176c24b4f018aae15da77fc5570ae53bf62aa83c29df716dc2b1854a9df315641e24ef789c204842724ef589c21394779c12109613bc616081be9ddf14ec2a74eed85820a1a592c3a300960ec226ec35309b9167e0188b24884705bc72d40c18182167c2114eeb8c1e149c2e84ee98aaa15da751c5271d451c9635587249dcf12341be464f8c9e062a772c53b1dc13b8e2f0854e9dc3163c2a64edf84a2099c4b04edd8a76153276dc25f04e620a276cc2a703393b5e29082a71d9300c47644ed58a1215da758c2071d620812769c5090add3b460a180ea9d9f149c2e4850d0add238e293860f0b910b6e16d88e29c57177400441dd805a04240ee8e2a9d9b15bc765c50d0b953b26327819c9d8f00540e0420d8ab201d410640b98172153a4c5c51b03be0a944c54eb78a2e0a7475b4ec58c821aea761c51b1317262c0c54ec190f612d44404ebf891a12543f64ebd8fe21dc424587fa9d771d9416f87689d73042c02e4ea1817a0a647504eb78b3a3ab275ac54100a60702759c02d054a04247504eb18a12004c0e04eaf8a760d92756c5db08a216e2755c5550add3aa63e8825112c538660718e190b710a162d182849d4f00e40d34ea5802e03ba751c5a10c1e174244ec89f113a0cb44544ea181c603cc0c54e9f8a7601041874e9d805a038c079819c9d37167c060837c9d3300cc22f8e97819203ba74ac52d1d2700dc1c74e918b3a16e2170c5a11c110b6e74882db05c220d2748c81105ba2392747c0350a5e36ea746c6870d413a2e0bc82731c7d3a260ca819304893a1e2f785fe9d0b155c2b74e8382c612c2740c3ff08020edc38f4e2b80ba36640ce4d6d825212b21dace2b06cd0afe25a83b5080635b207dc5d701f60afa73fcd09166207646384e7d83ba30e2592c525071109e619c8278962f2c5c0f281d718e12c5e61d81df1a112c0e5818b17189607646664b1783ce07846164b03962e2c940ed8b029cf715e423f4e79964e042c5ff469b82e21a6a73bc2e501ee175415f4e759cea08cc1168c389ceb2e141138b509ce739cc5ba8227168939ce119822d185939c65ce8225189939be6388d09044a2f3a531c5670ad2298a6c0ce6f1a76177c6c04e6f8bb6178469e4e6d891a124c51b4bbf822a0ce42f78bbe9ae304140b44d578aca1802240c105090118662f6861881a30f541b88d5707d635c2066c0d1019a05a2468c4c1098612d44684e61884a11e272ec4c1098612fc4644e4f82ea393a72ac18309b613da727c33f05d20db271cce390ff6100c3ef4e398822101c5154e1f813239726fcca1308161fa26efcddf14c21ffc2058a2e9bbf377c20a840d1455377e3fd84090fbd376e04d8400993330bc5bb82191931374e1d281f48e9703ec3a54dcd874a07e26e0c13f018536a62ab82089b070d4c7294bbf8d2a0c4a4dfc5a30b9d137626e81831bf11a6e08a85f109720c4c34d8134823713342b18171081e150c08d861893771bec72a49b98a8636a405549b5884a11f24d5c5270b9518e60bd84110c71268e2f685fe933715d45c346f38512169425646cb8d961bca4a8c2771b8123c6082847e914f025c124483f8916293a3dbc09b04911d2e2eb82bc8e8f372c6fb84748e4712bc0b283fe8db70bf4057469b8cce1a6a13cc1150bde38e409a41498aca09ac20a8dcd1b06046e379861b0e4503d671785fc81731c0427f4081884a1972010c7010d5d002600489bb04f220fc07a87b6801300240108081133609bc47889ab0db626e2040c0210c6e103c4dc40098172229c004874b0e8e26d404089a3012205fc6ea814b1b2e0524019811d023502060108951010126d601080810c662efc4dc411b880205a41ce811a810326ec45380b901021edc0bf89ab09ee26e24d5c40f0041229e41f87b70172264404888a6932305fc05b48a7914e00844d18951880609e2453c0211376103c4dc8dd3017120fe0108413082209e44dd47498066211c00e40b98012229c3a4899b017220fc4dc8629137e0d1470f40b98172377c05c8021081e393a05cc0b9137609e441fc95101eb376c01040b9914e1d244cd816f137e1a7c3528663068a12cc4a88021081e10142b189b9134608ec0c380910bde17b44c889b50252133c0b489ab01ea02e40b7805500d223c441f82f301b2044a4a8c0210f6e25442098dde92a31edc3a4899b114e00244df834512a2387e2668cd692a325444dc88a70e92266c0b7869f0d52199c1a284b300f604d409c8117136a20fc2678e1e9caf0e741fe47498e92008431a840f1375254620880208103104c010c009004239840bf80811cae266c13088f1049e25440478249017206c40f781ed1066345c1118c489caf02040108e6102fe002431a83771376099412988f112a2023c72b814c9c2f05f470b4081804239840048cd50102266c1a18329137e264408f831f02fe02d46fc814509be) (q (ReplayFast.packedGroup 6 0x1f3480bc24f0f4940563b0824f0ed1151e26c8546a0270c5410350118ad2133409b8e2f0c01403e16981f88f3b403c8088261049a1e72808d00f0f06093c3c4500f84c6099c12888d8a01b0414168500b892a1d7a3b9c07d0ee526a61328253101d1dfe3bf88929003251c1318800914b26a480588a49353035c06c89a8a017036c4635009881624727fecffd092a3f223cbc25304d61e5a803cd5f127d1dfe131877ea00b05dc0b9878e9f8f09947e34fa59f4a0022801c48b126540060c280b69fff251413187fe9fa73f4c3c24c2398462d141078b66984708941098c229ffb1fe4128897e91371dfc128889a9ff7012c1fe4ff984a609ac3d4479984a609ac3cc4ff7892a24fa7fac85704ce1dba597c30503e52c1659781e703b62c1207bc0f70d953fce4898495102d2cbe63481d9165d3fc62618dc59b8a10827f7c1f503620c140fc4fed8a520ec27f5c0d7026d3fa629d8ec29fcf030c0834fe5863605a2067c0cf02d11c4638886a29a5f34bc5ce8b9307a22e527f1c105059d3f667ec8bce9fc305cc30c4317819e0c5a7efc34506d93f760c380b6826f04dc0a781389fb7066411382251cde3f662c78bc88f0b1e144774fd7844a2eba7eac4c50a86373c09c4fd384c61ed23c2c26b0f093f46132826b0ee53f365308885091629627e1c7ad04d6273a7cecfcd1f863e727e6c26904d63f343dd82d90f5d3f3e134826b0f913ed67da8fcd84d209ac3e84fcb973e36042ed822d173507360f281cd18393f264c182510ffd1eb67e487ad0ec60b643b247ad85ca0bc43d64fc98f7e002416b87709f8f1e4c13589449f8b251417888ee9f873f0c13382d50f793f0e50382d913852e7e5cf822d1a793f063ba876101ae1e5a4e7c9cf00122624172883c939f273c17882d91089273e4e782d711093efe3c8878b1f7b10243c74edf9dbe09a413582530f393eee42b82f1140d366e6cd8d330b1634c27dcc91d080624fa7d6c2f910ad23ee411891105ba23ea614cfad18513ede0ff8358930b261412888009f6b1ffc1338a069f67208c4a2848d12613e864118927092224fa609cfa104d6094c1328782872f304c1cb826904d61e225a9c3df16a53ec60f88728960f2c1c7d3c26904a6099446c4a479f4e2214523849114c127a6500840313d127ce42c8a03092227ca7d7c1290645357e24a8944960f357c488824f11bd2bfe02981bc837f2bfc0e88b0680a301440df4c299852084c5a946758a7a3cdc33a854c9f5b08b410a8b409f5731ac1168b4e9cef05d473b47dd8fba100c3fc4fa99402215c24589fa9f4f3e9c43f848f10d93e9e24a849314813e964db849510793e8e0b282489f433e843c8824d0f4d3e86128826311bd3e7e3b78251105d253e3da8251129d0c5e18b82889f3b26647cdc2670f693b7e76f87cf049e1e9a7ccc7f90ffe3e3624a876e9abf0984126896098273e341cb8790981b12540044c0b8b16357a33bc6770b1e16346094677981a162c605409f8cee027c6d841bf858a06fa1fac3d907e93e067c0858d1f313e067c08c709f33162c6344e8d891a36c273bce771d1a0db27cbc63d061d3e560a180ec9f2714f42a64f919bf6016a7c7c03500d20682588c1e716213e36133826312213e2e2c68d7a9f1324444a282f710453e1e5d283d117413e160478f7898c331841f58b4e9f0707c41d84d459a8a35027c0c58f18d535165d783d31a893d16013803f1e6e3d1402d4f7f8ad2251a7bec7010bb6154a62ecc5d045608a45a94c5d968e08b462e4f7b922a0d344444f7982fe02c27b0cba7045a35226e4c04f1b9106e60cb81b89c7f05e471f41ab83a206aa2a2c0310a89193e28c864e8c3312dc30c4ea1805a3a82737ce751cdd3d4e4208f608cff146c33f4dbd805a3d4a252c08b1b79046608c84a49d47115c7514f5b86823d6a34fc16f0d3d150e0b8854285c3117c1704f77812210027bac15d02ca02da7b9c3591ee30d7c08f83229edf2c0c0eb81e5160d3db625383c49ed700e47684f6989ae3da2365c5d505790fde1c986cb07ed3da62128da69ecf060c27b4f6582c6057c0a34e7d83c607a473e41ad8a7a06b27b1c09102d1228e193832b11453d8643b888110ee121c52a4f5f84ee0ad27aec55900ea13641e24f5b84d238c27acc089081a15fc1fb4f578b46172a7aac0d711d93d4e152819c9ea32844520840b0fcd3d3e202891a9d67027c3384db3807a36ca0eec1e10a360a94759800503b938ae1548e2a9e9b11142dc4f4b83da3a3a70dc1eb1bc519fe0f0819c8a8b13e427e8e1b0712151433f4f498c92196a327c0310c9d3d1e0f78e049e8b36bc3234f158a1a14142bb483990723c5441d48398912125441c4ee18a36076c7704f438dfe152a77dc43f14751c5638a8efa9e831bfc31e8db0835714f411e82b903553cfe0e18de28abf157c2a54f3d804237ca79dc0c701d1382e2988e0a872b0fcc1ca4f2f8bb63cbc3574f398066381c0774f378a7a00fc0ea81ac9e6b155c1054eeb8b4611947754f338c261742798c03b1c29030624f80c09e5f1c042a54f2d8b463cae06382888c8b0b043224f2983e238a2793c52f006a36b2736c4951cd90e56021853f07293c9624a8a1c9dab140476a4f238a52388a790c40f10c538461398e109e3f02142fd4f1d85a20c12441c4bb11053c6e36f86ae9c23) (ReplayFast.packedGroup 6 0x2b7422a8ae307c62a32833c52915d20f945464ad1874a2b442208eaf1d8a418a832c6e30d753abe27684eb1d5d36f60ef8dbca0c713a427580bf083d4186064801ca0bf2a3482e8ac707ca0f8c5748f2315c541761ef8a8ca0b738a4280870c9b8b05f46e2420d841a0ffa71dc2671c753be603a8ef8a08336240e050238b5a408a7e7c4cd0976232a7cdcefd0c86024e04982469dcf05b41a6807902693b4e29785d09c7705e41a18da09b1f039407380969a0f186c2fd45938afe10342c940ad82f202b2651c399190f1cbc1dac167080101660bc805904da02b61da80ac91b309cc1b340618732376a02fc0610002017a3c1c78311be1e4412d8910838f341c2238cea82a305440e381df03a630523c4c1f11bc51e0e3c4827304ba1e0a3c4c8d904be1e225dace89003a025c0248248833b07140eb8c8681e705e46d040df805a067407980de8f931f241338bb48f931f2413487e6976b3f3c4f8437186e2266413587ae86e309a47cd42bd8a023b4a0a8cccd176a30b20a7c151029e0dc20aac6a50d421a2c34a81550579328626f861692bf38ec1b548a396161014317891e8673228c19c425984b2410239bc95f0e6d31fe5c2821919410886614822081ef0b9407b467f804a19fa57fc54115fd31e61a98d8e978302fc77341c798fe071c61c4bb5839631e25d9cbb517820f741f283cb17652c3e5878ca307ba0f945c94ca3972e0fac6904b0f9a6634a41ef8b9c9487177c2f08d0a90d321a4521422184422c3c6518219170d356e6ad844d089e2fd26acc9e904c22c2a5e0cbc1079a0f7c6ac4bc197760f1c5e0497f983625fa497c941125e12344105059969e0f1c5a64fb98a5636ea7a7c3e307d2338a585cfb9081e3d3a4bfcc3719fa072c63e496b84aa25aa2c8c59106cd257e4af825504de25fa4fcc9f9140506fe0df8b0a8e6f1cdc4875003a0062094244881ca007125480150579c760d9a82ac48b126131ce243892e961f088410d8ca28e272c840f08c3a8b231c4c2c841d99c7636820dfc1d9161e06fa290c52118e5414e2458a1aa05b14f47d5c1cb1d853d160ea8f448b7716742dd4d5b99d611445f64b0b9ab62c7c5858b009ab73eac6ad8c149f5707840e48c7e9cf72c7c0ef8b00961707840e58b0a91b7093c46d495f940209644af4e6d92060cac4494737927e097446e4453805e114c39b497b8b4a25ea28fc51f033934b67d58227179208947d54a3b986e08cc5bf49f387960f74670484f93e640b442749f993f2123442a484f90aa123c42748699476122c43748418b221c4c6d0469d9cda2104434886a8d1b034c2364133826617fa344c1251cf5188e1e98d2c87ab13041c943718d121b2a1b1c3630baa0b6413b86230d1a1a74188c6cb02ab055418840d187aa03441b883ed07d23562828c4910fd109e603d827889031c642404e35808606ba34bc4cb1c691a2634b86889b47368c11f433186620ccc45c46618cc21c1a09cc0d7027128a62038a289d7734c42ed8d349c070e644784d87891a1e8a4bdc0d3086925764ae897b0fa20bc43b4497b85d20bac3b8495d80121ebc17b87628f7f1efc75d82f705ca1eea3dfc7d10ee20b743df47a392ba380c3d147a592f61e924aec95d04be096c4fd497b9b0e09cc82a495d92ba09cc4bd47a58f4a1fe2701c7cb04ba1fba6c3ca0104b625fa4c1d0511b0e281c12d89829b0f361c7015051a0a21ffa76dd0531db61da412e8760a0ab097c4af505390ae1dbc12d882e905b20b443f825f0ed91e963d2825d0f9941466c387d09f9b03242344f1d8a4e15ba724c1871c912efe5df86a09a9307bc78e43399166274419c8a0499673f346a48cb310fd352624a848d14a5351e6a4858b1a8d39ee73d84b0a09f168c143503981220ff273dc4af085a139272cc42908f9263e41a88090696216a457d0291cf522b6193833d067e22ba451c8a313be22b41a5898e82730cf481c8e59027127a64f4840f080a279a46bc33d067e235a6f4c5a31bd11e2e20884030f1541360478b06a09701c40b44869891221a2824c38506fe11a2823c2f111c9411624a901ca05b1254816503382be40ca80ad01504a2099c4144da39b463a1a3d4d0450f52099c4b1504584a2093c3e85043892a2372820c40912b140fe50082670ff140b624989ee9fff089c1128b3c9967122443a421f9966087a738ce731ce13f4e26b902c9fa31dbc13188228f0b1e141328fd28eff3f443bf4fc79f8e3ffa400c80104ca09ac3ca503d8c22174281dc4c107ed40e60b7833d06d940de06b8008a06b36ec01a80b4a067059c05b4427884e11f2818c47908b60eb2817c39908f10b2e0c98197059540b62158da6a05718a41af5029870a0e0423c50278cba0c22812c5a10b9d3dbe213865c83c73dbc0f18b02a0334064128895e9297252c12887ae9fe305f419e8ff09c5f0ba400446c780da0822252c4951291046608c86c7094904ce7178132a04716d4004501da046093480e502392be098446e502188060fda7f5c07f1fd5407e80f8261049a20a280fc80f049e205a80ec24f121d36766ce8261049a258a6cec8e1049e244a60ec2f105ee2392587c1db038a2c3a388ce4f067e16bc3884c1b98363072647c0690761307663481c5191d306e0ed81d1183507660f381cf03b23072614cd9d1851406e20187c6a033)))) (q (q (ReplayFast.packedGroup 6 0x13a427584e7076a07f45258ae308f107f627484eb03fa17dc371c62f149d17de27584e90c5207f45288a730b5a16d651a851f89d613a45288633149a18dc4fb84130fd639540c38fcf0b6a13da0fec6290c6e0ed4539861d09da13a40a9847d08f2057c27b862f096618cc28f84db0bee279445f885f144a289c51182f7068a158c0fe836c8bef0ed4817451f8732147a1dac4e909d61b8c1da85f70c5229422fbc6e30c6e13ac27483b513ee04cc539862102a618bc3198a4f149a16b451a8e5511960d143e584b30bee13dc420818704e61faa3e5c4eb076a13a453986e30c5e293c2d68a350c66293431b89f70b6a13dc0c387eb04e62aba2dac4eb09d2395446583450c6629342768a170c3a054c27a84130ac61fac11d826f1c8e24b21dac6e314e613b427483b507321f2c5068919144e16d44cf49198c521b8a3e5c4ed14e61b8c1da839909d21f2c0c387d9082618cc51147cb89da0e642748e55117e18dc4f2861d02a613dc31986290966288c51385631c960d1411d87d904ba09bc4b48e6b12310ed61da87cb09ee11541d347cb82be11fa1dac62f0c5211fc1da851f89da13a428f8a0c8dcb113456146e389da13a42738a2109d61b866518a4a8c7f2b4c1e38ac28a3f13b4274851e8bd70f2c56245b987be0f1c541454b8fe616b43f845458022006c075451f944a16b451343c987c20f94543413394e604cc1ee83c90a8a152c1f0851e8a8b13ac2738abf0bb610fc2a284968a970f241c58a730a96114421f8e231521152e53985db0266162428b838b15661b7437186df0da61c0c38b841d0a96154c27e81c31c4616e454882b11bc62a7228fcad7087e17aa1e4c13307ba0f9453f813307ca0f842c483cb14e6145c5438a8308aa129c705897b14ee29ec14d851e826729cc28b838b154e2a8c09983c9071e382c798801f006e29dc53a8a67056207842ed8451021618fc02e80051d390f2653984390792115455986dd0da6107454246d1813200721e4c43914e62acc36e86d3083a2a14539843915661b7431e8eaf0dbe1c5c2ed837f071611745438a7515023adc53d83c9032e169454185550a220e7c1cd841789da13ac2738a1d0c5e2862099caa714e61b940998e0b08722acc3e586e10da2105c1f18aae8f97382c21c8a7308aa2acc36e86e10da61b4420e841715591b961c58a73006e0e3c1d2843907c61b9422a8ae90c7a1b4c757841d15911b965658eaf20ca2aca099caa715460e2c53981331c463cc421c845d07c617ae6db8ad68a8b2b5420e4133954e29cc1f18133087217ac55984390dba1b943698673083a1f2c22a8a930a8a2a7a3e5ca910a8a2a722f5c43914da2acc22a86dd153229aa099caa715460ebc1f1838b14e60e3c099807d09d6139c3e58399146e17ac3f147cb89da139c507862f0bb6284a099c3cd001a29a405281331dfa1144547413395a213ac273839902661fb46ea817f00fe2332099c4e909d617ac31b87cb0fd613ac26984d10ef61fcc30e815902a613ac1a2876b01b204ca534c45114d12b462288a92959f15542884ab187c62a2a551cab115c22a9c53984eb09ce176c22484970dba18f47578acf15460e945384aa394e613ac2738ab115c211242ed8497154e1b74369841d15b60e2c37286730c7a3abc5678ae708ba2a5c326810b0a8a2a8c79f8ad100bd2b9e1c78e0b074a007c01d8aa314e22b9c54b4ab1954e0e2c53984eb09ce388c54b85db08a2125c36e86e50c7a1b4c3398eaf15622b3c1c78e0b074a007c5518a7115cf0784158818a954f2a9c1ef8aa715ce2a2a6dbc41d0daa1b7c5594ae787160f7c1e38a830aaa2ae62b9871b8c4e15da36cc6d90e352a9e1c58ac514fe2a9c1e683e3157a2b042aa85770c2a08a455c441789da139c2c780a7082d2b8e27684e909d6139c525839914412a6e31485748a6714242b9438b953629cc1c5853295bb1b8c3814ab389d6139c781438b8a520e2c2c48a7d8b1e2aca1c5c38b0a5214c42898add07ca0f8453b851f150e0ab41588a7d028629d256ecaa315160894559438b8a5214c41c58aa307ca29da1c5c5290a262b8c545858907162b9c01d803714ea299c15881e115ba19fa574c4eb09ce1b747814ae795161624573851f95d2299c01281e115ba147a573c2b115ce29d2574c3a5150214ec75785db0c7a3d0a573c29b01e2031c53d4ae38a5208941f28ab2956310e422a841d15b52a862698f66953714cc2988aa10a522b941138ab08a6714cc54d8ac507ca29fa54dc52b153629fc1128aa695bb3df43364a7983be3b62299ca73151214cc53c83db15192a66369841c951b0f745704a798a2614ac1ed8a9f006213ac273844d0bb629e41c44545856219fa299c3df0a66151253ccf1b092d151653b852b07ba2a2a299ca8914e6066429983df078e29e42ba85850a2600c454685050a062a145418f6d094e005c54c843514ea10e415883890a8a3cba53cc3c70c2a2a0c2898031151a2a1453e84a71df2085c53c4ad181522aca563c04b074d2a6622c8e08951b110c5464a8987be2a22546c3891b6e107627484eb0b361072539ca7320ba2b1a539cad114e6417c54c8a8d15ba126627584e70216110424c906315ab1b4c36e4a8da0ce2a341f283cd07c62ba456a8ae30aaa11547b6800d071d2b46573905f153200dc833838f15a2) (q (ReplayFast.packedGroup 6 0x328c0fe84eb09a6139c3ac875b0a3e0d2c09983650736294c20987ed01223a021cdc62d0c4e17221b2c4eb09ce134c0fe87590eb6147c1a583650e460edc28885ad14a6189c26984eb09ce0d940fe834b0eb21d6c28f8723076e14442d68a530c5a172c099436583fa13ac26984e70eb21d6c28f834b0266118422b83b5076e14441cd83a683fb134c28f813309d6139c2968527070a07f423284d7135a132c46680d710e507f626984eb09ce04cc293852d0a3e0e143028a5703fa28dc1b2856314a618b47a945b587163c7c1b644d38a3e18a4319813309a6133c39184f7076e057478e84ad08b60e12269c6290c5e134a2d3c3450c41147e2dc86370a3e16d465185a68b73139c27485b50a3e21e427384e905e226ca2a5c18506ed147e27484eb09ce1b842da84eb0c6613a46518a4d0c6e27dc1c581330a3e149c2a5451f8c5216d42ec834b0266147c2e4438b826616a430f81530b1216341c545b5994613a427584e70dc6292a2b7c18709ed0b7e2b782f705be210a2b7c85305ca27021a5c56f0c5218bc1a585b90b6918862fe808506d916d627584e9149e21c427584e9092616d22b7c4e7069613a409985a109d640bc525434b8266168427584e70ade35b42568da702ba058c1a5862108fa28dc46684c915ae110421e8a930dae2b02310c1330b4215bc1adc4ad02ba13da1a5c4f7026617042d184eb09ce109c52b88cd135a2774266834b156a2aec13b835b13960dd4166456f826612cc302856f099e135c2df8ca30c3a05640a984eb09ce295c46689ad14aa0d2c6fa87330cce01fc09a456f826618142dc86210ade18b42e643b587f60ed41ff456f89d6139c5298a57146e1684282850d1dee15bc2b185eb0961188609986050c5e17322f5c36515b61b5c2208a968b7304cc2d0902e8b5b139c27584130fda0e6c7bb45a789d213ac4fb82f710e1036606c84ca8b230f941ef8ac48a9729f457245458b42369a269c5cd0265132e54b83e514e90f261e48ab115c104e6174813889530d1407a442f874e3a4c1d7442d87be2a2a1c5c3670e4a178a1c2c385071510763c78413127d0e2e5468ac081eb132c07a8696870b0f6c1f08ac487070e0c2938ace86cb2b1421e844715b6129c57041fd8266149c296839c82670e141b281fd02660e2c53984ed0c6640a420e842b085a3d9c27b815d02be061c25784ad1c1a11fc1d084a9123210bc2a289688953284424cc4130fa910b60fe8365070a10ac20e86290c6618bc31b81330c4213b40a984d3085a278450a8a13142222ec2b1849908260d1448b87d5108239ac12e8966885b0d9420e86290c6618bc53984ed0a9610b42b18a330b622692216c4ed14e60d943178629083a07f4319854b09a618dc099842d13da28cc24c84a912411266310815305ea232a216c4ed14e60d943178629083a07f4319854b082610b42698637026618840a985ad093227ac4618e6b068a228c13788408a9728c42d68a2e895310741b286290c5e18dc0998a730c4213b40a98413085a39ac24c89ed146625bc254825d0b2112a617b88668933188427681530b5a158c4f5896d118609741a28840885b1f842d687de8857133c4da815f09ed1076651838586ca07f41c58a7309da13ac1c2862f0c6618a450e8a5d14b2104c2b187f1030e378427b84a71d56133c77d8ada873b16e42f58abc870b29cc1ce85ad06ca07f41c584ed09d618cc3148a1f070a37844968918873b0d940fe84ed09d60e7450584cf09ee18cc0c38a1b08261f5a1cec36503fa0e2c1ce84cf0c5241247b384f70e4618cc0ae8161030e0edc7558dc7080213ac20e84130eba1c7a20ec4eb0fe61fbc3bd8563099a2b821cec36502660e2c27586330c5228e451e84130ac61f8c6f08eab15c90e162ec85ad0a96104c52d4365826629cc1b286e506ca1fac0fe838b09d6139c1c2841d07020e641ce839b0eb228dc23683b507fe0edc1dc85110b4e139c2758759018e007401983b0883b0d941d3438586ca1fac0fe84eb09ce0e1420e83a9190e1d6451b842d07f610041dc84a9094e05843a4846e883b0e141b287eb03fa04cc1c584eb09ce0e641cd8759146e10ac28883b70c7d0d963f581fd09d6139c1bf8a0d06ca10741cc839d0eb228dc216838d003a0ee404a83fe883b0dfc27584e7190e1d6451b842d071a0fec20083b90da10d963f5813303fa2834539836506fe13ac27383af14de2b6424c8399073a2a543ac8a3708c600ec25584ad0772267a1b2c4ed09d6139c1d28ddb159a2b6420e86d50d721b7c1b28db1092e14d455285df0e1a07bc55b4a0d94e60e2c0998a3492d3114454a492d88720e3c01d844915a2129c228843f15211fae27684e7071604cc0fe84eb14321fac4968969141a283c5398a358892114456f8e23152928362128a6f15b212ac24c8463152925a649687eb09da139c3aa875309d628640fe8133071625a45078425071a39841d08a6f15b2126454a8e23095a01cc4cfc125003925a649687eb09da139c3aa875309d628640fe8133071629cc1d7843f07420e7c56c842f886210bc2538511077a007401d844915a124b63f583b092331134224843f1582129c55f48cb84de16423f5c1fd02660e2c3f58a8915851fae27684e709d628641d280371cc20e3a3e5ce8308f917de0858a66876b05941fc84b083fb) (ReplayFast.packedGroup 6 0xece4198dc4826b061442c817f101a0d040c38881098a04d470b8543049e1bc441886c11b960ecc03f856907dd04d60c3888102fe2034262818510b20d040b580911eee0ffc1d983b710f6045c2f6841b0dda1b9c33486ab0e5604d434f822d0bfd0ede2f9818510b205fc4068187110205ac1db83b9081e22141cc83f10d521a7c7ef826105a620942cc80690aee14ac0fc43f18ad205fc406807f0766061c44084c5030a21641a086670d8604dc1f8887701aa0e1c43784cb0b52180439a86ab0d3e09846478824899711bc7b6846c8953166c05f8e18885f1184216c52d071d109e0199060882f105c43f840510c1105e2018f2087930c2c16743bd811213ca199c29d187903d619980f4873f0814036904a873b0f8c1f08bba87170e2c1ef83eb1af10e2e6b483e51ab90e165e785dd17a10d962aa83c486c73f9c0b4435b8a1e141c2bb434b86222e4c5cb83c717290c461888d21079a347a188c3df0c450b961ee815485bf0f045d942bb8a321482159c2f51f5909f644282f3140d09e62b385691491086e1248b0683fb19746d2415b91e22bfc7f1415981fa033c1664155870e1ab41ef83db1799054e0ba81790ed9053e2078392826709a42b28d0712bd044e3b2876704ee1d8a07cc5291d5503d616c82770bde16bc07a86830e560acc2fd80f90d32086c13e40f98b5e17bc13b82d901ea1cac2fd85fd0baa1c842f185150d063d7c159802d02aa044c1b682b70bb21a2c15d80f70d96072c29e815b01f20d8c2c3814f0266054c42a863510fd054e0d481990c6e2cba099c1330c6e205a0a7c44b098a0384330854c826724fc31a890e82270b6413b814e81eb1a1c34a831081d7171c2df851081b3036409980f5022603ac314852d09ee057431784ad0b42116c2e440eb81b2044c5508629026618dc0fe861d09da05640a984eb099e03ac4f1834b117903ae09980f50a5a036408984cf071e00340fe827901d614342d083c30f9509e627a80d8822704cc07a852d03fa13b4274811308c20e3c36b803704f2183c269885e84f303d4099852d0226118427484ed03fa03641c780370dae18bc319885f1d9e134a07ac0d903fa04cc30e84ed09d2054c27580f5142e044c1728a270c5e18cc51282df02663b3c13c839c85bf12cc31b89e50b52395422b865d117e0b7c2d3427983fa0efc2aa827885cb0b94099411389da07f427480d90c6e279409985a90c3a054c27b8f67030e217c45f862f0c6618a43ec8a251446289c13982f7068a044c1b340f581ea04cc293827881eb036455081fd026613b427580f50a1603ac0af835b1c1a22f21adce0d01b218a431b81fd026616a430e84ed02a613ac4f18a1f10ba0d1420b863305ee16d450d411387163c7a07ac0d9154218a431b81fd02661874276815902a613ac07a85a10226278c45e834b099e0d6a089c0d90856044a1a5ca1f141616a41a5411382660364314862f0c663b3c13c40f581b218a431b81fd026616a430e84ed02b2054c27580eb030603d408987510eae1cfc39e874d084a12a43a7411382660364075815d0c52044c267839b0709044e099811301b10d2e254885c81eb03ac0ae80f5095a133c089c62f0b9103d626884ac81d713dc3178605099e172206cc1fd09da13a42738a210ea613ac50c842f073e0f24460813301b203ac21285bf136a26840b1886101ae12c4256838308ca132a075c4ed09ce07f450780d90792230409985a90c3a05640a9886101d6189451640eb869a03d206cc4eb09ce13b40fe8a1906ca04cc08980d902c6173c2d0847c81b30d940fe84ed09d2139c51080eb0962036400681130266399c1e140eb8266044c1b2902481b313b427381fd0226283c1b284e914421d543a984eb143210bc1cf83a107922304099834b0b4210c4288801d077a12bc43080eb11c603621a5c13303fa13b427484e714420d94089838f079212b427282e58c1e09e61a5842d1589044e0fe84ed09d2139c51087550ea613ac50c842f074204cc21282790226218213cc461071a12b4093c127133d044e27584e709da07f450c84e91442109421783a1079223043aa875302a60ec40898127025204944ec801d0066019423587db09661354516834b04f1044e27584e709da07f450c84e91442044c213842506ca04cc25684d50b95044e27384ed03fa13ac50c84e91442109432e89c705ca0f2446081330b5218740a9815b02c612b4259846109aa0ec45168055069617e439886630226035c4d0442f83fa0d9427384ed09d628642748a211cc210ba172c2e505ba28ac31889e687930f2428585448793164428f84ed09ce07f42748a210792136426b8a0f06ca1d543a981330a221684779834b0aee17aa2c8c4e703fa13b42748a210792136426b8365026614342e8454589da139c0fe813309d228841e484d906ca135c2e8434b87ca0d2a28fc36503fa13b427484e714420f2426b838f006e003409986d710c2134c77e8ea31de5134e26584d307ca17da269c10b14e10f26099851f0dae13b427381fd09d228841b283c90a8a04843a9839b0a12134a28fc13303fa13b427484e71442151409083650ea613ac50c83850736142428f8d971c19147e3088f1d0c5a172a269c14b076b18442bb439b870612ba1b2c1330a4e14b41b281330a4e14b42c8436595160d2e1ee8a7e83fb))) (q (ReplayFast.packedGroup 6 0x7cc786806900ce02741d2859900960e0409281670b7a00742c6827187320fe4138458d9c2611f416fc43105bd04962f381f303123c342cc8bb30b9e170c2a08381003a05640668eb5048e0c3c2ac8125095a163427245cf976607cc0c48f0d0702190c2de8247003a056475a45c380ea11d43e48edb09221e922decbb300ea30a21ddc095077516362de85c30a2113fe0828eb484e3372c138409d8c6202720b9c58d0b1e302a04ec4ff013a18dc12d85990bfe18ac6c285cf0bfa1ffc0048a65069205ca2e7cf810446173a2ffc25b0bfe18767ed8f808b1b35742c68d688bff13fc04e863704b616642ff861d1f921b6c3a389cf1bbe31241138d328c3b096c27f809d0c6e17f62fe85990b5917fe192809d0c6e16641a783511f3205ce27f809d0c6e096c2cc85fd110a002446a8a6114ca05cc06b80791faa377c1cc8cb28bfb07cc2cc8e71139e06c44a7825105e220ba27fc6310b32096c31b809d07160ecc7e884ff1f8a39c227fce7105da3e921d9c03304b63e046cd867703ae0a940868810813b18dc034863109fe01a404e825b0b32071400185d51f02366c27380ff08fa032433b82a5021a0eca2eac069200e055212dcf8f1f6200d40c885ff03da000c12d85fd1b3618742ea88328c3b005c1c08e2c8bfb17fc0f68003002e3ec401a8191070238b42fe46019306361c76d45fd8b3217f44e78fb1074a2c3a2fecfb1006a17522e3c83d05aa215a138c7a51db6122c3d1425b874a00d47d885ff03da171c587859904e218dc2cc85fd0c0226dc318825a8c03166424a863104b600222fec599107a175412d45c78baa366c31b85991b5a14bc2fe85c70db63f0a2e3c6011fc6171c12f8ebc8c0300243d6825f10620b5c4aa45ff806a0e2a2fecd9b0bc236042ef8f8a8bf30e642fbc643176517ae44885e3912a125440245cf9b16351a275d055127d139e801892e87a3238412f87928717012c03542579a4610fc69542439312211417489c2835730242248c0682ab01a441140038bc606ac1ee81ab0006178c5a982570356163c2f18519038a00c412183df071210e422782231ffe2ebc0aa80331da1090e3578701044a153429e8b628357000c12b85e30a3207140d58c6b192214f4121854d044a3f620d5c3a5044e3182001c1ab0bc60f7400141a58c5e3e82001c25707a2000c2f085db190a0e2c649400387a2095c0d5858b0702012c0c88035003a178c28c81c50a7a153400182150bc2176c22784e717ca32dc0d28caa89cf0e942e743d184ae06ac2c581c50bc614642a98003074a10f41e88bb307d61ab41bd8bc287a3178c12b81ab0b16071428c855300061134223844f087235dc6078f6b0456352a001c7050d661bfc6d781ab0702012c0c88035003a095c2f18519038a0fac1c483d116be2ef40018075047a2db20d5c2570bc614640e281ab192214f427384eb0486153a275c5e10bb6366c1c58d7c89cf095c0d58c910a7a178c28c81c50a9a090e38286b30a322f2401583d3071235bc0aa8439087a11346b984e71af906ae2f181ab07be2d8a0d5c2570b1e0e040258191006a00742f18599038a0e941ef85190a7a153438286b30dfe36bc5d9815500ea01bc5b88243047a237c00181f107122e7421c843d03562f2c2758b8e8bc70e9402583810bd617dc65a8195177608942f18c648bef0e942f58213177517ae1d28227045a08545b583a500960e040ca8b490bc700d42e7801c8bab069c2f345cf80ea2eca1c5c1f11d1d095e1d2838b179e0e2c12b8bc684b7273c7f18cb30c6e3eec12d82e905d604d441842718ede1ed417882e90ffe18c43e7425787160f745dc41c5874a095c2e78c1b04e20f740e281d103b6307a0e2cc71038a32522e7c1c30e51095e0e18f1304ad171e4be8981091620c22dcc68909c516de2328f948a43155c2904257874a095c138c27118320744631427183b60714646425798360f7c12b81db038a2d82136c40713cd095e60d83df167e07445a8425584e209b412b82550f9d09b63d3826d12c116d6203891a8b5b3e343fc45a7812202341e14591a0161e3a2c3c19d182e0744625455f8e3616620cec1db033915162208bc08a433cd4103806d04910eee1dd83fe8a3f1494764451d8c1e3c72285c71915d513fe6ee8afe89eb36fc65e44f39a021134671441b8be2106a118c3250462088c62e4231846230ec1178b8689db330414c8bf489d7129c4bd44e987323dda22bc53d1e1107f60fe8e1287830034035437b88ae139a187cef908ea0f02003c4730a760dec2ed843f0b3613a40038005061e1aec31e86b90dfa1bfc27f855f0b6d13a62cd853b0a3a11cc2ed837d0daa1b4c380871489cf1684269c4a70869134614d82ad05622fda25cc4b905320aac68944b9980a0a4c5fc44a383620922240c32b1c61108e2408aea883705c425c83930dd2128a106c205012a08321d9c76300d22042198c89d115a0cc445542e1894e0b8209ac3b3110a04d4315841a8767189c09ac4d110b204d41338770826b04d4406817f09a504d6269888709a2108c44084e7076604d42018864876721641a2808f049206c426283b289cf134442c82611049134e2688859011e0984700882489a313446ee877089a309ac31a8884884718cc4428637083709a442c43f184e610340ec43ef8a4e15ca1dbc07f0845) (q (ReplayFast.packedGroup 6 0x3fda189c267121d09c63c9863504e1097e31581fd8c6a15d2039c05103fa383c2c28051038a26a41298073092a23820fec31300a207141e881fd0c6e01440e2836d0b22097c821436d901e097c3af431383fa18ac02881fd0c6e0714189894912861254413431380a21edc0fe86370b0a07141c883130f26377c48f89410afe02240bd903a862701440fe8637038a09ac2c841fd80a216147d381239c1e0e5a028c0510246189c1cb862b024701446f280030626150457f81930aba0e941dd86350c5a18cc09182c71b9637240fe8477136a0f04133826306da23921e0c30b12ba0d2a1b6c26704c624541a4836c82470eec31686330b0a014409143bb8aea000a1d9c5a10ba10db6483890d102e2454487840b1fc10ce61a087808627012c02883c085bf14442ab8246858f15542658527070617042bb412382462bfa138c26304ce244a091ca470c6a213c138812304c203743c7427184ce213a12dc7d104c21e4a0d2c2c71fc9048e09a90510ff5037624781a481a7229440580dd107901460348aff011e26446ee8050816f182423740518096000c032806900a202dc57f8da503260e0471280d3003a3cd409181b90c160c7a121ccb304ca139a069cda515fe15040ff80750e8e372428581fc816f369457f81930702389405b8aeb0cba1694069801d03fe0a2205bce250a820e047098dc90e8e01d40dc8f7504850146001806915fe023c2a08dd100a202dc00b8e251e6a048c0b4818502fe05ac121c35f063d08fe31285748437155c7124203904225042498924834b206c24a892882d7189418540b780d22bfc032804b0a82064c1c0801d1c4a01d46e48ddd00d2369457f8381009601940c9801d0a8201441698003011e38940fd81ff016e05ac0c3817f034a080c10d826104d239b421088231206224c3508491022a1a544938313136a17c449c421b8cba10641cc821b04ca241c44488ff102e12442048115121226d420d890c843722d442b89d3043612444f8421b866a26d44ff807f0d35080e1018a0104ca243a101c26104d224fa0d2c62d0c4e080c130821b067222444a181a51201086e13085e306820db4350869504361294413421b847e205424a89048407157410d820310b6202442484c5069a368a10dc339140a22cc4e884cd1b45080e1018495116d080e10184951411080e2ae84c5069a368c24a89d4834b2efc1b641559b9607f2092c40f082610143ed40cd8f6e080a00cc5031d95000e12d8d2d019a000c12d8599003204941cc8ddd1c9239bc2c7815504c23ea20aac4eb02a904960018019011e0494709825b074a17e411041258492000a00cc599019a0e5c31b801904b639bc2c781250a823d1c17f8fc7196616b41cc826302e72474205893e824b000c2cc81c50f6e24fc8048790819b0e9412d8019000607bc3db85f70441000e12d861d000501ce1298b070c6e2372001c01900e607142cc80cd024a000c49f86370c5e0c22001c599003201cc0e281251046415400c8073038a166409280cd000603fc0b989451cb206920b9c5d9060d04962cc83a5072201a40b9812510ea20bc76d876f0732021c31b8863105a160c205817b1aea0fda092c019024a0c0c31b859900d23ff2092c0690b3205cc3d1801900e6000c1cc8017074a0b7c092417380d200642cc817306063b7a0b9c47100d2166410d81731db5086e238848d130605ce31b8cb2819b006403980030b3205cc066806905fa0c0430040cd803201cc00181c50b3203320b9d00d01d7034c32e40cd904603f416880d30cba24c47d9848b013b18bc49f407383de2bfa00cc599013a01cc0348edf00e6096c0f981b1003202741d28833161d01ce0758399019a07f46d28aeb01a62bfc04e85990e320e5c039804b0702019400e81ff1c4903ae00c809d00e6096c1c080eb038a000c0f9800f002e38b40b942038c8609120b9c59905c6366c7d940eb9c2605cc6e580eb15fd05ce709820315fe11d403a83a504b605cc10d8243189a311c1ee8c488487076c6938d3107ba34ea10dc25b074a2c5c0f281d718c60f7463441739b4a012c00c807304b616641d283811f663e046cd83b302e6007408080c30cee031c16642038352006404e859900d203ac0d882031b3632cc7da8ff5091a26bc2468493139a27ec51c8e771caa18a446b42038032027441940eb80d2006404e85990c0100661d28b0f0032096c034861d01d602742cc815903623b7a0acc2430b8e0b7416b899881870a94227851e803302742cc80c301d62bfc025806b011e26440758aff009601ac047862f00e60062075c25b03e6033604e85990436096c04e81f30006003c025806b0b324132039c1930036000a00cc5e700e6006406680eb00e602742cc821a824b03fc23e40eb813a16641c08aff1b4a091c2ac8397041601940dc8101059903361d28bb2818701941cb40198702003400b80190006150457f86b7048e07fc03a807104061d1c3128dc91c8a03ac0fe85a1086901ce2f3809d04b60e040348f0d03e606242a0812501d6030c1dd8e13019a0564123855b1d6a01cc6b8415980e2080c27f8168819b01b4037855a8187096c0f985410bce3c341c0812501d602740348067074a012c00e85e70b8a062413880c302b2033475a846b048e15642dc427182ce09c472c8e1284e31664138412584b6) (ReplayFast.packedGroup 6 0x14f42a687498dfe18f41ca8ba3074a1cfe1e38ba089db1d240fc875b0ab21d543b58c5509da152c39f8069000637846298c5707e61d623b5c7550e7e1d6c276854b016a1d9e112855900d2000c6f087590ebb2e945d183f3174d1d6646d89068eaf0aa462f44ed8eb20894113875b0eaa13b45d68baf0eae155c31a862b0c6215c410785270bba2ec23abcedf044a1d54276875717591d6e3a4875b0eba1d663aa84ed18b61d642f086350ecb18c410747598eb23b7a3aec755097d1d6627687578c5a17843d447498ea2152c583862d0ea21d5439f87488eab08a4108822316821d6431687570eb2152c118855709da1d543adc06903f11d5611482231b3a1d5438d4759846208fc3ab854b0462155c11484ed06d2088c3ac87550ae51d664b18253140d1d5e3ab862d0c4e1d5c31a82310aae08a4276836904463aa45a885dd16aa149c2bb47578462155c114822309da3b7c31586310ae2083c3aac52716a217745aa47538542252a3a8c79d0e9f18d460947498e9213b6276822304522d123a4c54b0e911d36063801c8e93367460e901e8e7f13b40eb81e518b513b6622822517210cce27683328e7b01147fd43b38a5a116c1d9473b854a0aa461e4739854a30da39acd2d147633fa398c12709591cae61b8b7f045e3352392c0cb020d13b615884ec8e4739c438f47218a4600b4788471f9ce6333a38ccbfd08ce34d238ac56b08f51c462ab90128e0f005c2c8424d84c209344ac40839c86020c61b821919391bbe5bc8ce3079a3382376cd5513e633dc1e38ce88b733dc418e41c5838a16e45ec46e98912125443846e5862a1c62020c04103d21b92373c5171b551b96084802300b919e601986788dc715ac0738f648dc3060408f834f02891b561698e7d03c639ea241c4830daa249424589228dab124463944839036207424188208da72d740f68af48da30e1c1d340078a2e001a34bc415123507262938696804b009401f81c900b91b2e00b820a8d871db43b584890ee11b0610083208d7300cc79d46b7821a271234ec4730d323b1474d469b806603a2070c05d1e92038234cc4731b611a5e2ab86110ae116ee291829b0b751a1e00b84368817102c5074683805a3eaa33bc40d141d17062bf817d0b8119a628685050ae5198e29485728cc30ac4004464d928616bc4a0414f896a053a31fc00d0e71102e205840d148104e6266807b0271188e2608dc48407080c415849512ed080e24784911061037610180dd1252124441242e38c6a0b8a310c62110ca122442e462189163c92298c5311361187e22e8f308c3b01e44dc460187da33a22ffc635060917f620885d48bf332f4680829b186d17de5a18b7305362e222f8cbf517ce0a6c5e945e38cca3b9a2eac4c11c2d173e293903c8b8f1a747a988688b8716bc17585fb010a0daa2e0c26903b116f603c82671c7d156603a85590411141e2bf82690a0d16e662f829d187d16b604c801c8b4b103c7f8404d864605a4120804c8aa710347de445983b6146c012804101523e4477240018002001407144338ac6268a14ac4590865027e04f82948aa3163c054805f0c9a1c1c27cc55309f2154216fc0231d7107360e682de8b2307344534427839a109a093c1cd024d16360e68bb48b0f07346c741b9839a06e22c1c1cd0e9115e60e686ee82030734080456b839a15e200ec1cd003914460e68510841f3fe47e440838ad6083c041456b984e084c5a7430f8ad631d2049c093061d15b641c80088ad708941138bd086670ccc615455f86120b8c1e8450b869a142a20dc4490835048e19281228a4b146c53c42bb8a4a0aea2adc51b1b79054e0be81528a7f05e446c450f83da416a06cc0d91555025e0e68191012d142e03f9010827305d409c45078ace076210bcb65042e2d0a27fc41300fa159c39d43bb80fe2da2056c08901590d6e0bc83ba80b30bcc02c419186b6143c283857303210d6e0c8862706b506460c88195044113ae0858ea089a32d1c1098c24897f083c1128b688973353462c829b1a2112962b285fa8307060c26d814689430d3c3a244778f261e34244878e88d7118470a41cb8a7a146c0e5854e8877149428c8c388843072c750441b889a10fc6b043b78892111c21d8d6284ab09543c14117822e12f41a083b68233100c08c44199b723bba1f8c3471fd50f4661183d087bb0bb417c800887a3325c616821916e90eee2bf83f084af095c226843d1a6d0e0656a837c86ff36bc14a43138bce002214ac53f1c6905460458150823312d408c4271828611b20e6c37f07020e9a0e2c4d109710676189878e830f34d4636829f1a95048e09182ad0971048e0918bdd052e2f52091c295055e310a045c19d039a161a039c4c1097e24aa001c0030c5a000c31283ba80a30ba416b88f4800701440e2808b00e609c400186370ba9000e02881c500e6022c488808b00e601440e2894504e2208c09189470006157447785d50e22061c250412380a2022c3158123160d022e001808b078315ac2b6855e86db407c3199044811709c431980511c1e022c31a901c811709c40288e0f011618d480f408b892a09c431980511c1e07141c88941104a252447081770982022c48f839909cd022e0458583204109c60398051038a0db431a863304e216441e0849506250f06133881686db208c4a283970c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x87c2ac82818a1e08ae115822915f62f3c5b18bbb004f0a04129802686d32d741168c8a834b31dc1098b5c82272c541098af481a3034408983ab0086069410f81a10346003401c850304161b842cc8396834b010c2f480d182260eac02181eb03da36141b4821f0da21afc2ac8db301a2069480a844309da15c20d2c9b1027a050428085031b12070410386c7034a0c7a35fc04303d60da436881131b0a0eac0d883388ae3300c0848b28888708ac1148b3d02122bea1b4c571008614ac08981eb1b0a07b41d583691e1e36b41098229001a36a435f8443202915c608981b50ae2189c0898043036a064429583031e3207322b8c191008614ac181866903990c0e0b281611e1e051215ec6350f39044e08983ab057a18d4181877e870b14ac7424303808617a4181862b10010c0e181804303461e1429786311f8e16bc5d8822d1aa50af608983ab072e166402185e902270eac02181eb03da36cc089821f0da20e142ac85710c6a18ac1bb815f0c62083c15e874f045a2ca46a780a30bba1eb43698d52857b1cfc15e89cf0da737a416645718226087c1c28559008636cc1d58edf0447189c111850e870b010c0f581130da20eac0d883850c6a18c47e14385822606c402181eb0da20eac19cc3ef02b10af6114822b070a2f4415180088227010c0f5852b1b5a002c00781130c6a18ac1bb8e850ae20af40ae815f02c21434190824705121bda089c3ab02260ce41b4c3ab00863c3c2958dad001a36a40f586bf06d206a43698b3b021240521b4c21104520da43a98b348227010c2958dad001e3c3c0f683ab03621d543ad875d0ed6084c08985770c4a01f43df41138a1a155c1438443162a0c7465380a302251dae0d880431e1e14ac1d581a90da62cec084876d0ed615da3b6c0431e1e2cec2958dad001e14342ab8287063a2e34147811304ce20d23aec0430a5607ac35f871b8aae1c6a3adc1b1008614ac78781ed03d60844114875b06d21d743b5c62510651d762bb8557166a2bbc084898e8eb7010c29586bf0eb3155c55c4755808614ac0f5875503620eac0ac47559dfe1afa19cc07d00fe1ddc12787748447088c133825112ca0d3444c42238672088a1c2c22b04520e123a7cf87175d1b46368822b04522e7235fc6bf042208a45b3415982b21d24134826b0f760b5c3d747498e9209a47fa47498ed209ac42b473f84d6094c3ba834d0f551b465c8822d1a351afe5c882131951110e58a810917c50eb675a83ac8757110c02186751bc640d457f85010e1a0eaa33ac0431b66323a287cd4509db08b47c34443811e110c02180b51fba400401a81ed00063ee46ed85991ab23d82268c1690202410225fc1ed0e51110e02184430a1e02d2221c4430b3208a41158043011e2f247ee9001016a07b40018ddb1ab111666d983b08887010c1fec52b1c4e40d21cac0150b19089e11383430682232219cc34306710c0e1a38784844f27d41a688b084471ddc1a687d2835b3dec1a08343112d010e11181ad008631742ab83030761010e1118227045231740d6855706062d243688223044e08a40d68c5d00862d3c1d28b49072a1edc1e3864316990e560018b51169e163c2ab81b103de2d141ca83f38c6a0fbe3168832872b0fbc5a285e7139d089e1118c5d035a155c1138c51060714a455c422784462d1c1ef8c56844b0a9474e4223844e088c1128fd68503009c1358f44820f041c0b4425f9a3a0ac45fd42258446089414083030086097c2ab8627174e03341ca857685030a0405a8069050202d41118225174e010c181862704be155c0018ddb0aee190c1cac5290e7e2e92140c3030c4e088c1128bad03b6097c02182410aae2e9c1ca84a30aee149c294828117622e841e3851f174a0f6c2218ef91756129c5d44395844608945d681db00860c0c5d3862d0c660e5457a80a90f1e1e2c0308476872b088c1128ba703b6097c02180031bb61e2c321875d12350a06282852717620a046c843038446089412f8557174e0c0c3318ba086070f6c2ba860917550a0615885d31675097e11184be849b18fc6d4404388b2010c62e40a19dbe01a458340438086028405a41ad89a208441148b408143097c034800308b23ddc05081ad042208a45a08b4f169615641f98b4c835b116462b8b4718a6084c1f98c250ab23152050c24d0eb1009e01f853d03ce009c28c86748087097c3ce83030452084422c84ed008607d45a08da90aae004c00b8071040e0a0418f40438f3a13b40f781c3060608a4108845916a22d045a78b3f0ab236a45a6806d20b22d241d28b4b07fa010c1f983950d7e02840d68251049e1f1a181c3030c6a11645a38213184a155c1038da900e201b43ce8459042630942ac84ed18ae029c3a4874f0eb607d23a7c3a507be31423a4c45918ae315462983fd07e61f1c127879e860711645a38213184a316c2768edf18261d241818527041e176c62f47498c563a1233ac6750a9a09447c844598eaa13b43a782fd044a088c25f8ba7175a15645d2874903ea2bd475a845917451d260f78b5d0a7a1d24770474f8eaa08941138223097e2ebc6d4806d20021d3a3b3c2c11d691d561128227044613b425f8baf174e2eb46d4855700e2081c3aa80b515ea1e7422c81f517461d6e7828eb48eab088c11284bf0ab22e9428d81db0b1e1d9c3ce81ef16ba) (ReplayFast.packedGroup 6 0x82c40080190b5e0c3a026c04d04021dfa026c17f04c609943b740138006007c047818500ca092431b83750026108c12140138376064418a81ff06320404026400b8026002a10ac027029a1ca40cf8631045201c40cf8027042908a66ee819e842b18d47e183071ce105360cf814d00e2009c39385991cde1af469681e70b1e02a43c8420181ae1e120dac1670791067e0cf80710b3106ce2b38f7e833f009c038818d0006067a0c6c0270319067e1cb808f1fba376c6ac86431a5a378c5d9418d816a0e5a038c01f0c1607f4038418390223034476417f8ebe09ac4114071803e01c42ab802706be15d42bb852b0a4e05fc0c1826104c61ebc3e9819b0f5e1da4176862d06161f442d78c4e8307007c038835f02fe15d43198027033a18b40c1417f811e05fc819816883073fcc133900b04b5034600183a680b705c40b6878e804f009c31a805a816336fc23c405b804e016c00f862706b1016e0138627004e1664013805b048a06c40da80b11e8e03441f783d08163009c02d8245036202c40c181f88163016c12281b1048e059429583231b5a003c78c828680b7009c313805a8017002c1ca405b804e18d40c680270322007c02d803503da07c431685910492059c1ac82c9006a36b42958db303da07c441980cd1a5d016e0138599031a007c2ab805b06b207fc058819f0aee04d429381f3036a019c2c6846d074e132c2148dcb1649067e05881f30362009c31981350c5a20cc1a58f9b00c2171a058c18d004e007c1ac831503de09240b3819e80b7155c0c6806700c6007c0d981f3036209041af8359027e016c05841b3831a009c00f81ef049214840b38315033f18b46a4418d804e189c0138599031a14ac780418d804e18d40fa81b103f2009c0c1c62d060904d62948f00820f1d1c70940db995a085469e4027845236cc01383b101a307b41224027804e1b6c0838229003e36cc09a818303ee00d41d58dad01b6023c289852f06a20c5431881c31f862e7c068818d045a32246948d3b0a7a00ac1c486af0e02366c2a6418d96b62e2c5c98b9b173a063429e859d06f2162c2a686ff0ac218ea0c1c22903da11620acc49715ba13e209ac2291f621162089c7d508121f92013c229020e0da4013801f06a637dc6d98bb281b706446d685030e0e082a013c0db0452041c6d9802681b7007c1ac8319040204d41b4874906e2041c114819103d606d40d881b3048205641c28039033e0c0c28880db0f92060c08985bf06ed0e160ff801f062a0dc40c88dad003a14bc6e08385173d0da609a801f06d20d7a1c2c303053a343c1168b8a826b08a404783ab1ef20e14114808f0756041c00f83bb0072110c0fb81b10c4a20cc3038134888708a404781eb04910eee00f835703fe0e14114808f075636cc08381911b5a14bc70781eb036206cc00e83bb0bce20cc09a43bb81da03242f384691066135477c8d2e870b08a40478385075707b41244385803e3e141af43778bce3ed47ce8fca86d3189431481138e92044c7da41359f9604d41b4822d1cf10da65898af286072ce41168bfe8227125408942138606261c085821315e50ce622784510896359a181cb3904262f82134c60b06bd08a6114863104d2041c73882290db6389c7e142819d7e1b0a134c229049f0dd400f422b824e12ba114c22903e606c40838e711c4e0562114ce27045608a40f787b7020e18bc0898d2d047b103c11e422b9c4e041c7da8e6f04561784738422b845207bc1248fa31c4e3ed40c887490456124c24a87c90226161c0c1423d88221f72115ce270e923ed400f84952056044a114ce27020e07d40d881b30d7a30a41208fef0e9230a40c8801f0452042c108813b028604fc317816906c6044c24887c90dc618947db4229803e18941af4113a07e09a40894223885e179a10fc009106e12544d342119ffe2ccc1168bda834b005c79a41a38aae14420afc62b0ae9044e13587cc820f007c305857480b707fc02d40d1a0460344401826b14c9016e0c8820b0ad6016a068c5b1204626f413587b88163370409f813b020d01c618c80711e69016e18c81688087044c2f085df1aa1009e0668bb2803f010c00f8de303461ca4295805a803f02c400f80271b0a034402181f7006a02846d6852b0b3102c600f80271b0a0344021819103ee02c401a8069043e1b446d68503047a0ce2089cd1d0bb63462059c7c1066e1f4a013c01f01a2010c0f88db300b614ac6d6800d016236a401340b18606092200fc01f01a2010c05880b303ee18d41bb803502be18c46d682cf0a563f0c36840b3808636cc06881f100b602cc013c211034a044c11482131962009c65740b38c5618d41c2405b81a208ac02d8369045208b46a780271a8102c60218069029a152c31a81850c5602cc17e80b10aea023410f820504120c7c281850d1c8236b200fc0d1008606446d98675003e00d40f88dad0a0614ac10f86d1067208f40508559044508f6124859102ce01b4164820a803f19d40218db30386034400f83ab003e010c6d980d10f6e087c321828080b72ca41168af4803f010c6d980d10a5636b4006801f088636a41088113034a016c03e8229975a009c5d0405b807e016c3238daf0452093c11e83bb0eed08a63ba8f3700fe2eb2108c21104522d5c5b78aef004e2daa221c0d1048a010c29587588757)) (q (ReplayFast.packedGroup 6 0xfbe14084131965086e284821b0e190f4e201905287a30f3461a437189ce32cc1b8897e87932dfc67883d719f50dc61e48371080a152451543c9970a0f3467a43c78af2179a11dc61b04750eee6738b8507be33f21d6ceb31b61096639b8b0b13d20964201896a841b083411043ab808e0124167815111f50ace8268fdc84fb3e24159827c85e7105c4f482f316150e56563806a870b11fc45790330c7d0b7640c88f705ba241a0e3c1c7089a1124672437998fa33b465e869d19f10dde20a867686eb182c0ce43738732120a1b8c4090c410dbe5218ccd0bb633420b9cfbf02e63efc2a9869686db3cd40ce43698a0214ca1aec00f1c0d0d4677f819c8697002c1e74339998e2dd41e98cc4866b0d042de4333880a141a198c1e70aa107360c881cc865b12ec21941178016045a18cce890b210c460058dd88473002c11c4237801608da164c5550b4d03f607e82c8861f129c22a8503078a005c282843480c7019c031819100390c0e005836e84d709ac27f42ef8aaa132a137c445095104ce1a1813284b309bc12c42c78b323c4c032863f03220b1c1d2803700d622bc70f80490c5a18cc03282ee858f1664032863f032218cc313862d074e012c035803305f23b5477e82c70732171a17cc00b01d50bd629e868285df139c140897f05cf101c2088e3910c2123450c427184e23322075c0eb0dde33c41e98b7e85c70aac1568c00804f111c01341ab867206aa013c44d004d0b36236846f09ae10da165cceb18620ac45f642bf855a0a5c62042bd859a0b2c0804295852a2e1c6eb8b7e852b0a5467183eb19fd0a561f283df19d10a1e0ed8d3084e3331c1e68b7484cf12c414a84ae8233214c424885510520464426426384c6234c26388c484cb33141ef8b7484c713242668a4484c323e44a188ed128203d4480425b948a276c19689ee84a715ac23e425185ee38ba127c1f31cbe07da121c0d50665084631a835e82ff3c7c6d040858bf6021472740658b320ff405a862702fe16640ce85570aee14a41d385991daa05fc0ce85570aee3dd48198065048618d4713862d0422093c57f808f1322080418f81ff0371093e71383c88487189c0bf800b0b3206742ab85770a52334c5bb83df19a908ae1d0822a848307f444f83431151085626082148463149c2e4422f8c322432038c071121d05fe316817e845b1b54581417f82fe02d210ac4cd112103fe1ee80ff05ce0bbc42c40ff842a0022050c0ff014108a6271827109c1085e48f82bf1275085617c82f51069084e5c48c3d04323292107cb75198a0f7c664417f8b32389c81986350c4e3b541078211079205fc38642118b3214a4713800b05c6157c184821116ea01d418842118b32389c2af8e051c1e36a2107ced50aee3c0410d870d0792157a105c3a1003905fe047817e8413204440b82eb104904160828fe515d508061988341069a0cd44eb41fd86760d1c1a488b88377002c395419d801606740dd822f043a30820ddc00b042d06760058c98831b002c1188c2f16ee08cc66d417f93220d7a075c6ef07be0f1c5be40db805e2f4a050c42908f501c640b848b1215013648085ef1285009e19c8c10803f159430c401381d62baa005c04d0b3207f406d800b0ea2007c313801f0026002c31580a0803f007c31a8633004d007e009804d01b6002c0dd819d041e007c0c685af05e21c8c7938b9e803f004c00580a101b6083c0dd804d003e3ec417e837302fe063407a85af04020d3c0388221061e084400c86c70cf1013600f860b0aea18b4026402781b6002c013404d81b6002c2ba86350f5218cc02642058a4e3b3206dc0db0b32004c00580a101b601a40018f77040a18dc3948d2d1cde39c40f28b0a840b004c005824f0141036e06d862d01b607f6009800b0c620282074c62d0ae9036e00f860b03fa004c034800b160e0db46ce4013802603a42cc402781b6009a026c04d004d078e3c382d70ebd03a6009800b016a0af4009863501d104d6101897281d31164009862703f207d4005801f06b23b541d88529026a15dc28685b91dda0b0476340db8f52013624a9014804f406413390168027002c00f802701d20d3c3158575002618c405a8c13031a06ec10782fd009a16bc0f1819d05e2036c7538212840308043e1825112ad080613582530f3503a6013862b004e004c00580b51826013400f857506ba1d9460982fd031a01c40ce80e905e20c0a0f1c205040e00342818dac82ff1e640bf4013801602d460981e303f236cc00941e3803e0dd401341bb930a09ac12987aa81a72294069886c833f26c42828f2a833b3e7c13582530ec106363cb894e80e301c40c640e9807226c46f880e90a06005c0628209064506364a78f9f01ae226a0bfc7bd04a2254a038c26b04a63f02026c2fd03f1009e00580b51dbd004e1d681f6801701c400986350015004e2cc80708017009c038863300163894009804d1e2618b418583d112ba099c1318ff2829b146c06f407180e218ac005804d004e15d43948c2880e3002c0138e25072d01360268635009a18ac0138727001615d4614404d831a18b40c68599004e0634319800b1c4a004c18585e9001611d4013808303c61e2a009c19d04c2098c3e6400b804e05340cf8071042a18c431a800b002618d400f8fc700d600340198035042201341a7862b0f0a) (q (ReplayFast.packedGroup 6 0x35b2042c62b00a202140a8807103060374005820501f2209441388130692159407a8d1b102a0d3c08d880481f312544a48565164e042c5ff8465098234e2042c07100a218ac49f88210b52060c4a18261040a0d242b28d1b164e0d3c085850b112101c6005836f00e2014404280f902a2060c06e84e7001623f448981e30676370c71086a112761a544a8890506a6330a038c05101f20544038818281f30144005836f12810216028818301f218ac04241e3904a22540bb84c3081e0e4c6e783f0810b0544038c57500e225242b2808481f318ac2ba80f88253250417888208117022c41282d91025022e178808a821f208449f890f12360cec0ba833280e3125441188270b5e01c207cc93f0c9a250c038c5651a790136026882080a3179c16d862500a223cc47688110922122c47488eb0c5a23bc31890310aca23941cc8343070a170447340518c5a0b6c2f386250b5203e431880511042208c40b882706760c0c35186a70e121c3c6ab84f105ad0146028810f05d201c4488890f122a380c24883490aca241c4848409010208ba07cc2db047e06cc042c00b199d013600585a9127e243c4a18565067605d41b380850d4601342f68709126e355c09484b303c60ec2028c05101f104ce40b8133104d0b6e16d85e68267002c6e186a30e120d0c09984f11aad0b7630983b285b7399411642d786920c4430d84a484bf097c62242d5854e30ba167cd8d19850b2646289ef0656276a0d5c33f1489009e01381aa85671ab417282b2858f104c514426d84da104480d426d84da1f32140c2e705010ace1ce8d6507ca2eda132c40509310966249881c838b176c17a41238246071212ac851091221620aac15515fd023604680cf86de0022065c0cb019d085e032857483cb180c2ba41258a3e30b207cc81305aa205a028c2ed00a103467b6850d09a5024631b830a811b07946168be905623342045c3dd05ae23f2035c06b16f21804672406b80d60f9c1f48b8680d734141f58b828093088418a818c808b0c2c07f83388007002c024800319fe01141d28cfd19da2dfc01b812507da33ec2178d01000e33e422a830f071d01260228125058e011a022c0d1052a01240229001011a02441eb4049852a000c7898c37009233246718cfd074e077c02580c300d600cc5f74049852a000c7898c37024a155431f8045058e0f0c1c58ce317de113c2cf86af0e0215541e1863719fa0e9c1cc80490bb20bfc0e58da518f9012617785c6808b0344001804501fe0b4c5bf8125058e0a547a7855519f614742f340458006332414a83710615000e09282c7042e000c6f18037008a01240458ddd0c56156407c822081170b1c09282170006378c01b804500920acc1638125042e000c6f183a5006e01140248f77011505466af882281170b1c09282170006378c01b80450092190c7128258809301ac024808b019a0e5431b8254808b000c6f18217058e01140a883df04ca18c40488b0b07ba105a132c3a51eee0bca0a8c03716ea30b41f183e51996333c791846b17d2179c1b7866119a1011600180371bc6085c09282c700d601240a883950c6e011438f862901f1078e1d984ac808f155433140458006378c10b83a5006e01ac0248151008a011c16383ab059e100416e82db081a078a001c0d10006085c09282c704ca0a541dd8f130aaa0f642d381df1fba400413280ff16160a542f38f77083a0dca001c2c705920ff40018ddb18250ff610b82c704ca0a541dd8f1307b2077c1ca83df8c6e18bc07f43d996860f7c61843d79dfa0492164c1250c7e3bf40058294842f049410b83fd1bc60f5c7ba9033030a40047b182c908690f5e01b83a51bc6049431f806b07b2108a10bc3d7024a0b1c10b83fd1bc60e942198f77024a10d632182208867189407c43fd87ae0b1c0688432842f085c31f83d7024a0b1c211843507fa10ca21ac0031bb60952219c23f05290ff61d2803707f910762e28f1c87af049418583d71eea40cc0c290011ec602342d386431dfa140c714822087af0c2c31b8307024a0b1c31f821708460e2c20e83d71c06171a20ec3a511e20fba1ebc2c7024a18dc31f82ef052a0fbc00188f085df0f5c177438b80660e2c20e44238c863bf411040918122400220ec03307fb01ac1ecc04508010f5e2aa862b1e390e5620e8411081e1e420f2c73b17a60a9c5fa41d783ca075c634438591da239c20488ee84371ce45f7420987b230e207fc0ff041209448238912824b049410d8fdd0c6e023c1c282c7160d0e161e582c71536086e00583cb04360dc6163823e86bb17142f34287869a0d044ce421b8016086a13ec2871891086e394821b024a03ac1d2903920660b1c23f8370843703ac09282c7079614a410d857284e3031c3464125842e002c0924217806a378c1ca4125858e03ac01b806b009204941ae862f0c6e0c2c138815112ba082413e8413021a2fba092c3cb058e03ac1d2803700d6012439e8047032214a410b85d9070a04941c78cfd16fe33b461b8cf118fa0f5c0e58cfb0dfe115431e869919f1085e2948371071e23c423d8e61060e116c22a815106de085c4a0435d86ba3ce472a869a87b32fc41588d0a87a7183c1024243848617c21e5c3d907960f4c5c343cb87ca0f2c5be43d996fe33c41ec8cfe87a70f3467b4125882e04943ee83d31451) (ReplayFast.packedGroup 6 0x1f52042c2f3010a00220d1c4c31285065e178800880eb092403a82e6832b130425a87f6830718cc2e340638862018a0b6c2611d2e094a037c06f0801037606e847a82d31184471405d8c96001402e4077828a01da0a8c00b02a1059e0e98246823b130c08e40998132395a0afc34f19e505060cb874c827b06540d1412583261342089c44f0d6d044619f85c2818b3d44062811281ff097c07b40dd82c6059c11940c5882a102a05bc0770039029e03181f881230cec197834913ad007607380e5003901d605480a715ed01b6086811115f901160368f0f008a01d435c869b002e031418f836c80eb01b47878075076101b603680b7012218dc005800906160dba048c06d0bd2097c04880b7816e01b42f480f70246097c18382c1000606fc06e40cd85d6320a05bc5750c5610e403685e9072e0c2c07f80750006331412f822d024901b60af806d1cbe1162036c06d00eb14a41a8406d838601142ae806d00ea002c6ad800b11421ec44ca807f02da0d0433e851f174101b6022812304be364c1828a9b04be048c1618669031202dc03681a5051101b618d827f02d201b403181f4816f0dd42ba4075816e15d2022c57500ea31e402282af1e1e002c0ce8eff1bee14a41e74075808a15d431582af1e1e19a47958d8309ba01d41cb800306160284116818280eb3bfc29486690ba63cac7878075001a00cc16340758696156403a81b9019901162ba862b055e3c3c0c88f23027a050426c84df04c20d9402282e318f20db2171cf0f0cd215d479580c70ba6360c2c182c7858e36a2022c39700890abe2ba821f8c12052a07bc0f7043d091e2ee86e6812f025c12342a7896a21f212fc25f05fe0a9c3ab8bd8854f0a8c1508bdc84bf097c1718c4f055e2f5a0c3c12908222572042c085030e0a8c1538c5685e70bcc75d4085830e021462442f38bbe17846bd42d985e60b6217fc2a5053e0a9c60242979986334414b8cb885e70bcc5fa82a119b90bce15182a917d50bc644f82f7100d0b666618cd1055e2fa212cc2591266121c4124259890a096208ec4cd05b101de08e807685df372c57f83fa85db09dc1ff42eb97be0ac460a41c597de340461b8cfd18fa0ac40e242e7963a02945c142bb9b6a2e1209dc13f0276211a125c24b0576319c28b8c6285cb09dc20040db8b3e036c1c4406980d2000a16dc1ef00050b5623482d5086d099613287e7080e284216cc4bd14bd071e0e38f951ab50b567e6846e855b335468082ad186d0b464a48941098a2252124ccfb178a028c596404f809e0922167cdcb04790ad601c8e62847b08f415a42c7836207d20e0c1c11bd633ea0e0cf4f16f20f6c5bf41bd83820c040de41cd839a05160b2816102890afe5828c3719fa078458d410184c203bc08080c705a10ad616387db080a1f7213bc0950b5909860068ea4846701dc2b5418584660612125c2bb0a46146c6b54015802a3bc211ac4c9098e225a0f1c3b703c508ce22384491a8505f64f7817d064e360c4ed41ab835627ba117c65d0b8d08ae3a2897b0639078e20d8d67087a35fa0c2cd4d089a34fa0bec9ef067a23120b9c4b9057e31bc1498d1482b7231403c87e482a305ec30e414f921e0cfc4a14133940a0ca44ef4129829e04a4099885482530bc41748a02821f043c09483e907d634e2094cb9d07ce2e62059c0b3068604a20a7c009132e0bdc41d413385d62202094c7d306521f1208bc1f70025022e045885b066e2122087cd291a4a0fb45c941059246206c246892881f31e2c2da878e81ef00242478493107501c6591810b17f9004e038862f002501fe03f807d0ef101c6038801301eb18cc54d407180160ec46f1822d0e4639bc2f080708143363416782d519b9026e03f8772811f026c1254071904a0444038408b86860ca4425407196422c041198af080a32bfc1d7404d8456382200fc00b06dd004e0098051009a007c009806500a20ec41d78de3045a139c3af882107321e2c045401f8026014400f804d8c6a03fa00fc00b009a007c116804d0026014424a80650f1e037427383b100e2246c2038d311646176c0858718809b0134393822c809b014400980650f260134045c07d172d02161568d1680e3064470f8399080202841d48095071a0072026c7930822250200fce6506dd004e393822d0016014427380dd0306007c07f808b0252380c0ad8aeb002623c40408f6f02a20a241c8808502e6023c41288190ebe17841de401f80a2060c06e84e7009a380c0ad8aeb002623c40408f6f05120e44038810f02a2007c40b8819067605f4199401f801605dc24a80f71226247c49d89490676102400f407189ce2bac13a808502e601c40a8808f1032207c3af857f02f602241fb84b70c56209a047c177092a247c49d87930afe02241fb84b70c562522038c94100e22082042c185011e04147124071927e246c2bf800b0f1e40140b98f5901121b2436786c50d0a195c385872d0156164c2ca810b046a176c15a404d80a2060c06e84e7001601c4042804d02a203d407b881706760dac0be86a90dea16940a788051c42207a07bc0dd09ce05dc24a89131b861aa437a85a5029e2254710893a81eb05442d4820501f204ca026c18301ba139c00589411042243c47c833b06d61a94354868b0cce03dc13a82771202013463c8891022e0fc449b84b3084a)))) (q (q (ReplayFast.packedGroup 6 0x185a00ec627003a372c30684df01de18a411e81bb1c162ecc1b486691e1e14ac0e6401d89b23d74049401181de18a400883530c4e03dc3a3823d0182007439a40f781de189c00880c106a600743148735041a08f2060c60b00230304008821e8183185c650801d0c4a00443158629060a03dc09182a7045d01163058044803b36cc7c1816a802303040b5813f03e20634077816b018204fc31281f103de00cc0c8862b0c520c14008862701ca00741d282e5047a1cd200ec14300660044072831901de064409d801d06a618ac16a81fd0dca37dc103900d0a8e143478b413f8c4a0ec4060813f0a6206320fec24503f904fe0608143027e36cc159413f818204fc1a9816b0c5607d41828fef058a0e7c11041fd9dbe01aa060c0ef009e14c42948f23007603bc0c886290be63cc430f84390c4e039433480471dfe0bb46c1800b047a3cac6808c3719e232f467d8cf90b761b64060416b83fa18ac0b540e9854603a42aa82a30aee08440a1855500ca0c44027852b04a50846108863309c908462aa83111e2a0a8c1d382110aaa136c26b82291cb60e6413f43118a4e0ed2187c6271ee50c2e0f68c3683bf17840ef8df2860f117c2d085ce85ef14641c440d98016036211fc00305a6004a09ac00b047e256c3188134847f08fc3178134847f25cc11f813505ee18944bc42f781de17f43d04203875e2bfc0b64135826a080c3198972826b20ac09a895b12ea25dc07787a105ee104c0e7848d12ce328c4b841358c6e04d2181c3430ba9091e6d981f8847f0cec4a641d18c4a01120e7c17904e615fc044823f0a7d05b60e18003037e091c18181cf038617a41f5816c839f091c0df81c303a2079c0e78de31919074612381bf03860c1c0e88de316190c1e0df81c31bc62caa181c303048e0c1c0e88aec860f2be4181cdef048f0c0c5c28303048e070c0df8de31bda17a41f58d088607091c0ea8b59048e070c0df8de31bda07541f585e91901091e0e181bf163e378c58c824706060fac5904303837e070c2f4401583d600546dd42ff9d6a197470942f180162faa148c069074a013a125c24b05210bae67e8cc91a0238ac5f742e799fa14ec676405d85620172171c4851d410b5634d8261028611a2052cb87014a33fa070c02302160382166c4670b9902a601f82df0bb637ec16640a3814602a45e442cd83aa1b9a095c12b16fd0b2e2d18f3281a30b2c6d98b50801b0c3c22a838f001a003c06842cb833239d202ec02d0e423a7402e8670854f137c26c897a81bf19bc37e8671005a0ac42cd854501bd0936153824c802f003c00b415d8602000a065c15d01950a9e03282a682fb0e1c376410182fa06aa008c01102010b1e1ba822080df0f1403783be854f01a47f68efe854714a477442978386000a129c00b0119084e71c82530bb6084a148ccbb19ba0a44661428b89820a9a125c29705160a8c1254025839637ec01242c389fa13ec0f48ee2855f26dc03287b281230244157899d0652264a157c33706862632144c4b50976250a137c10b04dd037e2cd8f4c80af001402b80de8507179c715427183be030a12cc1e10ab604246cc805e80ab01541d8424b80163302124c4b50dd220fc760420b802e082a0a9c15306cd05960b28042811b179c04640158a0a140400a8eec848707e4009424180062c6a11fd0570d52195436683f50155081620c8e9e83fb000c00940ef9c4e02d600180b48023004400d80ee838f088402486cb050507165a18af103c22e120b6cb1102d906be0588724830714f40d7416d9a122cc40e78c9482cb07f41204159962e333c69d81db1899036e27182d481970594065904e819b33a428f8c3a810324fc2b18942809f020402785e50c060812027c081047e002c040804f04b20ec40f8806703de070c0c8804501b6071c163818307322a6c06280cc81b709641d88081008a002c02781f103de070c21c82c7074e2a6c1cc823d019b07142fc82710d71020612c81c3076207bc0f8800b0102013c0c8806702da033431686270b99033612185850c5a356c0ac82cb019a1c1435980da848710ec618851b19cd0566125847105860a2412482430732176c6fc815884870a241578cdf048631ea040c04f00160e9c1cc86350c5a0c140408e5b01d50b1e00482890bb60922129cc7f1871005e00b842904a50b0e67e8c7d19c630dc29e843b1e16167a157c43b0a3e30cc1218c14851330e428f8ce6849333ac28f8c3c84873d0476e41838162090c1308e970e2902c647880b0809f013c11f862d009f060c54d804e8413183c124404f809e171a0c1c183009f013c312804f04b20ec40f886270412184429383508413013c31380450c2a03a600581c0809f03a402786330ae9013e2ba827d04b20ec431a81f1009e0d7c78a856d00160824138c1430381082612182710599013e12c83b1074e07c40f7800b1daa013c0ce855901d503360668f9304110a1e71b8e0884830a1c120427f8d0e0f1213ec5271e2a172a12cc0030761092630a8044848f2bc40ea8b588467338c2278bee820b096408241d78466075c13e423399fa30dc0ef8cc8842b1df4260878083a730dc66a82ab17dd02de6ca80b683730a0467d414f829e23b20d1c2150346225a08ec11d11a2234c25d88ce832b06543fa84bb0ff906960d287e5080e283a0d2c4030822) (q (ReplayFast.packedGroup 6 0x147a01ac029008230dc671823317de00bc67e82f70d5e1c0435a86730762005468085a305b631f40b681cb031617640e98de70e69005601a803b19fa176c001802917de005461b82b10012148c22881c306021c8433780df0dfa33e474884f4806b2c6c0148bef002a30dc67e810b08a2017200ac5a900522fbc00a8de3006a2c6c01d81eb19fa02a463e403b80522fbc2d48cc90bbe0aa4189403580521e24049401580522fbc2288ce3005e0ec401a8cfd0bb60bdc04886af197a1c0406a801518fa05b43734029805214c41d880291d4e00a47d88cfd1a0236cc06e402999fa01d401485d90bb634042338129059900a603a8735017632f436b8d011e4633ec2ae814301ee30dc67e851b1552030461b8b7f005201d439a86d71a02031c01d814319fa14940c58cc9055a020c388813b06310306337866d0dfa1c0437584f90a9e17d407140bb80ea050c07b8c3719fa04fc28d829b1d221c7438b86730e0219fc7778b1b074a33b203ac73502aa33ec67180f7186e167c35787010d621bf4018814319fa2aa42ae80751a0202ec2ed85370a721bac27c85f5018101d60aa80f719c630dc0a1851f020e050465e829319aa184403a4141820e03dc61b8ce3028633f42cf86af0e02146c3228c7d1f2616140f2410781ee30dc67181430a3e167c3578701006233f428d8cc9048600842f081df051a0a7c083803318fa13e429a82e7197a33540c98585018e168c0e483830281055607b8ce3186e050c28f859f0d6a19cc0188cfd0e6a05546648525051a34047758cbc82ab30dc67e814319c603dc2cf86af0e021cd40aa8c7d05b60ec20aacce30062146c29e81cb1f2602ec2ec858507a634020a1c1c3025f000c15f40f7825e338c2798447087a33ec67c80f7025e13cc671843d19f2111c7518cfa827f1b5c680412f825e3404224843f19f633e40068f23079504be21c803b0859041e76b851f1a020a7c1838cd481ef0b840be40f18192168407840e38a6e14e4060404183ae01045f740dd999216a4671851909e62dfc01583890d5e1c040b384bf18f9035666485a9050502ee2d48ce309e6028617b85db1e7901066648c370186338a000d00f1636042465e828f017a070c67e80010bc20bec347869101761c0c161827a8003000463e80a119fa2c6c0848023197a0a3c05e82b71c1610e4071865b0c9201046768eb5000231f40118cbd017a0424147843901c6196c324804119da1b7c380865901761784161849b031e11c41868106814333f465e828f017a0284671400199fa0b4c0d481f303ee32f415c828f0386035408685e105f61a3c3498daf0cbe00040c140d583da31f40f88cc9197a33f40e182b9051e0354119810d0bc20e9417d8ced06fe1a3a049c5e705d501c606a82eb1bd20044303862b19aa0a84097819680db01b4038402188ae008417b4075842e013c29882a30aea187c31984ab01ba024c14881550c6a18b40df9027024601d423b40938126037610b8191009e14a4151861f095615d43198f01007604fc08e80f707f60374316800b037103de10b8191009e14a4151861f095615d4319813f023a18d436b8f010a6200ec1488dd30c6618b403a8141018e0d7c0b980f682830bb404b82fe827f085c0c8804f0a5215d431a861f1e623c04298803b05460394176813f0522050417f862d1fdd05066e9804e827f013c319861f0076064406e862d00160a041e4413d9eae0a1430386c0816f02dc5bf40d187ca0342099c04707f5048e1448123127902ce1a180b3082204ca039c0731286131c4924129802203b2022c1bd0c06011208fc0110ae9044e12f8165001103661c08496815f08242ba40a18a32044a049c003075d02462ce829d08a5023600886350c5a04fc04682d306b202440058cdd19b238ac2ee82f10012092c0cf80a0811b047c1f9813f0c5a08fc169863500221664057800b049e06dc78a813d06420c8c0468db30a563ba4075408d864a01942cc8f1500160b4c07480eb012602c4319808d0252061c13380d8827b156409e852901d504fe31680110b3202944d540d981b2092470b413b818e3c1a02ec51703c2017202ac2b10216176c02a8b4306622d3a02acdb300a902a60ea80a8825b176c01682b10e423b0c33784fd0dfa3ab2078c0391da600440784123898224da052c6271e29028e05180a4821f06546d38215098613343fe40f780ca16140048763092a0aba05bc12d17dd00760a58191016e39a2008c01d0c06004200ec01d0022181c0c640d993f20954245849513f9033e65f8c3b05322fca00ec00b003a043a060c0d91375025606c86fa803b1814008c00b0182025400e814309be004405082b50495030600880c0803b0254306862701de004400e862b1dbe0b64060c625019d0256313813f012a0044077801d0c563b7c0464095812a0304077801d0c56189c76f8629047a33fc67d83ed16fd0256060861701de004400e862b0c4e3b7c09180330276050407b809500d60e942004141827e030430b835302d6004400e81f31d620b1a09fc0c101de007431586271dbe043a091c0c101de05ac008801d0c56189c76f81f9021f36cc03540f782820af2060c60b0c4e03bc0e8401d8182189c00e40c1802202bc0b540939b66373200ec6250126004400e862b1066043c6d987228127182c00e80ef03a2) (ReplayFast.packedGroup 6 0x8642f4819d0a52000401f83cd193502460058c9f1706087466b40818016024a02dc05b124e208c2498491013a00ea02dc081127e02a44a380b50f2205ec1ca81b300b601f41ea80910de21be4449867b0e121aac0558239134638ec74381fb1272244425089028123131404840ab928e0d2447740a98c4a208c01d8ff70103020472a8892810318a44a388ef016a1e4431b89110272208a027c0ef009d01ce0d589a680e33974131405b80b6004402d807100e612cc7b34071810218dc02d80810152130405a84b3024604840c081471fa61e3c0c880e701ca23b4090815f0de6002c0d0856900fa17dc0388b86810302ac05484c100b602d409180810c5a3da42734081921e1e3c0bc87430e820e54040893f04e623b40a780f303b21a9c30d857b0afa1c3c088817f0b2e16ac2d980b88157395402d40a980b6395405a87950152250a02dc0bb00b6068c0558897097602dc44740ab8176016c26684bd015624f205dc05b046a222c266892a8157016c0d180ab016f201431780b68157016c0d184cd104e1274055848d0c5e00ea02dc0bb017a18a4315890f0682208448780ef0f1e01ec02d8627127e0e5474582731c62055c35486671eaa04c205ec0bb0c52224205bc49d016e123401d40bb89de130c31285ea816f2234215888e815724f421589348153104400a409f8e26079c0ed8b08812705b41b7803a811b29045078e1113dd021620281ce8037181c7ab40178036005a03ac45f01e101a62f3808480c3008c137403b80c2250431b800b122601844a0808d00ea01a441281751292024c4a28e55125200ec2b184c704760762049c061128202344a28413080a1e4c724891e811b0184319894080eb0184314894080c30234277806105a2252444a8075128a01943c98093012305442a181570bc61bc203ac0611292023444a834d0016046a030c08d112a130c0308945011a225403a87930122194a03ac4ef00c22514046889500ea1be4719840909ce13a448f40758d563d6c315891280c3023444a809100ca1e4c208808d112a130c03c800b02e2018405586510cca01d409b406180ca1e4c2778089010e247c470806109cd02461a38008811b0234489800b01221e4c0088949068617f2048c08d1226002c048801106062522046c08d013e0d24004409f898218d44a2809f02921e4a04fc5690be6027c00580651ca1027e192834f06aa24144a485ef0ad2130474387330dea18e43c98091104a05dc1ea4093812210443c9409180ca103c4a2408d80222522034c949112a027c0488945122601a4046825d0d022382046c091128a25244898895068a05bc04984cd0ac6023204fc945013e244a049c9130126027e72587928127244c1a2869f0d461c242b7832d080a24ec48f84cf19460412048c945112a244c4a48941104a0d1420782510c45023611d8e3c80eb209481b889480e33b541cd406f874a004a02ec2ef02d9015e008808d0ae9014e1ac801106ad008628c80208083290413989ee807f1554305857680770cfc004403588b207e2014c10b17e500960b08400802b002c000c0350002378c000812f002a340401a852d007e00a402981d30c0e3d5c2ec803b08b633e421c8cfd186e146c020802516360e946768d9f15ba3bba012c0151a0200d4296803f0052014c0e986071eae176410d8cc919fa30dc28d8bef005a01040008dfd19da37440128c7c80a700a45f780151a0200d401d845b19f202fc21c8cfd186e146c02081431d390106000802917de042c120403b8002000c01f8001002a340401a852d00522fbc15f804119f6112c474803b03a5010601f80151a0200d429682cb037500fe61b8cfd00522fbc65e80bd053200fc58d82bf021619fc0a686710c96393402f403f997a00fc00a8d011d2a00d201fc0010872000c61b8cfd00522fbc58d82bf09d5000667e803500522fbc0e1803f18fa010461b81f5005a0e946768001197a0a640c582f50cd618f46d8848d05c500060008035002a3404296803f008200a45f78c37005a31f467e89bf007617640e9902c808300047058034807f00546808035007e00f40d3403f838633f40148bef186e00b428d8041163600fc0858cd503a6062c338864b05be017c0958056808300a45f7802d038633f401a83a503de0b9c66485e1054a3b0a01fcc370002070c67e80151a0200d4296802917de2c6c085803b197a3a84225844119f60b7467c403b8b46181c2e84001800200ec58d802917de0054680803508b633e405f846119f610e40e18c7d007e02dc070400180760ebc0148bef1636042c00a8d01006a116c67c80bf0872070c67e852d032615040008e1b186e146c7508e9d197a074c2d1876705820c5c28885e50279000601d83af00a6064c01a838d00522fbc58d810b002a34042308cfb08b633240fc800100e2171431787310516220c43c403b80522fbc00a8d01006a116c67c80bf0872070c67e83a500820c2c0f7851b00763322020c0151a0200d422d8cf919da11cc0148bef017e118467d843919fa31f41bc8699013e1aec31e82b70c821bfc1be841f09f6127424f8eef19e2176477c806f019600641428607064100ee0868224806b0ec40148bef19c600bc11980151a0233f428c80350a5e3ca466480211e9631f201ac3b1005208cc6718bef186e00d465e8299052e))) (q (ReplayFast.packedGroup 6 0xec20a862f104100560088001199e34242f0801917e62c84084843903ba30ec00a801f0826221200ac0110002179c312801508b6341431784f10072104c43f401997e6342400c83a519de14ec0108ccf007e36cc61d402197e6000c6848019074a33bc0e18fb105b630ec640802d005e033c010818b1fd212141d6402f80320e9400181c31f6201440588001005e05740248284805f00442968f570c5200da010cbf31f6230ec01682db1902000c6848019074a33bc0e180cf197e062c7f48421008e19aa00ccbf30006070c674844f0042333c7d8801900a10086227802f1a12010c0108c3b097e3202021c2711a1100fe01685e1131500665f9802f0006070c00c8ccf018630ec0f68c81007b008468440198006070c5f9802f070e3ec40f78d091876033464082f70556033c3578cdb0e02181c0e585d9003201240e382fd00a5006e0fc822d003500e62598038802b00f411140098016000400a8009007e0da407581c10aaa010c0c883c6808303bc020404381de02ba01cc0ef021d00de07783ee806b03bc132403381de1fa2013c0ef0fc9007e0778770803b1624068401b8022016a00ac0ef0029005e7d8818c802b002401b40138a5a006a008c5990013002400a8065007e03d43168e39001601641b7400980120fec31382a3074d00260098011002600fc00483a500ae002c10740098012004c03783b105460ffc0a28f231b29002676a803f0012005a009c009007e189c76a8013002f384c00b83a28027189c78a8ed5001203d40378065032200fc70f86350c5a004c1d2801d0a56149c02e81130066000c0c480ed01b6007c1ff868904ed007e0c8812707f20ee41b184a3024900763138013074a15dc2aa82f8802700fc01a8012802f012c08b400987820e6401f862d01ea01bc78a80090462005c2728071003a007c31a8112803f3c540328f310c6a009c1138201003e078c321822a804f061403f8baa803f089c100828703c5007607a807109ca3c5403781910a56382c2bb8555003a009c0f1803900990076032807f175618d41134017801203d403780170a56382c78085770aaa00740a5807707623bd427080631e250076787801780de00fc78a862d001208c407a80ff00de00fc31a8f150c5a00241188399074203d40328f3104c2064403483b1034a061c213825680130e6401f862d01ea01bc03280091e1e09f4034801f1c7100261cc80731cb603d400b83a50012138c1a54009807e18b4037801d0a56149c12f801f0011007600b80031e02005c033819100de0e640398e5b00ee082a00bc0731fda1c6c03d83b1003a005c1c68096803b01bc01f806501ea0e6431a8fed1ca63c541d8806d0aee396c1d0862d0016010c0b4801c80db022c03680b304d9010e03c80431c7101ee0378fed0e3601cc07a84e3023a0242039c62d084a01cc7f685770aaa1f2a039c3a504fa11b2037c06f0c4e03a403983a505f101e603682f3110204642ea888680e70ec401f824680df000c01f801280bb07cc04040378aea03d401f803700ba0d741f7403781ea14a401f823d071e382c099803703f201ba00fc03f003d016631680a50c4e26aa028cc3b1a1a34240968bf2809f027c73f402980522c82026c0c9009a37fa023c63d1d19009601284f68083011c0088040808f18c43f28047148a096c022856300fa0d642ba8bae80831f94318804713b62314164804100f6269c4f784810d52199c08a87e502f204c406b886a808f011431889ef0fca05e402381350b02021c1354047934e18c44f7833b008a18c44f787e510d6269c1748047010a283a023c475008e18c44f787e5008221ac4d382e902a61a8c33d81ff03f601143128a450aca08dc0cc819b124a06c418080fd014d011e31889ef0fca010443589a705d2054c351867b008e07ec19d862514c601f411c4047808e28dc435863113de269c1748101009e1cbc1cc8163020606bc191404f808a18c44f787e50082054c35486cd0bb203140468a0f06b602240568f590a2a0164102404790d62724022863113de1f9402089a705d2054c353870f0d461c2433d86a90cce1a9434586a10bae1d2c07d81a9009e011c46280d7067a23143f28179066a056c70e404784ea269c4f7836118f229140398051147e011c7d740518bda02542bf8a0f011e011e0fd82d70aca011a027c0450fca1edc1bb4047853608da022c045118e03bc3f38079001603b40698b36808b03bc3f3807d0016004413c899a807f011c008803f00a23c0201fc045007e011c0088f15009e18d404d819d00ca0c3c319862d01260a8c04c82c11ba60fec04140998132011204dcdb3009d020e00582130105026631685fe812717944d54047808a18d402780470a523c046d9835f0339011e3138045802a013c0778db3008e03d401f823d0aea0da409980991b960a4402281f480bb08f41cc813280a314a4027403f81ea005402e8051007e013c07780f9002218b431a82a307fe0bbc0da830880bb024c001820280a3047c01fc04f0a5203bc028803f013608f402e83948137014431a826880a3013c0498de300a209340ce405181de013c6f1852906a20144005863502da189c04d81ad16ed014602880938006027402786270546372c077804f0546002c2948de301f23c040e2809307a10276077804f008e0b3a049c04f0016) (q (ReplayFast.packedGroup 4 0x2bc402a8060801f1b5c0078005166d003e00b8013085e003c2ae800517020dec1e540178022004c2308441008a0074000401581a20002009c00517060f84000400587ca0002001c009002a2c840018ce9000a0e946774005800633a468480171a1a176c009853b003210e4231845d1a0a340c2cd800509e20002002c47301b2125c0028f970db900660088391002e343400080191a0a11242788045082600d401280268033007c0098f950319005e001801b19d1000e00a8b210026000c6868017087a3a646814017802e333c0018d0d003e30ec0098d0902b2193c1468019197d005e0018d0d070e00545908013002e16dc0354003803e30ec0188015164211340108c810006070c684853d01410086226801f1876005459082db199e056476b401f802a2c8425f8c81002a2c846d98b8719d200ac7d88ccf007a36cc6748013087a113468180751a19006e36b8012803301247964015970e005468283e30001005614a801100261b5c6868d090bb6118c00083cb01460034681843f008a00cc207862f0081004e14a8db3002a2fcc61d801905620aac0678d0d19b6179400940198036006461d804f1a122fcc5908023031619c432580a300bd006e00c8028802b0a5400c8bf31642333c0848d0903d2178400080151c1630ec0fc801b04b2) (ReplayFast.packedGroup 1 0x12002c14a80030022157400980150a2a003c0028b89057600041e5801d001a2e0421f8007008a2dec23183a5166e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21834 : (runProg 6 (evenMask 217) (s21834,get4 s21834 0) p21834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h70 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s21834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4902,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1064,Z5747,Z1064,Z1064⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z7117,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,(R Z3203 u64 64)⟩,⟨⟨Z300,(R Z5052 u76 76),Z300,Z300⟩,⟨Z1274,(R Z6067 u70 70),Z1274,Z1274⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7318 u88 88),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3553⟩,⟨⟨(R u79 Z555 79),Z5254,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,(R Z6750 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2525 113),(R (R Z7551 u88 88) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3794⟩,⟨⟨(R u79 Z787 79),Z5504,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6953 u70 70) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7852 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4933 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1086 22),Z5828,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2107,(R Z7188 u88 88),Z2107,Z2107⟩,(R u63 Z3244 63)⟩,⟨⟨Z360,(R Z5108 u90 90),Z360,Z360⟩,⟨Z1300,(R Z6223 u116 116),Z1300,Z1300⟩,⟨Z2316,(R (R Z7408 u88 88) u116 116),Z2316,Z2316⟩,Z3614⟩,⟨⟨(R u79 Z648 79),Z5291,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6804 u88 88),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u49 Z2549 49),(R Z7645 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3858⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5562 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u100 Z1800 100),(R Z6982 u70 70),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2946 113),Z4806⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4980 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5847,Z1167,Z1167⟩,⟨(R u44 Z2140 44),Z7223,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3324⟩,⟨⟨(R u1 Z426 1),Z5168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z6555,Z1369,Z1369⟩,⟨(R u38 Z2362 38),(R Z7500 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3672⟩,⟨⟨Z710,Z5308,Z710,Z710⟩,⟨(R u22 Z1514 22),(R Z6902 u70 70),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2636 113),Z7695,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4237⟩,⟨⟨Z969,Z5603,Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z7014 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2997,Z4838⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5032 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u22 Z1193 22),Z5869,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2179,(R Z7250 u104 104),Z2179,Z2179⟩,Z3420⟩,⟨⟨Z481,Z5220,Z481,Z481⟩,⟨Z1402,Z6695,Z1402,Z1402⟩,⟨(R Z2395 u102 102),(R Z7523 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3727⟩,⟨⟨(R u79 Z744 79),Z5461,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6929 u70 70) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 (R u22 Z2763 22) 38),Z7755,(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩,(R Z4736 u76 76)⟩,⟨⟨Z986,Z5725,Z986,Z986⟩,⟨(R u38 Z1938 38),Z7070,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u44 Z3091 44),Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4910 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),Z5752,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2038,Z7136,Z2038,Z2038⟩,(R u128 Z3217 128)⟩,⟨⟨(R u15 Z309 15),Z5062,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R (R Z6091 u70 70) u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2248 44),Z7341,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3574⟩,⟨⟨Z579,Z5261,Z579,Z579⟩,⟨(R Z1445 u76 76),Z6762,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2530 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3823⟩,⟨⟨(R Z810 u76 76),(R Z5518 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1736 u36 36),(R (R Z6958 u70 70) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2871,Z4773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4955 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1090 22),Z5832,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2113,Z7200,Z2113,Z2113⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z372,(R Z5114 u90 90),Z372,Z372⟩,⟨Z1304,(R (R Z6373 u88 88) u104 104),Z1304,Z1304⟩,⟨Z2339,Z7423,Z2339,Z2339⟩,Z3618⟩,⟨⟨(R u79 Z660 79),Z5296,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1502 22),Z6837,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2573 113),Z7650,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3868⟩,⟨⟨Z917,(R Z5569 u90 90),Z917,Z917⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6986 u70 70),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,Z2965,Z4811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4991 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5851,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2148 44),(R Z7231 u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),Z5177,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u95 95),Z6579,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2366 38),(R (R Z7505 u88 88) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3683⟩,⟨⟨(R Z721 u70 70),Z5312,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u22 Z1518 22),(R Z6907 u70 70),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2665,(R Z7716 u104 104),Z2665,Z2665⟩,(R Z4415 u90 90)⟩,⟨⟨Z973,Z5634,Z973,Z973⟩,⟨(R u38 Z1926 38),(R (R Z7020 u70 70) u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z3012,Z4852⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5036 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 Z1197 22),Z5959,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2183 u108 108),(R (R Z7275 u104 104) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3458⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5228 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1406,Z6711,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7529 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3735⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5483,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1617,(R Z6935 u70 70),Z1617,Z1617⟩,⟨(R u38 (R u22 Z2773 22) 38),(R Z7766 u116 116),(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,(R Z4740 u76 76)⟩,⟨⟨Z990,Z5729,Z990,Z990⟩,⟨(R u38 Z1942 38),(R Z7083 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3125 63),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4923 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1078 22),Z5820,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u38 Z2045 38),Z7169,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3221⟩,⟨⟨(R u79 Z335 79),Z5069,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,Z6147,Z1292,Z1292⟩,⟨(R u44 Z2255 44),(R Z7381 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3585⟩,⟨⟨(R u44 Z585 44),Z5265,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1470,Z6777,Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z7584,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z6971 u70 70),Z1765,Z1765⟩,(R Z2881 u64 64),Z4781⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4964 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1094 22),Z5836,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2122,(R Z7205 u88 88),Z2122,Z2122⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5141,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1308,(R (R Z6391 u88 88) u116 116),Z1308,Z1308⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7441 u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3637⟩,⟨⟨Z692,Z5300,Z692,Z692⟩,⟨Z1506,(R Z6881 u116 116),Z1506,Z1506⟩,⟨(R u113 Z2577 113),(R (R Z7670 u104 104) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3876⟩,⟨⟨Z948,(R Z5575 u90 90),Z948,Z948⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6991 u70 70),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,Z2981,(R Z4819 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5006 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1185 22),Z5856,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u44 Z2152 44),Z7238,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3393⟩,⟨⟨(R u65 Z450 65),Z5186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6599,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2377,(R Z7511 u88 88),Z2377,Z2377⟩,Z3691⟩,⟨⟨(R u15 Z727 15),(R Z5429 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1530,(R (R Z6914 u70 70) u116 116),Z1530,Z1530⟩,⟨(R Z2672 u36 36),(R Z7731 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z4626⟩,⟨⟨Z977,Z5659,Z977,Z977⟩,⟨(R u38 Z1930 38),(R Z7036 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R Z3016 u90 90),Z4857⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5042 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z6023,Z1201,Z1201⟩,⟨Z2189,(R Z7290 u116 116),Z2189,Z2189⟩,Z3495⟩,⟨⟨(R Z510 u90 90),(R Z5233 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1410,(R (R Z6717 u70 70) u88 88),Z1410,Z1410⟩,⟨(R u44 Z2465 44),(R (R Z7539 u88 88) u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3759⟩,⟨⟨(R u15 Z762 15),Z5488,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1631 u64 64),(R Z6944 u70 70),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2801 u86 86),Z7813,(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4749 u76 76)⟩,⟨⟨Z1010,Z5735,Z1010,Z1010⟩,⟨(R u38 Z1949 38),(R (R Z7092 u88 88) u116 116),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u63 Z3140 63),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4929 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1082 22),Z5824,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2083,Z7178,Z2083,Z2083⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z344 79),Z5091,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1296,Z6167,Z1296,Z1296⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z7400 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3593⟩,⟨⟨(R u15 Z634 15),Z5287,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,(R Z6796 u88 88),Z1481,Z1481⟩,⟨(R u49 Z2544 49),(R Z7640 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3847⟩,⟨⟨Z864,(R Z5539 u90 90),Z864,Z864⟩,⟨(R u100 Z1796 100),(R Z6978 u70 70),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119),Z4800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4973 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1100 22),Z5840,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2136,(R (R Z7212 u88 88) u116 116),Z2136,Z2136⟩,(R u128 Z3316 128)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5147,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,Z6495,Z1343,Z1343⟩,⟨Z2352,(R Z7489 u88 88),Z2352,Z2352⟩,Z3644⟩,⟨⟨Z697,Z5304,Z697,Z697⟩,⟨Z1510,(R Z6889 u70 70),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z7683,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3881⟩,⟨⟨Z960,(R Z5582 u90 90),Z960,Z960⟩,⟨Z1912,(R (R Z6998 u70 70) u116 116),Z1912,Z1912⟩,Z2989,(R Z4825 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z5010 u76 76),Z158,Z158⟩,⟨Z1189,Z5860,Z1189,Z1189⟩,⟨Z2169,Z7244,Z2169,Z2169⟩,Z3412⟩,⟨⟨Z472,Z5211,Z472,Z472⟩,⟨Z1398,(R Z6663 u116 116),Z1398,Z1398⟩,⟨Z2384,(R (R Z7519 u88 88) u116 116),Z2384,Z2384⟩,Z3704⟩,⟨⟨(R u15 Z734 15),Z5456,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6918 u70 70) u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2745 113),Z7746,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4678⟩,⟨⟨Z982,Z5683,Z982,Z982⟩,⟨(R u38 Z1934 38),Z7042,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3071,Z4878⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z5047 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1247,(R Z6043 u70 70),Z1247,Z1247⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z7308 u88 88),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3506⟩,⟨⟨(R u15 Z524 15),Z5243,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1414,(R (R Z6728 u70 70) u116 116),Z1414,Z1414⟩,⟨(R u49 Z2509 49),(R (R Z7546 u88 88) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3764⟩,⟨⟨(R u15 Z766 15),Z5493,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6949 u70 70) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7830 u104 104) u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z4761⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z5739,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2016,Z7106,Z2016,Z2016⟩,(R Z3198 u64 64),Z4898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4903,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1065,Z5748,Z1065,Z1065⟩,⟨(R u38 Z2032 38),Z7126,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u128 Z3214 128)⟩,⟨⟨(R u15 Z302 15),(R Z5053 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1282 u90 90),(R Z6071 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2243 44),(R Z7319 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3563⟩,⟨⟨(R u79 Z556 79),Z5255,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1438,Z6752,Z1438,Z1438⟩,⟨(R u113 Z2526 113),(R Z7555 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3797⟩,⟨⟨(R u79 Z788 79),Z5506,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6955 u70 70) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2826 63),Z4769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4934 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1087 22),Z5829,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2108,Z7190,Z2108,Z2108⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨Z365,(R Z5111 u90 90),Z365,Z365⟩,⟨Z1301,Z6227,Z1301,Z1301⟩,⟨Z2318,(R Z7409 u88 88),Z2318,Z2318⟩,Z3615⟩,⟨⟨(R u79 Z656 79),Z5292,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6822 u104 104),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u49 Z2550 49),Z7646,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3861⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5564 u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1817,(R Z6983 u70 70),Z1817,Z1817⟩,(R u113 Z2947 113),Z4807⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4986 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5848,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2144,Z7226,Z2144,Z2144⟩,Z3326⟩,⟨⟨(R u65 Z434 65),Z5170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z6559 u116 116),Z1370,Z1370⟩,⟨(R u38 Z2363 38),(R Z7501 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3677⟩,⟨⟨Z716,Z5309,Z716,Z716⟩,⟨(R u22 Z1515 22),(R (R Z6903 u70 70) u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2654,Z7696,Z2654,Z2654⟩,Z4239⟩,⟨⟨Z970,Z5605,Z970,Z970⟩,⟨(R Z1920 u102 102),(R (R Z7016 u70 70) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3002,Z4846⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5033 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u22 Z1194 22),Z5870,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2180,(R Z7254 u116 116),Z2180,Z2180⟩,Z3434⟩,⟨⟨Z483,(R Z5222 u90 90),Z483,Z483⟩,⟨Z1403,Z6699,Z1403,Z1403⟩,⟨(R Z2398 u102 102),(R (R Z7524 u88 88) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3729⟩,⟨⟨(R u79 Z747 79),Z5462,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6930 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2767 38),Z7758,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z987,Z5726,Z987,Z987⟩,⟨(R u38 Z1939 38),Z7071,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R Z3093 u64 64),Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4918 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),Z5817,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2039,(R (R Z7155 u104 104) u116 116),Z2039,Z2039⟩,(R u128 Z3218 128)⟩,⟨⟨(R u15 Z320 15),Z5066,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,(R Z6095 u70 70),Z1289,Z1289⟩,⟨(R u44 Z2249 44),Z7351,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3575⟩,⟨⟨(R u44 Z580 44),Z5262,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6765 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1752 100),(R Z6959 u70 70),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2872,Z4776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4959 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1091 22),Z5833,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2115,(R Z7202 u88 88),Z2115,Z2115⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z377,Z5127,Z377,Z377⟩,⟨Z1305,(R (R Z6375 u88 88) u104 104),Z1305,Z1305⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7427 u104 104),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3619⟩,⟨⟨Z688,Z5297,Z688,Z688⟩,⟨Z1503,(R Z6845 u116 116),Z1503,Z1503⟩,⟨(R u113 Z2574 113),Z7651,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3873⟩,⟨⟨Z939,(R Z5570 u90 90),Z939,Z939⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6988 u70 70),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z2972,Z4812⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5001 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1181 u95 95) u119 119),Z5853,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u44 Z2149 44),(R Z7235 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3357⟩,⟨⟨(R u65 Z446 65),Z5178,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1389 u95 95) u123 123),Z6587,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2367,(R Z7508 u88 88),Z2367,Z2367⟩,Z3684⟩,⟨⟨(R Z722 u70 70),(R Z5420 u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1519,(R Z6908 u70 70),Z1519,Z1519⟩,⟨(R Z2668 u36 36),(R Z7717 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,(R Z4416 u90 90)⟩,⟨⟨Z974,Z5639,Z974,Z974⟩,⟨(R u38 Z1927 38),(R Z7025 u70 70),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3013 u90 90),Z4853⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5038 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1198 22),Z6007,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2184 u108 108),(R Z7276 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3488⟩,⟨⟨(R Z507 u76 76),(R Z5229 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,(R Z6714 u70 70),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7530 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3739⟩,⟨⟨Z758,Z5485,Z758,Z758⟩,⟨(R Z1628 u64 64),(R Z6936 u70 70),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2781,(R Z7767 u116 116),Z2781,Z2781⟩,(R Z4745 u76 76)⟩,⟨⟨Z998,Z5730,Z998,Z998⟩,⟨(R u38 Z1943 38),(R Z7084 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3126 63),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4924 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1079 22),Z5821,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u38 Z2046 38),(R Z7170 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3222⟩,⟨⟨(R u79 Z340 79),Z5070,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1293,Z6155,Z1293,Z1293⟩,⟨(R u44 Z2258 44),(R Z7382 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3586⟩,⟨⟨Z586,Z5266,Z586,Z586⟩,⟨Z1471,Z6781,Z1471,Z1471⟩,⟨Z2541,Z7587,Z2541,Z2541⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z6972 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2883 u64 64),Z4782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4966 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1095 22),Z5837,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2133,(R Z7206 u88 88),Z2133,Z2133⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5144,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1310,(R Z6395 u88 88),Z1310,Z1310⟩,⟨Z2348,Z7442,Z2348,Z2348⟩,Z3639⟩,⟨⟨Z694,Z5301,Z694,Z694⟩,⟨Z1507,(R Z6884 u70 70),Z1507,Z1507⟩,⟨(R Z2593 u116 116),(R Z7671 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3878⟩,⟨⟨Z949,(R Z5577 u90 90),Z949,Z949⟩,⟨Z1871,(R Z6993 u70 70),Z1871,Z1871⟩,Z2983,(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5007 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1186 22),Z5857,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2156,Z7239,Z2156,Z2156⟩,Z3395⟩,⟨⟨(R u65 Z452 65),Z5189,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z6619 u116 116),Z1394,Z1394⟩,⟨Z2378,(R Z7512 u88 88),Z2378,Z2378⟩,Z3697⟩,⟨⟨(R u15 Z730 15),Z5440,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1536,(R Z6915 u70 70),Z1536,Z1536⟩,⟨(R Z2673 u36 36),Z7732,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z4634⟩,⟨⟨Z979,Z5660,Z979,Z979⟩,⟨(R u38 Z1931 38),(R Z7039 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3017 u90 90),Z4858⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5043 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1202,Z6027,Z1202,Z1202⟩,⟨(R u44 Z2191 44),(R Z7291 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3496⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5234 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1411,(R Z6719 u70 70),Z1411,Z1411⟩,⟨(R Z2478 u64 64),(R Z7542 u88 88),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3761⟩,⟨⟨(R u15 Z763 15),Z5490,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1644,(R (R Z6946 u70 70) u88 88),Z1644,Z1644⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7821 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z4751⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5736,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1978,(R Z7093 u88 88),Z1978,Z1978⟩,Z3177,Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4930 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1083 22),Z5825,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2084,(R Z7181 u104 104),Z2084,Z2084⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z346 79),Z5099,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,Z6195,Z1297,Z1297⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7403 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),Z5288,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R (R Z6799 u88 88) u104 104),Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z7641,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3848⟩,⟨⟨(R u22 Z875 22),(R Z5540 u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u100 Z1797 100),(R (R Z6979 u70 70) u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u49 Z2920 49),Z4801⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4975 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),Z5841,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u44 Z2137 44),(R Z7213 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3317⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z5165,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1363,Z6519,Z1363,Z1363⟩,⟨(R u38 Z2356 38),(R Z7490 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3647⟩,⟨⟨Z703,Z5305,Z703,Z703⟩,⟨(R u22 Z1511 22),(R Z6890 u70 70),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2597 49),(R Z7685 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3886⟩,⟨⟨Z961,(R Z5584 u90 90),Z961,Z961⟩,⟨Z1913,(R Z6999 u70 70),Z1913,Z1913⟩,Z2990,Z4827⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5011 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1190,Z5861,Z1190,Z1190⟩,⟨Z2170,(R Z7245 u116 116),Z2170,Z2170⟩,Z3413⟩,⟨⟨Z475,Z5214,Z475,Z475⟩,⟨Z1399,Z6667,Z1399,Z1399⟩,⟨Z2387,(R Z7520 u88 88),Z2387,Z2387⟩,Z3719⟩,⟨⟨(R u15 Z737 15),Z5457,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1549 u90 90),(R Z6920 u70 70),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2750 u119 119) u125 125),(R Z7750 u104 104),(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,Z4680⟩,⟨⟨Z983,Z5689,Z983,Z983⟩,⟨(R u38 Z1935 38),Z7051,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u44 Z3085 44),Z4879⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5049 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1259,(R Z6051 u70 70),Z1259,Z1259⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7310 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3528⟩,⟨⟨(R u15 Z531 15),Z5244,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1418,(R Z6729 u70 70),Z1418,Z1418⟩,⟨(R u49 Z2511 49),(R (R Z7548 u88 88) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3765⟩,⟨⟨(R u15 Z767 15),Z5496,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6950 u70 70) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),(R (R Z7831 u104 104) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z4762⟩,⟨⟨Z1023,Z5740,Z1023,Z1023⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z7107,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R Z3199 u64 64),Z4899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4904 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),Z5749,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2033 38),Z7127,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u128 Z3215 128)⟩,⟨⟨(R u15 Z305 15),(R Z5054 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),(R Z6079 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2245 44),(R Z7336 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3566⟩,⟨⟨(R u79 Z557 79),Z5256,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6757 u104 104),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),(R Z7562 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3799⟩,⟨⟨(R u79 Z792 79),Z5507,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2859,(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4935 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1088 22),Z5830,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2110,Z7191,Z2110,Z2110⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z366,(R Z5112 u90 90),Z366,Z366⟩,⟨Z1302,(R Z6283 u116 116),Z1302,Z1302⟩,⟨Z2319,(R Z7410 u88 88),Z2319,Z2319⟩,Z3616⟩,⟨⟨(R u79 Z657 79),Z5294,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R Z6826 u116 116),Z1500,Z1500⟩,⟨(R u49 Z2551 49),Z7648,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3864⟩,⟨⟨(R Z914 u90 90),(R Z5565 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1848 100),(R Z6984 u70 70),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2958 113),Z4809⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4988 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5849,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2146,Z7227,Z2146,Z2146⟩,Z3328⟩,⟨⟨(R u65 Z437 65),Z5174,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z6563,Z1375,Z1375⟩,⟨Z2364,(R Z7502 u88 88),Z2364,Z2364⟩,Z3680⟩,⟨⟨(R Z718 u70 70),Z5310,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1516,(R Z6905 u70 70),Z1516,Z1516⟩,⟨Z2656,Z7710,Z2656,Z2656⟩,(R Z4413 u90 90)⟩,⟨⟨Z971,Z5606,Z971,Z971⟩,⟨(R Z1922 u102 102),(R (R Z7018 u70 70) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3003,Z4848⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5034 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1195 22),Z5872,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2181,Z7255,Z2181,Z2181⟩,Z3452⟩,⟨⟨Z492,(R Z5224 u90 90),Z492,Z492⟩,⟨Z1404,(R Z6703 u116 116),Z1404,Z1404⟩,⟨(R Z2400 u102 102),(R Z7527 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3732⟩,⟨⟨(R u79 Z748 79),Z5463,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6932 u70 70) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u22 Z2768 22),Z7764,(R u22 Z2768 22),(R u22 Z2768 22)⟩,(R Z4738 u76 76)⟩,⟨⟨Z988,Z5727,Z988,Z988⟩,⟨(R u38 Z1940 38),(R Z7075 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u128 Z3110 128),Z4885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4919 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z5818,Z1075,Z1075⟩,⟨Z2040,(R Z7156 u104 104),Z2040,Z2040⟩,(R u128 Z3219 128)⟩,⟨⟨(R u79 Z328 79),Z5067,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1290,(R Z6099 u70 70),Z1290,Z1290⟩,⟨(R u44 Z2252 44),(R Z7359 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3579⟩,⟨⟨(R u44 Z581 44),Z5263,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,Z6769,Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z7566 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5521 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1753 100),(R Z6960 u70 70),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2875,Z4778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4962 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1092 22),Z5834,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2116,(R Z7203 u88 88),Z2116,Z2116⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z378,Z5134,Z378,Z378⟩,⟨Z1306,(R Z6379 u88 88),Z1306,Z1306⟩,⟨(R (R Z2344 u111 111) u125 125),Z7433,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3620⟩,⟨⟨Z689,Z5298,Z689,Z689⟩,⟨Z1504,(R Z6865 u104 104),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z7660 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3874⟩,⟨⟨Z940,(R Z5573 u90 90),Z940,Z940⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z6989 u70 70) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2977,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5004 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1183 22),Z5854,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u44 Z2150 44),Z7236,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3359⟩,⟨⟨(R u65 Z447 65),Z5179,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z6591 u116 116),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u38 Z2368 38),(R (R Z7509 u88 88) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3686⟩,⟨⟨(R Z723 u70 70),(R Z5424 u90 90),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u22 Z1520 22),(R Z6909 u70 70),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2670 u36 36),Z7729,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z4522⟩,⟨⟨Z975,Z5640,Z975,Z975⟩,⟨(R u38 Z1928 38),(R Z7032 u70 70),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3014 u90 90),Z4855⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5039 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z6015,Z1199,Z1199⟩,⟨(R Z2186 u108 108),(R Z7277 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3489⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5231 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1408,(R Z6715 u70 70),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7532 u88 88) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3741⟩,⟨⟨(R u15 Z760 15),Z5486,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1629 u64 64),(R (R Z6939 u70 70) u104 104),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2790,(R Z7799 u104 104),Z2790,Z2790⟩,(R Z4747 u76 76)⟩,⟨⟨Z999,Z5731,Z999,Z999⟩,⟨(R u38 Z1944 38),(R Z7085 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3127 63),Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4925 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1080 22),Z5822,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2050,(R Z7174 u88 88),Z2050,Z2050⟩,Z3223⟩,⟨⟨(R u79 Z341 79),Z5071,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1294,(R Z6159 u116 116),Z1294,Z1294⟩,⟨(R u44 Z2261 44),(R Z7395 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3589⟩,⟨⟨(R u15 Z621 15),Z5267,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z6782,Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z7629,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5535 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z6974 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2884 u64 64),Z4783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4968 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),Z5838,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2134,(R Z7207 u88 88),Z2134,Z2134⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z5145,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1311,Z6435,Z1311,Z1311⟩,⟨(R u38 Z2350 38),Z7451,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3641⟩,⟨⟨Z695,Z5302,Z695,Z695⟩,⟨(R u22 Z1508 22),(R Z6886 u70 70),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2594,(R Z7672 u104 104),Z2594,Z2594⟩,Z3879⟩,⟨⟨Z950,(R Z5579 u90 90),Z950,Z950⟩,⟨(R u38 Z1873 38),(R (R Z6994 u70 70) u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2984,(R Z4823 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5008 u76 76),Z141,Z141⟩,⟨Z1187,Z5858,Z1187,Z1187⟩,⟨Z2167,Z7240,Z2167,Z2167⟩,Z3397⟩,⟨⟨Z459,Z5190,Z459,Z459⟩,⟨Z1395,Z6627,Z1395,Z1395⟩,⟨Z2380,(R (R Z7515 u88 88) u104 104),Z2380,Z2380⟩,Z3699⟩,⟨⟨(R u15 Z731 15),Z5441,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,(R Z6916 u70 70),Z1542,Z1542⟩,⟨(R u113 Z2732 113),(R Z7741 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4636⟩,⟨⟨Z980,Z5661,Z980,Z980⟩,⟨(R u38 Z1932 38),Z7040,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3025 63),Z4876⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5044 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z6031 u70 70),Z1235,Z1235⟩,⟨Z2215,Z7292,Z2215,Z2215⟩,Z3498⟩,⟨⟨Z512,Z5236,Z512,Z512⟩,⟨Z1412,(R Z6720 u70 70),Z1412,Z1412⟩,⟨(R u128 Z2496 128),(R (R Z7543 u88 88) u116 116),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3762⟩,⟨⟨(R u15 Z764 15),Z5491,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u128 Z1645 128),(R (R Z6947 u70 70) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7828 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z4753⟩,⟨⟨(R (R Z1019 u88 88) u116 116),Z5737,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2001,(R Z7094 u88 88),Z2001,Z2001⟩,Z3183,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4931 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1084 22),Z5826,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2104,(R Z7185 u116 116),Z2104,Z2104⟩,(R u63 Z3239 63)⟩,⟨⟨Z353,(R Z5103 u90 90),Z353,Z353⟩,⟨Z1298,Z6211,Z1298,Z1298⟩,⟨Z2295,(R (R Z7404 u88 88) u104 104),Z2295,Z2295⟩,Z3596⟩,⟨⟨(R u79 Z646 79),Z5289,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6802 u88 88),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u49 Z2546 49),Z7642,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3849⟩,⟨⟨Z888,(R Z5541 u90 90),Z888,Z888⟩,⟨(R u100 Z1798 100),(R Z6980 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u49 Z2921 49),Z4802⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4976 u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,Z5842,Z1130,Z1130⟩,⟨(R u44 Z2138 44),(R Z7214 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3318⟩,⟨⟨(R u1 Z414 1),Z5166,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z6539,Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R (R Z7494 u88 88) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3649⟩,⟨⟨Z704,Z5306,Z704,Z704⟩,⟨Z1512,(R Z6899 u70 70),Z1512,Z1512⟩,⟨(R u49 Z2598 49),Z7687,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R Z4090 u76 76)⟩,⟨⟨Z966,(R Z5585 u90 90),Z966,Z966⟩,⟨Z1917,(R (R Z7009 u70 70) u104 104),Z1917,Z1917⟩,Z2992,Z4835⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5030 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1191,Z5862,Z1191,Z1191⟩,⟨Z2171,Z7246,Z2171,Z2171⟩,Z3417⟩,⟨⟨Z478,Z5218,Z478,Z478⟩,⟨Z1400,Z6671,Z1400,Z1400⟩,⟨Z2390,(R Z7521 u88 88),Z2390,Z2390⟩,Z3725⟩,⟨⟨(R u79 Z742 79),Z5458,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6921 u70 70),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2753,(R (R Z7751 u104 104) u116 116),Z2753,Z2753⟩,Z4682⟩,⟨⟨Z984,Z5694,Z984,Z984⟩,⟨(R u38 Z1936 38),Z7052,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3086,Z4880⟩⟩,⟨⟨⟨(R u38 (R u22 Z263 22) 38),(R Z5050 u76 76),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1260,(R Z6059 u70 70),Z1260,Z1260⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z7313 u88 88) u104 104),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3531⟩,⟨⟨(R u79 Z550 79),Z5245,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,(R Z6741 u104 104),Z1425,Z1425⟩,⟨(R u49 Z2515 49),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3767⟩,⟨⟨(R u15 Z768 15),Z5497,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6951 u70 70) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),(R Z7832 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z4764⟩,⟨⟨(R u22 Z1025 22),Z5741,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7111 u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R Z3200 u64 64),Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4907 u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1071 u86 86),Z5750,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2034 38),Z7133,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u128 Z3216 128)⟩,⟨⟨(R u15 Z308 15),(R Z5056 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z6087 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2246 44),(R Z7340 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3572⟩,⟨⟨(R Z562 u76 76),Z5260,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6761 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),(R Z7563 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3800⟩,⟨⟨(R u79 Z793 79),(R Z5510 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1712,(R (R Z6957 u70 70) u88 88),Z1712,Z1712⟩,Z2860,Z4771⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4936 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1089 22),Z5831,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2112,(R Z7195 u104 104),Z2112,Z2112⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z369,(R Z5113 u90 90),Z369,Z369⟩,⟨Z1303,(R Z6363 u88 88),Z1303,Z1303⟩,⟨Z2326,Z7412,Z2326,Z2326⟩,Z3617⟩,⟨⟨(R u79 Z659 79),Z5295,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1501,Z6827,Z1501,Z1501⟩,⟨(R u113 Z2572 113),(R Z7649 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3866⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5568 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R Z6985 u70 70) u104 104),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,(R (R Z2961 u123 123) u125 125),Z4810⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4989 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5850,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2147 44),Z7228,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),Z5175,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z6567,Z1381,Z1381⟩,⟨(R u38 Z2365 38),(R Z7504 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3682⟩,⟨⟨(R Z719 u70 70),Z5311,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u22 Z1517 22),(R Z6906 u70 70),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2660,(R (R Z7715 u104 104) u116 116),Z2660,Z2660⟩,(R Z4414 u90 90)⟩,⟨⟨Z972,Z5628,Z972,Z972⟩,⟨(R u38 Z1925 38),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3005,Z4851⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5035 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1196 22),(R Z5955 u70 70),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2182,Z7256,Z2182,Z2182⟩,Z3456⟩,⟨⟨Z503,(R Z5227 u90 90),Z503,Z503⟩,⟨Z1405,(R Z6707 u116 116),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7528 u88 88) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3733⟩,⟨⟨(R u79 Z751 79),Z5481,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6934 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z7765,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,(R Z4739 u76 76)⟩,⟨⟨Z989,Z5728,Z989,Z989⟩,⟨(R u38 Z1941 38),(R Z7082 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4922 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1077 22),Z5819,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u38 Z2044 38),(R Z7157 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3220⟩,⟨⟨(R u79 Z334 79),Z5068,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,Z6139,Z1291,Z1291⟩,⟨(R u44 Z2254 44),(R (R Z7380 u104 104) u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3581⟩,⟨⟨(R u44 Z584 44),Z5264,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1469,(R Z6776 u116 116),Z1469,Z1469⟩,⟨(R u113 Z2536 113),Z7576,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5528 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u102 102),(R Z6969 u70 70),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2878,Z4780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4963 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1093 22),Z5835,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2121,(R Z7204 u88 88),Z2121,Z2121⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z379,Z5137,Z379,Z379⟩,⟨Z1307,(R Z6387 u88 88),Z1307,Z1307⟩,⟨(R (R Z2345 u111 111) u125 125),Z7434,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3633⟩,⟨⟨Z690,Z5299,Z690,Z690⟩,⟨(R u22 Z1505 22),(R (R Z6866 u104 104) u116 116),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2576 113),Z7665,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3875⟩,⟨⟨Z941,(R Z5574 u90 90),Z941,Z941⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6990 u70 70),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,Z2978,(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5005 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1184 22),Z5855,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u44 Z2151 44),Z7237,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3392⟩,⟨⟨(R u65 Z449 65),Z5183,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1392 u95 95) u123 123),Z6595,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2375,(R Z7510 u88 88),Z2375,Z2375⟩,Z3688⟩,⟨⟨(R u15 Z726 15),(R Z5428 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1529,(R (R Z6910 u70 70) u104 104),Z1529,Z1529⟩,⟨(R Z2671 u36 36),(R Z7730 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z4622⟩,⟨⟨Z976,Z5650,Z976,Z976⟩,⟨(R u38 Z1929 38),(R (R Z7034 u70 70) u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z3015 u90 90),Z4856⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5040 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R Z6019 u116 116),Z1200,Z1200⟩,⟨(R Z2188 u108 108),Z7289,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3493⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5232 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,(R Z6716 u70 70),Z1409,Z1409⟩,⟨Z2454,(R Z7537 u88 88),Z2454,Z2454⟩,Z3756⟩,⟨⟨(R u15 Z761 15),Z5487,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1630 u64 64),(R (R Z6943 u70 70) u116 116),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2800 u102 102),(R Z7801 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R Z4748 u76 76)⟩,⟨⟨Z1004,Z5734,Z1004,Z1004⟩,⟨(R u38 Z1948 38),(R (R Z7088 u88 88) u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u63 Z3128 63),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4926 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1081 22),Z5823,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2055 u36 36),Z7176,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z3228 u125 125)⟩,⟨⟨(R u79 Z343 79),Z5072,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1295,Z6163,Z1295,Z1295⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7399 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3591⟩,⟨⟨(R u15 Z622 15),Z5285,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R Z6794 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2543 49),(R Z7636 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5538 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z6975 u70 70) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2885 u64 64),(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4972 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1098 22),Z5839,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2135,(R (R Z7208 u88 88) u104 104),Z2135,Z2135⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z5146,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1341,(R Z6483 u116 116),Z1341,Z1341⟩,⟨Z2351,(R Z7473 u104 104),Z2351,Z2351⟩,Z3642⟩,⟨⟨Z696,Z5303,Z696,Z696⟩,⟨(R u22 Z1509 22),(R (R Z6887 u70 70) u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2595 49),Z7677,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3880⟩,⟨⟨Z952,(R Z5581 u90 90),Z952,Z952⟩,⟨Z1911,(R Z6997 u70 70),Z1911,Z1911⟩,Z2986,(R Z4824 u90 90)⟩⟩,⟨⟨⟨Z146,(R Z5009 u76 76),Z146,Z146⟩,⟨Z1188,Z5859,Z1188,Z1188⟩,⟨Z2168,(R Z7241 u104 104),Z2168,Z2168⟩,Z3399⟩,⟨⟨Z471,Z5191,Z471,Z471⟩,⟨Z1397,Z6659,Z1397,Z1397⟩,⟨Z2381,(R Z7518 u88 88),Z2381,Z2381⟩,Z3703⟩,⟨⟨(R u15 Z732 15),Z5451,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6917 u70 70),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2733 113),Z7744,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4646⟩,⟨⟨Z981,Z5662,Z981,Z981⟩,⟨(R u38 Z1933 38),Z7041,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3037 63),Z4877⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5045 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1236,(R Z6035 u70 70),Z1236,Z1236⟩,⟨Z2230,Z7296,Z2230,Z2230⟩,Z3505⟩,⟨⟨(R u15 Z518 15),Z5239,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z6727 u70 70),Z1413,Z1413⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R Z7544 u88 88),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,Z3763⟩,⟨⟨(R u15 Z765 15),Z5492,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z6948 u70 70) u88 88),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7829 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z4757⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5738,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z7096,Z2002,Z2002⟩,Z3194,Z4897⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4932 u76 76),Z35,Z35⟩,⟨(R u22 Z1085 22),Z5827,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2105,Z7186,Z2105,Z2105⟩,(R u63 Z3242 63)⟩,⟨⟨Z359,(R Z5104 u90 90),Z359,Z359⟩,⟨Z1299,Z6219,Z1299,Z1299⟩,⟨Z2300,(R Z7407 u88 88),Z2300,Z2300⟩,Z3613⟩,⟨⟨(R u79 Z647 79),Z5290,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z6803 u88 88) u116 116),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u49 Z2548 49),Z7644,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3854⟩,⟨⟨Z906,(R Z5561 u90 90),Z906,Z906⟩,⟨(R u100 Z1799 100),(R Z6981 u70 70),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u49 Z2932 49),Z4805⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4977 u76 76) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,Z5843,Z1153,Z1153⟩,⟨(R u44 Z2139 44),Z7216,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3320⟩,⟨⟨(R u1 Z415 1),Z5167,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z6547,Z1366,Z1366⟩,⟨(R u38 Z2359 38),(R Z7499 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3651⟩,⟨⟨Z709,Z5307,Z709,Z709⟩,⟨Z1513,(R Z6901 u70 70),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z7693,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z4158⟩,⟨⟨Z967,(R Z5586 u90 90),Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z7012 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2994,Z4836⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5031 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1192,Z5865,Z1192,Z1192⟩,⟨Z2172,Z7247,Z2172,Z2172⟩,Z3418⟩,⟨⟨Z480,Z5219,Z480,Z480⟩,⟨Z1401,(R Z6691 u116 116),Z1401,Z1401⟩,⟨Z2393,(R Z7522 u88 88),Z2393,Z2393⟩,Z3726⟩,⟨⟨(R u79 Z743 79),Z5460,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z6925 u70 70) u104 104),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2755,(R Z7752 u104 104),Z2755,Z2755⟩,(R Z4734 u76 76)⟩,⟨⟨Z985,Z5704,Z985,Z985⟩,⟨(R u38 Z1937 38),(R Z7054 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u44 Z3087 44),Z4881⟩⟩,⟨⟨⟨(R u38 (R u22 Z267 22) 38),(R Z5051 u76 76),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1273,(R Z6063 u70 70),Z1273,Z1273⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z7317 u88 88) u116 116),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3536⟩,⟨⟨(R u79 Z551 79),Z5247,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,Z6748,Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R (R Z7550 u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3793⟩,⟨⟨(R u79 Z786 79),Z5503,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6952 u70 70) u88 88) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),Z7839,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4765⟩,⟨⟨Z1063,Z5744,Z1063,Z1063⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z7116,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,(R Z3201 u64 64),Z4901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21834 ok21834)
