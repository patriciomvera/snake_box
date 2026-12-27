import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715398548333900709904) (lf 57349) (lf 57349)) (node (lf 15839084684) (lf 14966882372) (lf 15839084684) (lf 15839084684)) (node (lf 135804116164759) (lf 1044942872669356092) (lf 135804116164759) (lf 135804116164759)) (lf 16980599027)) (node (node (lf 5033517067) (lf 9150593950447406153752) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 7453367386077380771848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876131) (lf 17249050817)) (node (node (lf 14295408787) (lf 7600923345159537033262) (lf 14295408787) (lf 14295408787)) (node (lf 1728707) (lf 115458653700116) (lf 1728707) (lf 1728707)) (lf 16040943787) (lf 3260741)) (node (node (lf 6509830169) (lf 1117015860944044108) (lf 6509830169) (lf 6509830169)) (node (lf 1843407) (lf 990883183661121574) (lf 1843407) (lf 1843407)) (lf 68727329415253) (lf 13086851107))) (node (node (node (lf 1597579) (lf 9298023783451228373008) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 15570821224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 8707854102468317904964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658288700)) (node (node (lf 79174300680324) (lf 138550679928886) (lf 79174300680324) (lf 79174300680324)) (node (lf 136901614297241) (lf 76969035464716) (lf 136901614297241) (lf 136901614297241)) (lf 7315693605) (lf 3178765)) (node (node (lf 12282159239) (lf 8855446057362144362542) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 120952453464100) (lf 13893165191) (lf 13893165191)) (lf 1135039063399416036) (lf 3539279)) (node (node (lf 1315106069256880132) (lf 666607518017028104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102157552558725185994768402) (lf 97860561813552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645) (lf 12483584058))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 12550856883) (lf 747672307484622856) (lf 12550856883) (lf 12550856883)) (node (lf 139103322218715) (lf 134156257230956) (lf 139103322218715) (lf 139103322218715)) (lf 1056863)) (node (node (lf 26939175837705) (lf 14227767372) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004372998078618) (lf 101164465455116) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638257863) (lf 3227941)) (node (node (lf 720660063086346376) (lf 927847081589702720) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99740291233317385855918146) (lf 1044942872669356068) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 1974385) (lf 3162467)) (node (node (lf 7046750245) (lf 909832138022010900) (lf 7046750245) (lf 7046750245)) (node (lf 1744981) (lf 990899676335603760) (lf 1744981) (lf 1744981)) (lf 16577880279) (lf 16912769148))) (node (node (node (lf 7305658333200028598407) (lf 7084369463003828371480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 7231889363602151653384) (lf 1499191) (lf 1499191)) (lf 1585337444088922204) (lf 1958079)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (node (lf 96718788228421268288241696) (lf 8707854071681992327180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712016103) (lf 3473719)) (node (node (lf 86441664369572614215221262) (lf 9150666030031676768320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710733) (lf 765703200144965670) (lf 59928551710733) (lf 59928551710733)) (lf 1990771) (lf 3375481)) (node (node (lf 7046897673) (lf 516144) (lf 7046897673) (lf 7046897673)) (node (lf 134705007206597) (lf 16375513136) (lf 134705007206597) (lf 134705007206597)) (lf 136905775456441) (lf 1080987068958376032)))) (node (node (node (node (lf 155659) (lf 7895990169053459496976) (lf 155659) (lf 155659)) (node (lf 26941189349415) (lf 1062958370959122502) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553853078) (lf 15570108476) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315739)) (node (node (lf 13624254603) (lf 116559910174766) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 9002893888271801679880) (lf 66524816023607) (lf 66524816023607)) (lf 1892515) (lf 17248952513)) (node (node (lf 954846693886673028) (lf 8855301942174068244526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953940561512599404548) (lf 882796790993436708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9224444023324234301610) (lf 3211591)) (node (node (lf 10805780625) (lf 9298113889528636407886) (lf 10805780625) (lf 10805780625)) (node (lf 1974497) (lf 7748542329347709157414) (lf 1974497) (lf 1974497)) (lf 13724936103172250681428) (lf 878297594512916496))) (node (node (node (lf 1089541) (lf 1080943082922934288) (lf 1089541) (lf 1089541)) (node (lf 3288719377) (lf 15838576735) (lf 3288719377) (lf 3288719377)) (node (lf 1810525) (lf 127556905664586) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 5301739535) (lf 131953878499386) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184537) (lf 945832893064970252) (lf 136902151184537) (lf 136902151184537)) (lf 15906709733) (lf 3490065)) (node (node (lf 1253401) (lf 864791189114060854) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 909824986230177828) (lf 127008023109831) (lf 127008023109831)) (lf 7584211023) (lf 3342675)) (node (node (lf 100617059360903) (lf 945830694914506760) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 882806686598234160) (lf 133605092925651) (lf 133605092925651)) (lf 139104664461525) (lf 13087801408))) (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (node (lf 16308986035) (lf 882780298319003656) (lf 16308986035) (lf 16308986035)) (lf 138553499295962) (lf 2105595)) (node (node (lf 10035244966473436856328) (lf 16107044940) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 173731159187514) (lf 8117450174931155845132) (lf 173731159187514) (lf 173731159187514)) (lf 16577781959) (lf 3424553)) (node (node (lf 828750302635262088) (lf 1080969471202000960) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 99740291233317385788735498) (lf 13556596772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577312605488510992432) (lf 3211625)) (node (node (lf 3825524745) (lf 1062930883168428052) (lf 3825524745) (lf 3825524745)) (node (lf 64327135158341) (lf 13288128560) (lf 64327135158341) (lf 64327135158341)) (lf 16577650871) (lf 107214598144054))) (node (node (node (lf 1677860873) (lf 9150404799263056248856) (lf 1677860873) (lf 1677860873)) (node (lf 93696104730989123407855654) (lf 909801896485978120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1585337444088922144) (lf 8658067569)) (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (node (lf 140750441922744) (lf 747678905225494548) (lf 140750441922744) (lf 140750441922744)) (lf 16712081641) (lf 3309885)) (node (node (lf 1564833) (lf 963883575726948428) (lf 1564833) (lf 1564833)) (node (lf 59929625468941) (lf 91263492030502) (lf 59929625468941) (lf 59929625468941)) (lf 16577896691) (lf 3506553)) (node (node (lf 10994736881380318601250) (lf 120959097602096) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1098999269653364932) (lf 107764085456946) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141303956185273) (lf 6715299469142098378768)))) (node (node (node (node (lf 1204357) (lf 9297942718657935556624) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 1062960569982378058) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 8560199085085080240196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846119099)) (node (node (lf 13624369291) (lf 138550143057966) (lf 13624369291) (lf 13624369291)) (node (lf 4362543129) (lf 127552476479496) (lf 4362543129) (lf 4362543129)) (lf 1990851) (lf 3187075)) (node (node (lf 5838659603) (lf 1008901980485681198) (lf 5838659603) (lf 5838659603)) (node (lf 1026937276495052932) (lf 1044926379994693668) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68727060930637) (lf 3162443)) (node (node (lf 15101075617) (lf 9298276019115222040654) (lf 15101075617) (lf 15101075617)) (node (lf 1728595) (lf 9002920926362240368678) (lf 1728595) (lf 1728595)) (lf 139104933028083) (lf 783709901133471768))) (node (node (node (lf 2483134469) (lf 8855391997673941401616) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688721) (lf 1062970465587028060) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398294605) (lf 120960372670546) (lf 51133398294605) (lf 51133398294605)) (lf 139104664527069)) (node (node (lf 11745239183) (lf 116561118134336) (lf 11745239183) (lf 11745239183)) (node (lf 67624059232299) (lf 8560036924712169029644) (lf 67624059232299) (lf 67624059232299)) (lf 15906676933) (lf 3293461)) (node (node (lf 84122774184073) (lf 9298023804341949300790) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630345) (lf 1044936275599491108) (lf 1630345) (lf 1630345)) (lf 16175194343) (lf 3318163)) (node (node (lf 819750800901554310) (lf 990866691188293640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361377491) (lf 1098979471933243440) (lf 133605361377491) (lf 133605361377491)) (lf 2023543) (lf 13826023502))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (node (lf 16443187379) (lf 1062924286098178056) (lf 16443187379) (lf 16443187379)) (lf 778331) (lf 2105535)) (node (node (lf 10805715085) (lf 117661569302606) (lf 10805715085) (lf 10805715085)) (node (lf 1581247) (lf 8117477196528920117260) (lf 1581247) (lf 1581247)) (lf 1908841) (lf 3309867)) (node (node (lf 14698111123) (lf 8043735284817523802176) (lf 14698111123) (lf 14698111123)) (node (lf 981897982089117834) (lf 14764703780) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507192107241) (lf 3457393)) (node (node (lf 3288637449) (lf 778276) (lf 3288637449) (lf 3288637449)) (node (lf 51132995510293) (lf 1062960569982206000) (lf 51132995510293) (lf 51132995510293)) (lf 13872528070710259515496) (lf 1080971125838446656))) (node (node (node (lf 10268778631) (lf 9150449835259330035736) (lf 10268778631) (lf 10268778631)) (node (lf 101717107957911) (lf 1062924286098276360) (lf 101717107957911) (lf 101717107957911)) (lf 1153045214564941984) (lf 8658034785)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 909808493555744788) (lf 1597507) (lf 1597507)) (lf 7315742795) (lf 3440961)) (node (node (lf 1564827) (lf 963886874261880908) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 990883183661023270) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880275) (lf 3391869)) (node (node (lf 11745452171) (lf 11946156082) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653250196) (lf 8560172056890246201400) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1121531563521933496) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 7896071233846752313360) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 1044950569250971730) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 127556503011396) (lf 121510733439131) (lf 121510733439131)) (lf 68727329366077)) (node (node (lf 42332338626565) (lf 117659958689846) (lf 42332338626565) (lf 42332338626565)) (node (lf 12953526455) (lf 8707908112678497615880) (lf 12953526455) (lf 12953526455)) (lf 7047258181) (lf 3293443)) (node (node (lf 12282175639) (lf 9150512897748741242926) (lf 12282175639) (lf 12282175639)) (node (lf 12027736546106338197510) (lf 4026925092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980484331) (lf 3391821)) (node (node (lf 417827) (lf 9150593986731289870426) (lf 417827) (lf 417827)) (node (lf 50033483997203) (lf 11408900138) (lf 50033483997203) (lf 50033483997203)) (lf 16980549875) (lf 11678277678))) (node (node (node (lf 4630814725) (lf 9150666003643397701648) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 7231790284410349322248) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725987057741) (lf 129757136912476) (lf 68725987057741) (lf 68725987057741)) (lf 1139548161054703836)) (node (node (lf 13892706439) (lf 131954281152576) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 9395634188) (lf 138001260109995) (lf 138001260109995)) (lf 7047274567) (lf 3359007)) (node (node (lf 101715631349909) (lf 9150539923744552026166) (lf 101715631349909) (lf 101715631349909)) (node (lf 15637979273) (lf 127550328635428) (lf 15637979273) (lf 15637979273)) (lf 16040911055) (lf 3473761)) (node (node (lf 8486322024707295297670) (lf 9396019212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043744303020015894674) (lf 127550328635440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130803) (lf 15033983072))) (node (node (node (lf 13355835527) (lf 7895990173451506008088) (lf 13355835527) (lf 13355835527)) (node (lf 16376070322) (lf 91268592222216) (lf 16376070322) (lf 16376070322)) (lf 1827035) (lf 2056383)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 127552744914956) (lf 1581121) (lf 1581121)) (lf 8121098345) (lf 3227955)) (node (node (lf 981886983751221386) (lf 8855401031261475225664) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 59928551710789) (lf 1044956066809085988) (lf 59928551710789) (lf 59928551710789)) (lf 16175177961) (lf 3277173)) (node (node (lf 7046733833) (lf 12819185706) (lf 7046733833) (lf 7046733833)) (node (lf 121510330785941) (lf 1098993765584617520) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259417144) (lf 123158389325900))) (node (node (node (lf 684626317392527492) (lf 1080947480969445400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 135801968418983) (lf 882780298319200264) (lf 135801968418983) (lf 135801968418983)) (lf 1892581) (lf 8657838145)) (node (node (lf 10182981044251920580612) (lf 8264961095818015064110) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 680003) (lf 9932603412) (lf 680003) (lf 680003)) (lf 16846266603) (lf 3547567)) (node (node (lf 8191210140627507527822) (lf 1117009263874179148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197967) (lf 7453286337776762372134) (lf 13893197967) (lf 13893197967)) (lf 16309182643) (lf 3383707)) (node (node (lf 8633913991695749628042) (lf 1564732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 127555697705016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615707) (lf 123154966773776))))) (node (node (node (node (node (lf 90117) (lf 7084333429808762830864) (lf 90117) (lf 90117)) (node (lf 15839084684) (lf 1062957271447494724) (lf 15839084684) (lf 15839084684)) (node (lf 1108007568553951430) (lf 13556596796) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599019)) (node (node (lf 9597722763) (lf 9298167903037351002136) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 7748515291257270468616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925351) (lf 17249018097)) (node (node (lf 10268876933) (lf 7822284274044454305838) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 134150351650836) (lf 1613893) (lf 1613893)) (lf 16846250187) (lf 3293509)) (node (node (lf 4362346513) (lf 1135043453861691468) (lf 4362346513) (lf 4362346513)) (node (lf 1974479) (lf 1044926379994873894) (lf 1974479) (lf 1974479)) (lf 68727597867093) (lf 113262784528419))) (node (node (node (lf 1335443) (lf 954842291477512208) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 15570108511) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 9003074065242245660740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672121417788)) (node (node (lf 1140973579) (lf 12482871354) (lf 1140973579) (lf 1140973579)) (node (lf 12953526425) (lf 801717702841630732) (lf 12953526425) (lf 12953526425)) (lf 7852564549) (lf 3326221)) (node (node (lf 14429642887) (lf 9298167915131978907694) (lf 14429642887) (lf 14429642887)) (node (lf 15503909063) (lf 127550328537124) (lf 15503909063) (lf 15503909063)) (lf 1957999) (lf 3162451)) (node (node (lf 1368103) (lf 105012487553032) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 882803388063301680) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905641205973) (lf 12885426211))) (node (node (node (lf 13221601413) (lf 10201169944) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 74770012209160) (lf 12282388627) (lf 12282388627)) (lf 139103053766869) (lf 1007727)) (node (node (lf 10035244958226898321416) (lf 14362001484) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1126004372998013082) (lf 9395732492) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15638257831) (lf 3260709)) (node (node (lf 828750302635278484) (lf 954868679756578880) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 99739700883462732043010058) (lf 1062957271447273508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129722695729) (lf 3195235)) (node (node (lf 3825606695) (lf 9932890132) (lf 3825606695) (lf 3825606695)) (node (lf 51132995625029) (lf 1044942872669356080) (lf 51132995625029) (lf 51132995625029)) (lf 16577880247) (lf 16913031292))) (node (node (node (lf 1122313) (lf 7822239225953552613400) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 828737101985349640) (lf 65424767508519) (lf 65424767508519)) (lf 1585320401457348640) (lf 9445859000902036996286)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (node (lf 96718788228421268288176160) (lf 81367081975828) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136905372803301) (lf 3506487)) (node (node (lf 1319067) (lf 9298239982621621616704) (lf 1319067) (lf 1319067)) (node (lf 59929625468997) (lf 7453250308979743342630) (lf 59929625468997) (lf 59929625468997)) (lf 7852679251) (lf 3424633)) (node (node (lf 10920940896786848202788) (lf 1564720) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 121510330671253) (lf 1044956066809086000) (lf 121510330671253) (lf 121510330671253)) (lf 141303956283625) (lf 1135030262339436640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264925050528321617936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 13557555274) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 16375513148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707)) (node (node (lf 11476787339) (lf 123156980039726) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 115457848393736) (lf 3825655833) (lf 3825655833)) (lf 1990891) (lf 17248821441)) (node (node (lf 1237015) (lf 9150449847353957941294) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 909818389160312868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1941613) (lf 3227975)) (node (node (lf 12953329817) (lf 8265105228598277226574) (lf 12953329817) (lf 12953329817)) (node (lf 1843345) (lf 8117477210822571278374) (lf 1843345) (lf 1843345)) (lf 13724918087124272316500) (lf 107212048007184))) (node (node (node (lf 872488965) (lf 1116971880478769168) (lf 872488965) (lf 872488965)) (node (lf 7583703087) (lf 15839518828) (lf 7583703087) (lf 7583703087)) (node (lf 53332555817045) (lf 129755928952906) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719085)) (node (node (lf 5301985295) (lf 136351925076026) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780440) (lf 9395535884) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16443580645) (lf 3522833)) (node (node (lf 10330428900450345598996) (lf 7822284278442500816950) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 11945787428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584210991) (lf 3424599)) (node (node (lf 127005875364007) (lf 12818907144) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361361107) (lf 12348489776) (lf 133605361361107) (lf 133605361361107)) (lf 16980549861) (lf 622627))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (node (lf 16308920467) (lf 9127100424) (lf 16308920467) (lf 16308920467)) (lf 138553297944788) (lf 2105591)) (node (node (lf 9731956877) (lf 16643981388) (lf 9731956877) (lf 9731956877)) (node (lf 532543) (lf 8560172032700990390284) (lf 532543) (lf 532543)) (lf 16577781927) (lf 3162411)) (node (node (lf 1269787) (lf 1116998268757835840) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 990902974870536228) (lf 129207314800843) (lf 129207314800843)) (lf 13577380161132323242032) (lf 3244397)) (node (node (lf 7046897703) (lf 12818186276) (lf 7046897703) (lf 7046897703)) (node (lf 46734814781461) (lf 13556596784) (lf 46734814781461) (lf 46734814781461)) (lf 9150697582724241866934) (lf 927848737836482614))) (node (node (node (lf 9739988966106397196292) (lf 9297978751853001097240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 93696104730989123407855638) (lf 9127198728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17248821469) (lf 8658067553)) (node (node (lf 14161207443) (lf 138553095848026) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231119008) (lf 828743699055116308) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1117024664621465828) (lf 3350935)) (node (node (lf 1826977) (lf 981897974504865868) (lf 1826977) (lf 1826977)) (node (lf 12249124504285601153036) (lf 882796790993518630) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16846332147) (lf 3539321)) (node (node (lf 10994736874783047434250) (lf 134153237332016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990909030104334484) (lf 12348522552) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315284712) (lf 684626313297985552)))) (node (node (node (node (lf 1335429) (lf 819734302119346192) (lf 1335429) (lf 1335429)) (node (lf 91277957943849737030778894) (lf 14094426194) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357895706) (lf 115461874925636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9298289549712696230074)) (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (node (lf 8120705081) (lf 129751499767816) (lf 8120705081) (lf 8120705081)) (lf 1990819) (lf 3219847)) (node (node (lf 5838921751) (lf 1080959575597350958) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 93461709930532) (lf 1630279) (lf 1630279)) (lf 13429734148749317144652) (lf 3244363)) (node (node (lf 1008911880453030032) (lf 8855419056655101018196) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 50033618231379) (lf 120957419880486) (lf 50033618231379) (lf 50033618231379)) (lf 136905641320661) (lf 878307490654584856))) (node (node (node (lf 4630618117) (lf 9298113855443775946768) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 1062977062656868447) (lf 4362477585) (lf 4362477585)) (node (lf 68725718605901) (lf 129756465823826) (lf 68725718605901) (lf 68725718605901)) (lf 1153060609606975724)) (node (node (lf 11745222795) (lf 117660629778496) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 828739301008605196) (lf 32439015923739) (lf 32439015923739)) (lf 16443547845) (lf 3326229)) (node (node (lf 101715094462613) (lf 1008906378532192310) (lf 101715094462613) (lf 101715094462613)) (node (lf 15637995657) (lf 107756703416356) (lf 15637995657) (lf 15637995657)) (lf 16175194287) (lf 3375457)) (node (node (lf 1035927981531652258) (lf 1044909887320743944) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605092909203) (lf 107756703416368) (lf 133605092909203) (lf 133605092909203)) (lf 8121147479) (lf 14631067738))) (node (node (node (lf 11208302727) (lf 6715398552731947221016) (lf 11208302727) (lf 11208302727)) (node (lf 16443138197) (lf 1098953083654012936) (lf 16443138197) (lf 16443138197)) (lf 778327) (lf 2056439)) (node (node (lf 10805715081) (lf 123159127523406) (lf 10805715081) (lf 10805715081)) (node (lf 1564859) (lf 8707773006888699510796) (lf 1564859) (lf 1564859)) (lf 66528037642343) (lf 3359023)) (node (node (lf 12550627467) (lf 8855392024062220468288) (lf 12550627467) (lf 12550627467)) (node (lf 1053955576127045770) (lf 15570108452) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16175194349) (lf 3482023)) (node (node (lf 7046832165) (lf 1826852) (lf 7046832165) (lf 7046832165)) (node (lf 64327135043605) (lf 1098989367538040880) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445950943288) (lf 113262784528460))) (node (node (node (lf 9731907717) (lf 9298023787849274884120) (lf 9731907717) (lf 9731907717)) (node (lf 135802102669491) (lf 1098953083654111240) (lf 135802102669491) (lf 135802102669491)) (lf 942181) (lf 8658034753)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 9932505108) (lf 565315) (lf 565315)) (lf 7315742763) (lf 3473729)) (node (node (lf 1237135) (lf 981901273039798348) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 1044926379994775590) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577880243) (lf 3416479)) (node (node (lf 15772016811) (lf 882810542673657912) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 111063023042616) (lf 1761367) (lf 1761367)) (lf 1153058410315186360) (lf 102264245534736)))) (node (node (node (node (lf 1597575) (lf 8265006115321614434320) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1062964968028889170) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407855819) (lf 129755526299716) (lf 138003407855819) (lf 138003407855819)) (lf 68727329235005)) (node (node (lf 1207006482449645572) (lf 123157516910646) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12416639129) (lf 666609713886167052) (lf 12416639129) (lf 12416639129)) (lf 7047258149) (lf 3318163)) (node (node (lf 14429659287) (lf 8855392014166615818286) (lf 14429659287) (lf 14429659287)) (node (lf 12027736550504384708614) (lf 107756703318052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177957) (lf 3359055)) (node (node (lf 1368227) (lf 9298276025712291807322) (lf 1368227) (lf 1368227)) (node (lf 63227623530515) (lf 1098971775351783466) (lf 63227623530515) (lf 63227623530515)) (lf 16443662549) (lf 13087653934))) (node (node (node (lf 9463472261) (lf 95667712540696) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 7748299118475156291592) (lf 1466419) (lf 1466419)) (node (lf 68725718556749) (lf 134155183489116) (lf 68725718556749) (lf 68725718556749)) (lf 1153060609204256988)) (node (node (lf 13892968591) (lf 136352327729216) (lf 13892968591) (lf 13892968591)) (node (lf 138001260044443) (lf 990868890009862156) (lf 138001260044443) (lf 138001260044443)) (lf 6912794663) (lf 3490079)) (node (node (lf 101715094446217) (lf 8855446061760190873654) (lf 101715094446217) (lf 101715094446217)) (node (lf 1908873) (lf 909834881834975268) (lf 1908873) (lf 1908873)) (lf 16040911023) (lf 3490145)) (node (node (lf 3288653861) (lf 14966423564) (lf 3288653861) (lf 3288653861)) (node (lf 8929188018558074372242) (lf 909834881834975280) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130791) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 8264925054926368129048) (lf 11208417415) (lf 11208417415)) (node (lf 134152768077972) (lf 8117315064743311228936) (lf 134152768077972) (lf 134152768077972)) (lf 1827031) (lf 2023663)) (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (node (lf 35738222010417) (lf 129751768203276) (lf 35738222010417) (lf 35738222010417)) (lf 13282196226605860044900) (lf 3277107)) (node (node (lf 270351) (lf 8855446067257749012544) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 1062977062656868388) (lf 42336231399437) (lf 42336231399437)) (lf 17248952557) (lf 3309941)) (node (node (lf 3825606665) (lf 11409285162) (lf 3825606665) (lf 3825606665)) (node (lf 134704470319301) (lf 14764703792) (lf 134704470319301) (lf 134704470319301)) (lf 13872528070710125199416) (lf 131954482479180))) (node (node (node (lf 1812045835) (lf 1116976278525280280) (lf 1812045835) (lf 1812045835)) (node (lf 7010591510958326464662) (lf 9127297032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925349) (lf 17249050873)) (node (node (lf 1243039678052057092) (lf 8855256906177794457646) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1614019) (lf 107762072190996) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 3178821)) (node (node (lf 1318945) (lf 1008923970718318668) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 101166210285606) (lf 16040714439) (lf 16040714439)) (lf 9224480056519836713138) (lf 3473791)) (node (node (lf 15906201741) (lf 778300) (lf 15906201741) (lf 15906201741)) (node (lf 103367511432038389123694614) (lf 129754720993336) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389615675) (lf 131951059927056))))) (node (node (node (node (node (lf 155653) (lf 7600842263873569800208) (lf 155653) (lf 155653)) (node (lf 1933452) (lf 13288333382) (lf 1933452) (lf 1933452)) (node (lf 999917328870719638) (lf 14093533244) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599003)) (node (node (lf 10403029131) (lf 105564793733166) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 107761266884616) (lf 1515577) (lf 1515577)) (lf 1990887) (lf 17249018081)) (node (node (lf 14295441557) (lf 7896071250339426730030) (lf 14295441557) (lf 14295441557)) (node (lf 11953940565911115702338) (lf 91262686642212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 16846250155) (lf 3342661)) (node (node (lf 6509830161) (lf 8043735292514105196622) (lf 6509830161) (lf 6509830161)) (node (lf 1695889) (lf 8117450189224807006246) (lf 1695889) (lf 1695889)) (lf 112434676557187077582389332) (lf 10939924496))) (node (node (node (lf 1597587) (lf 963849490866470928) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 15571083368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 115462277578826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067245805)) (node (node (lf 1140973575) (lf 116560715481146) (lf 1140973575) (lf 1140973575)) (node (lf 16711688377) (lf 882782497342259212) (lf 16711688377) (lf 16711688377)) (lf 7852564517) (lf 3375377)) (node (node (lf 14429905047) (lf 9150666020136072118318) (lf 14429905047) (lf 14429905047)) (node (lf 14430036103) (lf 129749620228132) (lf 14430036103) (lf 14430036103)) (lf 7584211051) (lf 3195219)) (node (node (lf 3691372583) (lf 105012487651336) (lf 3691372583) (lf 3691372583)) (node (lf 102158438020456222074355730) (lf 11945787440) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712114405) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 113259898847256) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 828737101985251336) (lf 16308953267) (lf 16308953267)) (lf 139103322218709) (lf 974959)) (node (node (lf 10035244966473436872716) (lf 14630469708) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9224227823600260169882) (lf 7453367388276404027404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911047) (lf 3309861)) (node (node (lf 828746454143238280) (lf 963875879145537600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 99740291179273090748661770) (lf 1098986069003108388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13577380161132323242088) (lf 3309923)) (node (node (lf 3288653833) (lf 1044940126843371540) (lf 3288653833) (lf 3288653833)) (node (lf 64327672045651) (lf 1062957271447273520) (lf 64327672045651) (lf 64327672045651)) (lf 16577781975) (lf 107214061273134))) (node (node (node (lf 1140924423) (lf 8264961083723387158552) (lf 1140924423) (lf 1140924423)) (node (lf 30239992635415) (lf 74770817613832) (lf 30239992635415) (lf 30239992635415)) (lf 12987084341976450695200) (lf 2105473)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (node (lf 96718788228421268019740704) (lf 9932406804) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175145189) (lf 3522871)) (node (node (lf 1319063) (lf 9298276011418640646208) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 801731996492890150) (lf 51132458639373) (lf 51132458639373)) (lf 7852679219) (lf 3449251)) (node (node (lf 1400875) (lf 778288) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 1062970465587003440) (lf 134705007206549) (lf 134705007206549)) (lf 141303956283577) (lf 1117024659922944112)))) (node (node (node (node (lf 1106053) (lf 8855220860888101011472) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 13556768842) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 1044956066809086012) (lf 1794139) (lf 1794139)) (lf 16846250203)) (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 9002956938666584981512) (lf 8120639543) (lf 8120639543)) (lf 1925315) (lf 9482761497348356702400)) (node (node (lf 3691192343) (lf 9298023799943902789678) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 11140382756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722712141) (lf 3260743)) (node (node (lf 15100813465) (lf 8855446074954330406990) (lf 15100813465) (lf 15100813465)) (node (lf 1974417) (lf 8560199068592405823526) (lf 1974417) (lf 1974417)) (lf 13724936101522781798484) (lf 1080971122617221136))) (node (node (node (lf 2483101701) (lf 1134986279256686608) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622097) (lf 16376127604) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555817037) (lf 134153975529546) (lf 53332555817037) (lf 53332555817037)) (lf 141304224719069)) (node (node (lf 9731956875) (lf 12885524544) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 990868890009763852) (lf 1531963) (lf 1531963)) (lf 15638241477) (lf 3178773)) (node (node (lf 10330428900450345598984) (lf 8855301946572114755638) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630405) (lf 101159096746020) (lf 1630405) (lf 1630405)) (lf 7449731119) (lf 3490139)) (node (node (lf 127005338427527) (lf 9127583752) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410819158163) (lf 990893079265738800) (lf 120410819158163) (lf 120410819158163)) (lf 16980549845) (lf 1335372))) (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 990866690986508296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 138553499295956) (lf 2105583)) (node (node (lf 9731956873) (lf 16912449612) (lf 9731956873) (lf 9731956873)) (node (lf 516151) (lf 8707745985290935238668) (lf 516151) (lf 516151)) (lf 15503777959) (lf 3244331)) (node (node (lf 6107389979) (lf 1135012667535753280) (lf 6107389979) (lf 6107389979)) (node (lf 120410416439435) (lf 1044946171204288548) (lf 120410416439435) (lf 120410416439435)) (lf 13577380161132323209264) (lf 3285391)) (node (node (lf 7046750217) (lf 105015708942372) (lf 7046750217) (lf 7046750217)) (node (lf 64327135158293) (lf 990902974870536240) (lf 64327135158293) (lf 64327135158293)) (lf 2039929) (lf 1008913531800387648))) (node (node (node (lf 84122371432583) (lf 864774696439644184) (lf 84122371432583) (lf 84122371432583)) (node (lf 93696104730989123407757334) (lf 990866690986606600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15101304993) (lf 8658067521)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922720) (lf 882786895388868628) (lf 140750441922720) (lf 140750441922720)) (lf 1925227) (lf 3375425)) (node (node (lf 1269911) (lf 1008919572671742028) (lf 1269911) (lf 1269911)) (node (lf 12249124504285601103884) (lf 909818389160394790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16443662547) (lf 3187075)) (node (node (lf 10994736881380117200906) (lf 860288695843356722) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098999269653364884) (lf 990893079265771576) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445854497302812360888) (lf 8855121781696298680336)))) (node (node (node (node (lf 1597573) (lf 864770298393133072) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 14093639762) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 8560235113882099269700) (lf 121510733439179) (lf 121510733439179)) (lf 2072701)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 66524816023577) (lf 134149546344456) (lf 66524816023577) (lf 66524816023577)) (lf 1597603) (lf 3260675)) (node (node (lf 10268893331) (lf 1116988373153185838) (lf 10268893331) (lf 10268893331)) (node (lf 12027736550504854511682) (lf 93462515236900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13429788191944845590604) (lf 3293515)) (node (node (lf 303139) (lf 9298239993616737894484) (lf 303139) (lf 303139)) (node (lf 47834460741651) (lf 127554489745446) (lf 47834460741651) (lf 47834460741651)) (lf 16712114419) (lf 89620398833688))) (node (node (node (lf 2483200005) (lf 8855401004873196158992) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 666607514057605128) (lf 7583834161) (lf 7583834161)) (node (lf 53332555767885) (lf 134154512400466) (lf 53332555767885) (lf 53332555767885)) (lf 1153060609606975708)) (node (node (lf 13892706443) (lf 119859653066816) (lf 13892706443) (lf 13892706443)) (node (lf 67623924949035) (lf 882782497342357516) (lf 67623924949035) (lf 67623924949035)) (lf 1099008067021611204) (lf 3424537)) (node (node (lf 101715094462601) (lf 1080963973643862070) (lf 101715094462601) (lf 101715094462601)) (node (lf 1908933) (lf 491556) (lf 1908933) (lf 1908933)) (lf 16040943823) (lf 3408225)) (node (node (lf 1035923583015338118) (lf 1062924286098661384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361344659) (lf 491568) (lf 133605361344659) (lf 133605361344659)) (lf 8121147447) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 7084333434206809341976) (lf 13355786375) (lf 13355786375)) (node (lf 16443187349) (lf 747672308961034248) (lf 16443187349) (lf 16443187349)) (lf 778319) (lf 2056431)) (node (node (lf 720655664502898824) (lf 136353267253326) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1564855) (lf 115458116829196) (lf 1564855) (lf 1564855)) (lf 66528037642341) (lf 3457327)) (node (node (lf 14698111115) (lf 9150539929242110165056) (lf 14698111115) (lf 14698111115)) (node (lf 1053962173196812426) (lf 15838576676) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16175194345) (lf 3506545)) (node (node (lf 3825508361) (lf 120959097602084) (lf 3825508361) (lf 3825508361)) (node (lf 121510330785989) (lf 14093533232) (lf 121510330785989) (lf 121510330785989)) (lf 13872528070710259515448) (lf 117660831105100))) (node (node (node (lf 10268778629) (lf 954846689524023320) (lf 10268778629) (lf 10268778629)) (node (lf 101717107859607) (lf 101164197019656) (lf 101717107859607) (lf 101717107859607)) (lf 942187) (lf 8657969249)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 990873288056373268) (lf 581699) (lf 581699)) (lf 7181262891) (lf 3506497)) (node (node (lf 1564823) (lf 1008922871206674508) (lf 1564823) (lf 1564823)) (node (lf 13893198023) (lf 1098969576328527910) (lf 13893198023) (lf 13893198023)) (lf 16846315731) (lf 3506557)) (node (node (lf 12550758539) (lf 12348809272) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 115461069619256) (lf 47834326425623) (lf 47834326425623)) (lf 1153058410180968632) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 8855301925681393827856) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 14764728412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 134153572876356) (lf 120410684874907) (lf 120410684874907)) (lf 68726792364093)) (node (node (lf 9731940491) (lf 131953610063926) (lf 9731940491) (lf 9731940491)) (node (lf 16711622839) (lf 81373255860236) (lf 16711622839) (lf 16711622839)) (lf 7852630117) (lf 3326211)) (node (node (lf 12282159251) (lf 8265105211006091182126) (lf 12282159251) (lf 12282159251)) (node (lf 14430101703) (lf 111055640854564) (lf 14430101703) (lf 14430101703)) (lf 16980517101) (lf 3457359)) (node (node (lf 1400995) (lf 9150666047623862812768) (lf 1400995) (lf 1400995)) (node (lf 63228026183699) (lf 801734196187250730) (lf 63228026183699) (lf 63228026183699)) (lf 139104933028069) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (node (lf 11289920815357227327522) (lf 81372987424776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 105181121531399715726983244) (lf 129757942218856) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1056887)) (node (node (lf 7600842263877932630150) (lf 138551351017536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855786745484361882) (lf 1044912086343614476) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040927463) (lf 3178789)) (node (node (lf 101715631349897) (lf 9298167919530025418806) (lf 101715631349897) (lf 101715631349897)) (node (lf 127556637982856) (lf 13153894436) (lf 127556637982856) (lf 127556637982856)) (lf 16040714415) (lf 3514795)) (node (node (lf 3825524773) (lf 860280997248581652) (lf 3825524773) (lf 3825524773)) (node (lf 8929206032956583854226) (lf 945863679390810160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16712130775) (lf 16107724912))) (node (node (node (lf 13355901063) (lf 8855220865286147522584) (lf 13355901063) (lf 13355901063)) (node (lf 16376021140) (lf 8560036922513145774088) (lf 16376021140) (lf 16376021140)) (lf 1827023) (lf 2023615)) (node (node (lf 5570256915) (lf 136353669906516) (lf 5570256915) (lf 5570256915)) (node (lf 35738222010401) (lf 134149814779916) (lf 35738222010401) (lf 35738222010401)) (lf 136905372803303) (lf 3359031)) (node (node (lf 778273) (lf 9150593972437638709312) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 1099008059235991588) (lf 59929625469003) (lf 59929625469003)) (lf 17248952553) (lf 3342709)) (node (node (lf 7046897713) (lf 105015708942384) (lf 7046897713) (lf 7046897713)) (node (lf 117112149942421) (lf 15570108464) (lf 117112149942421) (lf 117112149942421)) (lf 136905775554793) (lf 136352529055820))) (node (node (node (lf 2885787659) (lf 8265123213309972791320) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 990866690986704904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990885) (lf 17249050865)) (node (node (lf 1243039678253408260) (lf 9297978763947629002798) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1630403) (lf 8560172037099036901396) (lf 1630403) (lf 1630403)) (lf 15906726059) (lf 3195205)) (node (node (lf 2214797329) (lf 1008926169741606988) (lf 2214797329) (lf 2214797329)) (node (lf 16040714383) (lf 8560118003799113007142) (lf 16040714383) (lf 16040714383)) (lf 2007157) (lf 3506559)) (node (node (lf 1392780) (lf 13154902084) (lf 1392780) (lf 1392780)) (node (lf 135804116164807) (lf 134152767569976) (lf 135804116164807) (lf 135804116164807)) (lf 8255332443) (lf 136349106503696))))) (node (node (node (node (node (lf 286725) (lf 7822203192758487072784) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 1044943972181205062) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 14764703804) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980598971)) (node (node (lf 11476770955) (lf 11677564974) (lf 11476770955) (lf 11476770955)) (node (lf 4362543159) (lf 8560172030501967134728) (lf 4362543159) (lf 4362543159)) (lf 1892547) (lf 17249018049)) (node (node (lf 14295408773) (lf 8265006131814288850990) (lf 14295408773) (lf 14295408773)) (node (lf 11953868503918561476612) (lf 91263491948580) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15772246187) (lf 3162439)) (node (node (lf 6510092321) (lf 9150539936938691559502) (lf 6510092321) (lf 6510092321)) (node (lf 16175079631) (lf 8560172046994641551398) (lf 16175079631) (lf 16175079631)) (lf 13724936103172250681444) (lf 13087408144))) (node (node (node (lf 7158066364012550996100) (lf 1008885487811264528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 15839256684) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956382669815962) (lf 120959835799626) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067245789)) (node (node (lf 3154255887) (lf 123157785346106) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 909804095509135372) (lf 16711622809) (lf 16711622809)) (lf 6778560549) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 9298276001523035996206) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15503777927) (lf 134148203610148) (lf 15503777927) (lf 15503777927)) (lf 7584211047) (lf 3277139)) (node (node (lf 6912663591) (lf 891787499385962504) (lf 6912663591) (lf 6912663591)) (node (lf 120410953392339) (lf 101159096746032) (lf 120410953392339) (lf 120410953392339)) (lf 16712114389) (lf 12885450816))) (node (node (node (lf 882786900221427845) (lf 116558433779736) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12550824083) (lf 74770817515528) (lf 12550824083) (lf 12550824083)) (lf 123160135155924) (lf 115457138689183988937637950)) (node (node (lf 10035244966473436872712) (lf 15033172044) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 68723839311931) (lf 107761535320076) (lf 68723839311931) (lf 68723839311931)) (lf 16040911015) (lf 3326245)) (node (node (lf 828750302635278472) (lf 1008911876090331200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 99740291233316286277107722) (lf 945866977925742628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 111225898279995991999184944) (lf 3342691)) (node (node (lf 7046832167) (lf 1062954525352886292) (lf 7046832167) (lf 7046832167)) (node (lf 51132995624981) (lf 1098986069003108400) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943) (lf 1008913530592428078))) (node (node (node (lf 1140924421) (lf 8855256894083166552088) (lf 1140924421) (lf 1140924421)) (node (lf 65424633258023) (lf 882780298319101960) (lf 65424633258023) (lf 65424633258023)) (lf 12987084341976450695200) (lf 8658067577)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272032) (lf 990873288056274964) (lf 106115624272032) (lf 106115624272032)) (lf 16712016101) (lf 3178813)) (node (node (lf 1319055) (lf 954876376337989708) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 828753594659766310) (lf 59928551661581) (lf 59928551661581)) (lf 7718199347) (lf 3473785)) (node (node (lf 10994520702000933650442) (lf 1826864) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134704470204565) (lf 1062977062656868400) (lf 134704470204565) (lf 134704470204565)) (lf 136905641238713) (lf 83572547584016)))) (node (node (node (node (lf 1138821) (lf 9150368766067990708240) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 14966931530) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 111063828348996) (lf 51133398278219) (lf 51133398278219)) (lf 16846250171)) (node (node (lf 11476885643) (lf 136351119769646) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136281) (lf 120955406614536) (lf 66524279136281) (lf 66524279136281)) (lf 1925283) (lf 3162371)) (node (node (lf 5838675991) (lf 927837185985052718) (lf 5838675991) (lf 5838675991)) (node (lf 14295801989) (lf 990883183660941348) (lf 14295801989) (lf 14295801989)) (lf 62129722662989) (lf 3293511)) (node (node (lf 12953329809) (lf 9298167932724164952142) (lf 12953329809) (lf 12953329809)) (node (lf 131956429406352) (lf 8707773021182350671910) (lf 131956429406352) (lf 131956429406352)) (lf 13724936103172250566740) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 8043735258429244735504) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446959) (lf 16375513183) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057755) (lf 8560280153176907939914) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653533)) (node (node (lf 9731956871) (lf 113262583201856) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 1044912086343516172) (lf 33539064487979) (lf 33539064487979)) (lf 16443613413) (lf 3277077)) (node (node (lf 10330428900450345582600) (lf 9150449851752004452406) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1908935) (lf 12348489764) (lf 1908935) (lf 1908935)) (lf 16175194347) (lf 3277149)) (node (node (lf 127005875298439) (lf 14966390792) (lf 127005875298439) (lf 127005875298439)) (node (lf 133604958691475) (lf 1044936275599491120) (lf 133604958691475) (lf 133604958691475)) (lf 9298276040563618513108) (lf 622659))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (node (lf 12416606357) (lf 1044909887320260616) (lf 12416606357) (lf 12416606357)) (lf 794719) (lf 2105567)) (node (node (lf 9731940489) (lf 116562057658446) (lf 9731940489) (lf 9731940489)) (node (lf 516143) (lf 111060070252556) (lf 516143) (lf 516143)) (lf 9076870068535266164902) (lf 3260715)) (node (node (lf 12550627475) (lf 9298086860234290741312) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173398212802) (lf 14093533220) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13577380161132188991536) (lf 3375473)) (node (node (lf 3825606693) (lf 1564708) (lf 3825606693) (lf 3825606693)) (node (lf 64327672045637) (lf 1044946171204288560) (lf 64327672045637) (lf 64327672045637)) (lf 66528306077753) (lf 1080969474624847936))) (node (node (node (lf 9731907719) (lf 8265006119719660945432) (lf 9731907719) (lf 9731907719)) (node (lf 101717107957927) (lf 1044909887320358920) (lf 101717107957927) (lf 101717107957927)) (lf 17248821409) (lf 8658034801)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119008) (lf 891794094777827348) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7449976939) (lf 3408193)) (node (node (lf 1269903) (lf 1117005965339246668) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 11140464678) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 3219847)) (node (node (lf 12550791339) (lf 12819251250) (lf 12550791339) (lf 12550791339)) (node (lf 1098995421161226388) (lf 107764488110136) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315284664) (lf 95667175669776)))) (node (node (node (node (lf 1138823) (lf 7822284257551779889168) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 990907373118521426) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 120959433146436) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366109)) (node (node (lf 42332338626571) (lf 12214435894) (lf 42332338626571) (lf 42332338626571)) (node (lf 8120639513) (lf 8560280116893024223240) (lf 8120639513) (lf 8120639513)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 10268893319) (lf 8265069182209072152622) (lf 10268893319) (lf 10268893319)) (node (lf 12027664488512300269574) (lf 101158828245028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175177963) (lf 3342667)) (node (node (lf 352291) (lf 8265123247394833252438) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 828755793683021866) (lf 63228026200147) (lf 63228026200147)) (lf 139104664576213) (lf 107212584878104))) (node (node (node (lf 4630683653) (lf 8855446040869469945872) (lf 4630683653) (lf 4630683653)) (node (lf 7583703057) (lf 666607514862911496) (lf 7583703057) (lf 7583703057)) (node (lf 68725987057749) (lf 127558113624156) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606910172)) (node (node (lf 11745222791) (lf 123158187999296) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 909804095509233676) (lf 102816351084699) (lf 102816351084699)) (lf 1892455) (lf 3490073)) (node (node (lf 88520954912905) (lf 1116992771199696950) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613961) (lf 120952453562404) (lf 1613961) (lf 1613961)) (lf 16040943791) (lf 3440993)) (node (node (lf 1035927981061849222) (lf 12818939916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056162730178) (lf 120952453562416) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 7986667575) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 7600842268271616311320) (lf 11208351879) (lf 11208351879)) (node (lf 12349489300) (lf 7231871349203642138632) (lf 12349489300) (lf 12349489300)) (lf 1843423) (lf 2056415)) (node (node (lf 1204243) (lf 119860995244116) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 120955675049996) (lf 1564847) (lf 1564847)) (lf 7584161893) (lf 3162419)) (node (node (lf 14698373275) (lf 9298113881832055013440) (lf 14698373275) (lf 14698373275)) (node (lf 51132458688581) (lf 16375513124) (lf 51132458688581) (lf 51132458688581)) (lf 141303419347177) (lf 3539313)) (node (node (lf 7046897701) (lf 12819152934) (lf 7046897701) (lf 7046897701)) (node (lf 134705007206611) (lf 990907372917112880) (lf 134705007206611) (lf 134705007206611)) (lf 13872496543863466164280) (lf 123156241842252))) (node (node (node (lf 10268844169) (lf 1008889885857775640) (lf 10268844169) (lf 10268844169)) (node (lf 135802102669479) (lf 8560117987306438590472) (lf 135802102669479) (lf 135802102669479)) (lf 106994141370981130044981282) (lf 8657969217)) (node (node (lf 1243039678253408274) (lf 138555109113976) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 614467) (lf 1098959680723877908) (lf 614467) (lf 614467)) (lf 16040960235) (lf 3522881)) (node (node (lf 1564815) (lf 1080980466318344268) (lf 1564815) (lf 1564815)) (node (lf 16040714443) (lf 801731997163995174) (lf 16040714443) (lf 16040714443)) (lf 16846315699) (lf 3359103)) (node (node (lf 15772115115) (lf 1098983324787834936) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 120958627840056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056315) (lf 9664299024)))) (node (node (node (node (lf 1335435) (lf 9150449830861283524624) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260774) (lf 14967079004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 8560280149878373056580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658419804)) (node (node (lf 9731940485) (lf 136351656640566) (lf 9731940485) (lf 9731940485)) (node (lf 106115288719513) (lf 747674506507878412) (lf 106115288719513) (lf 106115288719513)) (lf 7315693637) (lf 3211529)) (node (node (lf 14429642899) (lf 8855401021365870575662) (lf 14429642899) (lf 14429642899)) (node (lf 15503843527) (lf 393252) (lf 15503843527) (lf 15503843527)) (lf 16980484325) (lf 3490127)) (node (node (lf 1466531) (lf 9298276029010826690656) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 107763548586026) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139104933028053) (lf 13087719478))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357025861650) (lf 9002677715489687502856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890978005) (lf 134155988795496) (lf 123709890978005) (lf 123709890978005)) (lf 1056879)) (node (node (lf 1187857) (lf 13825065036) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078634) (lf 1062926485121531916) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16577798375) (lf 3195173)) (node (node (lf 6789122479188201341064) (lf 9150539925943575281722) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 50033081294923) (lf 990899676335603748) (lf 50033081294923) (lf 50033081294923)) (lf 8855513644349823500462) (lf 3539297)) (node (node (lf 2617548809) (lf 105013292957716) (lf 2617548809) (lf 2617548809)) (node (lf 8929206034056095482002) (lf 13153894448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130743) (lf 16644595832))) (node (node (node (lf 13356032135) (lf 9297942723055982067736) (lf 13356032135) (lf 13356032135)) (node (lf 16376070292) (lf 765686706665242632) (lf 16376070292) (lf 16376070292)) (lf 1843297) (lf 1958111)) (node (node (lf 5570453523) (lf 138552693194836) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241712) (lf 8560280119092047478796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16175145191) (lf 3424567)) (node (node (lf 188431) (lf 9298167925027583557696) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 765703199339659302) (lf 51132458688525) (lf 51132458688525)) (lf 1153054011731837160) (lf 3252619)) (node (node (lf 7046832137) (lf 115461539381296) (lf 7046832137) (lf 7046832137)) (node (lf 134704470319253) (lf 15838576688) (lf 134704470319253) (lf 134704470319253)) (lf 136905775554745) (lf 963883583041880142))) (node (node (node (lf 5033271307) (lf 8855446045267516456984) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 1044909887320457224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876163) (lf 17249050849)) (node (node (lf 10268876947) (lf 864786791067549742) (lf 10268876947) (lf 10268876947)) (node (lf 1663171) (lf 111060607123476) (lf 1663171) (lf 1663171)) (lf 16040943819) (lf 3227973)) (node (node (lf 4362346521) (lf 1080987063388209228) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 882796790993616934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306159701) (lf 3539327)) (node (node (lf 1933482) (lf 13154115652) (lf 1933482) (lf 1933482)) (node (lf 118211661586583) (lf 13153894460) (lf 118211661586583) (lf 118211661586583)) (lf 8255135803) (lf 138548129792016))))))
set_option maxRecDepth 524288 in
private def p21821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13346564d17830a119a649c6791925333e27a8cce99570bfc6554cb38af232ca64cc2ff193131de1798c7698f7128463d4c9f85fe327a1d5c4590755318e16b8c6298b70b4c62d421f85ae087a112c2d704490dfe22e837e883f116420f431185f60c421a8c2ff06a10d3e17f834e84fb0b5413e428185aa0a02141c2d505050ede18083b6858b0b4c16242bf85a60afa15ec2d3057906de0cd81b68367066c0d941b9833606e21dfc301077d0ee618083b88363066c0d8440b88b6102a204c45b0811101e22d840684f70b5413d427f85aa09fa126c19f049907e60ce81f886570bf4195435385fe0d4a1aac2ff06a90ef618083bc8807116c201440588b61012174c2d105d10b9e16882e688e3115c238442788b2109a211c4590845108622c8420884b11642124d0f85fa345a67bc2a11a1d125624a8cf698df116c6374c7d85aa31f262fc19b18bd0f9e02283e69a671cdc35ac7650d6908860d881b7098e0882698cc4d036e130c19e4d2f883205e2696c03706151ace359830a8d931d9436446df8eca1b7a695c1ef057934a62c58d2786161d6e381875a9a4b062c1764d238d621d6a690c4cb098617b268fc4b1062134760c681469a3705546304d1980a6017c19e421b8cc6086c0bc4d1780be13341954d15833e181c300824c9a2702dc059802686170bcc1854d11890e006c0da4d0f85aa16fc08c827e9a1b113c33c8464989711142384b0182a6312a57dcb01079a0f2457d4b0196020f4c60943bb86020eea67dc11b19f910460c38cfa872705342ff83930821342e0c4813e9a13181c15f4469889e11a2683c5310a5e125a682c2d5023209ea681c7370ec71d943b14861852e0a3414988609a03130c275492f80a600f403c40f985e600dc07c86b306150eee2bc83ba90d324bc4344cff8cfa14743194cfd88b61714191840897b3116c6268ce30b8a102257bcbc715ee0f2c5ec43bb81e20eea67dc44f0cf2119464b82e299f30bfc283849699ef121c00d81b699eb115c0c6867f08e10b0616982c099e70634238492f85220a2c497486990d20a1c4384cf181ce0ef2677c015003601e2676cce119c533ae01e810919d3006403c4ce7969e0f0c59e4ce582a60b0a671c053036d338626584c70cc5337e0f782be99bb08c44854cdb8602039c1dd4cd98c0e0b02646c67d19190bae34082ea99af0c041dd47078336130c0d946d38e0e1b4a570c0a704210b0e16982c295a70b4c30382c284470b5c1114ad1843e2b3629d8537092d0c1e179830695930cf41bd832a958b2b145668ac906b22b82566cac515a20d5c5664ad186ba2b165698ad106c62b1266ac6530c9217ca669c11b080d0d1617b84f5068a333a610c35f06b63082668c16302da0502667c197010207b2666c49f06191c0e39887029997058c0b6814698d7036c01a83cd18e231ac07c46b18e621ac2359c7050dd61aca626c4cd1899332625484c31941331e168868b03220baa662c6810c6d330e3458cc183220bb265fc68105d9119e227867508cd32f60c782ec9977127401681a0847b065c2b282af047a1b340f44cb98d961af265bcca10cf6198a611c5e10bd2198a0f5c08103d51b5e3b686d6968b08ac11a880296872d0c25284a118452d0e5a1849d16892dae0e881c51611052658d81bf16d505160a28165029132d608283f0996703c41df426b859a09aa34fc69f0df9324e1658c92996300bc1844caf85fa016405d832a995b09bc6264cab81120d42654c7790da5329e08d8146994b19d4227852906e61534651c7070e3532863018601092d06d60cd81b4993f02241a94c4d83363132177c2d105dd327625585e709d5326e295822b0a9932660448354875718241d58422992f1bd439dc73d0e75325616682871927061c1724c91859a0694295821102be09b2647c2d30c1e32362978662991713842f54c898162063c06a4c8787a6036407d4c858312051a3b7c6bf0d3f1dbc34f4c83819e02822fac1d9165d17c62fa864b0be1320634886fa98ff0cdc5f74c7b832a31ea357cac106b62fca34bc7010d2e1abc07d46ff8dfe1d2e3af874a98fb1724092827e834306540d047118e221db437d4c7b8062068263cc137026205e263bc4a3006e0f4c1864c758aae15443314c73879a036c07d4c71894a0682637c5c9024a101a636c0fb18d71b0c3a686ae8d431c443b686a098d317742f186628b0f185428c85870ac2125a633c10f0b6604b42ec8c658d6e1cf43b44c638a66088a3b0c2cd021a16d413685d90dba1de43b04c618c0a108a62ec2ff18b9317e261827500b606da62ec50701260d4a62dc60f057d316624b853f0ad6198a62bc0e301c205e262ac2d7044118ee22e853d06fd18e631c86490c751c3e398870e8e93191c2a687770e0f1de43a746db8eda1c42348c6910e0d001e00380050db50f9e17d83e68d971db4365472786ba2f0238ac6970e4d1c2625c83188d271a4c3a446db855e159411f46d98d2e1b6a368c6930e110d161a2869b0da10f9e25983e70621087616b821c8d371a6c38a46cd8db21d7c3664c538e721a9e3a986a68247047c091802698a3048408e8026989f045c08a802685db0b441764c4d80be06da171c2cb05c5312e328864903ea0b0a624c22f0472203a623c043062131166228adb06ca30e2622c36706c62b5a621c18705c1) (ReplayFast.packedGroup 6 0x27c6e282ed05ce192c14c8495189a227c0868d350e6e1b7c13485b71bc6239253bc18f050a0b9a522c18f1be60b9a2faca450bea2cc40e88bae948b298c53b81d3148937ce6ce8c890cd606040c780b11bd2068c14282991be637be0c08dee9be7225c44e84d90cd610e42888d351be31cdc39c87630ea2176432285449bdb03ac0134c899bda32226f7c469158a1b96372873e9bdb063c33282ec9913063c0588de90346322414c82e69bd73144013824304fd37a61118de78c9a0bb26f2c247058132260c782ed0d0e32fc64488f69bc7048c2044c89830211a439b86df158a2282622c28f19112b16147810d0b6a09a23bfcac50efe31146074de189b21d82695c4d91a55377e6ef8b5303ba2c7a6efc1cf03ae2f726eec1250815376e21788509bb306040964dd78b661752644c10d1ba11d6e6448cbd0d1202c43268223031e1d6c65f81f305ce0a6467184790a420812075c0ef01d605e256dcc2b15b60d6c60d48eb887210b44754dd590a210e44214dd3887210d446f4dd18ce235c60c08d708eb7315410e864d0a760bbc14c8ce28b0b1d6c2c24db9822636e26a1c1871a8536663a18d989b9f02dc0d482229adb06146b680c69b9b0e9c2034dbd8a7a36f2345c68b08e1372e0968dc98d6e1b8a6e3c8ef1b8b10e4465437186e21c7638e87389b8704942044dc19a26088a6dfc30105fe10826dec0bb044536ee0af80c69b7316dc1354db782a205e26dac1f118a936ce08d8c6a9b63088c0b9828099bf02ec66f46a38d461c126d7c0431a3d363e1698d8e9b5b00f464680269b57302c57c83d317fd36a609d803d191a01e26d3c1570581369639587369b471d442a4429f853e331a6d0cd6f0615367e6bd81ef05da35de0b181671aed36763448cbc9b37046c2044cbf831e32fa6ccc74f0a9504be2348d33025d365e18983729b2b192c32986369b2719fc3038636956f2aec55a8357156d36462e08662867f0cfc29683709b1f182c1608d8d8ae6198a6c5c68905d9083e296820e8d7f1a4c35f4d898dea1cec2344d879b0e0d941af8bba9b0f2f041ad8bcc9b0b14140fc4d838c1e0b0a6c0c605088218da6bfc1ef1ab205bc5694d7d814e08b40624d7b83de192432682c302de35626bcc7390ea21a9c3998ca9046e029c2958c9b0ef607340634d779ab219541614d758eb21bba6b9cd390a9535c62348d33025935be36387049adb314c2344d31888211c2209c5ff067e104a170c2e11a6204b26b5cc51050135a630884269acf146c24b4d65813e02740134d63884e10941d3844c9ac3062406a4d5f823209fa6aec0410141356e0588d5983de31526abcc4f028135560b381730281354e08c82809aa3014c0da4d4f898606d26a6c52906e117e62fc84128eeb1bac3ba4d4b82ae1844212454f8cb610222a4c54f0c7e15226a4c67705c5351e35486f49a8b02c462a4d438cf20b8a6a0c119028534fe3a8854c9a7b18142124d3b8dee1d5a69ccd2908d134c635b86f49a5714a42a64d298e761d52676c53318a9337e29e8c54842314b41084af795f62bda666c0c70d561532664c7150e0132c62948544992b05cc0a34c9198a6031a646c04f00a205e234cc6990d711d1625484ea82c305843a246ab8d561d5a645c01700f1321e2518d2898e312a46804c6b863a1022625c0a9018d310e58d84a3164d3086059821c8b0f147c2c3421b85ae086a110c19b04412f660cd8d3095a30b5c5684b6b833633b25a2c22b19212b860cd8bd882932dac0a444658ce211923b0c28f0ec121a61698d2a90c3115c625439388a20e4a3bfc36118411df63018c8c868b02041a2477b859e2b823bcc2d719bd1dde43088688ee708dc5a24771833633223b6c19518d51d961798ccc8ebf0bcc65841eb89ea07aa384c2f50e111d4e01a8c708e7b12940d047318cf23252396c037190d0d262dd8c8a85cb0b2c172420f859e083a0f4c19703d107b60cb81ec86370bdc1a4431585ea0c52136c2f5063509a6166826c84230b3c108423f859a09a2109c2cf0425079e0cb81e68333066411f46f98596310a170c2cb05c10b7e16582de86130bcc184430585e60c12186c2f306190c5e17a831686330bd418c439f85f20e7a1d2c2f907490e8617c83a088271144209437188aa0dc237bc6f90ded1b9637c86e48d571be435541618e7a058238fc73d0e3d1bae39e872c8d531cf435446b78e7a1ada005c6eb00151b1e37586c68d471bac35146998e621a623a8c7530ea11c763a9871c8dab1d4c36a472b8eca1caa3acc7730ee11c663b987188e871de43a1469d8ef21a7238dc7790e351b763bc86dc8e9b1d343ac472f8e9a1cba389c75f0e251d063b687408d1f1db434747238eda1c8a323c77b0c8d1d1e3bf86468e8b1df432347438eee191a23bc74308ed1d063a084768d771d1c23b46b98e8a11da0b0c6bb02c11a7635c816080171a7400546998d32002a34ac69500151a3e347800a9a6f01141f1831087ef114c1fb43fb88a60fea1fcc45307f10dce22a837286870bdc1a1434785ee0d1a1a0c2f706810e8e17c83a29a6b113c2324461889e1182231c44f08c5347e17d8d1e9a37116468d4d0d830e3432684c2d31a11318622c8c6085d70b441754cf388ae33ca671c19b19c5311e17d8c4699a7116c6694cf9833a33e266cc2d319b133c61808cf0995b)) (q (ReplayFast.packedGroup 6 0x34360b980d48df3343464b86f89cef19e46c486f89ceb14f41c74e738c9a196c2f54e7186ee3172737c5b50bb139b60ab84269cd7340c2344e6981620872733c7390ea21512732c2170a7d398e0b1816f01a9308629f8c2106a539861bb8c9e9cbf11f423c826f138a006412646d78ace1b5a6dacde91b6904be0c0812e9c9f170472749ef806227ba5b5cdf516d5390625e8e408d83129c3604413893234b2186c03306190cfe055833e829b05342094d7d830635f2232c44f08c91d8633887609cab129c72a4e5d8d120bba72dc18d194d07ae33f8860832f065c0f54e59851a16d45a246f98cf21be26fcc3df1bf1395e3408d249cab00e41844e538f4a1f0416387a09ca317d40e781dd149d393e24984910246009c19284089b8717246e14e4d897a12fc3314e4b8b6a09aa724c1ef13f9391e043808318a91c7669a871d06e5391600e801101a20282721c65b0caa15ec6834e4189ee12a424b405980b205e253bc1db03c229da71fc29d036526964d581bf0376269271ec19b05fa13346504e3b830605fc3f34e398a6a125a716c0a90a520dca345c1910d1538762b785ae8d8300e43604dff8cf617aa6dbc4591b6d0aa634382a89bfb169c2f84ddd8a522bb26edc2a70285375e3388dd69b43343411a873f0dee324a207c40f06be231265cc56d077d1d4e4e981d313cd06560ca8753197207aa4cdc1d913a525ce2598c468e8300ec0438c828dfb0f0c1ab89728d4710b44cd409b8d46026a349c6930df91a3e0c3867905ca325c686439d8d1e0e743a04d87815235b268fc0451a3d35d6694854a8d271a4c26d46979992079a25dc697060d013602684bb06311a5638a86949a7f06043388d351a47340c2ec4cb3852e319a63dc4b11a6d2bc611c8af0861b0d94186458d9a461632107c0ab041d31b655b8d3495e319dc294818315372a6c1724aed8cea345c55bcd290a992a6e69f86f28c4335d43104a2d81ce0ee2513c3011965288622c845d141713ec1a749fd8c22055c16149f99b0e2ada424ca9b15e20d6c57642a983160aa417746ad9092376c42543a38d0617ca07dc0fb07461c8c3564973881e25ca4f7cc6d0341276627d8352938f141c1aa40dd8d8e31ea03dc2f901ba01ec34749c584de06da4e0c6070c6526fe1b38308937b194c32589b78b5618ca3a5c5c91bb9054e0fa815305791b5e06f81990dae06820f6c035055e03640f686cf0d961b6435e819908e60682004c9cf13fa0024382c4a700720f0425c46d78dae1af2360c705061911d62538e2c83cf037c0f341e9894e00e40d041e78ace0e8a004c9f9136e273c4ef89fd04ae09744f78039094e0684360874b0d7a1b5c36589d9001226f470e8dff145a27044e384ed08f6122c4df83590a2a37f430a89c50bce16ba004c2af141607a40f3847500120662505cda11355276601c84a703421af436b86cb135603644ec82af033211d40f4820913c5276601c84a703421b043a589d91c3a37fc51684ed08f6122c5138e3b0c2a16bc2f389e3141638e45104e3b8a2a0d645054da1841226fa639c6730baa0b944f9c6f70ed527b616a889693bf273c4ef84a713f927ae008801d0141277e4ef81bd1355277e4fe89ed135606ec4df89ab0376277c4f5825113b9277e4d581bb007238140d089df0d8a1ac463949ed9356093c4f681bd13e5284e04480a093db093c1298e050476284c4f680391b421cf24f6c9ab037a27b2516c2d305ae387a509ca2d0792284a71cc3591bf937fe16982d709fa387a4fbc2af1bfd27b64fb825313d9275e16982d71c6926ae4eb82d505ae1c1c4d54e37891607e234fc69f061538d610281fd09fa07e2719c2d505ae1c1a387c70f0d7126ae51089ab139d38c624185209357275c6fa81d9135538be0068019021138a612f8e2904b138b601c84b88e0b1c1436381a09c5712bc2d7848b0a4138a616982d51c4f03941264e2598ca04aa49cc2871271388e27d8c9e9c4312bc31885ae9c3f021c0fc4e1d85a60b5c70dc507012607e270cc65105aa197416882ab0b4e17aa70bc2d505ae06e6266805f0371385627485ea9c2713ec64c4e11802e0282707c4ad1a6d38361ba8c5c897336840d0431589720c52705c4151931381e03f809a8dc712cc70346b78dc61adc0954e098ada16ba703c3e1188d381616982d51c0703c42bc824c9c0313ec2904dff800600140f686cd033137f62a1851284db12e4025826c9bf7194432e85ee9bf315b46784df78ca219742f54df585aa0b5c6f9c05303611d1e37b87469bd306740cd821e9b1b15dc6c645fb8bf6188a6dac0271a2636d26f3c5970b522b326f0c11b02813716325865b0abd0dc60c280a906e211a2173c18b05cd351e0ab86110845322634285ee97cf02b4057802696b7351c172475b8b8e0a0a332c5b7022609a2166c18f01620b346f38c54859b19941668d9d198623b2332c2cd1986063c176866505ce0a8c0588de90532227c0d1889b109637844774647847615f412e42cd96620a64151818f113e1d6c6ce8cbf05da2144332884f107a0b342da884d16b6213c26c844f1b3e20fc2fd86470a520e1442246478a8a1d443234b5b8a22210a54ccbe7153207445ad4b31831e0b9a53bc1d516452916253830a913f0a9434382ee8eb729dc5228c890cd606040c780b10eb6021c6f481a3033a) (q (ReplayFast.packedGroup 6 0x6fc5bd4f718caa193431989b70b32341a636c67518d93dbe5bd8bf9039a29d27b6c5a11bfd37b60918dec9883193432d8edc9867306c62083c918653a5e0cf8e9699bb15e466e4f6b806a28e27b4c49f16853d5e06782049a5f3d5c6974f658caa193431989b71ec93d9e32a864d0c6d3d962cc8e389db70e1476d4f0b8cea2ada712c28f1c4934be78588b6824b198432f8c6f024a34ba7b1c6610cbe3a6e07583b88f271e4c3e88e9b0f993bc632a865b1de13d8633b82e4847f16d411f4f5f8cee152a37ecbdb177e2f2c37e8bd49d473a8c694cd290a9136266c48c928b9f2eac5ee85cf17c13d7607281089ae719d46b94d759aea118a6a1c1870cf211a464b8d428a8f19dc2a34f5b9816173c6044f5985fa0bec19e4f579e1605fc42548a791e20b1c4534f5581e20fba0a6c43302993d4e0f782491a113d46126825c9e9f07bc0ff4f4b8a763d2c2cc8f329e9b195432d80271e661664125825d01ce15ea7a5c6550c9a18cc4db859915993c0e6e68448875f027404f82fb06222b346b2824b075d22ae47b82c7115539ae7818f369baf19c47358dd69e931fcc4104f478c9a11c4220898389fe0ddc1a747758cc2197c28081f91306022c0bc414d8cda0b1c0a687750bf53d160ce81fc9e87154c10247f38fe61fd27a0c16508e13cfe22286349e7b131429f4f298b32097278dc6550c9a166431a865b1b4e092478d857a8dc319cc79446d58daa1b8279dc03b01411fce16387f29e7305fc3fa4f3789ee148275bc1851d6d22d621788b49dff3bfc0504f35830e11a2799c4f71e63147c24b461f8eb2187a74bce97004d3cbe62781469a4719c46914ef7863a370a66ec0f10779316679681fe9893195432d896184823bdc160491f8cc2195432f864d0cb607fc319819d0b3238e42808c58920b0e0429f4819920a20644044835923e20d2482c905046208b44ac491f92c208e47984905920a08e448f48359e5e20da40cc819045e20d24b0c95b045a248240fc81f1892258411689249893312466e481f903e20e2798c231120d3cbe405822f1035207e624881e9e5b021c0504f2b8026007c0504e11801a3842109c0ab04253ca6333895e9e4f12bc2904f259d2e0972791c599048a096274bc6610cbe03a474b4983811e3c22351c6a313053c86244848f0a7d39ee33086550cbe07fc73d8f089e3f233478ec2c71145260e6e3899e8d47371c4c18dc70d453c6e318844707b2097278cc0e70211300e2d6863495872b0c601835b17fd3c5e262832a9e2b19c4339895a9e2702bc0304f118caa0b047844f0f833a07fa786c51112953c2e0c3818110813c2628081f89a1b05946864121815e04840304f0388f23c0a765c3d70779378e7658de29d8f15bc7634f07833a0802564cac9098a0cf2782c203058207e2781c47b0a7d37b6330865f0cb6018420583011bd90ebe32a865b092215ec1d780269db7121c76d4f0189fe0d4a77fc6610cbe3bf6042808302f13bee006800f01793bae6278eeb004d3be61208cd91def05b413f4ec79d8e0fba77ac01d02113bce142827c9de316642bd4d239d6e16cc6914eef8cb60494776874b05fa2b340cd819f05053bb629b853b0cb60c047638acd03360a0a775c0ff027d3a2e14d8e8a9dd30ec42bd4ee7830a11a2772c1d114b13b8e242848b0a7d389608685b51c490eae22183aa9b4f09246d34ee184fe09f409081b487530ea42034edf82c60bb276ec5a10bdd3b6e246853e9a6734cc69a4ed984820b0276bc19b033e09f22ebcd030bad3b5632a864d0c653b4e25e84ea9c7314e471c4ed184920b02560cbfb17de0d9c5604ecf80820422766c10502893b2e18082fd08053b26092828318de3b1e0cf83010af2125a5cac5b70226195432d872b0dbe2e52762c11905423212745c2451abd04b60c08eb7025a1cda31ec10d030218f26dccbf903a62cba6b8c19d033639a22edce8b03a6176a5cac3f71b720e4411d857a8c7b35c423445db83762e522ebc5db0c7a175a6b8cd710e6e071473f4ec38752100a75dc0691d753b0624b8ebf875231ba728ce5103b617d275ec66b08721182755c4091d56100a52ec1d30376297275dc66b1ae12a5e52681d3152d3ae60e88b529623077c0e281d11621389671285d49d6f19c42344e6f824a0a0a096c10d0d6a1d8c09681df1cdd3ad60348c449d6719ac21b8d349d63090412e4eaf82c6108a73dc14f1cf60b02756c44507e13a6e0c08e9a950304341478a811cdd3aae08f83bc950f2d040e88a869d53090466c8ea782da0a0a725c10d1c95107e212841f02a2335a6f7c6711bdd3a9633a84689d4719d42304ea18dbe09a274fcc57024d3a762da828f0bb13a6e33a8e6708d13a6633c8d709d2f03b40bc4a8198ca04b2530ca8114c22a240ca8a388ecb0d643b24e9582ae053c1de4e938ce204b463285d4987b30f456c8367183126de32a864d136d000600083089d2307740e18b10949f016c0db405f80be06d2520ca41038e293a740c05b1d013a3e32a865f0c9a196c62f821a9d1b292c0e28b0c9cf302cc73c4e8b96a6071c586405180a601441414e89870a14fa743c671030211a2742cd19036d3a0e1ac875e9d0309d40db4e7f8dbe1992170c17f05c139f65a9854316a939ee07481789cf3021c10e4c2186ee31746104e77830e39da2fec5fd068d) (ReplayFast.packedGroup 6 0x17463378ee70e6e1ce43b187510ba219142a6401f803e0d522c6c5911bfd161e2de8408876b0ed4213456589461cb42b2858c838307040e5c58703ae072c5824bd78992198a5e9cde9004e344c029822296fb06ec0e78b7c979f0fc465c83ea85c7060c1714bc796b6031257acbc117ae0f2c57a434f8a060d3a5cdc6550c92157a5cac4df09ca32825c2ce1f03fd2dee32486530bd52dce2d08638964b19cc3a9c1871b1103f627184dd194103de3a98a24800b03f400280f6962312a424184f9184613aa57bc4b10a412b5e0498e1b1bca009a47ac2c711e9229e45388b69593085c3ae4abd8cea19ac4b14a8d97862af41ad8bce951307d46724a718a163da2370c6710dc129860be8f38875317041d44a5d8cde3c52529c28f1c9529063088da6947f17047614861831a21821cec5c31d15017e266805e85f30be41ce49b79eb22b224acc9b712b2252a4dbc287052624da4acc28d125124b67858ea48b0f2dcc0de8b22815b02b42c38f568fc324b43f0894a925b0a4c14b886c923f305c56b835b184d21ee2ed8baa8b0f21ec2c3851d1882147c76987cd8bb61f3243dc0ad00de294c10b892c83832ebc58b81c116cd1f86148887a8b0f02b43f085330eba367432a865b00ee147467f81ff040a16842c3808702da247a3f0c0ad0fc23d5a496c0cf03f9246e7a98acc91c704d40bc47e1815a0cec3f0488183e207f23f0c881015a13dc06783850fc1220605684f7019e0e145ee8b1f03fa07044db8b6e8fc307f44db85da8f9b2c7c5ee81c116dd1e4e11389128ebb014c529474d82da108a31ecb85167e070460f458f894600dc1e98d270b1d04960928bb888c7089c11a891a824b2c640e08b68815b04947a180ac832f0a4c44040ad871618f40928463015a147c23182a7032d1b1e5fc81c716f5118e0928463040918f609282048b0f1d3415544bd898e06ca231ccbf024a1954326865b09ee28fc2d086350b0e34347a2838518820a1414e8f6d097a0cbc29f8409016203540bd863d09a210a428585230f26390445b852308c628d439b892d172a256231ec23511da08d433c884d11c618f444e43cd879a3d822c3c6550c9a28fc2d086350852173427b850b197e0494291865b1e8a0e1462082851eda29ac55c8be1097a0cd4015853f177e02c425180d502f61f342c3875d0d8e068458f47d1846a1ef23e6c7d10f9a08f43f047d18d1e35cc3e84a3f8a3e065e76984f7024a065a51dc6751ae9065e0fe8385136e02be0cb8f76815b06246868f4501aa342c05680af0162040c76d8eea847b08f47b04a358cea399c69a49b7898e39923a6c2510505162e54c854794e2076459244b99a1a3212252c4c506f614fa1e6cd3b0a8d0ebe6a4823d9a763d7a0cac4f5047904961c68125136e06542cc85ad0b423b4c3a68a3a832f2c4452e8a40832b3b54092c4f70a3e07ec09285ad0b4236bc76984a4824b065428f86550c9a196c12f863518f617bc7698125032d06560fd84f7070a06547348edb1dc63c8472083af0b5a12e21d7c4f7070a07ec0ca8e690a7e147c3268349032d065628f858b0cc2032c32f80d1098e3a040bc84f7070a14fc103819b1cc20e2c0fd851f013a027c0ca8cbf0caa193431a83af0b9a0a741538495036e125c00c85611e36056422184191b5e042451f83cd146a11d45304a3f83a22a2459e8a3f16ad2a2657d8b56875f13dc1c284c70a7e3a040cd80d11da604941d78c7b02822a0e0d482aa946f28dc1554195871a065248fc2511e2207fa361c7771755065648f86c3147206542d08ed30b5a166451dcf59147529a60f48d6f1ca928ee0ff8501033a193432a8637013e02745668f65092e07e478084c5019603441c58e7b1bda111c66b8e6c923f193432a86c30c6e28e40ca85a11da6027c2d6831102491d3626381ff042e344448f46c3947206542d08ed3013e16b418884f703f612962c58e690949162e2d08ed30b32066c2638f591e65065651c86550c9a18cc27b81fb032a39a40cb83491d11162612f8f5d04b1065e32a864d0c6607ec7348edb09ee18d404e809f197e3b4c2528c7b04be09740cf8197055606246ab4197833e065a25ccdaf094b0cf41c28f3c832f09141218f331aca131409041958caa193431981fb0c6a027404f8cbf0c2a198432f819b098e12e417d8daf18f63ccc7a683c10716110c12f825d0ac23c6c00c80af00b6384c0ac826f02f206cc0c48207055617340ca8b1d16262c9c0cb85890e9a1b3a0cac195005a162c2528be08b17068435e86c30d961d342c58bd3032e2e6a25cc4c70336195432686330c6a027404f8a390cb628ec53485cd024a17bc14e82a71c7e12540db8f33003215847a980d11d1e056420c844302122bdc58f84b914e62a0c53344b9977e00b425c4a698caa193431a8a391da6049252fc25f146f09bc12e419594e6297c5348195146d1dbe016806b0ede0682092c4c707163d6468c8ac9019603440db8a53024a3bbc75f844694a7131c0da4a35949228d45298037190d2a0e01c8c86947f00bc6434a3b988612942538bc69473147c4db43cd879a28e451d83c9147d0f361e683d307962a321e6ca89079a2a0a78ccbbf17c20f4c5794a6f80820f6478c4a4394de075c5214f7994d62dbc0df8b1e9eef29ac5ee81cd16dd3dd65358b1f03b22f727b9ca75165e)))) (q (q (ReplayFast.packedGroup 6 0x395c1a981910f1d0d4e340801b090e0bb40b3835283231e1c21480bb03211e7e3378ccc83231a040c882ec85df1ea40b5878708523f647ac86810f3e02ec14c8fc903220bba7acc1290f3e33bc7e487bd01761ec47ac8dbf82fa01a46df4f598cd21f0a6dfc2370152031c35487550a5215342688f58832305f40c887b10f721ef405480690cea36fc69a4ccd815214a411b84d919993f663d48fd792061e3a7eac277036d36fe11b8c9088c319c4230416b8f52008400a80a102d535be33784d9138d05ae10280bb02d61474661838e82d73d0c34485331b3e0b5c248801b091a121c6c58f6902c6059c0b58dbf18c6184c6b74edf8a5235ca1cac6811dbe3362088c111072a0fda05dc53d017530ee00d8487038217cc2df81b681770bf417f80bb06fd30c66188c17079230ea7e9c2fd06023f4608d84048c7702ec31d4fcf84823ce27e6c575076d33962748ce49f97144451d4fc985323da27e3c8230466250a7e2c8270466251a781c297052621ca6edc11b1bb53b0631786290cc53a46781844c971b12bc7d74b7d8b4a17c2584c24105052ac61208e34885b10b421a88d68d8f2df474886c6953f2c245c6835b153e06ec7604a9f9562074c54f4fc388f214827e0c4f709f2198a7dfc10d051e3762692c6891a493ef604280a09f773e841764e3188f238c27dcc01100f139e673c80a09f6f0c8c764c5c91d913ed62cc8e2a9f6707bc0fe4817846a205a7d8c23312b53ebe566849709fa31527d5c67b0be523d627b84fd1a8922a645c88f511513c066de8f011f553eb611a823310513e8e7d188149f57317410f4fa983e607fa7d3cb3d169e0f2c572459d8116023428445918b22167424b4fa581fe050a4a9c167028520c64a988309f3f36f462e49538466254a4e0c68113812e1e56a83c915b9132626485bd0655240e15182e688c7118c481822b12a5201e4038229044e205a403c9030466201a584cb871612071c5a04b8783a606ec5c34b8d9f3e074c0dd8b8c9f3f2d340e38b0a9f1f122c7c74ec1838e2aba484c2fd06463b023b9c7731f3e24227d1c23712913e860b382229f3f08a4113881c9213203411989089c8f391c0504b7d83a62df270ec4af1c393e76102808703fd3e6e28e81fe9f3318c47004f978c623c9a0eec1dd039e2d4a7cac67b0c66194c6ff4f938162088a7c8c5bd080d2bb611b8aec8d671acc0024e6f8b9239ba7c7c1f315a13cf679e8d0e9f170f5c7c54351811a0de41a84f8d836e1c1c02b8c549f1715b420a83bc9a1716fc6854cf7848233da7c4c235046e20827c3c4a90ab21482186c3cf0619278e20a8df8939f26ac4e781bb13c5364607b821088b7116c6c84f859b1a09327c1c47d0a4128e611c83ae923728e448d4e4b812a08124f7c151075a1082239c3e102b712cc18840fb81b627bc23980fa819300f472540c38186056c06449a39356268c0e289ca9f0305a40ba81409eff05b4160472786b21c9a7bec687054a0ba27bdc1c9039a17627b4c68905d13b463058ed09a53063c44f4d179a52345a19fcca3067d197e32a865f0c9a393464e4ab78b7e17ca3cbc675156e2fe23cac7970f2a009a3aec65b0eba0a021aac4fb06a92d9e1138b669ecb194c1604e9f9d3e05e23c9c79311fe08ac4a44793846a1e4a7aeccdd1bf20962783cf4d1e0d3d5e25485210907120c23d84ea88ff121c23f84ea9ea7122424084ea9e9b123c24085209e87123423f85209e7b31bc6264f398b7e09fa799cd070abd3cc614d8d5296cf0a1c0d28b669e4312c47004f1b8086028278ac15101e53c46344855e992f2fe464b8c429e17059417745a38b7a100a2c9c5a30b26125a77ac2d70a76198a761c455089e234a0aac1551d85399e01d8e6698fb31f466e8c6e9ddf0a646634eeb82ae18441604a0394360f2c5014c6b8b7a31aa4f9c9f30ba53b8e25585ae9d170bfc2578e8a9db701141884ec382a2009a6b4c2a70289007e00f84968c1b055c6b4439f8c12183424b410989460e7a048c09106a9004e009802302113afe0078ef49d1f12fc2e084969427010c509400388aa114400149a7862a269a745c4fb092d39960198e650e220c2273dc45508a2020427a831a99cb1a0c6724343862a2812001c70b0d221c4c37d834300060c22732c45508a23992736c3cf143933261ec8cf0887b1144227843c873f0f241858cc908a2114c2b1839e9ccf0224013443d8c2e10f21a0c45508a213c41a0431588aa114c18a4e6580fe0d0a730c03707960c1c66483a188a2114c06d83a09c97039c0134cd38b7a334a6f6c04b062d369e34082e8990b10641de83b90b82366a036c06d19090d1e27883469b4b3a946d283f89b131a146794d6785aa16fc3314cb38a2e359a4e3c17d00d232ca271c093138d137627184dd092d35d62e284089adf06dc13b8662816f02dc0db4353836e318a059cc5d01660d4a2b8c5750ae2198a6abc5c10cc615d420540b3816631522b4c4c3036d08462b585690cc502ae05582108ea719e43a94d49831a19fc63e8c6f08e2110466e45bb8b7616e424b4bfd8a323cc22a5c5290a952d6e0c18b5a97eb2fd45fe83c917dd349e08c818d0b7e33dc150814304a63222685c2a11aa533962de85ea997313a41d14b5b96b6031a621c2391ec11cb6270872c97f319d4773434d869a0dfa396c4e71941) (q (ReplayFast.packedGroup 6 0xa3c0958736800f1e241c58006803f19fc6c0401382ca0a0a003c7b90f4a067c0ce80071a12004c3db867904f6113c0f6801f02961e64167819b0f421eec15782b10a5608bc0ff8b650a163664131823c803f008c009814b033e06740038d090f320b3c0cd87b7089e09ec33c81ed0f421e743dd82b10a5608bc75287330e7e1d0c37b85b11de6324a009c2090f3a067c0ce80071a121e840118013003e1ec2009c14b0f6e09ec0408799041608342278007059e067415981611f36004a13dc187030a1e943d48784802719e433886750f9e004c3f242098f6e001c787851d0a1609ec3cc87a5030e1eec295822f075d07b63de80068297001c0a58cbf0f11052e3d28007033a07fc28e850b0f32066c3db81870f76007c2958b1316be06f411e40818f32067c0cd819d173a2e841048b7680471ee43d240078f72001c729819b0046020458381d103a6295419d8b8281031e640ce820903762c52011c19d03fe123c0cd8f870249007e1138798800f1f040cf819d0b0e0ab43dc87990336052c3ce81a50f4a089c7a2801f16ce2c145af8b65199e13d404081ed0d9e1b2c57486d90d7a09540038b74803f00543cc8227058a06942498481091e066c2448345003e0b141568493033e008c0cd819d171e2c2c5b18b790c3a186425084f317162e4416f8ecb17110d167098b6c800f001c39e42df8ace27dc36b414b8f320b7c0d2814a85bf161c3ce414b8f720ab4162819f033a0afc2fb82bd03362d840b1814b0c921e6424087a50f66089c336828705be1bd437686ef0dd632a43ac80ab0c362e0431086230bf215f41a2835904ba34dc5bf461b885210bc23887b68b0f067c0cd819d057e0af43298ea6856b043c33582970b663a4c6ec861b1a6507260e48b0c84cf13642a64013833e0a94154825704b2169c00942658236161a0b0c2b504ca099c0b047c581522d6a3b3cda30ecd1f0e14984d90e911efe0b982248603060c18047998f3235c43c447bd833a3e6a3dcc19d0f523cac0fe47b183362da213dc299033e066c13e827b0c963c2a3d4c19d197e36747a681fe858b055c16246b5833e067468446478ce62d6a2eac015123504ae2da810d0d6a1b7c3b1812b14a6175407a86468b3f00542cf86530e5a37fa3cdc1870a521d223cac0891ab91e3e2a9855b04211e36253849916451886336862105bd1e2e0508d5d00763782162c19f033a184416247899e563d123c3c4270842181422640c9802a05cc05a80b9028e03240a14783906208dc40b47819f5a3e8a3a4c67715351c5e25485208d9b128c18546c79ab205bc434469d886a1a3a343c6831c290cfe295833f1ebd187e32a863489df16fc14044958c0e33fa248cbe50e4e2f32246c6530c69121e60f8acb06be3042175c18b05d511fe33f8860874b061464843078c3e1cd2180c529147106662b3819885ff13643a442fd89361b5a17dc52914690bc62df827c8333037c15781990d9a333a0f4c45308a20e9205dc00b0e2e0c6a010cadb0176303c1b08ac68037247c1788c0f06be2b1a00ac01b004207a400a8aaa83d30bfc0108b4900fe0bf41ad803303d2026c18341e985fe00845a4807f05fa0d6c0198301169e123417d8ce707922d445ab81e901360c220f4c49f09322d545a986311f0d008617e82fb05fe0c0423a81e907821b143818e550f06008448f84870d8e0bec17f80bb15b6124424682550c6238847c38f430d0611fc0e98c3a890f0c04243835b15aa0f2c54e40218036005601080151905121e17f8301184a0f2c57f40bb86b202ea23fcc2907eb0d6c56c42fd85f62efc17d8b3d05f6006c0e9833b18310bc61ab8365159d05ae59a81d114f502ee1b38ace80f71a1c174404d848209f413d86531efd00961ad8ab880370bec17e833d004a013453580bb163e0bec5df802f0036121c0ea81bf17562dbc03d89c5174902ee1c685590f1613bc5ef407b86022f542b382fb177e121c23f8c9d0b9a2f841e48c86809b009417e82fb067a013423f807b02d61ea469480ba834f3a340dd8ee481771e34115878880f700943e8804d871a1e1a012c2f1004a08cc114816b0f890096535806905f62efc01782fd1792012c17f8bcb06022f544f289e105e20cf4012801b004200543c087951fa61f541fa804d07120e0c27485590fb21f4c3ee8bdf030a3adc054849f0e661ce4741869d0d4e1bec03d80c4809b006c00a82f1004a29ac03480210f2a3f4c17e82fb067a134423f87db034e0aa424a87c90f522dbc143804d0306325c0d280bb07021f1a178c0bf05f6008400a82ff05e208cc114816b0f351e0e17f830106ae0f0c61246c7970e0d6c61682fb05fe0c0460783c9184913be17d82ff07f32efc1ac8bca85e32efc5e5835b01422ae2135c6530c9217ba134c67b1db9069e17e82fb067a11fc76286c71a160e3c05d8d10809b19dc178818315e2310c3e987830fbe1f2c37886f3022616dc39586df0ea20fe41fb826904d615342a4804d034e159c277850f0e1d1b1e08c82a11a390d4e57d8c1d16060f2c61a42ef8ca618ca0e0c6c7038106462d6863882d705ac16687a882d71ea40b582ef04c21e1c00d84870322330c3dc81b718c60d4c0b3878f054639721a9c12905f60bf475a8cef0f7e13a419e419184c206443c380bb1fae04a43d887c30f7a19a46778dbe8323) (ReplayFast.packedGroup 6 0x2d7a434c1a5015510b6463842b885a10aa2fac8690be9323e10885ae941f283c6ba83b48b8b171426743238b8a0c8a646c14914cd017602e811b06551206247848105552ee614b8291117521be07f8140832f065c4374b1982f20aec3314a6596322ee40ec8a6490a312fc2e54817902e2142643c67d0c65320e2bb825898f325d434789428d6f2e3c6af410d821a1adc562495382e6254a63ac17318be088a634cb8f05052c3e1fe8662838b07440e28b0e9857274c64e4b5d939e198a538c66f0bb1129e25184a714e22d72044c08906fd2f261ab8c2a8bdf196c32685ee91d70b4c33188eb17913196080802698af16ec2f546878b761a1a628c9cf18452e1e00b8b8680b3016419541778ae2335a06ac16902ee0352627c42f11d9310e6128a0102b130ee1398662984b0344065817898472e3c3314c0380ae06da5b1c01716c52ff66de838e97d716947394be7989a0cf25ebc2070f320b5c3318223171e132c0db4bd381ee06da5e6c193055609d40bc4bc98c160ed25b1c00d16c5116e22d85c507692b761e98adc86470c8c2674ba1867a0e0c6874b9d863a0cf25cac39f1dd12e460758cd6971f171c2e183b48b2705542124537840e1e6429d85370b2639ca5c6c67b040e1e642ef8a210b21140e2818662824f05e422d81269717177c2f28662971313f41da4b87803a049a09fc16702e62b5c09f4b83811602f25c0c5bb0bd92dfe7ad8bea96f32d9c3298faa96ef31740104b6f800e19f439e863296db132c7ea4b6b800e19f4367855e84f3068c4d589bb04f228e41da4b699a1e0cf25b3c5a116cb19ec3194b6380321dc25b0c211137609725afc12702f129fe0e981d114fd2d6e2dd849696ab18ac1084b4f86fe0e3a591c13d026a280258ac4a9000e137c344855116290e8e1d185f1095e16ea58ac9a507692c4e1238026962303940134b0d85a6091c5008026961702b424b4b0781d2049a582c5930e092c0e11a822b12192bee1cf842495d30b4434489d295b703ac0134ad1826204dc568412b850e06940954ad985aa04640bc4ad781fe040c0b04ad5831202c40bc47858f0a378a568ca011ab92b3e33f8d308287063408d8142959b05841124abd80b6015c0bc4a2d87b228b254dc4a31a5929de303863494ab166c3d84a538ce23a746328fbe9487023c0bc44a189421c5a22bc3310811016622b80588f73115c3dc47b788ae1eda3efc4570fbd1e3e22b878e9473115c7e04a3588ae3b02515c4571d3d289622b8f849443115c77a4a1f88ae3a6a507c4571aad280622b8efc8ae3115c2b8421188ae08424fbc4571621279e22b8d6693c3115c63c49d388ae39324ddc4571b1903ae22b80ea8b1b115c2c649af88ae36a24d2c4571b1d268e22b8c8c8437115c10d477d88ae1df24cdc45716d524e622b8c22892f115c24b491f88ae31a248dc45718e923ae22b8c8e91c7115c62b466388ae198a0bcc45702f121a61428a771ca2290a41fc2930d1d1c162dd85ee885f23ac217445d99b216ba22cc2950ea5115e4e9883f08ba287c22b84590e0a111a430c0531a9d20fe5008337135e274c0e889e68d6711f427544bb852622aa06cc0d90975195e01b86b2897700dc25d464f852624e217fc5b30cde0bfa22ec83f0852117432b864f1805117622e845708b2231c217c8cd085e231241fc45d08b220fc215c8c50856230222ec86108ba283a430c35714020cd422e8a0f06ae28044308337135d21864cd8a2488bb288422c845d195628ac1b489ba907f115c22c843191b2231c21888e890630b4c22b867f0c0e1eda29ac65b0c9a14e429a85a50bdd205e41f82c710811f962dc87a48fbf003c00b808f00f204f447145a58b4a16541da47dd80be370a3edc36917891f660c280c48a9b19d42a647d58902050202cc05d00b1139e27384e1076918460ab86111db11f4e0ab86111a8e0eec16047d18b7e09a207bcce1098603da3e7c0b9004d1f2e14d8d408f933a5466c470f8e1e0c623e3c4890986130403080268a5b181431942138a5a084a3e0c3d919b51ef621f847102ca37323ddc4391f951ee6261819b0956178c63482110a0a0ed23dbc4c517ad005600a8ad68f6700547d747b1802a2e322c8c0150b211ea600a8bfc8f4b00546e047a1802a3d2a3cec0151f1d164e00a85928f130054733439f802a0e7a3c2c0151d1d1dee00a8f3282ab00540aa4771802a2f4a396c0150e5903f600a80fc8b7700542dd4743802a35aa39ec0151729137600a84dc8ddf005465946d9802a3cba36bc0151d2d1b3e00a8f708d97005471c466d802a390a32fc0151c81188e00a8de68c4300546da461b802a2f9a2fcc0151bd516e600a8acc8b1b00546d64587802a359227ac0151a0d13ce00a8ad0894300543b84497802a32da249c0151941123e00a8c50890300546274123802a048a013c015004d0ed600a8496875f043c74c43458aea105c1df430d9cde0aaa16fc4e90b7a0e8a0a5c47d029504b6338812c8103060c04042cf93563642162c6610cbd0ace1ad8e648563061c64b42af88fe3522147c29d1f9d09ee33c8f3484c726944d1420d89460c32036c11700d9082e0c18c4282a305441da42098b7216320f6c6791579058600a82070f32344a0a5c4851d8d04b6147812c8257060c35286a719521bcc3bd863f010308b417240239d0e))) (q (ReplayFast.packedGroup 6 0x297a160cbe117b62efc1e78cee85770364160422d8576001c15582d5006a07f4116879303e20b0401e848105c300f4037802701c634b2160ca5f0f990aee01a8781045b07f404884fd15ed07e610a822c83cf0f041dd41c39b722eaa085c0070cd500d610281fd071a0cc464589d7067613f428d80070ab600d462b878f0b7637fc0318389066e0e0c497805300f2004401486ef096e0e8c14285cd18ba150415285a70216335c0fc81c303ce3e9c0e98c2907ea30620f3ca8d163e126c26d86bf0341070e031838d07120cec19b83830a3a07f401a85cd09fa001c1d182850662322c4eb851b0ab6315c3c785bb1bfe24bc37784b700a601e401482a50b4e042c0088cd703f2154c5c581e71be607bc309840d18ba15040e188490e462b520fcc1f901223e9c53481d3183107e64a1897512e20ebc43a410b871a0cec0fe84fd0a36001c2ad803518ae0e8c1528c8b13ae1e3c2a98b8b0a3a0cc42dd8dff00c60e2419b838303ce37cc0f78613050a317457084030216105c00d884301223f1445686791e3e0b820f3c00709fa0a741d141c388ea1a4c34b4035871a322c4eb851b0a3a154c2ad8337006a3da40f38c8f0782070c3bb8b2e838707f41c68c8b13ae154c28d855b0a3a079c647878f006a13f419d8331000e2e3c33180d91bfe37640e141e783fa00d47b4838d0676079c3bb825f125e21ea0f3c51b09fa0e340038b8f04be036649787b2806b07f41c68c8b13ae146c28e84fd0aa6156c19b833b0662001c160878f04a2323c12a83c105760aac6c5816302ca283c06c80351f7637fc7b281f8806b07f41c68c8b13ae147427e855b0706317419b833b00a62f4c6f9807903de00440148613081a21240f38723090e2bf45a08acb068a00d460a472383a62cf20f3c47506be0d140f38697954a0d6c55741e789321a5c185835b0df62a8c554872303cd212642489f9068a273455a8b1b006a2ef206cccef15aa074c59e8b2b01b22b9215dc1fd071a322c4eb85530a36156c16080070f1e1bbc27e838306760e241988299171e2c243318dff035607e477d82bb17992a9e54682fd139b11d44e68b1c85fb2c6c5d182fd17790b060fe84fd0aa6156c1c6833b0662322c55382ab1b16058c556892f049e3eec0fc89a50582194c6ff4aad8aa607f427e838d1916275c2ad833b04ba2ab46cf8b299be61f3256acb5308ea3062556cc8b03f228945b18fb8954f07f41c68c8b13ae146c27e85530ab60cec198800705322e3c584803d14be2d846ff4aa5982211d45a6469389321a4a34bcb3b168e2ca424c869706151a4e349830a939b11d41ad8aa0890f0d7c23a848686bf27345538b3f06be2a92553c35706b62ab24e6caa716760d945a54025979600945df46af8d5e2fba3d9cc8b007a01e43a1824f00a103260b380c88f63001c3d9422d800e1ec2095c22d0255128627c84a08bab1ad42ea47a59bd21e923d0c0070f411e7623d879c8acb0f4c2b2414b8916052a279c00709e5182e3058d80837b06f44e64a7785ae2b52522c68114ed182601c8a4482a318240a840f7834603da05dc2f701750cfe117833e9a5719bc6f84c858cde34aa07dcfb71b8500d601a80fa81df03bc64249f789ee27da2fcced70bf11b3e00386ce9c2b08cc3a94dff8a36001c37784f5099d2c26155838d1916001c03c8481009e014c6318b089bd705b47684de7929625342c189429bb3297c10a81ab14a910ee21d88f091b3357c46c4c8b801e322a048cb1f14d22efa00ac507012200526e9c0950012372650080a08c9f193c495828d12a91f7e04587de92a72b5c4a94dc18076384403c4dbf83fe081401d8f2c9b6b299453fca7f148e077c59c448f84fe3b5c2474a919d722a421eac427084a0f542264dad8df60c2a6d4c1cf14d525761f68310832f065c148829712b92c265848e349b471134224841907dd048609085868e873b5c3a14b2f965e11d45f74d9d96b616446fd4d99812205e24e5c0ed02f1070e0fe8d991c6906f64d581bd0386272a431c291050e218a5bbcb77040127364e689aa8bdb1a0c2f64d998572095a6c8c00f1c69363e08d8d9b0cba283a498c93110e5363614888169b03092415f4d718c7214b42234851891614144288662951f30dc5a881d9151d35ae6af86f881fb001c07e85e719fd359e07e8c8696e3023c0fc41c5838a29b45b881bf1641357e6e98d5e886f10d421b4bcf87d603ac5e74d658b361bba335c6830cd5357e4608437886e23326abce0304b935260fe8c5d0035351e21c88bc9a8314145f5c9cf127119ae5f5855e860f19ac1838d349a6716f47d54d31958a37247df4d2d81a603340bc445b88b6198a689c9cf1a11344633e86369a1316ec62b86250cc527364ee81bb1399333e6678baa94b713941da4a4d951e2d440e88bda838b071452d81bb1499341e0d38f7899df2efc3608b1e99cf077c0e98a4a99c33c6458f8475177d333e53a8ccd83a22cba5f8c1d308ea2fc265bca69175132ce4e7891e9943181c6434c9d8c0a198a606c10301fe009a5f5c52f0a622faa515c16d160e28ac12e4a5983aa06f452c4b5f834606cc07bc9ab01ed1f763ee8e6e94fb2cdc53e81d918190eee1dd83528bbf177c5af4c9785aa123c013817901da0a0a648c02713b20542048c155012124c6145893096bf28e42d249a39346) (q (ReplayFast.packedGroup 6 0x1ddc4ee454f9b8200c2281c5ad04bd13fe3428ab6892f10641df447388e62ad43ed8bc088e711cc1b18365157d11ce5f28367157510b641189771286259c33b87c487eb1a0464e43af89fe140a1aac03f08e50bf65108e8104350b064f38bd2841308242dc882a83f3006c216847882af001c24b414f81ca3d52096c54f141d03ce5ef8bcb06c22ae2018c337006103661d7852081a719ec5c040cd997a0aaa039c6850bd5013e51c8520806b19ec31a4031840a013c01880351b4e2cc403d8f5700e50146148828710d5013e102833b009e00c40ee404f80a2013a03ccc5d03f9013e018803519160b040668773009e27641bb8f0106f2337c4978d5904be095c1dd859903f1013e01a833b0062013c0ab85f0809f03340188079009e1aba066c33b006201e401a8025019a2df42f885a11c01033603c80310676009464589d906f20ddc1aa84fb00e6147c30280cd1c6a184436140cd9b7a2d8c4978bd70c56097a039c0350776097c49781c080df19ec382404f83fa13f401a877305ae001c3bb804f07ea097a027c03d01b2196c4524031840a0cc4018829905a201e401a804f00e601bc166818f197e3c1c0fe8cbd077613f43258649019a148400a847d01a60074544808f049a268c12e840300360f6475f40d3804e38d46f180eb11c6091c0a78a2b01e5013e027803105320a9401a8c8b05fa27640fe812d1ce20de40698df30bb50bf6027833100620a641528079006a330c096838f0c7637cc54f412d83fa322c16880350e8a12a47ab8ed3097e1a0434986970cc5013e03c89af00f2013c0188035053201e464581fd19860e3c012835506ee0de40698e351dd609441278ce081a713f411186931f86338a018c205025a00f401a80790062055c17e829d067639cc452806f01a603341c2874303fa317454f45c784121ea2096c03500f200c40ab82fd000e0cc414e825d067604b4039806f07160e140fe85e507de168c58389cf1a9234b40aa8446825b00d4160812d0ee50bf602882fc809f013c0fe44db8a3e20aa17ec079135e0cec1608c8b006201e401a82fd09b6093c71a8eeb06aa009226dc0350062055c67042fd82ae39cc14e8771007a04b616b8e7304ba07f427e81ef144a093433d8f8280ab136c11a82fc806300c403c805500e601bc1c28b77019a034c01a833b0556001c16a807903fa13f462e85c7025a238c013808f1a5a09d454f46bf815a28d22e3c2d5095e0eec3158625171e02b4331412d819a034c16a825d14be09c41398d2d011e325a02ac03500620cc415582c1025a0154102412d807a093c09640558ee6370c02a838f1b7a06ac52f89130b320eea02ac773000e0b540fe81f300aa0fd625783bb0c5618943d08c2280ab097412281e705761e0a018c03100a307f403c804f870a3174012403180f226bc64582ab00f200d40278055007a093c06c8ceb00a20fd42e385c9078238d44958745055a18443e08355151a2a9c35f803080ab0e044ec89f919c218c41dd404f8582322c00382ab05aa00d44e6803d049e036401380510cb601540278e34939b07f427e8c8b000e0b5401a838f139a12bc1dd85990c5618943658c22939b297c12e8dbd156126be5df8ab906ce2f7a495c9f90702276215bc2b710c738dc126422d83e608b235fc0390d7d211e1c58780903708dc40d483989c63bac70d44db89b622e2096c0510ee5047e2048403023e3e2a03cc12d040901461608c8b00f21dc432d80508d67121435943c3878630d233cc86312560a2c423449b87de0fc41df84430e2d121e27e8f26825b121c096883900f600d419d85f116fa168424d8f2709fa19e224dc12d107200d403d849a9227001c74588f58c760e3a46fcbe1177e0f3c5ed4839825a00d40ab8838914b322c16087710ee5206e11a881a90f729a41e78b5690932ffc5348b349073121c09682a5053a00d441c806f067603347398793044623d45b68ce31eda3f0a41cc487025a0a9401a8780905719ec68447439bea37cc47186208bcb06740788e030bbf07d401341578b420eea027c03d00f2013c645838f03260dfc4d7815706a90b1e45288df058e22c20e1c5e50bbd04b60e1812d16620cec0e1812d059a0a645944479982e29a45a8425b9c06096a174ce1d04ad04b60e181fd09fa11e46d38035025a3c9c12f41f983f20932096c1c303fa11e4174864b191600f44978743025907760ee8db88f671ecc1158237101d1ece492822910711a4e34086931f751c8e2dc82228d7f00cc550447983860a640fe812d838600d466184fd090e11e4349812c8d2f181c71a4479806a148423c8ce3025b2ff409646938d020b04168892f1be62b244cd8d9f144a189412e412d8d26204c3f5882b025a209a349c229046e244a33cc7930cd723d46a280ad0a41170e6e7862089b7089c44642fd84562212018cab5163600c417e41f9835607e20e1c33b038508b60d583b4838708b43f081c2845b0cec116449b8f02121e19b809087eb170c2428d511c6a37ac14143bb9e4e0ebe27e81fc868b122c7c142c1802233a215dc3f107de10fc1df422d85560b5401a8007045a12bc0fe84fd171e13f4793862b0c4a198c56487cc845b001c11685190556147c5c782d5006a07f415d80ad146a0cdc16042e19196136446442c1800e0b541608793016207c4111827505c2) (ReplayFast.packedGroup 6 0x2fa2158c33d0cfe2cec70b8e3d08b507e634981fb056207e47318d0d14ee1a320fcc1f90d190dee3c9892a83f31a4c0fc81f1015e0dec19e41f98d1a1a4c0f782b1016213f419e81f91e4e113441183c51ce6088c14e8c4c83f30ac434981fb070a317419e80b11cc6035427e819d0a3e131415580ad0446373c26681f90459170602f833c83f30cf419585c10d7e2bec0fc48d784ba041454189a285630ac432d864d0caa198453e8e7505631a4c1588e0d06791c1658d8bc303b2299a158c2b10d1b2d4c19e42b18d2607c419e82b117fa0dee0ce8cad1a32133410a89a314aa0972158c693067a0dec5fe82d709fa07ec626829d0d1a0a14793838f0e0a0c741e7844d07860ac230fc19d02de022c71a8cd9048e093c02387ce86f70e3c30f869303f6067419e8b2b1c1a0dec3d480af1c2e2d5470b838f06f60c841428b6d146a235c00d878111bd187e349819d09fa187c1c7833d16560c841bd87a913b2097408381010c422d4e02f80ae96a30d1471884af1d163cdc1bf49939c260dfa0e1ce31038638aa349c0af03fa2d443498007067a34644c980cb01a2017c2c384af1e4a3512349c1fd16a2001c0d189ab1a32032c068869296a32d440574705834626ac13b870514bd2d4619e838f19be017a5a7c6af1d9d2d36312862b0b3226224c9c33d00be337c335838e8863337c734838e885710ac21849859a8e22b24a8c8a91f1208dc3f9482f8f52124c2bd4301930a20bc4a883011325252622688d9129223025a5c29d17cd14de29b8b4782c23152590cb2117c60764536461b8c3635822b2caf3174a2f842b28bbe94fb29f419e47678cde13643b385d29683313479e83d914bd1d5e3aa87570e3e1bdc4d78b3f87020e2c19e88af1e920c4c7164b39967211d46004b3b87022da225ec05f036212f402b837e961f06c43838d18921331344848d0e95571f3c1bf43298652370a3e7c0b50f9d29f651c84a50cc5187e5958596877f193430f41eb888a19fc0f58ead07d23cfc43a8165020218143008cfd077d2766127814a925724ac3a988c692932aac60b494781d22892495c94911fe24ac4a3448d8c9612324cac6250b321ea44e98b2a8b8b0ca42e2498981ee1ea2203cb07080d161636684a30b0925d63148a350f6e14fa20bccc9082e2c3c1e74419800e0aac3e08ec912e9086e718844b036a106420b821a92eb0aac71789b718a1255e4e9874491af0e3c1ba82b180360ac2467cb3b180d21d6003851f092618d2419c957132a2624180883290470b1c46c8a7c86471954191435f8d160e044ec882306be11d446d88dd09b23002411c42d104601a443a433f911222c446d88c1119e0cfc46b46c192ea1b021e7c57119b50f0e1e18c30878b0f3c59d891307890f3e6038913186d0f1661f83cf18310f0e1e183cf07890f0e1e18c1c96532ca47b04b3b98160f3c5ff4adf8236101c3258b3a8aeb068c62689ab0812192c09642bd93fa337415f82bd0aea3a524bbc4d90a9125d660f8adf06b630ba4a1c4d919350ac64ba897712860ac4411412f80d204ba595cb2b06792cee329865b08b52cbe68c81b096570c7c1c74b299a761522311c4af0a32188c3b84b13854e00c24fbc9f70e2d2c265ab8a6918392c1e329865b0cba116a57fc29b00612ad616b838f0a2618ea1e2c3c518252aae23a8aab06ca2d4254eca9d06b62bfc1e98c2c8a2713ec1bc8d9886130c2428942dd85ba29660c287f4934b269455a8a5895bb3e746ae4a43971e354a112c08b148504fe09f822494b3269452c43af875e3262563cc83156102260418088947b28f41e98a94953b2b7454e4667950a030456345db85a2176a011c6670302008a184c6ff06112bf63388d8695ef06143f34ae195122c4c15f42c395120afc12382c3004e05b40b780608b5338440da45978b2e16a41da4a4f87de0ffc5274ad5888a0642565c007092633fa564c571076d2afe1088ee2957b1fcc4164abb8a66170a55bc007045a33b255ac1f707692ac612c8e2704bd0fe61fc8bde926301047234177888e05dc3c3425b84b60fba028c05112610d5e1ab8bd0880310045c84aad971e06ac6a9405d80ba0cf2554c11b1b8635d40db4aa78a521eea2d2c19d139a1692552c16902ea051a551c32f169d24be0b38c9483b715a40e441d5999e24bc66781db03a92a864e983b4839307247b94a8d895a340252ec359184d29666c183b4949f0fbc1f883fd1d21292e2618f8c9457198c3db85ca84fb2e3c13e4a0f9dc21c1a035c02f00d5277625584ea939b1404282891e84d32d9c32982688f3f01a40be879e90cb0a3443249cb9c060fb24e3c54b194638b24d7c17f1ec1268e0838c6483ab29ac0ea8b1e839329640e44971957a353a265cc6f189a100c20284cb149d24be6d48a4a925714ac6b941c98392292a489c8a909b21f6a455cf6105ca29744ce48a592f2250c411887512e219cc4e345af9f6a16ba435c5a11f291b0660f86c116b117ae68a86348b5f12bc2dc85af0a321dc22e3c5eb0ae2139a262c5c7098a20aa26dc51909b51f6e45588ba8f83091479447718c56189462847438a7a3c5a382cf270d1a28e224bc3f1092e0fba213c155084d1abe4e788e28a9f169c1f840318062033c2a74697800e161a349c8e30b0d1846443822b119103a607489ca86470c8c24945db85aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4b62d681ea824f006c0238007071e00c409a813d00ea01c409389cf0a25049e00d8047000e00d41c7803100e204f403a8135156a0dfc0b780b50f9e006c02389eb1c6a181c6f240fb800e27ac3c440e789c607f2023c077006100d6198801a80530f5c704401b824e006c1c580e7003614646618029000e12a42f382c505fa0982014c0471c2227ac0fd809501ce006c0038cc30cfe146430a84a901f61784270872d006a3cfc2208029025a00244828662825b0a9c767402989ce15842e6812d0f0605a42528c8d005216145938b75037e29ca096c16905ae129410e804102e60d4c1dc832f025905a614e8bd881f7011c0fd801b1986039c254850b0e8a31c476984bf01f6087c3b9838102d207ac19f416982d6237a07dc67f159e18140b489d2808f039c00d8007008e1cb427085e10cfe14644e78663120a039c02385e1003619fc003872d03fa273c33182171a0d011e00d80e70e8a0e0425f84a91da631c40038cc30a3213440fe8c5d02ee33d415580470ee203ec3b988df03d627e44524177897e05ae4e78a348037006c093c0e7139e27da066c1f90445011e63a8283049e090c02387a48037006c34082ed019a32fc0b380e7054a0b4425487451da6130425f83f513260e3a066c01b0d020b4407380cd0c4a30aa066c0e700360334340887509820efc0938a45197e0ec41c741278952340425085e70069033600d868105a2039c31489d3054a1d1200dc0cd0036001c09380e702d6179c396803482d7001c04f809d18e21d1424084c1097e3c4c2c380d10196325c43782aa819b006c09380cd01cd055e0b58bb482a32cf40e88a84819b055c056862f0c52001c28c84a918a21c1c00386290c5e12a428c8c510c62027c04e8095070a0cbc7118785019a178449c84e70012277c0a883d90af5033606580d1000e027c04e87450902033443787c682af07ec254866a8037049c28c80e709520a1406a8d0d1cc6006c35a860715a633640f781570c9617a4317862b0e8a13041c28c5d081234f451383e9078610ac049415793a63a244d2401b824e035407384a90036178427080ad02ad006e06a84a90a160a1463887451da63d4c25f8f93146a006a049c46313f231e200dce3503fa003c00e80930c3634bc00d837a82eb2a541e48a8a82a3111c0a88c911e2605b40ba8176876336f40fe8e350cce16a2093c12701ce10c4003851909ce0ec430381fb1b010ec6093860705a6039c2188939071e14f419780070a320ec42734431824e039c2548ed31afe1dcc16986070e8a274c580862b097e28d42608c71071e10c46ae8ce0886307f46bf8ea90c3e0aac1bf8cfb196a1f4c27143b19da229041248599076205b47948ef10cb60efc2048a2c876307f430f8a410c85049e003851901ce12a4093829b053a31c43a28ed30d661dc41d881fb043e1dcc194c9eb0982001c1c783290d7e126c08385708763039c3a284c10d260e3a093c0e7076238442b489eb03f6001c28c84a9086217042f382a70e5a13842738193006a049c3b986bf9d9e33822e0c32f071e27ac00384a91da61acc155824d0b823e0412e862b1329170600381030ae31e5455543b181ce07f40038519071e0cbc34985e7054e1cb42738193006a1afc6de85c11c6a2e1c51f8447076215c235fc7071c66085c49c469383fa12a46388ed30cce36f430f837e8ccf3e7c70d464389c60dfa2eac6f7041517060fe838f065e36f470d8e350eea16a6045837e824f049c4ec8f28824f18bc70889eb000e1ea42cc8493049e35741ec8085010620bc778865d024d15c670d8b710f0d132e3218a3a898b239442788f711de043c75d44a582c208721a7c237069d121e1248e3488f306cc057445b846e345a20ccd5707dd105e04781fc81cf039c14c83b687ff11343e9842b17262f6c0e38c36876f0cf462680ae86bf0edc1a9434f8452223217ec63119e9086e2b8841683f32b5c6aa41c3995e088a073c0af01ce0a6c5f341a983be074c52440e781ce02ba0acce310b51039e2e081a901ce12bc2be81a3135605647a681f90a160a1419e8b3b071631342e481c3009e0a741a783c104362ed43ed88a906be19143b3421b92a20ff20d4c0e702b2121a027c46b009d039e5a581f90556297c0d4821b02b2142c142833d07023cf407382fd03fa0d3c02083c50c42148c1af83fd966a11d45ff435f92261f6c45488170cde15143aa87570e3e08d459f42fd83f20e2c1c082ab04de086c0ac8f4d050a07ec0f781f105fa235c3c182c706bd086e5a581f902b20aac13b827503520cf459d838108d611b42658b4104350ece4f5824c869f35ec6bb847085630ac40fe42fd91be233c6a48abd08f221ec33342b193d63b3a104c7f30ffd06562ea8d7e82b307e4003833d0a32147c0ac8195094a08242d082618ee20aaa104c33d0a320654252867f07161dcc1c080070a3e07ac62b82ab05aa03ec5c78c5112ea18147e6834f0df9065600385190a3e0b5c10482ab032a16b42d741958a3e146433f800703d6065423883bf1f41065616b820905562e3c19e8629146a1edc20c85b882b307e41c0867f0716001c19e85190a3e185402f8909195a3cf46268b3b0562133471e8b4d040e1de41ff83fd1dda0ecc1308b95042e0efc4c1846d05fa05640428ebf0aca211c3c18dab153a30745cf8c0f032a) (ReplayFast.packedGroup 6 0x63402e82d1198e1a2c14f801b02d212c419b8de10b96013a02ec00504be001c05b8e31068a3d5c002812d0ca2017403a80710c92142c08280ff1a3e009c580813f02aa2784046846b084904fe678844b07860e041638b7f060220cc4c3897912aa053449f405d828a01747668d1e80bb06341c0805c825b33cc1c080b71eae063400283451c62001c12f8e2918f6040c08280ff089601740388ad102aa27840b08b8303f9017602e8146816f19fc660867f000a04b423f8cf50c52110428c851f016e0014003825f04b2040c07f8f5d027e06dc19d813104321d7462842199be607020dbc18d028e2a9472d86d90232045c4ab8a89136e289209fc0ff0206063400382d715ae2b7c4ab82150db22cec0db81f1027d0856003807115a2278420b8026836f051c08b89b6825b00c40db812d066a07ae00285f4836f06dc002867f000e097c12c81ad01ca347c68a8bab0c6a1e0c2208f5d17e906de0028031036e04b419a85f4836f001c3bb81ad8a3e14645c78ef904be3c8c2c48ebf0f52010471a853b035636c205bc3371a6e0512006c005198605a400680050532006c3408875090a291425880b704b900360b4825d0c52001414c868105a2006c25882ed02ce0034003801d0032092c4f5824717a61c8c71a400d800a1a0400382ed02ca059c0b182a3006200340b4825d0c5206b456981f50492009c3d4832701ee01820d6c00502d2097414c82d1003612c4512824d1da639d424282a300620a6423c400d8c52001414c868105a2006c006803f17a6341a0b4c01b0962001463d868b008a06b44f58a13036e3cdc0b441b798f61a2c02283bf02d106b600d84b11db6001463d868b008a0b4408081fd09fa148424683bf07ea138c0b440d9802201147a840b7849a380c008895c802b010c4f58168800b07ac00380051bee39cc26d8e31003612c414e80531c7e148427e8345162600540fe825d16f6010c003832d05860eca029c5211c620d143ce80b70f61001600d833700360cd405781b70536006c54680d9034626ac00a825d000a014c6718df316da131c7188d7f146a272a002c29b034626ac00281fb1aaa38441104005803612c40fe84fd0a4211fc30a829b189a0f040948007061e33441c7836f03f2138c1d5844318c21ea42f28e03096e01240d682ad0ee6299416486e70dd21a443588319000a2bba0fccc4d0c7612f20dbc1b703d70cd400d41b7855607ac06c801500360c3c258852109fa3cdc79082d504ba07f4121827104e605a40db8a3883d7005401882ab03d6297c7bb41eb80360aac00380d9002a1dcc258830f14be1f0412e81bf8b72090c3d241b788de372206cc1eb0536006c2588daf01b207ac094801b09620c44008800f1b5e0054003825d036e1dcc24387a919f6335c0df8b1e836f12c40ca8311001a004412e824d090a06dc01f80ae83d7006c6d784b1002a03641558eb109620c440078daf000e14643e08b8f14be38d43d485b9065a133a0dfcaf317c21db45ea4169800e0cb4555838e802b0854082801b066a006c10a8015000e39cc70c84db0062011408084b10a4238c427e85371c7e02ba00ac01b042a0f74127801503f6284c708816902ef1dcc0f5401580360854155824f03fa0cd4258800718f60f7427e852103f212141df8045065a05dc11681af0ee6268c00a8d1b037d085668f801a83f3123441741eb97322ed45e58ba503322f520dfcbcb15722f6c2078bd482ef1234267882e82d3006c0228c7b000e12c418881bf12620efc79b4025939e274a00dc01b0676009400d89030061024e00387df17062b6a01ac007004e1f7c252402582ee13dc33086550c9a196c00d8047006a00941428e31068a3c9c0f581f91cd635440b4813b026a04f403a8d9b19e60fc43b98c2106fa107c0bc8fbd012507e60f581770c9a006c0238007006a05a409a813d00e201d46798ab483d700940bb84f71e4e38c400d8169027604d409e82150a7e07e40f58c20842b19841c0837d1b4605e20fcc035003605a40bb865b1b3601d4038813d026a04ec01284f71e4e0d140238007156a07ac0fc82bb13d6085467041f98036011c0bb816900ea07ac73c801b004a05dc0b48135027a01c403a800703f207f210aca9f0f0107e633081f10432009c6db844a83d719543268aff133506c66fa81b1042a03ac3104177803605a403a813d026a04ec023802502ee006c0b48071004a38c414d81b7120604ec023800719c21dcc3c08dbd043e1e740f780b303f6254456141bf9102268a0bbcf2709fa374c0fe416b83fa275c58c8e34802b00543038e1a8297273c3db41278cf6344a012c01b008e049c3308169026a04f403a8dc90296330c00d804702d20bf4093813d1e8e11fc09d838100c60a140b587731e320094216416b829605a467a801b008e049c09e8acf006a196c6cd807100ea11fc0fe853b000e19843ef82190cb6147c318846d1ec61b5c417414b8036011c00381270cc2196c01a851f071e0df429e83770a721b2c0b4813b026a04f472b807500e2366c0bc877302aa3bfc09386610a32185414280930b2e052c2b24093888e287c2158af50125049e00d8047000e049c661867f006a146428f8063050a0e040b4813b026a04f417e847f00ea363c5678a0b02d63c642168dd3004905ae4e7878315920d4a0b4c0310035)) (q (ReplayFast.packedGroup 6 0x11342158a4c810707f412e82490dde137c057825d0492146c27a855b05a609745b082b901ee1bba02bc02300ae020c127804102a60282041c06f000e008c02b81fb0c161bbc26f89fd05a6001412e8eb10556362c0b281671c22112467e8221144e0fb41ff40578046020c03785170a36001400380d9171e3f240c9805709be155c2a888ea80af3ecc0fe81f5015e093c3ee851b0a2e2e3c13a8ba11a3e0f744d1866d0ab6015c0b540d983fa001c14285170556362c0bd816302ca3b4458a86ef19fa0432041c02303fa001c0378fb3000a0974758824905720aac3778ae90d122d7c057402380de008c14d808301b204e4020813304c6372206cc1fb04ba3e046aa89eb1c22093411085770ae6246c057408380460a6c03782850106041468f8559076d020e0378d250252145c28d800704ba33447c08d551c06036456f8083089a2932041c06f0a36036412e8e03000a0fb41f78449010607f43338c6307aa38d43248655003a2892041ce030346156c2a9894702f6020a087c2091b69020e15b82090fb6229c2328e150e6e1b7c44a86651165008e4e78023021e07ec0028d5d1c220214041812f179a341a097c9cf05320884683410f800a01bc011810f050a03d4002815704121f6c40b88a70dc204ba087c2850532156408740c19642030454b410f9b16059428b851b000e043c2ba8d06821f362c0b1817b03fa043607a80af03462e841c18d1f07ba0f8c62e8a4d08420432011c06f000a001c12e8023021e0b4414c868913d6154c512402384ba01bc00280070046043e155824514be1bbc26f80ae80470a1414c806f0a36362c0b180d904ba001401140c183a2077c0608aae81b30974701842907da10ac46c842306a615dc06c831080471a2400385170a36362c0b28e03080e05ec168823b0a16008c2a98a25003a38d47dd81a3021d0a061198229130a241a11fcc0903be2ed2087c4c505022384425889b021e01a46e5823e8503118433887370e6a1b7c3ac823f1126228444c883d0bf601a40b440238ffa1ffc3fc87f100461f9a12dc1a31356145c2ad855316c21bbc30980f6842723646af843b118d053636a8212821b1ab421786a3021a226a03ecdc711ed01ee33184cf073d01be0068005800e01bc03d807d0a32147c33d8005050501f603e84a909c20d1410e8f3700de0cd419d801b029a32242df8a4b039105366fd8335095213841a2821d1c021c5c003814d071e0a040b7816702e602e405a89711b0613bc4d1825a80fb00142f8406f800e01bc03dc51b0a2e1a1a037c06f000b3df4002406f800e01ec28c851f00dd01ee12f85f109c212a46fd85ef000e0af415d807b066a0a7c6448d890d0a0d1475f85bd0b7e0f3c10e8d5d00a60f0c3b9867900f90b0e2df8ee1091e00745a3429f8be217bc00382bd04b203941a284e10952001c10e829f071e2a8c0fe80410f9d0aee00382bb057b146c28b84e90b7617b215dc44d04d61a1400385f1095232242df805316be0cec0e442b79816301459a876d15f10ad62d782aa855b229c25d8984853f13ec6ce8e00850716ec2f984e116090a0619788f484f30f8471040fb9c2203ea139c19b1699023e04782b684c314e42e2424b800e1e7210fc19f162108760ce8b88843719d46bc420d81a2310a0f5c45305fd072e17a870e836f140442841ad833e2c320cac19f04f105a60c082b480c30cbc0304161848a2e3c14085b90f7d026e0788579013501667c08058829b001c32f8aa280b3334419e8de100b104fe0c08af6813705842dc8c548117192c583407d975a2e5c5598bb11752083403e83650066026a022c08b03f900360068345008a001c09f801b02d20a64258825d0a4213e427e81fd13d638440218ae1049904fe0228903006204fc006c045001a369a09fcf570be90116002804504bd013e0d685f4808b01140028195009e04fc022814d000a086c027813f000a096412280070f5206ac5fe414d800a09641208245000e041468f81b7029a06520dbcf57089a0f1446c82c717d9011600281cb006201142588219035b34040e44045808a1dcc0e5800504b204fc12082450436013c1c78031000e146428f87a90d962cac18f8d0106520ec2022c00504b204fc12280e5000e06b42588045036d06b60e5800504b204fc12280e5000e06b408381eb04373d5c10cc0310be907ae28f81b78b72170a0d6c04f000a09641208007035a06da0e5c04f000a096409f8241048a0b5400381051a3e06dc28c851f0f5205345c78a43098e1dcc51a8d0111be173c46e41b79eae11341e288d9058e2cdc0eb8b38829b146428f8aad0f5104fe09f814d000a00c4667413f829a001409f81958ee62eaa09fc105029a013c002813f068a11345588e4908562fda09fc105029a013c002813f0f062eaa0a6c04f000a096407280070eee040c0828d1f0c9e05343b988df089a111c317862916be06541698a411512255c3d4802700e22caa0cacab10d66072a0a6c777020a193c68f804f000a04fc1a2844d15620f0c0f782bc827f147c28c8ad705ae041468f810304b203940038195042a2ac470186b30ae62b7c1e1833d146a0e3c1908742809f330c02740b78c963d02046c33d07020caa027c04f006202dc046412d92261f6c40b88a90a920a5c3ab408d9eae07aa02ec3d90435013e05b83451c62) (q (ReplayFast.packedGroup 6 0xe34080c01b040900fe01f870481ff340c53840f989c607e2078c07f068d03962538b4281b3022c205406b81b201ac23a8a4681b329e45d981d11665035e24e85150dfe31da035c06b005e1a7a060c363179102f62cf8b648127041404940b99eea339c548409b930232144b6409380ee06240a08115000e045c047c5871a19020e0bc80e9011d01ee39e8b9a80a722d445e404580a6093c002804480df32340a48a490376295a029c053000a001c1f7825d040a2764702874100de137c27285550aba0ed40fb85051876380a037c38916d60cf45278ba1015d014e00281fe808b08147ce8d5d04b900fe0d48a868077273c5154027939e2d82011c057038900562578c8e802738ec4204009889e114c22a898a800b001c0028009095e1464312862b002a009c00982fd0a3a008a013c5910b762882009c009002a001428e8007007616bc018800500121894315851d002a0b5c4ab80131b4e1ddc1398f6e80270014004851d002a004c17e802384e62ff2009c009000a005400386250a322e3428e801b0c5612bc0118771171e188c1288027056a085c00982ec8047189428c8b8d0c560aac13987a11f750056003800500120054011803f0c56189428c84af0d6e290c2b78988807f002401180050c56189400385990f5200fc0de89d2807f0024002862b0c4a2d7c01181c0807700142d68008804700541538009002a001428e801b07ce12bc12885ad0b3236bc188800f007e38d4668845c802b00140048519095e001c01180150b2216ec2708faa802b00240118da7000a18ac31285190a3a12bc00387730bb6255c01d801500621ddc58b8baf03b2298a01dc6250c5614742ed8957006212bc6d385190d862e3c53e4023800a00242d080090a3a006c0028519095e001c0118015971e12bc2d682731d520052011c51d003612bc15582510b5a0e5400acdaf1b220c42006c59509cd00260118005095e00341a28e31043a009c00481fd0082094c7158f37002a001c1618053036600ec0e481bd15a100ee002800d004612bc1a28e31043a009c1588008804f36bc0fe4009801a00142578f370a4213e40118e2b068a38c410e81fd012a002448f8015004e07f412b8007043235a403880751aa227ac5708d0b0499009e1a28e31043a001c0298cdf09fe0e3a011c0050b4e005400684af0046009c01d8337009d00ee257859b1c6208740fe8cc30b4e3d5c2908f370a1600ec1298107020a040462d8b4700621dcc0ac812d024900ee1f58257095e166c718821d03fa169c7ab8007008a026c01d804e808b07f40ac81c0804f008c00284af001a166c71885a71eae3cdc00a83e504f211ac12b81c1032a3a12011c005095e00342cd8e31043a169c7ab8015000e0e3c66f8023036a0702011c0b906422d4200ac00d0036001400a8daf07750056006801b000a0c3c257859b1c62087479b81fd1c8e09441ed8f21002a330c0bb400d800a003401184e90aae15444e78abe8047008c00381d5006201c403a806f01fe0114013406f800a003401180070a2e0e8c174400d800a001c0378005004600341f3807b066e051203dc023043100360038005001a01be26f8d64801b001c002802303aa00c42cd86ef19f6041425784f50a2e0e8c0388075071204a41e08f690afa142c1c18257001a024c1f58a2701e2352c2c986210bee01ec03782ad07f901be037820905022bac5d4878d0cad01ee03d8083166e073c5db40938a2e003400383a307823da42be850b08520f5c224860d084e17dc03d83fd0107229c16e84bb060e22f203dc06f114e08243ed8185060e375c473406f965a2fc45d34035899a0cf2011c00504aa0014003802309be155c2a886ef042215b42b5859b071226ac0b8844d0846015c4ea81bb13d1008e011803100e201d41c48005162612bc2ad855307060cdc1988035139e323a01ac5170062001c25785530ab6363c0068135027a2bfc128859b00de00d41698eeb02a61b1c05e8bce806b00c41f583c10a2e003409a813d02522bfc003807b1bfe19746e481fd012600d406b83ad00ae1b0431e8475093203e4573407b8aa637cc12d81b113de2d1a037c44907ae3c5421386210ca619646f9807a80470e24002802304a23bac02b8449151d015e21788c711e210cc4744023800a12bc2ad855300460a9c02b8263191d015e28b8383001a0014003859b19a21bbc67d8056804702bc01185530ab601bc002800703460b3c37784cd067a36bc226810f04260302011c06f000a169c15580af0a2e00142cd80070aa612bc2ad8c510c261bbc2d38383001a24240d78dc300460cf4187815480df0b446c58f7d0d12058c0b28517000a12bc00385530f1e0e0c64786ef001a33f402bc0af0047096c5d0827907b61082006cc9f00f1001600280230a3a0032011c023006201d4038805704b2097c072821f008b273c03a8ad1008a085202bc023006201c403a8007027a04ec09a825d00ae06b412385df03f9015e0118aff006204ec12e8e0300ea01bc1c4805700620b5c09a813b027a372419b835307de252202bcaff006204ec12e8e030062349419b835307de201c46c82c7089a2eda011c06f07120754037800700460b4c02b829b010607ec30586ef09be0364086c139008204cc6e440d99aaa384411080ae8107015c011806f000e020c12781051dd6) (ReplayFast.packedGroup 6 0xe0c1c4804509be139413385cd1f8a0a141318f4f15962c246f380731ad5099e13388cb04e609d4274878084eb3df4465427384c60b341c6812c84d73f2407e856884cf232c10a826684d300c405c426784ce098c34185330275099e7be878084c718441c687f70452221a0dcc1b918de343a12dc9cf00863722030c33b00c109361c5844c8027298400942498986283a022c045071d091e53d8a950c322a4a066c0cd055509163228d3e8487273c6e4423b9d0e1cdc3b186711bde16d47bd8c44845f1d3c65486dd1cb106763378266821f038476740e38236280408740e181c603844f54193833a064a05ac0b50699006e1c6801a8437061c22f8d2f009229620cfc185043505860cf8160845b324c4554221893e0c2210ec007134907f616c8d8c821f01243c540d5833a08b2040c4af0ee1013e1c6820503fa006e27e801b0a421c5c0878080803702b428f81fb009213f40ce803101aa006c41584e116b5006e02480310a3e013c00d83350171086600d8335000a085602380b88413031c355854c81d7382c20a848b06a20ef472280ea83f3011c00241f582e609fc60141eb86c60d5a0e7c9cf15a10706003858d0db106fe02381d4828f158c0e54127903620da07ece110409034e0028268818b14745b540af95ba0812040c0470be901ce03987f7025603f40df88cd0102232c33d85a100e61fdc1c688c9115a117c062851f01a60a1414e801b1db60c446d08011085202ba069c007037e233428c80811196147c2dd867b0b4201cc3fb8049108602b445680d3110e0b5c7c98d21161503f603987f7037e233404088cb0b4202b44e7867b000e02f42cf83490a3e146409389391609020645680730fee0e3446480491086051c0954073915a020446480731196070446381cf0472060c07e8843052a0b843a440fd915a020446480731196070446381cf037e233407e801f118a114445185ff03ce225c11c82cb05360abc0f588c283cf19dc16582890b6a1d1c10540fd915a020446480731196070446381cf0472060c2858293047901ce05f8005115a02fc04088c9047201cc0df88cd01fa09a2039c1bf119a16840028b7302f62de42148073050a1a3c4634081837e233428e8b6b037e233433e851d03ce18dc040820483cf06fc46680070e7905fe00385a11acd05de0bb886a81fb22b405f84d1050a06fc466800501fa232457888bf0702231c0bb81c081fb02fc00288ad0466060c2688285037e233407e88cb0ce605fc17288430de21bd414d87630e76225c2da85d30afa0e2431c88c7085234d20bfc67300d208cc3e28459117e0e0446340d382fe06fc46685a1000e142c28e851f0a322324069852b045e134414883cc839f14a40e2c381117d07064658147108601243fb823905262c920a3c23508b103162d0867b1ae102062148095115a051c3fb808103060a14119868f118e0e24464820b0dea1aa40628381015222fa0a3c8ad08520e344648049108608d4148868f02570e2c4634081915a06fc46680950fee051c4438d7d010204ac46587d1112d051e16b88ad0fee060c0df88cd0466051c6ae825f0afa189c31685a10f42232c33182930b6231ca0a3c2d713d638440df88cd001e021c0a388cb0cf6168416b826b18820b0456641478fee22b41198183114606fc4668429012a19cc149868f05ca231c37a846d088a110435486eb1b92230446280c3072601a4461811b1085020645680950fee35f435386f30e72060c21486731a6a02044638289052a11b44f68897108604643e58ad1028d06fe78e88ac837b0e3400241bb87a62a6a0d8c953044506be5918c8a835b0dd419e41a994ba30e20c9c5b91e11064666e825c8313175c7434175939e05d20bdc64b05dd05e631686270b42274c2754177800e1cb45b341758c5a189c1088aa082e33aac1af416b87160012070c0e118490566200817882ab14a4295891882a7120461240158c620052022c38d008905462888bde8293068c6de413d8a2225da09dc0050abd04e60af8d6c826b19a4288854a826719d469c8c84825f273c4e6412388860642090c0eb1f15045e21f83a70f7a11c43298eae820f160c2eb8eb2815f17ac12e405b840a034408382cd0532032c12e805b015d041e04e809f000e01241c682ab09023094090811704ba0914121826f0b0e041c24b81e708c63dd2090c0490556001c196825d048609bc0904117813e001c12e84b514be09140df4057874e015a06bc4f101ad04561ae8c0e820f0c94083410f8962006a074cd150c65020e4b6820f1221016e0cd80e903fe020c02d8586820f048c789409397b62ae41b48bde80ef04547d2406d89c607fa024c9cf00ee0122035c6070cfe18ca024c04900da06240a381150d2e12e2024c049066a012419b80b880b339bc3ad832a80930e3400d8093031204a405f807707160e1415382a3020e032c04e809f00b2238c0998255000e161c0bc80e50092043c1928cfb1b363f44727833d01de13ac4de8e9500d6233c45384371499043e0248385071a006c0c48077054e01640ff8c5d04aa0394151829b012604a405f810f0d66336c08b8a6b0ede2c7a035c2c700d5045e1c68117025b232411a88ac822f0e3400d8093022e049646d82351161045e619815102ea0d640e88b48821f01dc1db40598faa12247a98058820f)))) (q (q (ReplayFast.packedGroup 6 0xcc236804b142a00cc1c58005001207a44dc89c314520d9c730404b882a0d44090403d807a0054019845508a60e041c580050512259c15b807912d100f60f4803d07a2287201ec009138500ce228844f11d2115422788d300660e143fc4033937207a422788c706ce115446987b508a62384045800900660c0c17980bf012e00f4002831d082a272450d8a091406036c067804b14660cec4da408b81160e14761408b889e001414488c6807b07a44dc835b06ce00145084009801200560f489b9055e0ac2004c03d0702002400a828908aa22fa01ec009002a0a2422a844f12da002400a828906ea00f415e844f1b8624ca01ec37506f20ddc004801505120af407a81e9060600bc22780b71bf2106c20e80b506961f5c04580dd0b7a32cc6f1803d0359022e22787d7057a00bc6cd81af011612ac0d640dd889e2604017857d02ba19047128876816f0dd4004801505120af407a802f0afa11440ae8641089e100c2d184051fa2194c0b684231332389443e407988aa114403c837512d6045c325815680f3100c05b8404802b045403c4009855a00bc4f1810900120e1c00a8a290c6213ec7934015937228544e889f101be03743944009821200bc0f489b908a2114c227800912f6265c1b3834b07060aca004c10906ea0ddc004802f13c60f9407a81e9137215f40ae8641089e047c2d18fd10c960054514836710ee24cc7128980821305ac01781e913721154227896d06ce0424514416b83d226e422a816b14520d9c45f4009805e278c14f8c6f05060022159cf9714510a7e01789e306ea1d2c0f489b908a6113c1c0838512f6001414f42ad84a600ba14fc36714510a260f489b906ce0d9451841578c92055a141c45508a60e0446841e9856627fa0e7c6a11c0d06ee140870d05122852084c4af037a3e6206fc56701be07a2067c2ad082500be0178337066a033c348832d0212269c4d94109805e033c348832d066a0a041a18a06819f00bc35e8337053e28bc4d68a2919762742017c02f13fe0ae450e89e506c60072017c9ff050628bc06789ad005e0b0c4e181cf021206ec50a86fb082a1a44655828106ea2812161c9ad005e0a7c5148a2f021228541ec80eb141a27441ac8a68806f00bc01b89a0839f0a7c5178a291386283401b83d30585033e14180cf145e0b141e483d3142a270c0e78a6e858b11d44e842c384fe1c443b24283850626e2160c45108a6113c4bd83a712f90af6229844f12f50a0e14f828314510ae614f8a2885070a0c159c335066e0af4511428393fe0acc1978a0500660a0c37d869105660cec14089ac8567288c4ff803305660ae215ec9ad0577077c4f242b9940a0ab414142b788aa1144229896912d60e9c4b342b3856e28bc25182b305720a7c517845508a239b45148a0d082a0d9c1ba896a857328bc25182b300660a7c22a84510d9a1c045148a0d0e5e0d9c21e8375143a10544b542b7945e00cc0848a14856b0c541408a19067626a2158c01d13c90abe1ad8a0c855b320418a429f800a04541c58ec281b70e8406d869485131c541d04283893e26fa140c45508a637b213fc359068104561c280048183030408a8c1a835306a460b41b788f6122c27e81b70ef509e60c18bc6806b00d404642738236115c653426b854a369a133cc470679098e26887cc849b035415540e3939e038a075c9cf01d503864e780e08383273c0e04159939e05620a9c9cf02a508964e78224802b273c00a4179939e05e2090c9cf024104364e7810c80b7273c02d405d939e0172123c9cf128d08e64e783ae8443273c2e341b7939e06da106c9cf041908464e78a24838f273c50041af939e27820d3c9cf1375061e4e7877c82e71fdc46588bf15fa231a0b4c2391a85055e6e683a70e9904ee4e784e10b4904b64e782170f7104ae6fe824c821f273c0874107939e06bc79d40cd8092210a059ce87025501162cc85ab0769007600e80450092240c3c0404580620754022801d0259011600e8263059a0a641518045198602cc0d18bfc8167007413380b3046e13643f58761104d02ce414887912fe01a46984045926a08dc409401d803a1a241318533071a04ec0de801d1a4a00c40d3801d071a09aa00ec045003a0e34059401d871a0e247e2864b04c614cc13385cd102a06140c3801d020e0aac0668d9b128a348c0e38172819b0cc462680cc820f19f44a68187003a0e341c48fc504ce0e3440a818504c614cc14d8aff02ae21b467380b9034e01a40b48107037a31d412389451f8e07fc1d484ab01a9061e142801c816708cc3fb4045871a0014022401d871a1fdc00e838d000a099c2e68959030e02ca00ec23304ce173400e80310fc221b40348a74803b0754131801d00ea2aea00ec2630a66373c1c68011003a0014022864b0bf1061e0d180450cfa192c1c4838d04ce31347e28173102a204c416818704761fac6cd88251bae2fec30c8e7682e708cc494823b10da366c4a286650dca3ada059c0450aba1f32022c9cf04c614cc13385cd000e157c27284df06760114631824b03aa05cc1da89bb18d20332022c263070614cc2af8335067613942a0804504222fec53a8bef005e088427684f101662fca108c2670b9a098c3f08959125e0e7455b4045939e098c299855f09be1394003804504223ea41da404584c60e34299855f066a) (q (ReplayFast.packedGroup 6 0x43208fc049055503e666f80f91b7902f633d80bd1ae1001602380051b7d01ce039884881bb0e3406e411d8a02350208cc041022f03dc102411583b63942089c38503720cf2085c4df14b504260fb82be809b16fc6248241009a25846ad824919a9041675e85111a5503ee10d88b681eb0fbc513825c819303d453a8047019203d453a8c7f01f600145fd40fb860603d453a850b15820d6407d8bf281ef06f406e40f5999a2eaa077c0bf067903ae0178c5481bf071c1128200807b00f43e64091803a024206ec005043206fa047c11d011d036e012814b06790336021800518b102ce0c28208815711245cd83d480ff130c254819480bb189c3168b5c8003007402e85cd00020e343fb807f108601a405580dc80ff02cc45680ab118e007403f87528167349400040ab8712000602e85cd05c2232403f8001118616cc538876b0dee033445680b30fee35bc05540b3919201fc02e8001118616cc2e682e114e21da439d80490166210a066c07f003a082c4d780cd0fed032600e8baa80ff017403f8297108501fe03f80f48157240c421407f85260172000c05d003a0004463807f115a036c22c884280ff01fc00080ab0fee01742e6801d0192210c03480dd870605ca03fc07f10860326077818b0546329a03fc8c90002231c05587f700f60172000c00100fe210c08d80ef0546347203fc0eb00b900061c4801d115a02ac06d8e3b00ba19cc421829505ca1bcc3a886f50e3e1fdc1c088bf01520fcc3d587af119203dc294854b1a9a2bc4716827909e2134c26a831304da01fc6e1870b0da2225c38984770bfa0002055c05d003a02ac1c688c9070a0372055c049108601743aa873b0165017613a88ad0156210c02e801d05221d4a055c05d0156232422f88cb003a041445680c91186042406f88970b6e0a1c39886f10dda1b7c6548665168a042a06fc8cb00ba0414456801d02320a3c06f4109919602ac464805d08be041445680c9118601240898109112d044e05588c9117e14a402e87f7030a007408985b7050e1cc43a480f70de2073475041098232232c05588c900ba22b402487f7051e01cc0b441058552232a055c109020a02ac1c687f700d20452055c1050156045669288428157232c0828115071a1fdc02e8185003a312c3528ca9022e225c0948e5d0d061eb400e816502ce13bc79c81a30156221c2998ced13ce069c018850509ba17d208bc01d1cba062c01888430516298a08ac105054a232a085c149110d04261c188be820b017445688cb003a1d4c1428287197216fc44b405d918e0e2446588c700ba210c66188ad05220e2c3fb8069070203de3fb88c90cee00743e288be80bb017407ac903115901760e2838900ba230c464867700921fdc0c1801d0a52349c44b82871ec21d243e286f1039a39fa075c38b07120e043fb88c90f3e22fa06fc0731a85036e45680db19f622b406f88cb0b7a017467284e9197203ac1f382a11d0a1f3206fc8ad0526007406f40ef80e203bc1988aa881df0cec3e640db81b60a1414988cb05be017206dc0490fee018c06d88bf0702231c00e875281d70e24463811b003a05140a0828503161d4c45640df8ce601243fb818305ca1bd439d80df1dce231a06fc3890526037c72d806300921fdc06d81c481bf0e0402487f711920a1410586f30ea2007406ecc85117d017602487f7119216f413283130192063402e8887070214ac05388bf01ba0dca064c2a7118e03ac39f86f700921fdc132831301be22fc3d68cd301920b6433b801d05c601cc3d68535033e356444340eb84f6231a06fc1830cee007405485291c5a271c652871d0e42134437b820b05c60a1430e8d331199017613283130b7a01243fb88c9031a017445f8e2d01bb09cc39082850ba901766c48685031a334c132853d00ba376a06dc183003a02a43e28c4b0c8e18fc35288cb0e36365c13240cf978a1c9c5dd401b80363512060c1bd09d2042a05fc32f066202e205bcae507a62d5a05ac6e10bb100b60168f6a8117063456c407b846e19c403482970272374203cc0790676051203cc1bd00f205ec6438ca11e622b1a03cc1bd02fe1b3c00384ab0b3201e46ca8175097e094c68285cb037a001c0ea8653020a0ccc03881371fa23034077859d02b101e633e80070e7a2d72025cf4f0ee500f607b81b4806f0064108403398a62fe2017c2070f3216e200ac07b1a21000600081e6801303040d4400384de2d7a000c001065e000c15d8a22800300045024003935a00041988a0480030004019802f1446270c4e8825503ae27d2000c003006600540048a1514460c54067870b07820f44389803d000239ec51481fb13b500ce15c833b0066012c4ff83c1002a127c01b8363060a1bec34882b505820e0415b4037878200540178079006e0c2c37d8691050226a41eb89b080f300bc1f283df142d012e01989ff135a000424f82810d221bec3af8363002a285401ec009143a03ac5064003806627fa000c45508a6127c1ac827f00061b6c18b86fb000100ce01784b3002a002462383db14290056004802f072200543718a1d07ce270c19b83c7037626b200ac9ff001200bc00a83c10796270c129810f13e201244fd8d5d0f2a021c506819913b5005600a83a101be00bc4e1825313e1005639286d105020c544d6833b144500260178015007a) (ReplayFast.packedGroup 6 0x14a43a8894f128214442a4405780a20e1406e80b5010601241c5804d059a34bc00380b1003605dc3a48da11ec2148c214813d04261bc41118d450a9e169c36481a303e607c44d183e903c6033c68c811d196d01461c280b50106001c00d838b008e0124082805100ae01f46d0405189a20a1402881e11bfa037a082c047009a02d406e84d10b160e1404182cd000e006c4c2810500ae07845368285025504167868964816b011c05a84d10a8603740ba40b5846a013416688bd046a01241c5804d059a34bc00d801d130a14441c282fb115d020e02682cd009217340418051052e2102047c5231ab5020e04184d900920e2c02682cd1a5e006c04780b51d0e0624695892d0c2e091205ac38502fd023e00d84d9030e020e02682cd0036020c11a88bc8107012478184d9071634bc0418da118da091443940838092261422c8dd4809b006c1c58049071a020c33a804d011e041469780b5046a04e46d086f30ea204f422c815d12ee042430b885e827b0e2c03e4105811e013400d80830cea0e2c0238049027a03dc0ff838503ca041403e8155029a1ccc39c8ca90ea205640b58511003a24dc4b78869122905ae49389910456083a0acc1590a89053633a80491a6a06044274105829a1d543a7873b19523a1c0008105045605aa0a6c109020a0074642890e820b20ec26c823b020a23f205ac6750716012469789851a6a1cdc39c87630ea2053405a822b121613640c3c105003902d60a6838b016a242c29587bb129502d626c80b50c8a06720a6c96502122432047c04d003601241428b3100a22614024801b010601341428b3100a20e2c69786751a6a1ce43a88bb910aa0424438405185260a44427404d8092023c0a682911076023c0a68291010608d41428049071634a4697801b0a5600046ea87bb0822014402681fc829b01241c58d291a5e020c00d814d030e14ac45e87bb0001061e6948884829b34a41c68054811f01241c58d291a5e006c0418675070a061c69a87390ea236840a6822b1606007404789010a221344658414d8036020c0c38da1070a01241c58d291a5e05344868901154e23fa0a6c01b0106061c33a8049071634a46978d350e721d440a68c9a830f34a400d838d00aa1d4c4c2414d89a2023a04dc2911099020e04181be811f05dc023868c8107020c0bb829d011e2c3c3e6408f853a011c04d40838106006c09e838d011e22e4479805508b104f614c8b30811f01241c6884c810701241c6884d071a227400d838d047623ca00dc38b00920e3400d818f113e0b3459880f7053207fc1c281e5010621fc4ce8921127626340d2814d1589020e00d8b3101ee07fc0f2818f070a0a64166889f0716011c04780830a2205d404dc7071a0d020e04186d30135023e4cf8923127a08bc084401b871622dc1c2838b003601244418291030e08d43f1813d1a5e023c4c7401b830e01241c58d2f031a006c148884a803708d41c58047047a2ca429185290a56006c1c289168037006c0ac418d8316061a047c5290e92015e268838b02ee011c131833d1a32313468784c91e7a023c14e8e9100ae2eb209ec38b116e061c11a818d00920e2c0cb8d2f1ec21bcc3a8813d047a14441c2809a827b01241c58d2f032e3d8429488ef0de61d440c6838b070a04f44b6418d871623c20c5c5110001061e1c5838d11d904762f485e1023a08820bfc049071a2134420879b1089047e65f811e82ef0cd410a405780ae084a0bac159153105ce06a8f9281d717742ca812d03ea03aa01bc26f006e27120b8c119043d00b601681a082df033410240b380ea0cec0ea40a78a2210e468b40a18a56029c05940758956179c00a816f1a02028403a8d06814305bc07b8f9d040a0124050416f802a179c25580311a02341a0b5c20f108905a641a881f1bae206209bc2290fe903f66a780f7026e0e3407e413781ee066c26180e109262d9c68040e1895218e410281ff08f604dc70f8f9d02f63b5423e816918be397c12e811901c235740b58621041a110c71741699562373c52f81190bf104de254847b138212542568f4f040a353c7088385193e024402a83f8826316fc38340e3831a038a08dc11b18d503b60b781630d5e03b412e410b81ee05da06fc44d042629b2067c027193e11ca013c027092101c60238dbe805302a429480b2804f07ac067402383f201c409b813101be303200ac4e909ca137c0de838d000e15742aa8389065e0e0c19d8169005207fc15580af18ba0bb41028f9d002a0094013816302ca27ac383810b043a06dc2828863080a358c011825c805306f4014816b821a0812014c33b02d20e0c19783890aaa157427484e509be06f41c6800719a208147ce81ff002a009410e89eb18ba1c1c6c28e1f10c606dc12e8fd11ac6008e014802282d30e340de80af067615542ae81bd000e07fc013810b0a0a2d7413b8d06804b15742ac8533071a001c1028f9d03fe07cc0858d5d004d005628e8b6f000e03dc00a867d0c4e009408b838d000e011419d81871c222db468341679b7637420aec29309b21f0c172864513e5022e665892f011505662a381df03a629420abc777055603220a4cef7071d04263378942820f011c08340398c1e0422016c0390059026e00e809a82830f040b84083803a020a09cc2d9045904a625581748243001c3f2410d8092))) (q (ReplayFast.packedGroup 6 0x541bb8983088201f2056c4b31a6d02ae07b8bde8143028405581d9163d02ae19b8a6a81430cd45ee404397be2f8430c8bb480830434087401181ee048c05080410a06005405580a10082010c008809b00fa02b434080f70b5a097407a8ef701d102b600a810b055616b40a480f4815716b400a809b01ee18e4221817b01420104021810901e9028607b8156813703dc56a408f802a01f2044c015011222e4119809a811308dc11a809c810f234c457883f11a9015e05280c6802b00140ea801501de033402b407f86c203c203cc2991ed20522039c0f71c95017e26c805d8f2e3a9432280fe80b316cc6d2815f0065015611880a0808f12ac070403d82c2053201dc4ab02f100ce01987d88027086c00980fa80730e945fc401d9f3a05c2001c01d00062bfc01280390d19000e0128039165e00e400180f7007614c46e280bf099d00ee01c81b30f9900e601c8003800608ac114809a8073005400e402794be1c1a012c0f7003500760018229003a000c011c227026d0076001822b00323da4173811d01be0a5c06440038032000c013801d015a3da40628293019100760018027037a00e45cd87cd0712017c05e801d004a2d7c6f9867d019610e401140258536000c01381bd00721f3402f803114fe05d401180250c3a032a011c1bd040a2a3c0128022807300540134003804e000c3e68039002a3da2001c233004e000c3838fc91109000e01381bd173600e43448d8b1ed23c4401e8163000614bc00b81051e0900e61198884806b04141024027869e034200cc0c100323df402a40198072009c0608f7d003203dc7a78b13053a00d453d803b00ea08fa01dc25d1b56380c0234027803203dc7a7829d00723df401a80c1027219ec2d0886b16ce05ec76a852d0c02097463a803b0282009c68a4039806a006407b80c1023200e201dcc4d0982092c0e1811f1f2100e60ab8100806b0cd400c82a704d100660ee8019005f046407b8157022d006600c813b04bd006600c825f0956178c2ca802f09e607fc03f8a4a8033095c08c82590956165403c802f02420bc40d8803100320452013c14f0249004e0c1808e801303dc03880090702004c00480270b5a041433f897304a2168403a833d011a00d40a586270d1611c40b280590555004e00481050cfe16b44b985a10b3216ac013807519ea0a6c0838627136e00ec13340098b5a25cc03a80090536041c1db40098b3216ac004802500fa0cc407e8089027d002601385ad12e616642d58075004a01f40d6833d01fa0c7c07580dd000203dc28485a10b3215f40128285001218b401d8299002607cc0aa83f8804f03dc0ff80390b5a25cc2d085990b5601d40128087027e064c013805d0b9201cc5ce807c80e7330c07182aa804f021c01c85ad12e609442d085990b5601d401280f7004e19246c2860500e6330c071824d061901ce6ca80870b5616640c98025015601f406a80f8804f03dc6ca82510b4216642d58075198a18dc33f87cd004e20e467c80d5099a366c155402780fa0c74039863b00aa009a01cc5ad04a216642d58075004a336430387c90ef200e40b680d9008a017c130883100f904266d9807c815704f45ae4085824e04ac7d8402381ee0e0c1c4833d0046021408480ab00f902e603a80b88037006c0b741578036316209bc01b026d055600d81688047006c78d4007800e008a057c01b015d01160038044801b001c006414980360522066c01b0199012e00d804a8027006c00941538036096a093c01b024d04a6003812881b3001c06c40d38036034a0a6c00704f9051600d8242827f006c79d413d800e0c8a09cc01b12a104c600d813e8257006c40d411f800e088208ec01b0f65044e00d8d5c8213006c50941058036384207ec0070d9503b600d89ea81d7001c24940df80361fb206ec0070769034600d87ee819f006c40040cb80362042062c01b100502f600d880a816f006c40240b580362072058c01b101102b600d880e813f006c3f4409d80361fd204dc01b0ff5024600d87e6811f006c3fc408380362032040c01b104101f600d838e80f301e426180ea80f304c41244025818a0054012807d10c201e4018407d818a00540ea403d837a2e6c01e40619d0e1ce4353816680b7392c0614057837a0812028c2a700a20ce4707814480a317c41f084b31db617c41aa8144809f0014027805103a23c62028ca3d1509013e05b8b3c8093132c183404787de049200dc049003602b402385a1009e014400381570a320202028c049009e006c02385990b4216ac056838d037e0aac0ff817300aa011c0df81ff003609442d08049009e0aac2d580ad0b3205cc41c817707f20242027ccbf003501360878204808f013c0df80f7000e006c02380490196034465f809f013a013408f8153090203b42c38051169e297c030805a80a3027c00d81bf009a047c0568cbf000e02740a980ed0b86120407b863902f605dc0238049088608347588ea914de03f4089404d81ee006c003838b0179006e1c6804d059a014445c808300a2006c02b807d0df1020e028804d059a0e3445480dd1e9d01f6024838d0135015e0288049071a026c028804d059a0e341c58c4f1c9222a473b801a80a302d400d838d009a0b340f68049071634bc1c2805100fa015c1488dd5082231b404781fc80fb261469a8c6d0e72) (q (ReplayFast.packedGroup 6 0xc077801c80070fc41f784191c16012c009801b17be007c00a804306b2035a000c00300020a6415180310f9a3134012833c8003000400c801c8007377c0644001803a000400582db00190006064802f001e045c00480f703fe0074011800d00060002007c00f04ba005c155400f819203dc08b80cd053601c41db4001801e0002010c207004d000e0018e7c803f000c58d401d80062c7a00dc00315c500560018b268027000c58e400d966a000e07b8003000a0752001c003000a02bc05c825c800700940098003001a0944127804f000a03dc072802d0d8a1c0c0ff8f4f0c1201bc2618e5f042e00dc070864917d5004e001800d000a1f34656833c801b00142fa81c9098603dc7ce820503fe00340968014801b044c12f4003801a0014128824f00063c64009802708ea01ba009cf190025005e13787cc8027001423a803e801b03dc00680350039003612f8005039217d4255800d01c100466cf8000800f097c08981168003001c008826b1122000400180f702a20302008c88f00260044481800680270304009801709b2222c0688001000e000c0c280a7112200f417540138042006c33784d9002e007c42d80bd1ade247477b801310b5007e00d802900f61e44098802106de136400b800700062fe42e887970072017439b87390c8a1494293815f014a007c39587510a92127403c88591b4a051c1fb40298262008400d866f09b2024414b8a5318ce033c77b80b08043006c26c801700060084098802900f604cc05b4029812200a442b402190b602f43cf8916803f03d414b828d00a9006e00b80030106037c0628185052e018200bccc3000d004e05e88f902fa2a02008c0d100d220ea003c0010006004400380f717be030428888908023002c0018011018a004c1428291050e0a4c06f80bf018e33dc06980e31a85004e00880c50016000c3a94011800603dc5ef818b11220004085800b01ee000c008888b0d3a1a3c444842900ad0046149888e801b03dc057825f001a03dc0ff812f04bd003e0f780e28017002c085800b0032004401d800f00a611245ed400f8016006407b88bd001e006c05a400f808a01a4420804500ca019c0088185117a004c005801901ba1e8c5fc80330e6e1cd40af80a301521cac38c88af023600044c288b30a221eec751804906d60db432285250a4e135c020800f07f5004e022802b012a018c206801101d2002c00c803b01ee004c00b801f08d21ce43a880011a8e037445e80470a2222bc7518c3909a201440d68020802f0114000801700d22102023c1850a520dc476f8135039e01fa022c0110016006407b801f008a01f40008ebd0e721a9c02d404580160064008801f17f21ce435380730185010638481cb0d2216046d6401f8002005e04080b5003e002a008c03b01b2002c00c80f70216006c4af400b807622dc45d809d0002004400584351161002e0c280dd046e1364008803b08ce116c57687370e72143c28686450a4e1cac35380170082026404b808f008a0a342e888b10f461e9c44a857f1dee1aec4598111001501160c280dd046e017a020c0dd09b208dc0c2805d01ba004401d84d9046e174414684d915da149c11b8ddd030a021c3d188b1112a15fc77b81cb00b222ca008c8bb0022022405040118002010406e84d901ee011402680031b7a00440238c3c809b010400080f7009a110c02bc011012501360208011000203dc07380f2808f011c07040458076023a020c03b0082257c06e818b00760214055404181ba1364000809d117a2614288845a807b0a1402e403b8002037400380f70112054445e401f803203c200dc18b17bd005e0328056801f0bdc007831b01761b6c34d86fb0d720e6c185400f85f21bec1858399072e1a62003c0070036026c0208116800f006c007803d01ee11b4022804d0c4e01dc081803b00d6070400b8007194e007a035c10302da0514102404d807a006c07b867f0c6601ac56380070115011607b801b001e19fc056833700d618cc0458ac6807b006c07b809b0099006e00d809f001e00f400d80f708da19fc12e806b1daa045c076815304e2084201ec0f7001e1104236867f000200f477789c104ba18cc76a8d15048e03b41a88020807b00f404d80ef001e110407b817b0cfe000408b823907f100f60078441013600f200dc01b04bd00f60c883528037003c318801b008a003c318806d0002189c0108105016600f2022ccc7001e110404d8143019231f42d08776807b01c400fc67f01b60232007c67f01ee364c31b801f0c7200f404d80450406138c6c2800f02b61dfc00040458cfe03dc31b86031b262e1401ec0f70196026c33f86390c6e180c2d5804501aa03e40768cf5021e095c68a81ab007903e610180d58c7216ac33f86371b2a3d9c065820503e21804076811304ae345406a8db0819703dc31c80090409027e004811680ab032c04f805510a503d614b886481e303dc0a84015802a2772025c0150095021600a80848077005401d40ef802a0492075c015090503a600a81ec81c7005445440e1802a340206fc01510b902d600a80b481bb005445c40d9802a256a065c01510cd031e00a89248107005404140c5802a2482060c015111902fe00a88fa80fb00544b1406d802a01b403e8375017e18c400d81ff00e2141c094833c80db18c4220806c817f) (ReplayFast.packedGroup 2 0x80b3000603dc7ce80068007001400182a5005e000c0008d0700ea097401080e10022397a001c00501ee02bc0008075004a03dc00185cd0032006c00f80150086163a001c00100ea000c51b8d068007000403a8025009e03ac07b829b022e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21821 : (runProg 6 (evenMask 217) (s21821,get4 s21821 0) p21821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h20 h44 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z6552 u44 44) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2231,(R Z7694 u94 94),Z2231,Z2231⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z213 1),Z5052,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,Z6840,Z1392,Z1392⟩,(R u113 Z2529 113),(R u127 Z3294 127)⟩,⟨⟨(R u90 Z495 90),Z5456,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7158 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2739 113),Z3637⟩,⟨⟨(R u15 Z765 15),(R Z5812 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z7349 u94 94),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2971,(R Z3938 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1179 u88 88),(R (R Z6678 u44 44) u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,Z7764,Z2343,Z2343⟩,Z3200⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5126 u14 14) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1430,(R (R Z6903 u82 82) u88 88),Z1430,Z1430⟩,(R u49 Z2548 49),Z3372⟩,⟨⟨(R u79 Z555 79),Z5503,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1798 100),(R (R Z7211 u82 82) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R Z2800 u102 102),Z3688⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5959,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2105,(R (R Z7490 u88 88) u94 94),Z2105,Z2105⟩,(R u90 Z3004 90),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4910 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1262 90),(R Z6748 u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2377,(R (R Z7848 u44 44) u108 108),Z2377,Z2377⟩,(R u63 Z3235 63)⟩,⟨⟨Z365,(R (R (R Z5158 u14 14) u78 78) u102 102),Z365,Z365⟩,⟨(R Z1496 u94 94),(R (R Z6977 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2623 113),Z3491⟩,⟨⟨(R Z613 u108 108),(R Z5717 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1892,(R Z7254 u82 82),Z1892,Z1892⟩,Z2859,Z3765⟩,⟨⟨(R u20 Z974 20),Z6138,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2136,(R Z7527 u88 88),Z2136,Z2136⟩,(R u127 Z3056 127),(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z4980,Z139,Z139⟩,⟨Z1341,Z6783,Z1341,Z1341⟩,(R (R Z2475 u40 40) u44 44),(R u127 Z3261 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5179 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1629,Z7032,Z1629,Z1629⟩,(R u100 Z2681 100),Z3577⟩,⟨⟨(R u15 Z741 15),Z5750,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1934,(R Z7296 u94 94),Z1934,Z1934⟩,Z2912,Z3858⟩,⟨⟨(R u20 Z990 20),(R (R (R Z6381 u44 44) u88 88) u108 108),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2179,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2179,Z2179⟩,Z3106,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4807,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1130,Z6595,Z1130,Z1130⟩,⟨(R Z2240 u108 108),(R (R (R Z7724 u44 44) u94 94) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5095 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,Z6847,Z1401,Z1401⟩,(R u113 Z2533 113),(R u127 Z3299 127)⟩,⟨⟨(R Z507 u78 78),Z5461,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1735 u36 36),(R Z7178 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2750,Z3644⟩,⟨⟨(R u79 Z789 79),Z5822,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z7371,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R Z2988 u26 26),Z3992⟩⟩,⟨⟨⟨Z35,(R Z4873 u102 102),Z35,Z35⟩,⟨(R u20 Z1188 20),(R (R Z6683 u44 44) u108 108),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2348,(R (R Z7809 u44 44) u108 108),Z2348,Z2348⟩,Z3211⟩,⟨⟨(R u15 Z309 15),(R (R Z5135 u14 14) u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1439,(R Z6911 u82 82),Z1439,Z1439⟩,(R u113 Z2568 113),Z3397⟩,⟨⟨Z565,(R Z5599 u102 102),Z565,Z565⟩,⟨Z1808,(R Z7219 u82 82),Z1808,Z1808⟩,(R u63 Z2814 63),Z3706⟩,⟨⟨Z960,Z6007,Z960,Z960⟩,⟨Z2112,(R Z7502 u88 88),Z2112,Z2112⟩,Z3008,(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4916 u14 14) u78 78),Z88,Z88⟩,⟨(R u90 Z1268 90),(R Z6754 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R (R Z2398 u78 78) u102 102),(R u127 Z3248 127)⟩,⟨⟨(R Z379 u40 40),(R (R (R Z5162 u14 14) u78 78) u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),Z6997,(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,(R u113 Z2634 113),Z3510⟩,⟨⟨(R Z617 u108 108),(R Z5722 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1897,(R (R (R Z7267 u44 44) u82 82) u108 108),Z1897,Z1897⟩,(R Z2882 u40 40),Z3794⟩,⟨⟨(R u20 Z978 20),Z6163,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2144,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2144,Z2144⟩,(R u127 Z3063 127),(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4989,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1363,(R Z6798 u88 88),Z1363,Z1363⟩,(R (R Z2479 u40 40) u44 44),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5183 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z7054 u88 88),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u100 Z2690 100),Z3603⟩,⟨⟨(R u79 Z745 79),(R Z5790 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1944,(R (R Z7309 u88 88) u94 94),Z1944,Z1944⟩,(R u113 Z2940 113),Z3863⟩,⟨⟨(R Z1045 u22 22),(R Z6386 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2183 u108 108),(R (R Z7592 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3115,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4812,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,Z6623,Z1154,Z1154⟩,⟨Z2318,Z7745,Z2318,Z2318⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5101 u14 14) u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1411 20),(R (R Z6875 u44 44) u108 108),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u113 Z2537 113),Z3318⟩,⟨⟨(R u15 Z525 15),(R Z5477 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1763 u102 102),(R Z7185 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2767,Z3661⟩,⟨⟨(R u79 Z794 79),Z5837,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2083,Z7376,Z2083,Z2083⟩,Z2992,Z4061⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1192,Z6695,Z1192,Z1192⟩,⟨Z2353,(R (R Z7833 u44 44) u108 108),Z2353,Z2353⟩,Z3220⟩,⟨⟨(R u79 Z334 79),(R (R Z5141 u14 14) u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1456,Z6929,Z1456,Z1456⟩,(R u113 Z2573 113),Z3418⟩,⟨⟨Z593,Z5607,Z593,Z593⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7235 u82 82),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u127 Z2837 127),Z3756⟩,⟨⟨(R Z964 u84 84),Z6015,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2121,(R Z7511 u88 88),Z2121,Z2121⟩,Z3018,(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4920 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1318 90),(R Z6762 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3252 127)⟩,⟨⟨(R u104 Z394 104),(R (R Z5166 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7012,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2647,Z3524⟩,⟨⟨(R u79 Z657 79),Z5733,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2886,Z3829⟩,⟨⟨(R u20 Z982 20),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2154,(R Z7544 u88 88),Z2154,Z2154⟩,(R Z3092 u44 44),Z4544⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5010,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1370,(R Z6804 u88 88),Z1370,Z1370⟩,(R Z2503 u108 108),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5189 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,(R Z7087 u88 88),Z1659,Z1659⟩,(R u49 Z2706 49),Z3616⟩,⟨⟨(R u79 Z749 79),(R Z5796 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R Z7316 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2952 113),Z3874⟩,⟨⟨(R u86 Z1052 86),(R (R Z6431 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2188 u108 108),Z7649,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3121 u108 108),(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4853,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,Z6663,Z1171,Z1171⟩,⟨Z2328,(R (R Z7760 u44 44) u108 108),Z2328,Z2328⟩,Z3195⟩,⟨⟨Z260,(R (R Z5121 u14 14) u78 78),Z260,Z260⟩,⟨(R u90 Z1421 90),Z6881,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2544 49),Z3325⟩,⟨⟨(R u79 Z544 79),Z5486,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z7204 u82 82) u88 88) u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u86 Z2788 86),Z3672⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5864,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2090,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2090,Z2090⟩,(R u90 Z2998 90),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4901,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1202,Z6738,Z1202,Z1202⟩,⟨Z2362,(R (R Z7844 u44 44) u108 108),Z2362,Z2362⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z344 79),(R (R Z5145 u14 14) u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1491,Z1491⟩,(R u49 Z2597 49),Z3460⟩,⟨⟨Z603,Z5636,Z603,Z603⟩,⟨(R u100 Z1860 100),(R (R Z7245 u82 82) u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u127 Z2849 127),Z3761⟩,⟨⟨Z969,(R (R Z6083 u44 44) u108 108),Z969,Z969⟩,⟨Z2131,(R (R Z7519 u88 88) u94 94),Z2131,Z2131⟩,(R u127 Z3045 127),(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4960,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z6774 u44 44) u108 108),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3256 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5174 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1606,(R (R Z7028 u44 44) u108 108),Z1606,Z1606⟩,(R u20 Z2665 20),Z3557⟩,⟨⟨(R Z669 u78 78),Z5740,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1930,(R Z7287 u82 82),Z1930,Z1930⟩,(R u104 Z2897 104),Z3847⟩,⟨⟨(R u20 Z986 20),(R (R Z6330 u44 44) u108 108),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2169,(R Z7556 u88 88),Z2169,Z2169⟩,(R Z3096 u44 44),(R Z4608 u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5026 u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1382,(R Z6829 u94 94),Z1382,Z1382⟩,(R u113 Z2525 113),(R u63 Z3274 63)⟩,⟨⟨(R Z483 u26 26),Z5439,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2731 113),Z3620⟩,⟨⟨(R u79 Z757 79),(R Z5800 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2007 104),Z7324,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2958 113),Z3881⟩,⟨⟨Z1075,(R (R (R Z6514 u44 44) u94 94) u108 108),Z1075,Z1075⟩,⟨(R Z2214 u44 44),(R (R Z7679 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3127 63),(R (R Z4764 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4802,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z6563,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R Z2236 u108 108),(R (R (R Z7707 u44 44) u94 94) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z221 65),Z5053,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,Z6842,Z1393,Z1393⟩,(R u113 Z2530 113),(R u127 Z3295 127)⟩,⟨⟨(R u90 Z499 90),Z5457,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1712,(R (R Z7166 u44 44) u108 108),Z1712,Z1712⟩,(R u113 Z2743 113),Z3639⟩,⟨⟨(R u15 Z766 15),(R Z5816 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z7350 u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z2977,Z3942⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4869 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1180 u88 88),(R (R Z6679 u44 44) u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,Z7768,Z2344,Z2344⟩,Z3201⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5129 u14 14) u78 78) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1432 90),(R Z6904 u82 82),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u49 Z2549 49),Z3380⟩,⟨⟨(R u79 Z556 79),Z5505,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1799 100),(R (R Z7212 u82 82) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2806,Z3697⟩,⟨⟨Z917,(R Z5962 u82 82),Z917,Z917⟩,⟨Z2108,(R Z7491 u88 88),Z2108,Z2108⟩,Z3005,(R (R Z4145 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4912 u14 14) u78 78) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1264 90),(R (R Z6750 u82 82) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2380,(R u63 Z3238 63)⟩,⟨⟨(R Z376 u40 40),(R (R (R Z5159 u14 14) u78 78) u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1497 u94 94),(R (R (R Z6987 u44 44) u94 94) u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2624 113),Z3493⟩,⟨⟨(R Z614 u108 108),(R Z5718 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1893,(R Z7255 u82 82),Z1893,Z1893⟩,Z2872,Z3767⟩,⟨⟨(R u20 Z975 20),(R (R Z6151 u44 44) u108 108),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2141,(R Z7528 u88 88),Z2141,Z2141⟩,(R u127 Z3057 127),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4984,Z141,Z141⟩,⟨Z1350,(R Z6794 u88 88),Z1350,Z1350⟩,(R (R Z2476 u40 40) u44 44),(R u127 Z3263 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5180 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1630,(R (R Z7039 u82 82) u88 88),Z1630,Z1630⟩,Z2684,Z3578⟩,⟨⟨(R u79 Z742 79),Z5751,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1941,Z7299,Z1941,Z1941⟩,(R u49 Z2920 49),Z3860⟩,⟨⟨(R u20 Z992 20),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2180,(R Z7561 u88 88),Z2180,Z2180⟩,Z3108,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,(R (R Z6610 u44 44) u108 108),Z1141,Z1141⟩,⟨Z2241,(R (R (R Z7726 u44 44) u94 94) u108 108),Z2241,Z2241⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5098 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1402 20),(R (R Z6869 u44 44) u108 108),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2534 113),(R u127 Z3300 127)⟩,⟨⟨Z512,Z5462,Z512,Z512⟩,⟨(R Z1736 u36 36),(R Z7180 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2753,Z3645⟩,⟨⟨(R u79 Z790 79),Z5824,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7373,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z2989 u26 26),(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4874 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1189 20),(R (R Z6684 u44 44) u108 108),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2349,(R (R Z7810 u44 44) u108 108),Z2349,Z2349⟩,Z3214⟩,⟨⟨(R u15 Z320 15),(R (R Z5136 u14 14) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1445 u84 84),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 Z2569 113),Z3399⟩,⟨⟨(R Z588 u44 44),Z5601,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1817,(R (R (R Z7222 u44 44) u82 82) u108 108),Z1817,Z1817⟩,(R u63 Z2815 63),Z3719⟩,⟨⟨Z961,(R (R Z6010 u44 44) u108 108),Z961,Z961⟩,⟨Z2115,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2115,Z2115⟩,(R u90 Z3009 90),(R (R (R Z4153 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4917 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1271 90),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R (R Z2399 u78 78) u102 102),(R u127 Z3249 127)⟩,⟨⟨(R u104 Z383 104),(R (R (R Z5163 u14 14) u78 78) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6998,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2635 113),Z3517⟩,⟨⟨Z618,(R Z5723 u102 102),Z618,Z618⟩,⟨Z1911,(R Z7268 u82 82),Z1911,Z1911⟩,(R Z2883 u40 40),Z3813⟩,⟨⟨(R u20 Z979 20),(R (R Z6178 u82 82) u88 88),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2145,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2145,Z2145⟩,Z3068,Z4440⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4990,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1364,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1364,Z1364⟩,(R u104 Z2494 104),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5186 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1655 u94 94),(R Z7083 u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2695 u84 84),Z3613⟩,⟨⟨(R u79 Z746 79),(R Z5791 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1948 u40 40),(R Z7310 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u113 Z2943 113),Z3864⟩,⟨⟨(R Z1046 u22 22),(R Z6398 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2184 u108 108),(R (R (R Z7638 u44 44) u94 94) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3118 u108 108),(R Z4742 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4829 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,(R (R Z6654 u44 44) u108 108),Z1155,Z1155⟩,⟨Z2319,(R (R Z7754 u44 44) u108 108),Z2319,Z2319⟩,Z3175⟩,⟨⟨(R u65 Z239 65),(R (R Z5115 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1412 20),(R (R Z6876 u44 44) u108 108),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2538 113),Z3320⟩,⟨⟨(R u15 Z531 15),(R Z5478 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R (R Z7188 u82 82) u88 88),Z1765,Z1765⟩,(R Z2776 u22 22),Z3665⟩,⟨⟨(R Z810 u78 78),Z5844,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z2084,(R (R Z7388 u44 44) u108 108),Z2084,Z2084⟩,Z2994,Z4080⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4888,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1199 20),Z6703,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2356,(R (R Z7835 u44 44) u108 108),Z2356,Z2356⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z340 79),(R (R Z5142 u14 14) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,(R Z6947 u88 88),Z1464,Z1464⟩,(R u113 Z2575 113),Z3420⟩,⟨⟨Z594,(R Z5621 u102 102),Z594,Z594⟩,⟨(R u100 Z1854 100),(R (R Z7238 u82 82) u94 94),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2841 127),Z3758⟩,⟨⟨(R Z965 u84 84),Z6019,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2125,(R (R Z7512 u88 88) u94 94),Z2125,Z2125⟩,(R u63 Z3024 63),(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4953,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1324 90),(R Z6763 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3253 127)⟩,⟨⟨(R u104 Z397 104),(R (R Z5168 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7014,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2652,Z3536⟩,⟨⟨(R u79 Z658 79),Z5735,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u104 Z2888 104),Z3830⟩,⟨⟨(R u20 Z983 20),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2156,(R Z7545 u88 88),Z2156,Z2156⟩,Z3093,(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5011,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1371,(R Z6805 u88 88),Z1371,Z1371⟩,(R u49 Z2511 49),(R u63 Z3271 63)⟩,⟨⟨Z455,(R (R Z5190 u14 14) u78 78),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2707 49),Z3617⟩,⟨⟨(R u79 Z751 79),(R Z5797 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z7317 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2953 113),Z3875⟩,⟨⟨(R u86 Z1053 86),Z6454,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,(R (R Z7662 u44 44) u108 108),Z2189,Z2189⟩,(R Z3122 u108 108),(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1174,Z6667,Z1174,Z1174⟩,⟨Z2338,(R (R Z7761 u44 44) u108 108),Z2338,Z2338⟩,Z3196⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5123 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1423 90),(R Z6887 u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2545 49),Z3326⟩,⟨⟨(R u79 Z545 79),Z5491,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1789 u36 36),(R (R Z7205 u82 82) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u86 Z2792 86),Z3680⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5868,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2093,(R Z7410 u88 88),Z2093,Z2093⟩,(R u90 Z3001 90),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4906 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z6742,Z1235,Z1235⟩,⟨Z2365,(R (R Z7845 u44 44) u108 108),Z2365,Z2365⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z346 79),(R (R Z5146 u14 14) u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1493,(R Z6955 u88 88),Z1493,Z1493⟩,(R u49 Z2610 49),Z3465⟩,⟨⟨Z605,Z5647,Z605,Z605⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z7249 u82 82),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u127 Z2850 127),Z3762⟩,⟨⟨(R u20 Z971 20),(R (R Z6084 u44 44) u108 108),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2133,(R Z7523 u88 88),Z2133,Z2133⟩,(R u127 Z3049 127),(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4962,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6775,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3257 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5175 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1617,(R (R Z7029 u44 44) u108 108),Z1617,Z1617⟩,(R Z2668 u36 36),Z3559⟩,⟨⟨(R u15 Z728 15),Z5747,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,(R Z7290 u82 82),Z1931,Z1931⟩,(R u104 Z2899 104),Z3848⟩,⟨⟨(R u20 Z987 20),(R (R Z6331 u44 44) u108 108),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2170,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2170,Z2170⟩,(R Z3097 u44 44),(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5027 u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1388,(R (R (R Z6834 u44 44) u94 94) u108 108),Z1388,Z1388⟩,(R u113 Z2526 113),(R u127 Z3291 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5440,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7132 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2732 113),Z3632⟩,⟨⟨Z758,(R Z5803 u102 102),Z758,Z758⟩,⟨(R u104 Z2009 104),(R (R Z7338 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2961,Z3884⟩,⟨⟨(R u86 Z1112 86),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2215,(R (R Z7680 u44 44) u108 108),Z2215,Z2215⟩,(R u63 Z3128 63),(R (R Z4765 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4805,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z6583 u44 44) u108 108),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2237 u108 108),(R (R (R Z7718 u44 44) u94 94) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5091 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,(R (R Z6843 u44 44) u108 108),Z1394,Z1394⟩,(R u113 Z2531 113),(R u127 Z3296 127)⟩,⟨⟨(R u90 Z501 90),Z5458,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1733 u36 36),(R (R Z7174 u82 82) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2744 113),Z3641⟩,⟨⟨(R u15 Z767 15),Z5818,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z7358,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z2986,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4870 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R (R Z6680 u44 44) u108 108),Z1181,Z1181⟩,⟨Z2345,(R (R Z7803 u44 44) u108 108),Z2345,Z2345⟩,Z3208⟩,⟨⟨(R u15 Z305 15),(R (R Z5131 u14 14) u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1433 90),(R Z6907 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u49 Z2550 49),Z3392⟩,⟨⟨(R u79 Z557 79),Z5506,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1800 100),(R (R Z7213 u82 82) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z2808 63),Z3699⟩,⟨⟨(R u20 Z922 20),(R Z5974 u88 88),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2109,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2109,Z2109⟩,(R u90 Z3006 90),(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4913 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1265 90),(R Z6752 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2386,(R u63 Z3241 63)⟩,⟨⟨(R Z377 u40 40),(R (R (R Z5160 u14 14) u78 78) u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1499,Z6993,Z1499,Z1499⟩,(R u113 Z2632 113),Z3495⟩,⟨⟨(R Z615 u108 108),(R Z5719 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1894,(R Z7256 u82 82),Z1894,Z1894⟩,(R Z2880 u40 40),Z3773⟩,⟨⟨(R u20 Z976 20),Z6158,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2142,(R Z7529 u88 88),Z2142,Z2142⟩,(R u127 Z3061 127),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4987,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1355,(R (R Z6795 u88 88) u94 94),Z1355,Z1355⟩,(R Z2477 u44 44),Z3264⟩,⟨⟨(R u65 Z440 65),(R (R Z5181 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1631,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1631,Z1631⟩,(R u100 Z2685 100),Z3579⟩,⟨⟨(R u79 Z743 79),Z5752,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1942,(R Z7307 u88 88),Z1942,Z1942⟩,(R u49 Z2921 49),Z3861⟩,⟨⟨Z1023,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1023,Z1023⟩,⟨Z2181,(R Z7562 u88 88),Z2181,Z2181⟩,Z3110,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,(R (R Z6611 u44 44) u108 108),Z1142,Z1142⟩,⟨Z2295,(R Z7727 u94 94),Z2295,Z2295⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5099 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1403 20),Z6873,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2535 113),Z3316⟩,⟨⟨(R u15 Z518 15),Z5463,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1737,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1737,Z1737⟩,Z2756,Z3647⟩,⟨⟨(R u79 Z791 79),Z5832,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7374,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R Z2990 u26 26),Z4040⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4875 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R (R Z6686 u44 44) u108 108),Z1190,Z1190⟩,⟨Z2350,(R (R Z7811 u44 44) u108 108),Z2350,Z2350⟩,Z3215⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5139 u14 14) u78 78) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,(R Z6913 u82 82),Z1447,Z1447⟩,(R u113 Z2570 113),Z3412⟩,⟨⟨(R Z590 u44 44),Z5605,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z7227 u82 82) u94 94),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u63 Z2826 63),Z3739⟩,⟨⟨Z962,(R (R Z6011 u44 44) u108 108),Z962,Z962⟩,⟨Z2116,(R Z7508 u88 88),Z2116,Z2116⟩,(R u90 Z3010 90),(R (R (R Z4154 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4918 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,(R Z6760 u82 82),Z1287,Z1287⟩,(R (R Z2400 u78 78) u102 102),(R u127 Z3250 127)⟩,⟨⟨(R u104 Z386 104),(R (R (R Z5164 u14 14) u78 78) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6999,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2636 113),Z3521⟩,⟨⟨(R u15 Z634 15),(R Z5724 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1912,(R Z7269 u82 82),Z1912,Z1912⟩,(R Z2884 u40 40),Z3823⟩,⟨⟨(R u20 Z980 20),(R Z6186 u82 82),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2146,(R Z7542 u88 88),Z2146,Z2146⟩,Z3071,Z4540⟩⟩,⟨⟨⟨Z172,(R Z5003 u102 102),Z172,Z172⟩,⟨Z1366,(R Z6802 u88 88),Z1366,Z1366⟩,(R u104 Z2495 104),(R u63 Z3268 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5187 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z7085 u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2700,Z3614⟩,⟨⟨(R u79 Z747 79),(R Z5792 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1950 u40 40),(R Z7312 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2946 113),Z3866⟩,⟨⟨(R Z1048 u22 22),Z6402,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2185 u108 108),(R Z7639 u94 94),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3119,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4850 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R Z6655 u44 44) u108 108),Z1167,Z1167⟩,⟨Z2326,Z7756,Z2326,Z2326⟩,Z3177⟩,⟨⟨Z247,(R (R Z5116 u14 14) u78 78),Z247,Z247⟩,⟨Z1413,(R (R Z6877 u44 44) u108 108),Z1413,Z1413⟩,(R u113 Z2539 113),Z3323⟩,⟨⟨(R u79 Z539 79),(R Z5479 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1786 u36 36),(R (R Z7191 u82 82) u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2778 u22 22),Z3668⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5851,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2087,(R (R Z7389 u44 44) u108 108),Z2087,Z2087⟩,(R u90 Z2995 90),(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4891,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1200 20),(R Z6731 u82 82),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2359,(R (R Z7836 u44 44) u108 108),Z2359,Z2359⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z341 79),(R (R Z5143 u14 14) u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1465,(R Z6949 u88 88),Z1465,Z1465⟩,(R Z2593 u82 82),Z3434⟩,⟨⟨Z599,(R Z5622 u102 102),Z599,Z599⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u127 Z2846 127),Z3759⟩,⟨⟨(R Z966 u84 84),Z6023,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2128,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z2128,Z2128⟩,(R u63 Z3025 63),(R (R Z4173 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4955,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1330 90),(R Z6768 u94 94),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3254 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5170 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7022 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2658,Z3540⟩,⟨⟨(R u79 Z659 79),Z5736,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u104 Z2891 104),Z3831⟩,⟨⟨(R u20 Z984 20),(R Z6218 u82 82),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2167,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2167,Z2167⟩,(R Z3094 u44 44),(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5022 u102 102),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1375,(R (R Z6824 u44 44) u108 108),Z1375,Z1375⟩,(R u49 Z2518 49),(R u63 Z3272 63)⟩,⟨⟨Z459,(R (R Z5191 u14 14) u78 78),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7091 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2719 49),Z3618⟩,⟨⟨(R u79 Z752 79),(R Z5798 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2004 104),(R Z7319 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u113 Z2955 113),Z3878⟩,⟨⟨(R u86 Z1057 86),(R (R Z6475 u44 44) u108 108),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2204,(R (R Z7673 u44 44) u108 108),Z2204,Z2204⟩,(R Z3123 u108 108),(R (R Z4757 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4856,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1176 u88 88),(R (R Z6675 u44 44) u108 108),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R (R Z7762 u44 44) u108 108),Z2339,Z2339⟩,Z3197⟩,⟨⟨(R u86 Z276 86),(R (R Z5124 u14 14) u78 78),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1424 90),(R (R Z6896 u44 44) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2546 49),Z3327⟩,⟨⟨(R u79 Z550 79),Z5495,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1796 100),(R (R Z7207 u82 82) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u86 Z2794 86),Z3684⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5869,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2102,(R Z7412 u94 94),Z2102,Z2102⟩,Z3002,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4908 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1257 u26 26),(R (R Z6743 u44 44) u108 108),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2369,(R (R Z7846 u44 44) u108 108),Z2369,Z2369⟩,(R u63 Z3233 63)⟩,⟨⟨Z349,(R (R Z5147 u14 14) u78 78),Z349,Z349⟩,⟨(R Z1494 u94 94),(R Z6956 u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2621 113),Z3488⟩,⟨⟨Z608,Z5649,Z608,Z608⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R (R Z7252 u44 44) u82 82) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u127 Z2852 127),Z3763⟩,⟨⟨(R u20 Z972 20),Z6110,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2134,(R Z7525 u88 88),Z2134,Z2134⟩,(R u127 Z3050 127),(R (R Z4180 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4963,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6776,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3259 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5176 u14 14) u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1618,(R (R Z7030 u44 44) u108 108),Z1618,Z1618⟩,Z2678,Z3572⟩,⟨⟨(R u15 Z730 15),Z5748,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,(R Z7292 u82 82),Z1932,Z1932⟩,(R u104 Z2902 104),Z3849⟩,⟨⟨(R u20 Z988 20),(R Z6354 u88 88),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2171,(R (R (R Z7558 u44 44) u88 88) u108 108),Z2171,Z2171⟩,Z3099,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5047,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1389,(R Z6835 u94 94),Z1389,Z1389⟩,(R u113 Z2527 113),(R u127 Z3292 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5442,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2733 113),Z3633⟩,⟨⟨(R u15 Z763 15),(R Z5807 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2013 104),Z7340,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2965,Z3885⟩,⟨⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z6550 u44 44) u108 108),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2229,(R (R Z7681 u44 44) u108 108),Z2229,Z2229⟩,(R u63 Z3136 63),(R (R Z4766 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1129,Z6591,Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R (R (R Z7723 u44 44) u94 94) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5093 u14 14) u78 78) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1399 20),Z6845,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2532 113),(R u127 Z3297 127)⟩,⟨⟨(R u90 Z505 90),Z5460,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1734 u36 36),(R (R Z7177 u82 82) u94 94),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2745 113),Z3642⟩,⟨⟨(R u15 Z768 15),Z5821,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2064 104),Z7359,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2987 u26 26),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4872 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1187 20),(R (R Z6682 u44 44) u108 108),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2347,(R (R Z7808 u44 44) u108 108),Z2347,Z2347⟩,Z3209⟩,⟨⟨(R u15 Z308 15),(R (R Z5134 u14 14) u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1436 90),(R Z6909 u82 82),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u49 Z2551 49),Z3395⟩,⟨⟨Z562,Z5508,Z562,Z562⟩,⟨(R u100 Z1801 100),(R (R Z7214 u82 82) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u63 Z2811 63),Z3703⟩,⟨⟨(R u20 Z926 20),Z5995,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2110,(R (R Z7501 u88 88) u94 94),Z2110,Z2110⟩,(R u90 Z3007 90),(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4914 u14 14) u78 78),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u90 Z1267 90),(R (R Z6753 u82 82) u94 94),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R (R Z2396 u78 78) u102 102),(R u63 Z3247 63)⟩,⟨⟨(R Z378 u40 40),(R (R (R Z5161 u14 14) u78 78) u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1504,(R (R Z6996 u44 44) u108 108),Z1504,Z1504⟩,(R u113 Z2633 113),Z3496⟩,⟨⟨(R Z616 u108 108),(R Z5721 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1896,(R Z7266 u82 82),Z1896,Z1896⟩,Z2881,Z3774⟩,⟨⟨(R u20 Z977 20),Z6162,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2143,(R Z7530 u88 88),Z2143,Z2143⟩,(R u127 Z3062 127),Z4356⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4988,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1356,(R Z6796 u88 88),Z1356,Z1356⟩,(R Z2478 u40 40),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5182 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z7049 u82 82),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u100 Z2687 100),Z3598⟩,⟨⟨(R u79 Z744 79),(R Z5789 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,(R Z7308 u88 88),Z1943,Z1943⟩,(R u49 Z2932 49),Z3862⟩,⟨⟨(R Z1044 u22 22),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2182,(R Z7564 u88 88),Z2182,Z2182⟩,Z3112,(R (R Z4733 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,(R (R Z6612 u44 44) u108 108),Z1153,Z1153⟩,⟨Z2300,(R (R Z7743 u44 44) u108 108),Z2300,Z2300⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5100 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1404,(R (R Z6874 u44 44) u108 108),Z1404,Z1404⟩,(R u113 Z2536 113),Z3317⟩,⟨⟨(R u15 Z519 15),(R Z5473 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1753 100),(R Z7184 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2765,Z3649⟩,⟨⟨(R u79 Z792 79),Z5834,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z7375,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R Z2991 u26 26),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,(R (R Z6687 u44 44) u108 108),Z1191,Z1191⟩,⟨Z2351,Z7812,Z2351,Z2351⟩,Z3217⟩,⟨⟨(R u79 Z331 79),(R (R Z5140 u14 14) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,(R Z6914 u82 82),Z1452,Z1452⟩,(R u113 Z2572 113),Z3417⟩,⟨⟨(R Z591 u44 44),Z5606,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u127 Z2834 127),Z3746⟩,⟨⟨Z963,(R (R Z6012 u44 44) u108 108),Z963,Z963⟩,⟨Z2119,(R Z7509 u88 88),Z2119,Z2119⟩,Z3012,(R (R (R Z4155 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4919 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1317 90),(R Z6761 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3251 127)⟩,⟨⟨(R u104 Z392 104),(R (R Z5165 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7011 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2645,Z3522⟩,⟨⟨(R u79 Z656 79),Z5731,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2885 u40 40),Z3826⟩,⟨⟨(R u20 Z981 20),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2153,(R Z7543 u88 88),Z2153,Z2153⟩,Z3086,Z4542⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5008,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1369,(R Z6803 u88 88),Z1369,Z1369⟩,(R u104 Z2500 104),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5188 u14 14) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1657 u88 88),(R Z7086 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u49 Z2701 49),Z3615⟩,⟨⟨(R u79 Z748 79),(R Z5794 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1977,Z1977⟩,(R u113 Z2947 113),Z3868⟩,⟨⟨(R u86 Z1051 86),(R (R Z6430 u44 44) u108 108),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2186 u108 108),(R (R Z7647 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3120 u108 108),(R (R Z4753 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4852,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,Z6659,Z1168,Z1168⟩,⟨Z2327,(R (R Z7759 u44 44) u108 108),Z2327,Z2327⟩,Z3194⟩,⟨⟨Z251,(R (R (R Z5118 u14 14) u78 78) u102 102),Z251,Z251⟩,⟨(R u20 Z1414 20),Z6878,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u113 Z2540 113),Z3324⟩,⟨⟨(R u79 Z543 79),Z5484,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1787 u36 36),(R (R Z7203 u82 82) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u86 Z2783 86),Z3670⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5853,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,(R Z7399 u88 88),Z2089,Z2089⟩,Z2997,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4898,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1201 20),(R Z6734 u88 88),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2360,(R (R Z7843 u44 44) u108 108),Z2360,Z2360⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z343 79),(R (R Z5144 u14 14) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,(R Z6951 u88 88),Z1490,Z1490⟩,Z2594,Z3437⟩,⟨⟨Z602,(R Z5623 u102 102),Z602,Z602⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z7244 u82 82) u94 94),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u127 Z2847 127),Z3760⟩,⟨⟨(R Z967 u84 84),(R (R Z6082 u44 44) u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2130,(R (R Z7518 u88 88) u94 94),Z2130,Z2130⟩,(R u63 Z3037 63),(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4958,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z6769,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3255 127)⟩,⟨⟨Z406,(R (R Z5173 u14 14) u78 78),Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7027 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u20 Z2660 20),Z3553⟩,⟨⟨(R u79 Z660 79),Z5737,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1929,(R (R (R Z7286 u44 44) u82 82) u108 108),Z1929,Z1929⟩,Z2896,Z3832⟩,⟨⟨(R u20 Z985 20),(R (R Z6274 u44 44) u108 108),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2168,(R Z7553 u88 88),Z2168,Z2168⟩,(R Z3095 u44 44),(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5025 u102 102),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1376,Z6826,Z1376,Z1376⟩,(R u49 Z2524 49),(R u63 Z3273 63)⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z5192 u14 14) u78 78),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7094 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2727 113),Z3619⟩,⟨⟨(R u79 Z754 79),(R Z5799 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2006 104),(R Z7321 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2956 113),Z3880⟩,⟨⟨(R u86 Z1058 86),Z6490,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),(R (R Z7678 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3124,(R (R (R Z4759 u14 14) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4857,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1177 u88 88),(R (R Z6676 u44 44) u108 108),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,Z7763,Z2342,Z2342⟩,Z3198⟩,⟨⟨(R u86 Z285 86),(R (R Z5125 u14 14) u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1426,(R Z6901 u82 82),Z1426,Z1426⟩,(R u49 Z2547 49),Z3352⟩,⟨⟨(R u79 Z551 79),Z5496,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1797 100),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u86 Z2797 86),Z3686⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5871,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R (R Z7448 u44 44) u108 108),Z2104,Z2104⟩,Z3003,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4909 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1260 u26 26),Z6747,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2375,(R (R Z7847 u44 44) u108 108),Z2375,Z2375⟩,(R u63 Z3234 63)⟩,⟨⟨Z353,(R (R (R Z5157 u14 14) u78 78) u102 102),Z353,Z353⟩,⟨(R Z1495 u94 94),(R Z6957 u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2622 113),Z3489⟩,⟨⟨Z612,Z5691,Z612,Z612⟩,⟨Z1873,(R Z7253 u82 82),Z1873,Z1873⟩,Z2855,Z3764⟩,⟨⟨(R u20 Z973 20),(R Z6114 u88 88),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2135,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2135,Z2135⟩,(R u127 Z3051 127),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4965,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z6779 u88 88),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,Z2454,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5177 u14 14) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1628,Z7031,Z1628,Z1628⟩,(R u100 Z2679 100),Z3575⟩,⟨⟨(R u15 Z735 15),Z5749,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1933,(R Z7293 u88 88),Z1933,Z1933⟩,(R Z2907 u88 88),Z3854⟩,⟨⟨(R u20 Z989 20),(R Z6378 u88 88),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2172,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2172,Z2172⟩,Z3101,Z4628⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5051,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1390,(R Z6836 u94 94),Z1390,Z1390⟩,(R u113 Z2528 113),(R u127 Z3293 127)⟩,⟨⟨(R u90 Z488 90),(R Z5455 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7147 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2738 113),Z3635⟩,⟨⟨(R u15 Z764 15),(R Z5811 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,(R Z7343 u94 94),Z2029,Z2029⟩,Z2968,Z3886⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z6551 u44 44) u108 108),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2230,(R (R (R Z7692 u44 44) u94 94) u108 108),Z2230,Z2230⟩,(R u63 Z3140 63),(R (R Z4767 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21821 ok21821)
