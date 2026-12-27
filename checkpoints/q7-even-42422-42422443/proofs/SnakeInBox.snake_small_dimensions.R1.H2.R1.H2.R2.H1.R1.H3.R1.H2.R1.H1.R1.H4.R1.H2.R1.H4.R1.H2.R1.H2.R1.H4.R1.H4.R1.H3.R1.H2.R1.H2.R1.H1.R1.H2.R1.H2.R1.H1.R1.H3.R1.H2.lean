import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s26769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 9002983986652628320312) (lf 57349)) (node (lf 59927477723179) (lf 864776894657298456) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 860278798225293332) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 7305793440084505690132) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 7969939304621831503942) (lf 5301985295)) (node (lf 31339772796967) (lf 100066027552796) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 860288695306485802) (lf 14564384981) (lf 14564384981)) (node (lf 9187586568371679461560) (lf 118753161773092) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 9150449846254446313516) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 972885278027612228) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 882796791798988838) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348921001831055364) (lf 92368640737296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973352519) (lf 136353804124246) (lf 5973352519) (lf 5973352519)) (node (lf 139104396091627) (lf 134153237332060) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211569) (lf 6174670896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3178857) (lf 972880879511273532) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 864786790262095896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 81370236551188) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 909808493958610964) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225023082331373585) (lf 136352529055768) (lf 9002956974950468698186) (lf 1225023082331373585)) (node (lf 66524816023607) (lf 6420241649148895789096) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 107764957872176) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 1098979471933243428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361557) (lf 981891934036115520) (lf 10537361557) (lf 10537361557)) (node (lf 1564735) (lf 131953073193006) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1044943978019749958) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 8560136020396645777450) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 7600842263873569800208) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 945837291111481364) (lf 7584211023) (lf 7584211023)) (node (lf 3277117) (lf 1099005860212703280) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 9002902928456405270596) (lf 13355901063)) (node (lf 35737416622097) (lf 1116992771199516696) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098997070630109380) (lf 108864469516324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880247) (lf 9002956945263654748180) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 1062977062656868432) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 7084369471799921393704) (lf 105565532897448) (lf 105565532897448)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 141304224653501) (lf 108857020432420) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 1135023667417153620) (lf 1319067) (lf 1319067)) (node (lf 141300197728441) (lf 8855401021365870575662) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803301) (lf 1098989367538212938) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408153) (lf 101160438923312) (lf 3408153) (lf 3408153))) (node (node (lf 57728186064937) (lf 7084369458605781860368) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717255) (lf 8043735292514105196622) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 882786895388868628) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211591) (lf 9002857885863061717048) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476885643) (lf 3441023) (lf 8707836088069808390212) (lf 11476885643)) (node (lf 1466419) (lf 981902372551442456) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 134153237332004) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775554777) (lf 1062940778772611108) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642899) (lf 1116988376039227438) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 102266124582956) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1098983324787834936) (lf 1925283) (lf 1925283)) (node (lf 974943) (lf 972892974139195428) (lf 974943) (lf 974943))) (node (node (lf 10805813393) (lf 954842291477086224) (lf 10805813393) (lf 10805813393)) (node (lf 15369674949) (lf 117660629778496) (lf 15369674949) (lf 15369674949)) (node (lf 15906726059) (lf 1044950575089516626) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 891820483057057840) (lf 3260709) (lf 3260709))) (node (node (lf 96218878664843) (lf 9150512881256066826256) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 9150666041026793046100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 828743700665794580) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293521) (lf 7969903268128231079992) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548869) (lf 3178845) (lf 7305793462074738245692) (lf 548869)) (node (lf 59927477723173) (lf 1080956277062172696) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972369429) (lf 860285395295158292) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 882786896999645204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 972886377337913414) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221012) (lf 93464864358442) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615707) (lf 134148203610148) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 8855392013067104190508) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611204) (lf 1044942872669577284) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 846770192460939306) (lf 8657969217) (lf 8657969217))) (node (node (lf 30239321546759) (lf 6420241635954756255760) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047094341) (lf 138554572243056) (lf 7047094341) (lf 7047094341)) (node (lf 15906726061) (lf 1099005865245966440) (lf 15906726061) (lf 15906726061)) (node (lf 3227955) (lf 115454895603760) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 1098981670956695612) (lf 2483200005)) (node (lf 855780147877691534) (lf 1116988373152940056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1062930883168428052) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 8707773011286746021908) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 1098989367538188362) (lf 3422724115)) (node (lf 35737953443865) (lf 8855211866882985787432) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567303803656110108) (lf 111057050353712) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 68727329366109) (lf 103359462211620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12684861589) (lf 1116999922857476160) (lf 12684861589) (lf 12684861589)) (node (lf 516143) (lf 7600878309163263246382) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1098987168514957382) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 972870984175124522) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 9150368766067990708240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 8043708263219759530048) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 1098959680723779604) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 9002902918560800620594) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1179782) (lf 3424633) (lf 945863679390908484) (lf 1179782)) (node (lf 26941055115281) (lf 981890277923356696) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098997070629994644) (lf 12818448420) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2039929) (lf 1044916484390486036) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 963877534184423468) (lf 8707836095766389784658) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 9150449844055423057960) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 97862910869554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975676) (lf 1044943972181000228) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269911) (lf 1080983764853276707) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621465828) (lf 12818546768) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522841) (lf 1044936275599491120) (lf 3522841) (lf 3522841))) (node (node (lf 15637881001) (lf 9150404794865009737744) (lf 15637881001) (lf 15637881001)) (node (lf 130855776895118) (lf 8855401038958056620110) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129454063665) (lf 972858889278455828) (lf 62129454063665) (lf 62129454063665)) (node (lf 3162443) (lf 7969876246530466807864) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11611021451) (lf 89619861536784) (lf 8707908145663846449220) (lf 11611021451)) (node (lf 11289920813158002606098) (lf 1117024657037197336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108003719927611542) (lf 860288695038050342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283625) (lf 882798990016725028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 13087801408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 117659287601196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 972880879981101116) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 1062977062656868388) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 1134986279256260624) (lf 1319057) (lf 1319057)) (node (lf 98531217821735768159698950) (lf 138551351017536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1098993770618060882) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 107758314094640) (lf 3211559) (lf 3211559))) (node (node (lf 129205167022219) (lf 9150539902853831098384) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092925651) (lf 9150666044325327929434) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 8560117993903508357140) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 945857082321141816) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 8707746011679214305340) (lf 286739)) (node (lf 15906349229) (lf 11543085080) (lf 15906349229) (lf 15906349229)) (node (lf 64327135158341) (lf 882786897200971796) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 7453376399873705295892) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 1597464) (lf 1098987168514932806) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 8855274910680699322396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1044940128319766570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 891813885987192868) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 954870335869190202) (lf 14698373275) (lf 14698373275)) (node (lf 106115557073053) (lf 9298140892434703007788) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449927719) (lf 1098986069003329604) (lf 7449927719) (lf 7449927719)) (node (lf 17249050817) (lf 1044928579018031146) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811120685952419553314) (lf 7600833256674315042832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237858288320580) (lf 7600923349557583544374) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 139104396091565) (lf 747678904554389524) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 118753430536240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 1044938474623041596) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 12885426200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 105014500835364) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 81370035126292) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 1098993765584617552) (lf 10403094675)) (node (lf 11511056563710617518104) (lf 7600842277067709333544) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 17248755873) (lf 115455096930352) (lf 17248755873) (lf 17248755873)) (node (lf 114852675792889672658419772) (lf 1062952873400696868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778273) (lf 963883580894396494) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 972888583004946506) (lf 8121098345) (lf 8121098345)) (node (lf 3440913) (lf 97861903990832) (lf 3440913) (lf 3440913))) (node (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941707) (lf 8855392024062220468288) (lf 1941707) (lf 1941707)) (node (lf 16040943791) (lf 747678907372978196) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 9002983983354093436978) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885804043) (lf 3187075) (lf 1098986069003206724) (lf 2885804043)) (node (lf 62125695672337) (lf 954876376337989656) (lf 62125695672337) (lf 62125695672337)) (node (lf 103366625961301253300994070) (lf 118760074313764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528305946681) (lf 9003056024455457079316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14228299922) (lf 11678277678) (lf 1044953867785830488) (lf 14228299922)) (node (lf 32439015923739) (lf 95669054717996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 1062954527366152242) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 972888576092618788) (lf 1056891) (lf 1056891))) (node (node (lf 855771900466610318) (lf 1135039060579942512) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 129755190755408) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522845) (lf 891816085010481200) (lf 3522845) (lf 3522845))) (node (node (lf 32438613270539) (lf 7896071233846752313360) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436465169) (lf 9150566958536455831630) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1098959680723877908) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293515) (lf 891813886658396216) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11611119761) (lf 783715955024183312) (lf 8707773038774536716358) (lf 11611119761)) (node (lf 133602945163411) (lf 6420241642551826022428) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603545) (lf 945860936248999974) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641238713) (lf 1044928579017981988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054252200188107210772) (lf 14362894422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 7084369473998944649260) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 891820484734795844) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 1062940778772693030) (lf 2056431) (lf 2056431))) (node (node (lf 352291) (lf 6715317483540607893520) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 131955220676686) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792478765) (lf 1044953867785855064) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244331) (lf 108857020432432) (lf 3244331) (lf 3244331))) (node (node (lf 8633913990596238000266) (lf 9150548910053085855760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133604958691475) (lf 105015709261880) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 7305757411287486660628) (lf 7718199347) (lf 7718199347)) (node (lf 3539285) (lf 1062950674377605176) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 909830484996472892) (lf 1335431)) (node (lf 26941189316623) (lf 1116987273641295896) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672078421) (lf 945860935041040404) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664576213) (lf 891794096254402580) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023081257508878) (lf 113262784528408) (lf 972888576092667978) (lf 1225023081257508878)) (node (lf 9076653868811560468630) (lf 9150512887853136592924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453652033690) (lf 1098971775352168490) (lf 137453652033690) (lf 137453652033690)) (node (lf 16846315707) (lf 972878680487821348) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478020867438799962132) (lf 1135014320964337722) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135012671898730652) (lf 100067235512366) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 108858027147334) (lf 15638257863) (lf 15638257863)) (node (lf 2105585) (lf 7231970447087142141994) (lf 2105585) (lf 2105585))) (node (node (lf 96218610196615) (lf 9297933711458680799248) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 8855301946572114755638) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484269) (lf 846758097832935444) (lf 16980484269) (lf 16980484269)) (node (lf 3326265) (lf 127550328897584) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3506545) (lf 891820483728162884) (lf 1630343)) (node (lf 62125695688749) (lf 16643981336) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771141) (lf 105015708942372) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130791) (lf 7969939277134040809492) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 1098997064119550032) (lf 14161207443)) (node (lf 106115288719529) (lf 116559507521576) (lf 106115288719529) (lf 106115288719529)) (node (lf 2097312) (lf 129755190755376) (lf 2097312) (lf 2097312)) (node (lf 139105067245757) (lf 972885277557686308) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778267) (lf 963886881576763476) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 8855301942174068244526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 1044946171204460618) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277077) (lf 846777889042399280) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999399) (lf 119856431841296) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 9298122889031309770816) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 8707628896098669903892) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 7453331383668640809016) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1269899) (lf 3539325) (lf 8707809066472044118084) (lf 1269899)) (node (lf 62126769446929) (lf 1135020364117164056) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 127556167467044) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643491687329514818043960) (lf 846767993437601828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3691192343) (lf 878307492130979886) (lf 1099005860212703324) (lf 3691192343)) (node (lf 103916399648939) (lf 8855220876281263800364) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 909832140437930040) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 6174670884) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 783705503086870544) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 972892981051457618) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 103360267518000) (lf 3522847) (lf 3522847))) (node (node (lf 90068884532267570048622626) (lf 9298023783451228373008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 6936804515414115024916) (lf 141303419347177) (lf 141303419347177)) (node (lf 3457359) (lf 8560181064089500958776) (lf 3457359) (lf 3457359)))) (node (node (node (lf 94568470151306) (lf 819744752043212816) (lf 108857825820742) (lf 94568470151306)) (node (lf 1089971177395601554) (lf 8855211860285916020764) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 1062954526560845862) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 103358119936036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 16644333688) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 9297978762848117375020) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 107758515519556) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 7969822193439333613606) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 8855139796094808195088) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 131955623329876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 1098997064119607384) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408175) (lf 111056043720752) (lf 3408175) (lf 3408175))) (node (node (lf 33538393350187) (lf 9298239956233342550032) (lf 33538393350187) (lf 33538393350187)) (node (lf 8043744303020015894674) (lf 127556167467103) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 7969840197942238478356) (lf 16443662515) (lf 16443662515)) (node (lf 3473751) (lf 9002956965054864048184) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 1062950674377703480) (lf 90117)) (node (lf 33538393350181) (lf 11274616856) (lf 33538393350181) (lf 33538393350181)) (node (lf 51133264076883) (lf 747678908379611156) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 882786896194338836) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 945864779573641286) (lf 9731956875)) (node (lf 30239992635415) (lf 102265050841116) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 860290894329774122) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854497302006923448) (lf 6174408740) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 10537361547) (lf 10537361547)) (node (lf 11658900736126696767532) (lf 9298023798844391161900) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443613413) (lf 107764958068804) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 1098969576328790054) (lf 8658067521) (lf 8658067521))) (node (node (lf 10773348923200854310916) (lf 7084306408210998558736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094343) (lf 131956025983066) (lf 7047094343) (lf 7047094343)) (node (lf 16175177963) (lf 134148203995228) (lf 16175177963) (lf 16175177963)) (node (lf 3244337) (lf 127550328799280) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3211625) (lf 103360267681852) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 954858784151683096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 1044940126843371540) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 7748542319452104507412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187983) (lf 138551552344088) (lf 972888576361168970) (lf 1187983)) (node (lf 31339772715033) (lf 94569274638376) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 107758515421232) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 882808885621522468) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 1080969474624847936) (lf 12684861595) (lf 12684861595)) (node (lf 532543) (lf 136351119769646) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 8707709972986590625834) (lf 3219847) (lf 3219847))) (node (node (lf 6715398561535624495238) (lf 7822203192758487072784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 8043744288718243676218) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 972858889278357524) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 1099008059235991600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 7969903274725300846660) (lf 13356032135)) (node (lf 62126769446959) (lf 927847081589604376) (lf 62126769446959) (lf 62126769446959)) (node (lf 972894631594852500) (lf 108858027065380) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781975) (lf 972858889547218964) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1099005860212703312) (lf 1220629)) (node (lf 1116998273120780456) (lf 9150404808059149271080) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876647) (lf 882803389875388466) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 945864778902454308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 869299194305118368) (lf 9150666020136072118318) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789388457) (lf 115461539381328) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424537) (lf 945857082320945200) (lf 3424537) (lf 3424537))) (node (node (lf 12416524455) (lf 7822239221555506102288) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 8855392031758801862734) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 891794094777827348) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375433) (lf 7305793459875714990136) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 9002983993249698086980) (lf 13624369291)) (node (lf 32439284424723) (lf 1080981565829988376) (lf 32439284424723) (lf 32439284424723)) (node (lf 972895731106496662) (lf 134148203995172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775554745) (lf 93461709930532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 105564659515436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 1098979471933562936) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 118753430536228) (lf 909407) (lf 909407))) (node (node (lf 12953329821) (lf 963849490866044944) (lf 12953329821) (lf 12953329821)) (node (lf 125358554259650) (lf 119859653066816) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 107757508788272) (lf 3309861) (lf 3309861))) (node (node (lf 129204361732267) (lf 9298086833846011674640) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 8855419057754612645974) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 7748461254658811691028) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162451) (lf 909828285973217336) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 882808886426894396) (lf 90119)) (node (lf 12684992683) (lf 1116985074618007576) (lf 12684992683) (lf 12684992683)) (node (lf 51132995625029) (lf 860288693830090772) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 8560172037099036901396) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 1135014318145765392) (lf 8560262136579375169606) (lf 11745222795)) (node (lf 135802102669491) (lf 136349911810076) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 972882534281707562) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 97861903990820) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 8043744281021662281772) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 1062957277017636932) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 882798990016774186) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628540153895) (lf 94567664025616) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159877) (lf 138555109113976) (lf 7047159877) (lf 7047159877)) (node (lf 16175177957) (lf 1099005860212703327) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 1044950569250865200) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 972880879779774524) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1135002771930857496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632852) (lf 1098959680724000788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 9002920916466635718676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 878304192388087836) (lf 972892974139195472) (lf 5570207763)) (node (lf 66524816023593) (lf 9297933724652820332584) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 12818448432) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 972880879511109668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846764701413228692) (lf 1135012670153392192) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581247) (lf 7822239238048180518958) (lf 1581247) (lf 1581247)) (node (lf 8121032807) (lf 111063492853834) (lf 8121032807) (lf 8121032807)) (node (lf 3326211) (lf 8707836073776157229098) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707295297670) (lf 9297942718657935556624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 8855365002464456196160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 747678905225494548) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 9002920932959310135346) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11275468934) (lf 3449251) (lf 972885277557784644) (lf 11275468934)) (node (lf 62125695672361) (lf 1080969471201902616) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 6375997476) (lf 1761367) (lf 1761367)) (node (lf 70926621122617) (lf 1062930883168403476) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 117108525670547) (lf 981879287706239020) (lf 9002984000946279481426) (lf 117108525670547)) (node (lf 136352328261800) (lf 9298023796645367906344) (lf 136352328261800) (lf 136352328261800)) (node (lf 1892581) (lf 105015306584114) (lf 1892581) (lf 1892581)) (node (lf 1153060609606910140) (lf 1062958370958917668) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1269903) (lf 1080983764853276739) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 116560447045686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579048063144) (lf 6376095824) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375389) (lf 1062950674377408560) (lf 3375389) (lf 3375389))) (node (node (lf 127555698237606) (lf 9297978747454954586128) (lf 127555698237606) (lf 127555698237606)) (node (lf 130855776862350) (lf 9150548944137946316878) (lf 130855776862350) (lf 130855776862350)) (node (lf 111225898279995991999184976) (lf 81370034864148) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195211) (lf 8560172056890246201400) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1187979) (lf 107212047581200) (lf 9003056050843736145988) (lf 1187979)) (node (lf 11289920815357025861650) (lf 1135039055815114776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 882810541465698342) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 891806189405683748) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31338296188949) (lf 13825761358) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 131952938975276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 105015977672764) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 828753594659766310) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 6346382602065745772560) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 116562057658446) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1098993765584724050) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 1044942872669356080) (lf 3227943) (lf 3227943))) (node (node (lf 6862972516324592599178) (lf 9298113855443775946768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211795902611) (lf 9298276037806919712880) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 8707691946493453205524) (lf 7852679219) (lf 7852679219)) (node (lf 3293523) (lf 972878680488017976) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 891816085681651772) (lf 77978150488493595035746308)) (node (lf 129754989961386) (lf 819749693805658136) (lf 129754989961386) (lf 129754989961386)) (node (lf 46734814781461) (lf 891817739512496148) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 891794095449096212) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 105564055535640) (lf 9003056051943247773766) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 9150422815860589019164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1044928579018416170) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 909828284765110308) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 981891933633462330) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 9150666019036560490540) (lf 139101174472877) (lf 139101174472877)) (node (lf 6912794663) (lf 909835989198389318) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 1062942977795948586) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811084653856798556166) (lf 7822194185559232315408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237858288402502) (lf 7822284278442500816950) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16175177901) (lf 765693303332306964) (lf 16175177901) (lf 16175177901)) (node (lf 3506487) (lf 1044953867785797680) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1171591) (lf 3441009) (lf 8707908141265799938108) (lf 1171591)) (node (lf 26941189365801) (lf 14227767320) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470319301) (lf 105014769303588) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 1044916484390387732) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 118753430536272) (lf 12013707411)) (node (lf 11511308769138242404392) (lf 8855220874082240544808) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2097368) (lf 12818546736) (lf 2097368) (lf 2097368)) (node (lf 114852675792889672658288700) (lf 1098981670956531748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 7822257252446690033710) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 972888576562495562) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 1044932977064558640) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241189) (lf 113259361976336) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941701) (lf 8043744292016778559552) (lf 1941701) (lf 1941701)) (node (lf 16040911055) (lf 747678908178284564) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 8707908135768241799218) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885902347) (lf 3219847) (lf 7969939303522319876164) (lf 2885902347)) (node (lf 35737416572945) (lf 963883575726948376) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038939215151126) (lf 118753631862820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 9003074038853966594068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 116558702747794) (lf 11677491246) (lf 1062968266563747928) (lf 116558702747794)) (node (lf 67623924949035) (lf 6715398563727063498796) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1098983324385181746) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 1062960569982205988) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 702640708586242064) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 129749620613200) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359007) (lf 103359462211632) (lf 3359007) (lf 3359007))) (node (node (lf 58827831877675) (lf 8043645186436697161744) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434513) (lf 9298140911126400680014) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 801722102901522452) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342667) (lf 7748524324844804292664) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1286289) (lf 878297594512916496) (lf 9002920943954426413126) (lf 1286289)) (node (lf 133603213598867) (lf 94568469331996) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901719) (lf 972882534013272102) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 1062942977795899428) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573028832560988180) (lf 14631067738) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 7600878308063751618604) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 909834889686761540) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 9002812839971183280166) (lf 2056383) (lf 2056383))) (node (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 136353267253326) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930605) (lf 1062968272133914712) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 972886377069330480) (lf 3309867) (lf 3309867))) (node (node (lf 8633913991695749628042) (lf 9298122862643030704144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 107764958093380) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 7453331363877431509012) (lf 16577896691) (lf 16577896691)) (node (lf 3359063) (lf 1098979471933440056) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 8707773033276978577468) (lf 1597575)) (node (lf 61026184060967) (lf 1135001672419213336) (lf 61026184060967) (lf 61026184060967)) (node (lf 51133264076821) (lf 972882532805312532) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028069) (lf 8560181044298291658772) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1225023082331250702) (lf 116561319460888) (lf 1062960569982255178) (lf 1225023082331250702)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 137453651968154) (lf 105015306240048) (lf 137453651968154) (lf 137453651968154)) (node (lf 16846250203) (lf 101161244229668) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164982626875818004) (lf 927848738507571264) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9298023808194401632412) (lf 102266258800686) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638257831) (lf 945864779774967878) (lf 15638257831) (lf 15638257831)) (node (lf 17248952513) (lf 7305757423382114566186) (lf 17248952513) (lf 17248952513))) (node (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 9150449851752004452406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9298240007368016167084) (lf 891794094777729044) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359035) (lf 129749620588592) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 7969885260326791331908) (lf 11208351879)) (node (lf 35737416622121) (lf 864791188308672536) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 105015977410596) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 945837291782946836) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 774711505823563816) (lf 127550328897616) (lf 12013756563)) (node (lf 136902151184567) (lf 131952670539816) (lf 136902151184567) (lf 136902151184567)) (node (lf 17181638816) (lf 129749620613168) (lf 17181638816) (lf 17181638816)) (node (lf 139105067180221) (lf 1044942872669356068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 188431) (lf 981901280086278228) (lf 188431) (lf 188431)) (node (lf 96718788228421268288176160) (lf 9150449847353957941294) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136905372803303) (lf 1062960575552520266) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 882806686598234160) (lf 3293461) (lf 3293461))) (node (node (lf 31339370061861) (lf 131951059927056) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 9002776801278559600660) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 846777890384609336) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1400971) (lf 3359103) (lf 9002956971651933814852) (lf 1400971)) (node (lf 91882494649641645491191848) (lf 963886874261880856) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804250415303) (lf 127550328922148) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 91264834125860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 927848737299611694) (lf 1099008059235991644) (lf 5838675991)) (node (lf 138001394393267) (lf 9150368781461153497132) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 101161445752888) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 127550328799268) (lf 1007727) (lf 1007727))) (node (node (lf 2214797329) (lf 9663873040) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 972892974609006674) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 1044938474622779440) (lf 3178789) (lf 3178789))) (node (node (lf 90068884478223274941366282) (lf 7822347307946563190800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 8043744303011894837332) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837160) (lf 7231952420594004721684) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3490127) (lf 8707755016679445807160) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171471) (lf 864780748316999696) (lf 1044943972181082182) (lf 1171471)) (node (lf 1089973376418857106) (lf 9297933718055750565916) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385241) (lf 1098983323579875366) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360920) (lf 107756703318052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 7822257251347178405932) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 945863686705791044) (lf 6778560549) (lf 6778560549)) (node (lf 1153058960071049406) (lf 8560118003799113007142) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10773096719422698307588) (lf 9297861653864642740240) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436399685) (lf 136353669906516) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314407980) (lf 127556167467100) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457327) (lf 1044946171204288560) (lf 3457327) (lf 3457327))) (node (node (lf 59926672416811) (lf 9298275985030361579536) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929188018558074372242) (lf 134153237332063) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 846758099980615700) (lf 16577880275) (lf 16577880275)) (node (lf 3490135) (lf 972878680756518968) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 8707908139066776682552) (lf 155653)) (node (lf 59926672416805) (lf 819747494782369816) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972369477) (lf 860280997248581652) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 7748515297854340235284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 8707809067571555745862) (lf 9731956871)) (node (lf 65424633258023) (lf 105563585773596) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 882810541734133802) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 127550328537124) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 8043708252224643252268) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676933) (lf 107758515617860) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 972868785151868966) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 7047159879) (lf 136354072559706) (lf 7047159879) (lf 7047159879)) (node (lf 132507057873069) (lf 1062977068226936936) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162419) (lf 129749620490288) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1044938474622943292) (lf 1597587)) (node (lf 96218744414351) (lf 963865983540641816) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1044916484390510612) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 7969903248337021779988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1319057) (lf 10940022812) (lf 8707836091368343273546) (lf 1319057)) (node (lf 66524279136297) (lf 7084324435803647606824) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 108864469516336) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084845) (lf 891816085010481188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805813397) (lf 1080971125838446656) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 138550143057966) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1062958376529264710) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 9002857878166480322602) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707362447522) (lf 7895990169053459496976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 7822347334334842257472) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 81370034765844) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 882803388868755506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342585991) (lf 3252619) (lf 909834883042984004) (lf 11342585991)) (node (lf 62125695688721) (lf 954868679756480536) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098997070630109332) (lf 111063492804644) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 8707836061681529323540) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 878307491996762156) (lf 1099008059235991632) (lf 46731190542357)) (node (lf 136352328261814) (lf 7600923341861002149928) (lf 136352328261814) (lf 136352328261814)) (node (lf 942183) (lf 891817741525762098) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 972886377069330468) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319055) (lf 1117010368419266646) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151800) (lf 9298239972726016966702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835899561) (lf 115455096930384) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473689) (lf 972878680487821360) (lf 3473689) (lf 3473689))) (node (node (lf 128105521160359) (lf 7896026197850478526480) (lf 128105521160359) (lf 128105521160359)) (node (lf 130855776895174) (lf 9150539936938691559502) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129722695729) (lf 81369229557780) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424585) (lf 882806687403638840) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13624500363) (lf 3506559) (lf 1044942872669552708) (lf 13624500363)) (node (lf 63225878470707) (lf 1117010363385823256) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108004270019068054) (lf 105014500917286) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775456473) (lf 828755793682972708) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642887) (lf 1135014320159031342) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 113261241024556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 882810542942093372) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 1062968266563715108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319069) (lf 1080943082922508304) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1062964973599031378) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 945863679390810160) (lf 3326245) (lf 3326245))) (node (node (lf 129205167038635) (lf 8043735258429244735504) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020456222074355730) (lf 9150566962934502342742) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663525096) (lf 7969822183543728963604) (lf 140753663525096) (lf 140753663525096)) (node (lf 3195219) (lf 8707773031077955321912) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 7969876248729490063420) (lf 155655)) (node (lf 130304812884139) (lf 1134999473395925016) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672045651) (lf 860290892853379092) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 8707745989688981749780) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 95668450738200) (lf 8707836089169320017990) (lf 13892706443)) (node (lf 135802102669479) (lf 138548935098396) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 105014769713194) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1098976173398310948) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021037) (lf 8855401020266358947884) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274567) (lf 1062957271447494724) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 93463857463338) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199943) (lf 6715389541134645952528) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159889) (lf 7084387493895012302902) (lf 7047159889) (lf 7047159889)) (node (lf 132507057823917) (lf 1099008064269221996) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309875) (lf 1062964968028782640) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 8560262131081817030716) (lf 4630814725)) (node (lf 1071961176664260750) (lf 12214255640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 1098983322371915796) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748884) (lf 945837291111841812) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570453523) (lf 864780749122306076) (lf 115454895603792) (lf 5570453523)) (node (lf 66524816023577) (lf 95668786282536) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 6375997488) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 103360267517988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 1135014321366990912) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 7896026214343152943150) (lf 1564859) (lf 1564859)) (node (lf 7047274537) (lf 111057050402890) (lf 7047274537) (lf 7047274537)) (node (lf 3350935) (lf 828760191729549360) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 100065222246416) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 9298086860234290741312) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 6789149498030877360148) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 1098976173398556722) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1376390) (lf 3506553) (lf 1044942872669454404) (lf 1376390)) (node (lf 35737416605713) (lf 1116998268757737496) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587207) (lf 115461539381284) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 1098959680724238356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10470203538) (lf 981891932693938220) (lf 1044950569250947154) (lf 10470203538)) (node (lf 1531963) (lf 8855419032465845207080) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1044940128856637490) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 1098987168514752548) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1564827) (lf 1117012565295038554) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 127556167467088) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391773) (lf 1098979471933243440) (lf 3391773) (lf 3391773))) (node (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 9298122896727891165262) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225898279995991999184944) (lf 1044916484390125588) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3244363) (lf 9002893914660080746552) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1286283) (lf 774708755769425936) (lf 7748542346939895201862) (lf 1286283)) (node (lf 102816619585683) (lf 6346436651858344083484) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401685) (lf 882796792805621798) (lf 5973401685) (lf 5973401685)) (node (lf 141303956283577) (lf 93463857414180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48932092846101) (lf 13826023502) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 136350985551916) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1062954528037240892) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 91264834207782) (lf 2105535) (lf 2105535))) (node (node (lf 303139) (lf 6420169578360718196752) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 117661569302606) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 118760074346584) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 1062957271447273520) (lf 3260711) (lf 3260711))) (node (node (lf 8633913991695816810658) (lf 8043744265628499492880) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361361107) (lf 12818571300) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896947) (lf 9002839851673342902292) (lf 7986896947) (lf 7986896947)) (node (lf 3342675) (lf 101161244426296) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 8560181066288524214332) (lf 1138823)) (node (lf 1433647) (lf 864785690750451736) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 105013293219860) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 7748524305053594992660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 107215269134360) (lf 9003074066341757288518) (lf 1187857)) (node (lf 9076653869361651925142) (lf 7896134290838605381660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453652033738) (lf 1062954526829281322) (lf 137453652033738) (lf 137453652033738)) (node (lf 16980598971) (lf 101160438923300) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477269) (lf 1080966176089964602) (lf 33537319477269) (lf 33537319477269)) (node (lf 864795044787617948) (lf 9298239971626505338924) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040927463) (lf 909835982755938374) (lf 16040927463) (lf 16040927463)) (node (lf 2105593) (lf 9002812842170206535722) (lf 2105593) (lf 2105593))) (node (node (lf 88859811120682653817520134) (lf 8855211853688846254096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 81367081975828) (lf 16980484325) (lf 16980484325)) (node (lf 3211577) (lf 1062968266563715120) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3457393) (lf 9003056046445689634876) (lf 1237127)) (node (lf 35737416622125) (lf 14630469656) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 12818186276) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1062930883168305172) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 1044953867785797712) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 100066832859176) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1769632) (lf 6376095792) (lf 1769632) (lf 1769632)) (node (lf 114852675792889672121417788) (lf 891820483057057828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 35738222010417) (lf 7822284274044454305838) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584161833) (lf 111057050501194) (lf 7584161833) (lf 7584161833)) (node (lf 3522833) (lf 1062947375842476080) (lf 3522833) (lf 3522833))) (node (node (lf 31339370061863) (lf 116557896908816) (lf 31339370061863) (lf 31339370061863)) (node (lf 15839346884) (lf 8855401031261475225664) (lf 15839346884) (lf 15839346884)) (node (lf 16040911023) (lf 9002758786880050085908) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 9003056040948131495986) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 945863680062013508) (lf 5033517067)) (node (lf 62126769446953) (lf 981897974504865816) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215052822) (lf 12818546724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 91262686642212) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14228357269) (lf 819750800632234030) (lf 1098997064119582808) (lf 14228357269)) (node (lf 94902964506261946789871642) (lf 7084333445201925619756) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 1098976173398679602) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 115454224498724) (lf 1056879) (lf 1056879))) (node (node (lf 2214830105) (lf 756683904919994384) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 116560715481146) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 134153237332048) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 945859281344233520) (lf 3408159) (lf 3408159))) (node (node (lf 32438747488267) (lf 8855301925681393827856) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965201) (lf 9150666037728258162766) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 8707664924895688933396) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359055) (lf 7969885253729721565240) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1417361) (lf 10939924496) (lf 945864778902536262) (lf 1417361)) (node (lf 837769598262853778) (lf 6715389547731715719196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973401625) (lf 972868785353195558) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185305) (lf 97859890708516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573028833030774806) (lf 16107462768) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 33539064438813) (lf 7822239236948668891180) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693605) (lf 909834883244310596) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 7305739406784581795878) (lf 2023663) (lf 2023663))) (node (node (lf 1368227) (lf 7822122127965194256400) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 117661971955796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 1062968266563772504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326251) (lf 1044943972181000240) (lf 3326251) (lf 3326251))) (node (node (lf 1417261) (lf 9298140877041540218896) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 115461539487826) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 846758099175309332) (lf 16846332147) (lf 16846332147)) (node (lf 3408215) (lf 7969939296925250109496) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 9002920938456868274236) (lf 1204363)) (node (lf 25841409253391) (lf 11677319192) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 972858889748545556) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 8707754996888236507156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389090458612408334) (lf 117658683621400) (lf 1098989367538090058) (lf 10035389090458612408334)) (node (lf 35737953558569) (lf 8855401011470265925660) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020317460381850) (lf 105015708942384) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846250171) (lf 1044936275599491108) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 954870336271843392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429847708) (lf 105564793733166) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 972886377539240006) (lf 16040911047) (lf 16040911047)) (node (lf 2105537) (lf 846770193803214890) (lf 2105537) (lf 2105537))) (node (node (lf 100616656707719) (lf 6715398548333900709904) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328513094792527882) (lf 9298023804341949300790) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 909808493555646484) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 134148203970608) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 891820484533469252) (lf 13355835527)) (node (lf 26941189333009) (lf 981884780365135896) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771093) (lf 107764957872164) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 8560235087493820203028) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 783720904101576748) (lf 129749620588624) (lf 14161240211)) (node (lf 136901614297257) (lf 136350717116456) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 134153237332016) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 1062957271447273508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 1080980471888609364) (lf 778263) (lf 778263)) (node (lf 96718788228421268019740704) (lf 9298023799943902789678) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132506789404841) (lf 1062960569982378058) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326229) (lf 891813885987192880) (lf 3326229) (lf 3326229))) (node (node (lf 57727649128485) (lf 136349106503696) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 9298239982621621616704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 828743699055116308) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 846777891189915704) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1663115) (lf 3383707) (lf 972885277826285636) (lf 1663115)) (node (lf 91882494582086001678942224) (lf 981901273039798296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 129755190755364) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 972868784883023908) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838921751) (lf 954870335063883822) (lf 9003074085033454960744) (lf 5838921751)) (node (lf 103916399583387) (lf 9297942734051098345516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 105015709237304) (lf 1990891) (lf 1990891)) (node (lf 1007711) (lf 129749620490276) (lf 1007711) (lf 1007711))) (node (node (lf 4362346521) (lf 819734300642705424) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 113262583201856) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 115461539463250) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 1062952873400696880) (lf 3195173) (lf 3195173))) (node (node (lf 90068884532266470469812234) (lf 7896134284241535614992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 9150548947436481200212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 7305739396888977145876) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211601) (lf 9002902921859335503928) (lf 3211601) (lf 3211601)))) (node (node (node (lf 3154255887) (lf 878307490117713936) (lf 1062958370958999622) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 95667980976156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426865689) (lf 1098969576328912934) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812360888) (lf 5369102372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 16912769148) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 7822284272944942678060) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906709733) (lf 945863680263340100) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 8707691956389057855526) (lf 2105473) (lf 2105473))) (node (node (lf 10773348923201055662114) (lf 6346436645261274316816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5973270597) (lf 138552693194836) (lf 5973270597) (lf 5973270597)) (node (lf 13429788191944845590572) (lf 127550328922204) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506479) (lf 115454224498736) (lf 3506479) (lf 3506479))) (node (node (lf 33538124898341) (lf 783712100156669976) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206032956583854226) (lf 105013292859412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 8560136008302017871892) (lf 16577880243) (lf 16577880243)) (node (lf 3539287) (lf 8560262128882793775160) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 9003074058645175894072) (lf 286725)) (node (lf 59927477755949) (lf 864783491727163416) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327403610195) (lf 105013292957716) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 7969876226739257507860) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1116982327450206224) (lf 9002956972751445442630) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 116558702215196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 882798991828877354) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 129749620228132) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 954870335600754742) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187757) (lf 8855364991469339918380) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443547845) (lf 1044942878508122180) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 828755793683021866) (lf 8658034753) (lf 8658034753))) (node (node (lf 30239724216359) (lf 9150341744470226436112) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352517) (lf 136355548954736) (lf 5973352517) (lf 5973352517)) (node (lf 16980484331) (lf 1062977062656868447) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 134148203872304) (lf 3195187) (lf 3195187)))) (node (node (node (lf 873787397950750854) (lf 3244397) (lf 1062952873400860732) (lf 873787397950750854)) (node (lf 131403384971431) (lf 1080959575597105176) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 1062954525352886292) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 909808494763917332) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1204243) (lf 13087506460) (lf 9002983996548232970314) (lf 1204243)) (node (lf 66524279136281) (lf 7822194198753371848744) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846287716436) (lf 108858027065392) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70926889558125) (lf 909830483788398628) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12684894365) (lf 1116998271643877440) (lf 12684894365) (lf 12684894365)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 1062958370959122502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 1062942977796210730) (lf 3293443) (lf 3293443))) (node (node (lf 8486285992611741450374) (lf 8855220860888101011472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 7896134310629814681664) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 1062930883167944724) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 9002893911361545863218) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11275468934) (lf 3375481) (lf 9002920942854914785348) (lf 11275468934)) (node (lf 35737416605737) (lf 963875879145439256) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 111057050353700) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 9002983966861419020308) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 963864889196724268) (lf 972892974407680082) (lf 10182981044251920580612)) (node (lf 136351858475176) (lf 8855301938875533361192) (lf 136351858475176) (lf 136351858475176)) (node (lf 942187) (lf 105015306485810) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 108857825738788) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 1135024766928781398) (lf 1564833) (lf 1564833)) (node (lf 9445602264933595545760) (lf 102266795671606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803241) (lf 118753631862864) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 101161244229680) (lf 3490073) (lf 3490073))) (node (node (lf 15637749927) (lf 8855256889685120040976) (lf 15637749927) (lf 15637749927)) (node (lf 113813011087502) (lf 8043744299713359953998) (lf 113813011087502) (lf 113813011087502)) (node (lf 62129722499121) (lf 945837291111579668) (lf 62129722499121) (lf 62129722499121)) (node (lf 3457353) (lf 7748515317645549535288) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10537279627) (lf 3539327) (lf 1098986069003305028) (lf 10537279627)) (node (lf 11289668611578869858322) (lf 1080983764853276696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108004270018969750) (lf 860285396503117862) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775456441) (lf 846770192460890148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 12886237248) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 116559775957036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 909832140706365500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 1098997064119549988) (lf 2105595) (lf 2105595))) (node (node (lf 12953329809) (lf 1116971880478343184) (lf 12953329809) (lf 12953329809)) (node (lf 5839118407) (lf 136352327729216) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 1062964968028889170) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 972885277557686320) (lf 3162407) (lf 3162407))) (node (node (lf 102816082649227) (lf 8855391997673941401616) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 9298140915524447191126) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 828743701471100948) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 9002920936257845018680) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 8560172059089269456956) (lf 155659)) (node (lf 15906218155) (lf 783720896249823256) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 882810540257738772) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 9002893894868871446548) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 107214061027352) (lf 1062958370959097926) (lf 11745222791)) (node (lf 135801968418983) (lf 7084369465202851627036) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 93464864456746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 846777889042399268) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 927848738104918074) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 8855419034664868462636) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1098986074036666436) (lf 7047274535) (lf 7047274535)) (node (lf 2105597) (lf 972870983906361386) (lf 2105597) (lf 2105597))) (node (node (lf 56628540203047) (lf 7084324422609508073488) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061658427460) (lf 7822257256844736544822) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16980517101) (lf 1099008059235991647) (lf 16980517101) (lf 16980517101)) (node (lf 3326259) (lf 1098993765584617520) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 8707836083671761879100) (lf 2617368583)) (node (lf 1071961176664227982) (lf 12482723864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 1098959680724262932) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147479) (lf 972858889278717972) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 878307490923020316) (lf 1062964968028782672) (lf 10134659219)) (node (lf 66524279021593) (lf 7084333443002902364200) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 115461539381296) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 1044938474622779428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 954876383787122766) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 8855256906177794457646) (lf 1564855) (lf 1564855)) (node (lf 8121032805) (lf 945866978798223434) (lf 8121032805) (lf 8121032805)) (node (lf 3375377) (lf 882803388063301680) (lf 3375377) (lf 3375377))) (node (node (lf 26940786663461) (lf 102264245534736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663173) (lf 8043735284817523802176) (lf 1663173) (lf 1663173)) (node (lf 16040943823) (lf 6936723450620822208532) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 8707809056576439468082) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1376400) (lf 3539321) (lf 1062957271447371844) (lf 1376400)) (node (lf 62126769446957) (lf 1135012667535654936) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 115455096930340) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 8707908119275567382548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558702747794) (lf 1080958479508570156) (lf 1098993765584699474) (lf 116558702747794)) (node (lf 33539064487979) (lf 9150666016837537234984) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 1044932977064927282) (lf 1990885) (lf 1990885)) (node (lf 1153060609204256956) (lf 111056043720740) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 127550328922192) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490077) (lf 882808885621522480) (lf 3490077) (lf 3490077))) (node (node (lf 32438747504683) (lf 7822284257551779889168) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 8855419053356566134862) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 1062930883168043028) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3260747) (lf 7453376419664914595896) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1417355) (lf 878296495001272336) (lf 7969903275824812474438) (lf 1417355)) (node (lf 133603213631667) (lf 6862945485923151052828) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 91265841102886) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238745) (lf 972870983906312228) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330573015638421454868) (lf 14228676692) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738222026797) (lf 138550008840236) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 891820491177246788) (lf 7047258149) (lf 7047258149)) (node (lf 2056439) (lf 1044926379994775590) (lf 2056439) (lf 2056439))) (node (node (lf 319523) (lf 85771570872336) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 119860592590926) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 118753631895640) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 1098986069003108400) (lf 3162411) (lf 3162411))) (node (node (lf 8633859947400709554314) (lf 8855401004873196158992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410819158163) (lf 105015306608690) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 7231970434992514236436) (lf 8255332403) (lf 8255332403)) (node (lf 3391829) (lf 1044936275599687736) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 8707755018878469062716) (lf 1204359)) (node (lf 26941189349415) (lf 1080958476085461016) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133264076869) (lf 81370236452884) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641320661) (lf 7969885233938512265236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1225005489071464462) (lf 113260637044760) (lf 945866977925791818) (lf 1225005489071464462)) (node (lf 9076653869361651826838) (lf 8043708243428550230044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 1098983323848310826) (lf 120410617757850) (lf 120410617757850)) (node (lf 16846315739) (lf 945857082320945188) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 1116994973108994106) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730668) (lf 9298276000423524368428) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577798375) (lf 108864469598278) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 6936804527508742930474) (lf 17249018049) (lf 17249018049))) (node (node (lf 100617059377319) (lf 9150359758868735950864) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 8043645207327418089526) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 828743699055018004) (lf 15906676909) (lf 15906676909)) (node (lf 3277113) (lf 1098997064119550000) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3482023) (lf 9003074060844199149628) (lf 1368199)) (node (lf 26941189365777) (lf 16107044888) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470319253) (lf 105015306240036) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 1098959680724140052) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 1062968266563715152) (lf 12013723795)) (node (lf 11511308769138242289688) (lf 105564391079976) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 17181638816) (lf 127556167467056) (lf 17181638816) (lf 17181638816)) (node (lf 139105067245805) (lf 107757508788260) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 516123) (lf 1135020368882270286) (lf 516123) (lf 516123)) (node (lf 96716463925156082222497824) (lf 7896071250339426730030) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121032745) (lf 1044946177043005514) (lf 8121032745) (lf 8121032745)) (node (lf 3178773) (lf 1098976173398310960) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128487) (lf 117657408552976) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 9150548936441364922432) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6936741465019331723284) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 9003074055346641010738) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171595) (lf 3416479) (lf 8560235113882099269700) (lf 1171595)) (node (lf 62125695639569) (lf 1080977167783411736) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748167) (lf 6376095780) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 828753594659684388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 864786790463569966) (lf 9003074076237361938520) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 7822203208151649861676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 882810542673657912) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 118753162035236) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 774698303697911824) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 134148203995216) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 972880879511109680) (lf 3490079) (lf 3490079))) (node (node (lf 58827831894059) (lf 9150449830861283524624) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271052884099088) (lf 9298239990318203011150) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192107241) (lf 9002812830075578630164) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440975) (lf 891813887463702584) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1417373) (lf 13087408144) (lf 972886377069412422) (lf 1417373)) (node (lf 1089973376620322978) (lf 7084324429206577840156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882073) (lf 1044940128051331110) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 101158828245028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573028833030774804) (lf 16107724912) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 68723570860077) (lf 9150404810258172526636) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 107764957970500) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 828753596270444582) (lf 2023615) (lf 2023615))) (node (node (lf 1400995) (lf 8043483056850111528976) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 119860995244116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630956) (lf 1098997069152944216) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359023) (lf 1062958370958917680) (lf 3359023) (lf 3359023))) (node (node (lf 26941055131685) (lf 9150666003643397701648) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056162730178) (lf 118760074371160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 7748479269057321205780) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 8707809059874974351416) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 945859281344397372) (lf 1335435)) (node (lf 61026049810471) (lf 819750793317302296) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 105013293318164) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641205973) (lf 9002902902068126203924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035389090458612408334) (lf 117660831105048) (lf 945866978596896842) (lf 10035389090458612408334)) (node (lf 35737953558553) (lf 8855419025868775440412) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 105015977410608) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 1062950674377408548) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164998020239958042) (lf 963877535526600768) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1135012671898615964) (lf 116559910174766) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040911015) (lf 108858027245638) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 7969840210036866383914) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 7084333429808762830864) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 7896134305132256542774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 81369229459476) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 1062977062656868400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 62125695688745) (lf 1080963973643681816) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 107758515421220) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 8707809040083765051412) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 11544059948) (lf 134148203970640) (lf 14161436819)) (node (lf 136902151184553) (lf 138549740404776) (lf 136902151184553) (lf 136902151184553)) (node (lf 876645) (lf 134148203995184) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 909835981346619428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 1117009268907638868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557171361) (lf 8855392014166615818286) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835915945) (lf 1098989372571549770) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375385) (lf 909828284765110320) (lf 3375385) (lf 3375385))) (node (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 7896161339924160348238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856716849) (lf 846758097833033748) (lf 62129856716849) (lf 62129856716849)) (node (lf 3162439) (lf 8707709980683172020280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476787339) (lf 3408255) (lf 8560262135479863541828) (lf 11476787339)) (node (lf 91882494649641645356941328) (lf 1117009263874179096) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 118211661586583) (lf 129749620613156) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 1044926379994693668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 100067101294636) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 1062954527768805432) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 134148203872292) (lf 974959) (lf 974959))) (node (node (lf 4362346513) (lf 864770297587499024) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 116561118134336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 115455097012306) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 1098981670956531760) (lf 3227941) (lf 3227941))) (node (node (lf 102816082665643) (lf 8043708236831480463376) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 9150566961834990714964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507124990184) (lf 7453313349478921994260) (lf 132507124990184) (lf 132507124990184)) (node (lf 3260753) (lf 909828285167910968) (lf 3260753) (lf 3260753)))) (node (node (node (lf 5301739535) (lf 927848735286345744) (lf 1098987168514834502) (lf 5301739535)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 105014769352746) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 115454224236580) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 16913031292) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 8855301941074556616748) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 972885284470063172) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 8707709970787567370278) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274378863047984037892) (lf 6420223621556246741008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047012421) (lf 131955757547606) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314358828) (lf 129749620613212) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178801) (lf 118753162035248) (lf 3178801) (lf 3178801))) (node (node (lf 59926403964965) (lf 10469212184) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 81370236092436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 8707709960891962720276) (lf 16846315731) (lf 16846315731)) (node (lf 3359067) (lf 8707836081472738623544) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p26769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21143e64783908a1e0a3eec8530fb91e5642987948f03214c3c0481590a2205238fc8510e3d1f8e42887e28dcb218c372485f90ce1b9242dc85f0dc9207e43286e4903b2184372481b90b61b92264c81b0991206640c84c8902f205c2644815902a13223acc81f09911d5e40e84c8827f1d5c09f47538eb204fa395c753027d004e39580128e4f1c9c009471f8e3e004a342c16d09e21a1216ac32505a90b5e19282d6891f12ac2474453895a114a228c4ad08a111562568454877f12bc1df439b86a20e6a1cfc351073d0e661a8839887c70d4c1f14e63883e398a8cbc32d232d0d2e0b5834aa31f05d48c74ac382ee2b0a8c5c32d2315464e1ad9192a2e7156c8b9514f8c06453a88dc34d223546de0b284b6a23305e488c50ff866243fa878c50121e108ae198822a84630cc411841eb82ee07aa0f7c17703dd07b60bb81ec87570d641d54293865e0a4a14bc32f052d0a66197829887ef0d6c1fb42eb865a0baa172c32d05c90b8e19682e2835305d40d441ab82ea06aa0f8c17703e109d60bc827484f305e413c43ff86b60ffa1fcc35b07f1068e0ba81a286ef0d5c1bb4291865e0a4214ac32f052918b6045862c84fb05e413e427782f209da13dc17904f507ce0bb81f286f30d5c1bc437586ae0dd21b8c35706e10dce1ab837287fb0d6c1fe434586560d121a1c32b068546d62d590e4a2ff05dc8bf513d82f244f2890c32f224146ce27f8624a36303145bd51af907a183a3a1c84b0e8546b605a80d28eab1d5409f51ab89ae18923fdc8130ff5469e8d3860ea35316b42ee51a78f7621028d2c73b1081468e047808b004d4686124824b13a90fee1ad83faa33f0cc404390fea33b105482a519b89fa153a3a8c7b10ea1466607f868d07b6123a8cbc69505c92b0628d854e947716a42d384e69093212c4244a0594762b0450382a114092b0615682a7158128ee15782a5055628ea8cac51b0a953e3e72690670826433a520c6e90dde1b121fdc60307f5282e5208a0a97373dbc6e884131f1d0fee05f83fa95870d642b584e685cf0cb41734047806e011a3bac7a30ee9290652082a9053e2b0a520cac905462e6a505ca4114160a745265193816a0ff28c8c0cf002e011a8c7c0370351148e291851f0df509a60b98268a31b091459d518b8d2a0b9a89fc70d227d46261ad83faa30f0a5c071804ca30b0d5c28c8374a307410482383b920a106960ba851b0349088e03e822285d30cb41745181865a1a54174517f8ad601940f8422f866208ba8bec32b02c60d0a8bdc22b169f16d42d884e686971c741a54a2d945a45e45a482ad169d45e614f82a716cd28b651c8a2d054228c28bbc6ef0dce1a0a8bac32d0bea17e4175477386a2156c3b9917382e201540ee517189e60d7a3ddc8110f751cee408873aa2df0abc307473d8f461cf28b6c6e7097145ae26a84d70d4145a604483c8868f0cac38e816b068d459e38e84b8a2cb1c740b58348a2c7168c194824500fa08828b0c7110691457e2d185730ba145763818338a2b7059c1a447e989e21fa239bc7850e6d45668a6870b0df5454638e9150a2af199c33b86faa2ab01540ed478590a21e128a9c23f04aa267a8a8c16b0975453e05f83fe850f0c9c1434271804e43ac13882948eef21743bb474d90ae1d323e4c7c90fa94536348868f09cd069e0ba81a6a2970cac38b82bb06954526195834aa28f1a4c365514581fa124287ac09321e90fb634b83ed0931450e0588026a2830cb434e913f8b4e1bea89ec603017e09e289dc5f309ce18e4314512d899244b42be5139885202a4064513789de060289ac5ad0bc11a1610481828d031a143748680a267209c3af51318fe6217439f512f899244b64128851102944ae2e28578a2531aa42138610a24f170c892c5570af1209e4228826a247049c0528078a243191c0738294a23f0e247fe511d802a012288dc4f7005610a41af51198c021a7c13d5117882a02ac064511589f2060a889c64701ce1192888c7610e7320bc39c510f8cbe19a437d510d81b618bc885c0f52213196c883c74710262132882c43d01a9440e2d585e0a20305140a1822f0dea0a5a87fc5ad045d43f619380d90c620a2432d879110ba211a87dc693093143e602d80788aff199433a86fa8af715fc25f857a8bcb02c406645df8bbe1bac2f250f78aae15f2058c0b1015e054287ac5b707911b3e19885b7045d08b6198822c8d9b1b3437386ce90631b942e9885b0f93217441847bf90a21f22390c7210f7d208e1d98edc8edf21443b74007800e000c2ac81da8fd31aac2be479980f20074066472d8e5a1e62392c7250fd11c8e39188228f171c943c547c18e461f023c3c7cd108a1f9a3b4c76910a61e1a3b9c39d0e521dca879c7c910a220923e8c8530ed108a619882288e531ca43e850f188760d8a3b3c8510ecd0d8e1aa83628ee321143b850ef816a10c406950ed81c2039401350eb81c6037c013434986560d22874c1070931439e03e8241013d43961d183c886770c8c19d50e3808a009a316c6ed0dd6078411646278c5a133c31350058b92171c80250e1871a403a0bfc16d02fd3ece37686e7020a0b9a79acf350b8e170c7ad4f359eba17248194f339e663cd42e48fb29e67171c2e18f32807f00ec01f8150a1bf090c12c89a89cc7101420b8e3a8403080410382091cc5) (q (ReplayFast.packedGroup 6 0x488e36f8454a44314d48c3521f8202032c095521d8dd21bbc365521b8e1e1a5436552198c7e1bea1dec5a50779485e2fe86faa42b058c38d834883b316940ec52138e461d72908c6eb045d48163948756a40700e402451fb8ad207ca8f3c1df23f6052c8c051e585fe1c0c19d50e781ae45945b382590e12055c03e85a32406439c8a282fb0e5e15bc576877722c6073410951df83be1b9c37582e9029647ea8ecd16516cd472e0ef8212a38b1bc417451b181f6441634582d697031c6425c4b7b8a0e0d8a2e7c703107d035e06b85cf10cf1c648df483f86761ad43d8c83f0f4d035e2e791e501ae0f545c340d78b9e035c09ac70f237d035e2e791e5170e173c06b825104b22bb41888b6681af478c5c38b8b0e02173c0b282ed026a07d42b987b116ce0c5c8eb832d020a1ea43d387ab0fee20fc41a84b9096a219c2e891cb0dd611ac59186df0db616845c286b516e6127c0498b7b07960544240836501ae11545c047b18b9e1bf60b29166826b2e1c2e782ed15da0c441858b6716b2475c3d687a50e661e6c2e7816509721bac5c5868b05da1ec404f8b2300f701ec09a85d48b9f1bf490785ce947308a411785b103e1173e37e89bd0e1e173c51c8b870b1e471251cd1e70b9f1bf4387910515da26f42e7824d23be2d9a2e7d1b1170e1bf42e7858f14711cc63a18730a36326f417691b123b22d9a8d8c6fd226b1c3c8ef5105a40a44148f689bca20b1bf490285910e1a471437e92050b221c341898b67220a090489a8b22a20b481437e85910b9e28e63868a8b11f623e42ef85e10966150c3788a3b0d8a28e4882861923623712902d2050dfa483e387874ca41b0ce4905d1c301e948268758296a40f02041df5205970e1bf41898b6705da26f41ea91d9951609648ec87ad0e66056405051f98d3e12728fac58d09cd478603480268c67164c2ef459f8f0a205413486330b3e206a37ecb8b151647d48fc8b870e32478438c82ed0b2644d459186fd16ce1c0c0ac91ed240626f28fcd1f923ba0c7a8fccb8b23ea2a2c17691dd16ce0c6403a89bd04b247643d687db1f02128c5c2869f022247e424d8b73072a47462d091d0a407090403e92018676475404e51ff8d32042413982eaa3f7077c11651f5a3ea26f48fd8b870e3247142c991e0a3fb0f445b951fba3ea479a3ffc7ff0e9547e61d18111093547de8f68b86a3eb05a403a9167063d47ce35a88598ea221628f8c0ff0d1a0b5a2e7c5cf23df013c8f6c7190e9947a628d81a6a39b036c07a51c587a247328dcc51907891bf638c91de8b9f471437e8b87157a0bb4387871d17162d9c12a91b923d2173c4de815f23d70cec3d687330141173e12a85350b9e20ec3d791d702ba28e22e7c5cf0ae601c457651e9a3722e1c1ea91e4a3732e1c55e91c50e3a2d9c12a870f17161bac1768a8b063e0c640ac91d90f5a1ccc8f48075237226f28f4d1e715162d9c55e825523b21eb43d183cf16e645a41ca83a3170a124607e84a30d1212428f3c3d51379472e5c5870115da0c5c2b9869f0ba2126c2d091caa3cb01cc4de51e382b628e28f0c31f23bf05ac25c51dd82d6459a8edc1110d3e126a36ac0c50239175616b81cd0459173e2ea86d50b9d47660ac91d78e120cea8eac7330f59474e043822ca343021c8d051d180fe0ef28e7c4ff0a9d47368818b72a3970e8c5b951c98b420d9c1df51c78f5e20ea8e2c04f0e9b05a425c47418e9a1d028e1c7470f5947061b38392a37f059425c51bd81fa1a248ddc3db091d46e63d8809f164601ec03f81df045a16dc5b9513fa27e027a8d7c7d50e5d46862d6822ca33316dc1165187813e44fc2e9517b8e4a1ee28b8c7e3235d457e344848ea2bb00cc01a81508e4f1c9c3ab515589fa152a8a9c13f103d451604e85d1227f1cd441d434b86560d2a89cc07f013d44de73d84f71d1144a62088dc0a22b164c89a510d8b5a08aa880c0bf0c0609ea138c32f04e143f6197918694170cc48bd4a0588ee4432433c70122bd219615390fc90c713c48944861848e468242ec4ab2331215e348913e8ee701543b942238652088a42aca051415214e12b915290a30c8c8ae484b869a45c2422c55b22a920de38d85e0902712ac8a24811828e4402402c02922290cf60b6913684cf00ac89c417382e6099a0bdc16d02f50886191833c83b30ca4110417182e207620eec17103b9076e0b881da87430d441d047b182be439a144c327051106560b78194832305bc0c8419382de064a1cec351073906060b6818082fb05b40be418382da060a135c17304d50ce61918338866f0c8c19b435f869a0d7a1f0c35307c10da61a7836887bb0d4c1ee43e586a60f921efc35307bd12462558490877b12bc1de47538f621d4a3d7c7b10f5d1d263d887488e6b1ec439a413f902604fa3a7c8130e9d1f6e40987da8f47204c402473390261cca3a3c8130e8d004e3d180128ecb1e8c3b2478f8f461e3a393c8110e4d203e408880e8fc320443f047eb90221faa41ac83710691f6641b87d88f8f20dc3e3477b906e1dea3fbc84b0fed1f1642587c4907f215c42a480190ae20023f7c8570fdd1e7642b879c9037217440d472b90ba1caa3ffc85d0ffd1fce42e87f28fab21743ea479b90ba1e6a3c8c85d0f2120be417883e901b20bc40647a1905e1e823cbc82f0f2d202e422880a8f9b) (ReplayFast.packedGroup 6 0xd7a93dc1130d460c6a8d2c5f70c4545be196832f04fb02fc301827c98f72eec1538b9895ef0cb41988c78854b2c0414f8af6854717ac05482a304d21e343c2873b107a45bc06342a385460a94618c0c7234a183a14ec29d186131de5b28241164131ce275912a98e317e413b4b5b85e22d6a635c6a30c5531a6196832b24f60352633c32f0656300633982c4853b31a414e81c91801319627f8628980331a493f8c67053a06b4197832b18ee13bc6328c6b005a0cf43b0882f071631cc16286490ce631ec2f5860f085210042088c01251e31c2946ca8515060bcc5464c7980b607aa632cc7709de31a414e81ad065e0cac63282c50c920ecc63c44c38eba1c8c3af882709de08142e284c298f331e410285c502fa1d7c3ae88270e46130e2bc84c30a71444601480c722220602945c65101394a162f880ad07c131a66349285251a4a2a948c437251f02d4068528d865e0cac516866f0dda051c25b528b83960a72944c507250f10e41b151158a0e4452942c32f065631a451686ed0dee31ec33f867d250a3004943802d21e231aa943cc6918f60cbc1958a2d0dda1bdc33e928518020a7493f8c670bd613e432481ad03021d84417860f080249f463580d1082202d46385285865e0cac516829d24fe319c2f584f90c9206b401481810ec220bc3078401085249f4635527f853a06b4196832f065609dc89e92310bf231c46008c7b082a00a427c81810ec220bc93f8649058a28b4634527983062ad630782c1905e1d8214ec32f053a0cac5a48ab5066249e458c429d865e0cac160829ca50717ac30752818d860c5a93fc32d065e09dc2f385f90c1e31ea14ec32b053a31a293ec50106c50a7693e829d054628c293eca03053e2ada93dc61d063149e611d8c6483470cbc19880370345496623b9258a4ef0c94345881aa4eb1e443d252018e12057c12c920087eb135c1ba83f4a4e705dc0ba822a87eb0fd423452178e26151c2ee46018c02485a5b3c02723462d9a938c02902f549be30c8621169d078e116822f03c6066c273526d8dd2119a935c5a307aa09142e9526982d21c6425d5267828a0f221dec08107794996088869f0931021638a867e8107020c0428026a4c71c548db52618e1e12e28ead1d50441497e3878599061a1b2a92ec64505310c4638a84b685130c441a440dd8c6a0374144525b82ce495615f9254a3630c040e791b0a4b3036c3178452a4af128c08f52558e2e45225c5c2f91715494e92981c103763ba2929ce87037e3e7a928c6a92061493e9238026a287016c0bb9142a49b0a9c06c86310511492e0738468a49318bc32b5247817a02e40a84bd5865a04140a849e193c20f441ea8bd493c327dc1e789e091f707bc2d788faa48b16dc04983caa4871e743d3524180b615840f7523f820a462a3bcc5f90c51154e34687788aa3154426585528343023c0d0822ea47b0f9c23251fd8b6e47f291dc56903e148e634486b4a46f09ec88c8603093148d606f8290a46745740245231816609d2917c0e708cd488e1ff84468fab1f543f99223077d48b6117819903420b1a915d1a3045d48961ad8359092d01ee2ce807aa3fb024c1174779839e458c3bc82d6a3ef43d48bf88f8a3e7168439787330faa20e491251d98092466600b80cc8e830e8c8cc41198e8204628a2c70102ae15cc8a251afa35e027a8ccc6e70dd6126c0a583c8a2e70ae48a486e90dd62bb28adc859023d1de63ce8778971703ec34591f3023d2e1e3988098970b069c14b4b7390b21aca5b3c1e104592c8e0a5849a957b065c11582290dea2af2576c197045e2af60a78296951714940218376937b077c47cc0932331027647c89bd23ee23e44de809d22b62d9c127807515d923e68b98b87013a2e040a2915b16ce094c1208abd164616b487f8719038e178a04ec8f910ce027247ccb8722e626f4039809c81af4574013409d9516456c5b388f902d212e43878b8b05fe1c645c386eb01ae3d6404e84a3170a0f3c5b983a322d146d63a187a9044123ee2b583c891f346d44de80d711f623e48b98b870e1a163c36586cd0de2176c27f914d0a7a013a2c8c5910bc146d65c589bd1516456c5b382ff22e62e1c38c84b9028a476404e84a3170a46d48fe51d981ae3d628b9c3d50139445621f8362a1cf02cc068409d813a01cc04e80d71516439c8ec916116ce45cc57682fb046a091c1278b23157a2e1c04385ad0e1a43fc2f18197038a44528ecd17323b22bb28f1c4cd09ba18a28ecd0e71516027406b91611ea60bec5b350e79716027406b90e722e62bb48b2874d16ce1c641278b86a2e701d404e5115945a3eea873ca8b01ae439c17f91d8a1cf035c7a94b598676047c2d8c74f0f59027604e915b16ce26f406b8aed049a3d4c17d8a8b05fa04d45c543979f0a082473e409d80ee456c5b389bd013a09641208b8716461c6488a409d951607d48ad8b67137a478c06b8f5305fe0bc45c58b5921ce2c8c0ef8f0d2302052c088810d045a2e142ce85ad0b6216dc5c383ab16e61c247bc807f072e45cc04e91450ede1ccc41288390afa13ac2e950e7937a2a2c8ad8b6701ae3d4c17f8b8b05e22d6434a870f21ce2e1c2c886caa2b7035c8b251058e36456a081c0fb220904060808103004d48a60848150a20b0be4882522781b203d2912c3bf070a174a8b0c16722c1))) (q (q (ReplayFast.packedGroup 6 0x30cc279855900ee0c64351857c84cf00ac196832b0e761eec1338c611a860c5c1088bec9a871b0c5f6c84b18b9099e196832b04ce004c08983148eeb13dc015832d06561844351831b0226014606487390f720d7a009c5eb09ee00ac176834d17da00240fa8211041631746198c350ab2085c692886300261ef41af401381520024190873d0eea1e3c00980c9018e05c413480fb02aa03640284d25805600ba028c72b0e96047a017d27f1081004e0b78051005e004a62acd43189a349462a4d43880a10446288c6718c13496212841717fa34946284d378aaa15f2695c32d065e0cac5a38b4905e22a02692c12921dd348624683e299f71b0c1088316995f146494a4c49832213141344275986a312461b800905021be4376832f04ea31742f085c7169909d661b800905020cbc19881a31866085c58c40eb81d609d2622c02b065a0cac1af87bd0f6e1cf441380c90afa0bfc17c8b5298830ec462a8c4500aa156c24683e30f0e0e7a13ad16f065a0cbc13a923104ee00742fc832d09ba0cc40f98c33189a30f45fe84130012310464ec217186931061988447163d192e3b3819281d7098407584fb09f24aaa075cc411a4203ac0048d25193a192c65781af196d32be0168cfa8c97192c6c44c9d993a1924016916f001234ac214911b0f7a1ee43b2882f0302183c0d785e9195d34ae016916f001234ac1af87bd0eca192c0c081af197934ae20f84131ab219bc6b44c9da2de327420984290c9635a264ecd2b193a33160168cc4993b32740044d2b865e0cac0e482c29a4b0cb4197827722de30643258c2d0822301c26e8cef180a00b400481af03ee33da67dc1810ec61eec88d4cf7994a05fa5c6c1c9065e0cac33c82c88c970cb41978c7081d73484620916f0012341c67d8c0f0052349469580eb0c9606045c5c1af1941192e2f4841501561d6c3b187610fc61cec41783e1222e031c307861102aa1bfc50240eb8bd2105404a802901560024196832f065606c40c0875b0ec61d843af87e30e7620bc3c183e3222e031c3078611094603ac153864b055a2e346508cf7171608142e3825e9a4b002465081af005245bc67d8d2503ea05fc3b0882f0ec61cec3ad87e3015634ac20a85e9222e18441f184a31a0534ae13092aa9a4b00240d7832f06620cac57b8c8503ee085c4c48aa115aa2b4c12c8ad90a8e2b6c15081c919ad3486196832f2461075e0c781d71029344e0c08c9d835e06c464e4cef865a0cc49544cc5994a0602620c32d065e48c46208cc507123052662cc41005a00240d9833d0ec61eec88d802d001206cc19e916f065a0cbc6628c711ad133163b187bb08260d7a652d27f0ec531068b78cfb06a6002428781b302de0cb4197833104ea48c413b801d181e179c26e802903e60cf4642875b102a15642ad8d0b076233ca2b6cc85053b085c65041a3865a0cc42b092a88013002414e929d03464ab4662450d82fa06968998578834706941c1829d00124ab4663400998820694277816d001232942b683af03460d3c2868cef02fe1d6c3af88271a260e0c6958d490aae43dc40a86a90be235546a18d178a0e10cc1b14d13834a068c65283b31a41068e65283af076615b40048c41034a13bc14e929d1a4a345c68985c30aae15e44168765034605fa677c29d034706b40d1456d8ada3292655c20503fe31fa2b6c35d0ada3102652c1a5053a4a7465281a5053a4a741c4837f1a2d0026620829d005a002465592c7194132ae620802d0adb0a741d983af0ada4b32004c009053a0694620802d253a0ecc652ccef070633da004c29d034a3104277929d034606b40be8009194a0e0c6554009988200b43af8827001231040d284ef1a1644ac2ac855725850026379814d075e126c69b81a5053a4a741978331006e06ac26b80090aae344c1c18d2a9a6f0a740d2929d1a4a34861c18d5080131d7c413875b053a069462092a700520024277816d102a17ac2f8912b184e36346b284372325324607680c6834b32440d28d4d1b0a34dc62084f5053a068c0d6817d0ebe209c2be86a3065e0cc401b81ab0a1605b494e8d21069e1d6c40a84d709964abc37686f7255a33342f585f11b123584312862b085e1a0a6a6c29d034a4a7469083b31a0e0dec6a64c91834a0a7465b8c4103ea07dc94c8c909a6f15642ab8c91254a34da969c237049a2ce2620c1a518b20a7494e8c4107063122968c03700914b3e12282591441069614e832f0662071c0d252cda59a32841d98cb8a59b0a740fa929903ee4b1c1d98c94a59717dc8c4528789fe4a1a964c0ab018d4b1e0fa81f725323212962c66f0a914b0e64292a519e52bc615382ad15e14b064c58ad104822b8a94cc32d065e0cc40f6929903d54afe550824115494af606d92492577441c0784b3584b2091459a52b98f7217ac95bc82f0c1d4ad6327809ca567137431252b1802e0342957c1c303454ab6196832f066209dc13a84d7002e06aa955c32d065e343c6388cc0a553016c0f952a7865e0cc42858037035515b6379832d0df20cbc19881f5254e13542b681ab002a07aa953c32d066207d410281ff03da31fa952c32d06624a8e2b5806503e51c7e38f875b03014a864ae82a112bd4a7e3f58762a53b0cbc198929b8a4a010c0d5529989aa00540d55297a26643da94ac457252700e41bb527f8f76) (ReplayFast.packedGroup 6 0xcac940417b865a0cac27c84f51a1e33ec6854171998200246078115015200a4672817b16a212fc26084f51a16068c64281fd059e49c413581870f121dc40b8417b99ca330460780a90052064208ac009171600a40c48ce503a604540bd41d38152064620087630e76032408b8d02831300a40548009069a0642029c01301d6002402981891982303c0c68029015232140e98cff04c6099414e8190858713e42f5818104d21e143ad4265801206c40d98cd7171a341a0c8c2650eb6060426084bd04d21da40c842658ece1e14624426380260c1467f818d190a03ac660802917e600240b7832d06420cbc198832b05020a1466b8263086e343c33988d316362c7431382c3013a0b4c13286c3035a1c1c685865709ea1564423818110361d6c2888814886f109c681434d831a15b2182c26306622c7a0e9c33103a62c7c131c18d190a0a7400441dd805213e4131818083a7303c20d8d028313014c00980eb03121bcc0c481d303ba0d3421284230816105c6118c2d18320c1460d434d8312074c0ee8c1f0826107c2148d811af635746b6830589fe17dc337862883bb077460f80090a1e06cc27d802d0846105c6168c1b18ce302c14081810eb61d9c5a3819083bb00240d984fb005a0cbc1958425083e10a40c0875b0ece36046b68c010012143c66e828103ba06420ebc15916b1074e0c68c05084a32320c4c189031a074c0eb4263865a0cac3b187610e7620bc064927b0c21075e198832b16be2c7c573823518fd074e27d802d145d06361058af68313062400483311936085c58f418b8712331a0c4c18d0312075c27d802d03161dd20e8c26904d60a04168811f0b6221420c5c1f71979062605484fb005a0d34004816f065a0cc42f58ca5100a06040fa87590312062c0c38b3303a2074c393418d89f600b4517818d03ab07dc603418d8eb20024196833115f62b5c13181d50319075e27d802d065a0cac2bb81d706be1ef43b2843703ea07fc18b86c3184d075e02a800906620c142f780a903ae1d6458f818d89f600b41a6816f030e063438f4759865a0cbc1988b8f1656073c57a45ef865a0cac67d8cd08aef17bc27d802d0eb215dc69d4759865a0cac67d45ef860a0ec427d802d194a060c2f6c1f71971075e27d802d069a07d40eb457783fe1dd20c7c0ad031d10de27d802d03050c160ff821e83af060c0eb875a843f13ec016877483bb085c659418f8be20f8a029c01300a6339401684fb02e61d8c3dd81dd19da212c0c78c0c843b140c31541d7801205bc196832f06622d2c5aa8b1f04ca075a0eec02d09f605cc3ad81a319061dbc004816f193e07dc10b88450762339a0c7c42519d505ce0048181035e327a029c01301d610dc0298c0e822b07d40fe8af71909014e0758cc100120cb41988053190a0b3c14e8b1a80a702a401492a5034633bc6798d0b0aaa133426e835109ea2d443ad87650f0a04543518052822b00240b783310c56343c2f586ab0eb209a40c78b2480a700a45f984f504122d443ad87610ebe1dbc3c287a1104e014c6428d3719dd014e054800906420b3c2ac817103ba09ac181830502e615dc10f821d00a617b42f78709022a0a0c8a94b51801206040c181af03ea07f457b8c7e968f085c6034a2f83ea1dd66528182886f10dc196832b16aa2d7c17782f115ce01dc5434437886e1bce6048425199510de004832d065e0cac21b86f3082610a4212841f0eea0a045a38b491a560bbc03b8ade8eeb2fb427d802d16a228bc10481830ebe209c3ba4c3385e62b8a5f6c1a3191928be6c68cdf1aca35cc64a85f70ce628bc67747758aae1dd25a8cc8d254a33bc69f8d3119b2133426e86730c5128be26686288eeb15f43518775192e320464587e98ce6189a3bac57d0d4615e42dd8cef09aa133426e862b19c232f46bb912b1b1219e42a446f389f600b46028af7034633bc0fa8c270aaa133426e81830ebe209c3f4857d18d630b221bc009065a0cc40fe82cf1636085c60382cf065a2b8451780c500ee2a0a13ac7070cae088410dc7af109d004e075832f065630dc61e82751872004c21b8bfd043610a420f8c611802314210dcc3b187a00241968331043630cc16786f2843730ec054821a886f0cb40098c3b01d630dc61e8275187210dc61982cf00120cc4379cc9d163510de57b81a319de07d42aa84cd09ba30d437986ed0bd617c46308c4d086e464c8a3862a8de731742798c3b069a00240b7832f06561bcc63082c50ce23164287912f22551bce004816f0de61bb419783310c0e1aac3638b25225a063c5a84267905e20a210dcaf703ea099a10cc0090642086410d915284cf068c6778c5d0aaa13cc622401381d630dc61e82751872004c62680ad0be23154196832b04ce2bdc18b8315186604a45fe8775188231723bac02b18aa1bcc376856f09e61b141af87bb1a91099e61b82751872004c62685f118aa0cb4195826717fa1dd403b83188eeb00ac1088c5d09e61a8c3ba8c611a4a18423bacbed0f76350a133c211065a0cbc19581290632099c63482c484cf1bcc37686c480271bcc19686ed0656004c5fe8129016a0c5418c80d3042210dc362401398aa02a413388411a9231842f580130ee93526415832d06562fb457b831718661a8c3618c5d09e615642be81fb18692fb6415832d065607d4108820b18ba)) (q (ReplayFast.packedGroup 6 0x2bac12489baa1872a8c1288980999b10a410f4c9d867e33345548c9d1329424e1ba808f045140166a4824f1cdf09444d84e5f849e09444e74e4f849e09444eb4d8d8212438a6c4c1c1036a397a6c2c7071ae5360604e895b054e26b26bdc09d169a0a9c51b4d3f9a7e093c1288239133d350e6a1824f04722c726bbd0051fe217147f74a5b88e611e452d4d079a0e45726b9c15d241935b60b48b509a4b01646924d51a24648ca668c03508d121866a882510472092c4bf433f99a22184127825113050b76043833f04ca0b7269dcd3b049e08e41258aae9a7734ec56382351565069e02181a69ad33b940fd8e6e9acb18c48848c80954b022c5524d6193760f445b84d138e0e05746894d5d9dba07ec7364d5982ba355619c821b0cb5341e0a58d07045135466a889850466269a6a8c23704922aca6a6c9bb046e2c8222ec04108ba0dda6a4cb65049a26ea6a1cb65046a2c8269fd2d313aa08d44d34d3b848e08cc59c4cd199a221844c24d378b8a413a698cd310b92171c7274d319c6a17147194d2b954609545714d25824601e216ec04d0df200548ae82dd197933661be8ec0994b329466c8ee8994b17146524d218ce60b2a16ec2dd14711f0e1b391c108aa1fcc3e14d13a49a49d419c4a138542284a687c24315b5331e3828cc69a1705a425d4d0785ba018451c4d03816e0542552c05b04512a8650a825912ad08fe11f824304aa2a8211fcaa5047e2b5267fc09d15c60ab45084cfb84b22b8a67bc167229133ce12c899699df2b44122898a99d704a43cc4ce7803a01e2672cce5048a090c4c74ce595aa09644c44ce180e60c7a66fcae304b2262a66ec6310cb533662e38eda99af00e48c24cd1849a09245634ccd999a263c12a897c999b095c12c8aa49997029c06645118a22196a663c6310b96196c660c849106532f60438228997320d42e54cb796ca0274659c2ad146d32ae1208ad8994b172476e4ca180720dd2135c5eb015209aa64fc6a9162921160548844993b094c57f4c9b802a07ba64bc06103dd325676e82071d51143627a850c9923121c1884c8d88ee4af25b3d27316cd078e5a781e29917023c9164c85879e47ca138c4e304e1182e278860a83bb11cc0ee44c3837a130a640c15b244d31fe014818098d7103c41f44eb89d6449a634c3cf2391318625091bc985b071c616419d8e364522071c0e30339316634a925e98ab05648f24c5182ce459a402c16d1009313610792409893121c9314c45840607dc7904c41840607dc78e4c3d87060e2475a48bb847a08dc45d4c39862e0c7c08282ea986f28e40f540d38162034a61ac647245d30b627f866f1581308e28a85170df50a260b18288850f18c414341d58616077c0ea4c1f80b6015c1164c1b87ce43a260cc1650969303e26c84d10a913036020837298170fcc24c43f5802e03841fa4c098ac60eaa603c1c9009d2fb628e8374971f00f40a8419d833a0a5a5c6c37f07123b025c5cb8b06fe0dec8614b8ba1260e2483f41938a1e064a5acc60104f52d460448150913f0574078489d913a227c273495382b2057c0ae8952968f202c3f34b33950a2d7c0628a30963716bc2734afb87462bd63a084b90282051424d86f1079128be03f83d30b420efa0f8c05b03e1235e37586f10d89234e385867a8bab03e40a585d4908b17ac134483f8156348240ac12900b6082c03c47eb8bf218923c6c5370c1d1e26055840919211dd620a860e8ee30b040c0476b904e15d23b4c1c3231d1d6602d81ee8c171aa4305474b842e047a393c5e90c1d1c7e05980cc8de702b413546b18be20a0413446a78ac207c22f7c1c304c917b601c804c8b3f14141b145778ac2166a0c7c48d031d15b62fc80b304f51446424881c897f155c3f387250f9a1ee41cf8003109512f62ab848d073110de216836282e705cc3de434d80ca15ac1d543218bf209ea182c01500f10b66417860a85a71ec435842d1802a0eaa14ec2d906290a160168cf6850710ec06841d981020762132c0370099098e1ad914e84b700e41b942198e1e46da0eec0db0e0e0ab4905822083ab1a7c08882e883a71c0c344883e83a305d40e541a38e2a1d320c8c73b0fd6031c23b83e0831b00c40c9418b8fd61e320c3d21302fd05ce39e80c682e3191c925411f832609743c1876a822b06bc0bf40eb8ec61eec064c02d09f60d7a029c01300a6032407584fb005a100408a8ca502e5045627d802d080232945a840eb8192014c00980eb09f600b42008ca509f600b4689800881d7004c0648053080203ac08a8211030e047c224817103162e3466641718422061c0c68009066205c464b8cbd03ee085c56841898e0e05ee19c821b0cad05c60548211001217ac0ee81af03662e3465b411f831a13ec0168c05194a07540c14115880213ec01681150eea06342f68c94822b063427d802d194a32ac0c140c980a6100400980eb00120cb4197832b1982303c01480a9022a0a04141828519ae05c40c68c8502f6062468581ff03061d8c39d80c90226047c68783190c3a0b1208fc02901d63304054818d190a07fc0c187630e76032406381550ebe1e0c3b0882f0eb61e142ac82ed17e600240b7832106620cac2f5826b0c22218c16882d30d4e074408f8ca10432235c3a581af0b3e096a0c4c0a9001208440c38d0f0bd62e2c0ee4187865a) (ReplayFast.packedGroup 6 0x1d340788251049e26c408cc6eb0e9a04642d68a37023203c4128895a8233027439586eb0e9a0d2c14d91650b5a04642db812d0612454424089bb16e24b0c5bf430985360bb45f087f106122d5c5448b4d255a03ec93f47f185362d345448b8916f2092e37f824a825b45cc09641198dd61d3408c424b82aa11f406286090fe1046637591bf04960d2c14d916505da03c412885b70b3a2a9c1848877135a26cc43a896f135e036423f83cf198203ec2b7926f023203144da4aa784960d2c14d80f104a216dc2ce89ad136626fc23f83cf0ae63302125c0f10b5a45cc1254a7b83f6399a228c6f10dd61b2216ec20503ee36e2125d0c3049604b2078d2eb23da0b740788451259a4b021c7c3d102b60e3a53ac6f501c644840738bed255e11a2536cc9b06e9114656891ed25d50e3e1b380db08f6481c3eb87430f8a1fdc077838f082611424c6c5150a9925ae00c837491932e2c65548bb8766177a078ca1101e20272395c6eb237d03c6078886725d503c607886eb0e9a1caa436c70715451cae16e92c08857036c23f870705fe35ca143c143097103e6062815d05fe129442887a90f5a1d0c3a7912681e303c49538aeb0b5216ac2d3834b0536283c37586f50e9a4afc572898b08c24b0c57440f1a26a4bac23f91ed22ca0c7495d862725560354975834b05360b7421582b901e225ac53d8a7502b621b2078cc2b185e16ac2d386f102aa22ec4cc8add15f201f406c80f10e7e1e44395828701f203f413082eb162207bc032849a9177055437f87f1131a2bcc1e88e3690db1bfc3f8c0d90c6225f2215d165063a4aec31392ab25d60bb41a5829b05ba1bc437a82c714da2a9c55581550dfe129464688c910da09bc30283d908561fc43a88749224d21b62d485a705ba283c43688bb14754bae9538aeaa5d3050c23248c986b60d5c0b888c8a5cf29cc1788ae0992f0b9464b82e6a5cb04340f749978c32262637886eb15ad255e4c48956917b265c58048bb917622f256bc58f0d892a9e5538ad6a5c714c432d52a78dd61d3495352bba5762bba970c55d0b354b7e0ba817905254b762b28758a24f449c07847ef88fa496421587ef0fe94b6e2568c610d124b66400885aa5af14542a44a71848629c296acad704862bf2916d22d15c54b4e0408c68963716cc58d52a785ba4a9a961c4772497056c89844618902118216ec2dd2495383671f84051c190b7689682dc99bf1be406942dd85ba4b0c66f92cd82d64952961d12d258549be93788d6a5874b0c9668aa0a5874b0c2359150a59b027423f92c3a586337a551caa315b14b0e16e9173013a14c43828a1106960a6c4c58d6515bd4afe46088bf09cd4af62988d2a88c30fa4232846101ca0dd2578c35b06ae1182152caf105494abe0bc835b0c06139a8b9c2b922e620460cb88109a570a8466e42dda4960b746954aa38c5e1fcc423865a85bb2a8c3758cf702ce0b741a4510989ea05fa551c5ad15464424575524b8b5a2baa437c17702ea32f2369d2ab1421197687684668cb31974369865890db21bc43684e69e4f09bc3024997932e090456d4d5d9e4e357285acb1d046e26c2536d2bd14d92a9e4c9823d154d2aae9578aaaa0ef119c92584609e5742d4825837f20ed3c9e1028f269ad33cac6b44a7d818a29f242cc68901fa1acc08ec859023941ae06d8d729e4f3c9c0fb8edc9573182455c504185fa0ab44284f2b83ee08147954e6f9fde3f441bf8fc497172e2c83583832081283e50791ed1cdd4aee3048ae6941f39bc96185430491263e4ac823512bd26265078241142925f695d86568493162c2ef4247849225f44c482470466267a4c4c98f047626224bec24912fa25fc11a898284934afc1248253047a2b5295fd2bf049a08dc55752c781ce0a62961ce6f15a216b49614ad19cde16b456852c3a5860924119899aa587260411b8aac95a3262c551823d15a14af64b5823d14e14abe4cc823d15b928e65528a38a55b2a240628b78a55729cc0628ae6a54f33bc11cc23904a2266a663c19703952a0654080c5169533062988cc68b97172c660865ca54b00e41e3529987aa0f3c4d94ebb86f63aea737d1dd1cdd4a063a3884d19b949fe06c8118a4f7050424c525f87b6114a5f0c47f08f62f825d0c2ad053e2e82737ce6f24be44b46a45275971a3b6a92fce6f15d544c606d8ad9226203d2737ce6f225a093c66f4e6fa25a39bc66f524b81c20ff2655cb8b20a12e365c68eb695b311fc06d83670c5e115208cc155023203c21dfc13b077d2196298847f10c92aa669f8ce5132a32ac57f423f955234ec11f8aff04762b62920ca15141e090c50b5239805a0d7a918c631054e196a917c0bb02a1489e0449226a45b090c568522780b201745a8845d078d1a96352881aa4272b541568a0ea41b144c1b4510781ea441c32b520b81ce0a5a8f9c4850d0521963828864a3cb00b40c051c98ece1d6c0be464b8c961d6a8dec0d1230b005c024457988f2182432e40078ab215e4412882d0ede1d94003817e831b144c0c6516f82ca2f528b3ccdf15d512ee0a184ba93230f541e78990a2b7056417f88508f4f20043d34aa99a7608fc554514f81fa456c91c512d8dd61d32895d20f063d43be014817e825b43bc86140f78cba21343a380f381ee04b4079512782660472884c2571315430e8618abaa1df)))) (q (q (q (ReplayFast.packedGroup 6 0x1962436c883136121a6018819481ef14c407b47c385720d2a36ac4a50da918ce1ea85310c5e036c3e1424b90d2092c319811890d3046403b811910da21a45228b4090f32cd443c8bb0911305740aa897290db4774436488785360d2a436ca4510d921fe46d8241168921e61208b3e90db44b404e8b4106960ae48a8846b12b604648b283070b3a0d2c14d89bb144614c48a88481135521ae4e789e70486268a434c31322c910ae44989d887eb326c0134271a5a2072a125c1c9069621a437a81190392092c071854325be44b428a83f5138e10ac5108270885721ac436847f08560904446486d8b5604644368879112a247c925891a90f31bd496f827090db16ac37a92df111e09c2435c6f525be046443f827090d329141fac1c90dea092c07185150a5244b45a08543138e11e42d586f525be04641fa886d04e328ec96f806f04e115e605f83fc88f302744d882ad12b5092e375824b08d612ca215c5ab0dea10ac23f8478885711ac2d586f51452238423a911d194219745db43f58b561bd41fa847f10d621a44b08a3a87eb16ac37a89671112221c23a847b147627c423089e88497237c2d585430bae046437886eb049612cc25c86c5028201bc94383b5181243ec2fb842f0c51092e2158515039228b446f854304960274294912d10ce270c1fa8a308857092c04e88df225a270c43385430a2a14a42bc8878849744b44d8912d11be02742a185150a52270c433888312a6092c21548df945a14a4896895915d2274c46b8d73144e258c46f89d5149a267a46fca251339236e5de82451679223e120888f11b6237c15692c290f31454294824102be22344fe8a1f14560bfc3f7c63105422ca21fac15b0b561bd443c86ff140a35943f78b91151e2e5451d83d107ea11845c980cf018a378243cc15b173a2cf44718bac8af344b423f824110f20ab42d586f5144a2aac46a8a7f14760bfc230857890f30ab45128b308857257c4e48d5912b9092e4e0847f0b561bd45128879139625c451d842b05fe2714230824a944b057438380d91a5621343a380f49387006c0244963938611fc53a8963048a289253ac47f04b209043838d65165d270e15682a713862bca523c0312419271e28a85430b4e16ac53a499d933a271a4e4c9c92542270615682a7138127264eb8967053e27224e1c245164d238e640807d07a22e1a441c9bf05fe25ba2bcc15f0e0e09045f08b290f5218c44248b310af22caa125c24b0e0e05745f08b290f5218c442489c30af2272a43fc9290482238a125c9c113b2273c125897290db220c43f887d111221b44354927828212e2470c927048223824cec2431339291663b8259048a2c72512cbbd1b1a2e62511c9ad12de26d412589be935702744dd870519ba211c4d689b7137e26bc31884ad24ed258e5a18b38912726ac12189f888f322544498a3b08f211cc5228461148d22362d586f5111e223451d847908e6288c2308a2492c311e4239896108c2258a6c6cc810dfe4a026b9ca2708fe25625a1c2590e0a35945934b41a25a2cde4cd89bb149b090c4d849d18bae274a4d2ca4d13a22692526ca4d048a09045da4a4d966e09645a049d193a2090c4f74a29949a09045144a27944e35cc5dd8241168535ce86f918c944f35cc4fb4959944e4b3c4af824312b1337632d8cdd0c5e2712513ca4b12ca09045134d73a1be275a6acc6311651355605a84409a9344042b684429983050c14b46f38bd61bca2c6c5430b1a177a655c5570a19326e37c8c8d816e48ba63dc10d1b19310614a81c3053130ae0bc80bb21c52f8638383388b9714c438285ca97bb18a436243798a3a0de25d0d0270b8a40925c5c5f904f12cee04483c6965b26845b24b298e0e355258cc21703192c4651f82a114952bce5d08c7a94cb1c1c6ac4a5f87d6119252dca5b08ea11fc23d8bdc94b7296c52f846d14c92ba627f92d695cb140496b4ad18a3a0dc2536c0e304e11976578865c944323a404e82ad1121274e27e92d6939b2e2417f8a8893531bc437a84e30c0a0fc401349a195120bc45ab499785d60c624c7c05900ae054222ac03d06e90efe3178367077e11524b6c56503dd018603081509203189c4644873a4b20f649324871804a008c8ff8a3a90b3310475481f91cd91ff6153824a8fdf4b7c4804119a25a04622d4c2ad08550fce1568ad082330fcc078811923ba263c11b824d14410fce08c899723ba03c450786f10dd634fc4d485ab0b5221c41948237046a27344ec887d10f6020437f8a3b10ce25cc18081550ffa273c06284a50c1221644e984b9028212641f983d90fde27423fec155139a12bc37586f508c212e44e8814115b2036c1f687fd0ea603f44e9487181e234fc4d48a0f14da21cc4cf8871135628ec0ae82ad20821ea43fb886712da26844d18ad188fa03e24d0cd3f0b5626842d486f508c22b644d24a6d95a203c24cbc11901e244d44cb8a6d15a3093458e4a6d932e04644cd499781e2046489a8d3f141e08dc11a887b10fa28ec4cb886712e5265e4cb81130b521bd437c88570b561bc4375858f0966235c3659261091217e42fb83150282050c1758a6d08d126a656889a9049a2cea568c237046a275a555c99d16524b0c5964aa786b649944a747f182860a52184c2a7163104b624484b2823344b42d6812d02323524078412d8dd6) (ReplayFast.packedGroup 6 0x115c0098c4f097e108c6af44bf805a132c94984570072212c3da87dd009212bc04a83d70b8e32c2009c03909a6134427484ab095a10442f483dd0e4a12fc3dc835f223600b45ff8013188e01741e1804918c7009c05280b0985f13f427484cb095612b46938c5f1aea4a4c01684571ace10442f4835f11ab45ec1ee405780ae1f7e02e83c88f9712bc255855707311b3e0df8c7e80971b3c617804b1a2200ac1c4838706f6362c6bc8d290a324a4c22b8d6b08262e4439287b906be13ec631404b8d9e30bc1d98d8f0f9635e446a84cb09d214046c58c630706170c0148d2900724a4c22b8d6b0fbe1c940258205197d23561d98d8f095e12ac1b183af080210b46a08d6b0aae0e643c38b908f971b3c61783b31b1e12bc25583811a5223541d78d410aae0e643e987cb0eca1f741eb8095197206b463184f518fd1f7e5c8840f1b05012e25787610fbe05fc1eb81ad012a012a5c8c4ab095a02ac1ef48098f7e2022367c6cf1a2241ec3678d111722362c2808c7d1a820d8c25784ab0aae0e643e78725218620242568401086a360c6b584a907be044c6654b919722338a861c4af09561efc1cc855720f70ecc6c74ce38d9e34441c68363087635e25c8cc7d1a821b3c68884af095614146318d8f0aae0e643df8825172232fa66ac0b5004d32661e58bc698fb1b3c1d78d1097f71c6425948d58b8e32fa367ccbf17f60e246c5838706f635e469485ed06ae00e466b851908ba4a4c0e381c90092022459f8c7d0d9e338c0529227228602c40a88c9921c630ac10b88d505023352832c5f104d1415e3888344873f155c1cf411589f60452816c6150c362c6a80ac32f0c7a1bea2c2c58523e9359623f8d649fb311fc9184fc380863f0a7e6d267096915062a0853b09cd3f1e38c85ab097205141e54233846608d455b403f807e06aa7e1c52506e9119e321846685bf0b7c91d4fa18c0209da7cbc4f924f13e2647f8f6511dd3dd6115822d011e06a27b2c609013917ee2ff85fb0df53c4e31f86fb0bfe11a22f9c5f50be61bea0e2c1c515813c4627e85489e1f18e431b84e69e1b088409d87a90e8603d2640c15f053e46d464045d18b420f4c2e84e5582be3952785c2ed22c93bee31784770cb53bbe31d84830cf539568ea809e97bb09644ae4b378b562cbe38c85e296571c5c67b40f582b603d2563c70b0d89174e36f85d29567117c0208376930b18ec233497f92fe2acc4c28241158d21e67cb8f9d082e3dba435c87910d506e65958b2f037e06e472a4ad186e22b44567c5210df52abe6118548948b133426e8ace85131c741444983948a2cda4bfc98304b2090c4bf4983955e09144c143bf88e60efa567c69117b92b269398027234600dc11749879592261c12c8ace9d0b14c455d4d61835e06ec77d4963a532358241cc15f067520ce3828962877f168438285310ba620cc41c87f7077d2d165a28e329cdf419420790568fdf14c43f74e5f89ae18a271dc4ff0a92135c63247db8ff60efe3ed83be9b730d641aa84df09a2166c1da4afd8bee0fda4e7c1350c4d264e4c98afd04b2093458449939326273a6c6c9f7049a2c4a5d8cb5f15ce0bbc5aa499393ce093c4c94afd95fa397c5d84d739602393c5dd496b89b625aa6acc4d708a9288e5118f691f3a10a46e54d2b884a3d9266ec4cb09aa166a668c04b006600e41e54c3387a64802595cf49165639da01ec377007a0f22570cae118662bba65cc0390095326e7b48f890826372a63bc5990d9931ce2af859a976f3cd47a943bd877a17725cdc6f10dce17821dec5410a7645320ecc1d9077a1f6c3be4b998a7a150c8a64b958e26178a5c9c5190a992e462ab820518e52e1e28a92c4968b380c1bf8e12964f0d5c5934b439f8a0e2c7f749719cde25c47e5837b1fb122260ad888896831a4c24d4b3f8c8e482a0d3c525034d0c3e187923e832302ac0c84b3587aa4882598c03919a12cbe77781b11d0927062eb89c0965706cc7754b278a3a139a558c8db0ca2194c7d04aab8a2a14042a64a8f951e40e41c2904c951f0e2c1be907a94ff00640264a75a05a0e248064a4d80722fb251fc37d07160e1c83d4a2b86f60e2480a4a2981ea470c19b4a25829212623dbc35f094e202c3db49fd805600b46cf48e193fa23845cd4a23944637442118dc09447109c2128f6e8b9b25748e385cc91c7238c8eb41dd82ba0772471d1c711c5287e6ed8ded0822378a50cd13709f213ec7b74a13942610a42098ff894273f3420a8fc6940b3c3c0ff8f9493fb2e6c20a84291ec927c641789e98bd218424e9c3db018a38b24e3c235156127167c281ff1e19270628a89ab89fa1532301cf6b043e3a121fac17907e915e63018578933f13d40c041fd83fa267a4d1ce851e2207fc7cf48df9e1607fc73d42018402237c7b5837b1ee908067b18f7106fe3e0a0fec2011e2607f4743499f9e123d740ff8e78933b0a9450a4973854a284c50c49719cde0e241c18fc291071c1c441822092cf0a841568a3e92c714c42e949619c761044704495d8e120882471c7090ba123868948dc691bf0e0c1c48f6091b73d147c9864f1f2d173638485cc91271c242e691c723ad223e8cb92e523151ad60ef810506160ba2247c68901fa128c247411d823a1ad2446c6a9197121fe28187ea85ab21fc12c88da84c3098416a48838436)) (q (ReplayFast.packedGroup 6 0xea430883a300260ef43a28bcb126347745d3846b10c71f745294745895a12bc0d189dd07aa1d145e443bd895a12bc30883a3075224c41ac80130022012c43184870e2a068c5df91bf13ba2a541ea84a517922f344c483bc90c712b425791dd174e11ac37081311796225c5298bcd055a1ab459443a98c220e8c008804b095e0ea44318481090a225c5e28ad79eca2f62431c3a90c220e8c0098011009635f443184af090a1f4c5e243a98c220e8c23580130022012c25783a91afa218c8ee87d314a1218e00983e710c6358a1d4c61107460ea41ac846b002612bc24091dd0fc229465d287dd14a11f860088649112e4774009804b095e18243f087dd1759225e930870f0d26051c56b8aae8fc312bc52c889724c21c3c3498459028e1bec4c48aae8c2311ac25587e1146a477404e8013095618441568b62968f120423584ab17be29743ee8bae931f348c1bd8d0890c7004c0258b470762361a420c08907951f8624283908fa735f421183631a110ef6389858f077a1b123a2cd7d0a8e013a1c8c46b0026012c25784ab026204f42568bc723ba2ecc3e98be310ce3f1c2d5871915360d9425c814714c21f845f2848717b6031407787450f8e0e4420884231abe202e2fd83f68fc311ac3ee47d3895a12ac8ee8bb308d6004c3e98be514c21f7615686108fa712ac25681a307aa27b21a3c34717651e3696b85490a320f2a308c6e1026204f436b910a8ab71bd41e084688a5b16ac96b44ed895e12ac2408bc08953008c06744598a2e18fc27340a797a218245e94013814e1164009804b09da12a4296842d1abe1e3462b452d87321162254c0110a5a012c27680130b861aa4080880d101e20a44208575098e184222cc459014e012c00983890b8613b45f98d05168e1aa467e8bf90ab633d222cc0a70096004c1c48011070633c468f8b4710c60d8a053c38d1ade012c00983891a02170c27686a917f20ebc6994013814e004c1c48d0c8027029c025845907620e24682838319e200e4254801319fa115c94a825b0a3a1d5e1e480890091004e1c1801319e112a6200840d095233f2394c38319e1156e01c8457252a096c26b83a307860ffc5fb924688b3029c1c683891a01029e1d980a6873300441b140a78ab60e346ba801100960e643e78725014e10dc6b343999afe0ebc69e855b071a35d402584ed002212bc2558399098e0d8c21d842d1852359c63587ed0fc61d9441e845918bd156e008852d88020d8a1d0c7150965015625784ab00aa156c1d044a980722fcc94a845709ae096c1fb9189021602e46b68048802730fc05387e3107a1fb43b285e900720d5c5f984ed08b230442f681ad009202940518ca32286321c0fb817c8023012c26580130a0214140088d8707060e346938d75252a359c2828c5f0a02361c27483611afe17a4255840d014e1fb43f387e30eca202c41e84a908b2044c06a8c2886a71c3c25940118a02004462d84cf099a13a41b083af1a721f2c3e787bf101a20941a98d631afa1aa408090f7084e07d40ff8c251926464c8ed81f086a72d1c6be401189d20e0c1c683af0fba2d1c69a85e906a612ac25685570f961f4c3e787290eca1c941f28011000a1d5c296899f18ad1f762e184cd09d2132c3f0898f17fe2fe435487dc97ff34cc94a8d1497f3155c3e590f30ae91f7668f87dd2525263e2e18d2f1a36155c3e58ca10f7e43d441284eb0aea07d40ff86a90eb2323a404c7cb10120402431c42d1a351f866218c53252a313a3eecd5f08ae35ba3c6c401071a17a405387ed0fc61d9441e8b4708b235bc21d8c2088b300a422c44bf8c7619ea1ebc1290e3d004e009804a820312ac5ff40a7895612b42f483dc8027134c26884cb095612b400980a707120e1c1bd8bf91ae2348c650845d00724a4c22b8d63082217a41ee87250f720124044911b184a31f463140a7802634241c18cf1007201240098d09070633c41c68d0109964a4c22b8cfd0bd2328401c845d095e025404481011946172405387e50fba0f5a053c4ab095a0f941ee80a7015610040678c1088b31e3419e410197e6134c268816102020542009c4fd0026343461f886319e20e0468084590ec61d7c3f08827188e12fc1ea857b0d52341225fc4af097e0f5a22cc4fd1a1a30fc5f984d309a2133c6238805182234145a38cfd086202d48d69189024a048422c898f01ad2d1e25584ad0bd210346178b4707b930be25586a9081a129a431c4fd002634346178cfd0bd232fc608841517221f8c41e88631a0932fe0098c2f19fa17a427e8d0d17e6134c26884ab095a335c01c8cbf004e029c1f287e70f9a1f2c67a83c317ee02c265fc03900d60122658c05d004d30be0098bf309a613442658ab3007230bc60880b5004e31f65fb898e985f004c61f84fd1a1a30bc4028c47840a328a617c01309fa34341d38d01084212ac3b1880f17fe341246ac05b004d12fe2e38ca2874f132c94a401389d20e1c1bd8c2f002634746298cd7005a12fc6ad83a706be1a162118d6e874f00e426984d10f661ef43df87650f961a146998ce90786235460e80b5074e009a5fbc169009123565fb84d309a220140fa805d2246493a25fc4ab095a2352009c013097e310a46ac4110bd2235442544bf805a12ac25f884b0f72203468f8bff8d52129a25fc4231a3d004e2658cd72526) (ReplayFast.packedGroup 6 0x12ac8a88ba90022181c36e81310dae12d460c84b302d2295454b87150e321c3c4ef8bd1179e2f4c12c82ad05fe088410d82d2825b126437384b2821f043c3f040a7818a11f44be40138096004c66b87dc8097012c3a080a68097029c3748011095614ac324804b05361c6438e824f068604b428a83c300262cfc1b5c1c70aa10d0e240812c849f029c387852b0c920db20bdc1670685012e29580a70dc612ac09884ad0e321c740258bb317c6086c1ea853113da173412780751615012e2ad80a70e1e1c64295864902f61ba4008804b0c46120428a87dd00260dac2a44515890210cc28a404b8022181c37084ab026204f436b804b08d6441c533455b814e1c74387852b0c9205ec00886070dc212ac098813d0dae156c23584810cae188c427850309fe1ebc2ed91071491176e09886d7043608842e48d868437004430386e102621b5c2e185c70435156e05386e915e205ec37584ab00960f547e684b5074a05140b4855b110a139a295c0a70e2a02721e1c3c3055a0a8451e43c394920a9c5cb417b814e1c3c38a80110a56181c2fc83c30e3a11ac0bd84810c4d05ee37084ab02621b5c2568be717662f94342812d02f514ae05387190e2a0f0c29585da8d0b12ac25682ed05fe0bcc54d8fb31745195635987b117c1176e25684ab099e135c53084ad09562f8c5f2854908fe14c46b8452b814e00442fb86e90a290f0e00885f7014e1bac37383a3078a0f0c1e440a78a5612cc242848108d6477405380110c0e1b842558131027a1b5c57d8baf14ba04e45ef452b896611ac8ee80a70022181c37084ab026204f436b84ad15f62ecc5308bdb090e2f9409cc2ad220d04b625584ad17660ab453040a78272029c3248401025904e657d8138868f14649494139814e100425584ad17ca298423d8139236e342c54d89ed018a0f542958c1d17c6151c8c841398956029c2568a610022181c36e813902621b5c339866f0a5627b48df920f15362f9c14382ed05fe0d1a295c0a70022181c36e84ab027204c436b84ad07aa2f8c8df85ab0bb62a6c2c78be70b260a1c1808b0a814f029c25dc1450971086e110821b0ca90db63138010814f2bec0534287894a2dcc36a40a7814e100400884ab050e14ac1e483c70b5e16ac22b836d090a2dec25d894d164e140c1da44bb802212145748401095612ec1c4853114ce2fdc8df8cdf153e0314608452b802210045bd852a8ab716cc1b583ca8a57029c242852b002216ac1e08ae90a5f263c1c48728897712ec684452b87960db45fb84b88977358c2058d7c8733051c25c4287814e0e640088287097617ca143c0110bee0a1c2ad44bb8bee17e42f384ab095a00245fa8bef015a0f9463387ed17e21e3c3584399814e43d41e485ab0022133c5c383990bce12ac4318949129612145f483890a5e14ac25d928919ea155c90287ca897700442678b8707320e2425d8684873300442fb85f90bce0e6225dc011099e2e1c43184ab17d217dc2fc85e7071214dc9448acd1986092c25d4863802217dc2fc85e70732170c1c485c90d0a4a2466184bb895612b425d83b319ea33f464380ad07ca1e1c02a4685a512343225dcc4d19750e6625584ad1a72333c6b180ad07ca1f9c3e687cb00aa361c6268c92814f004457d83990dea029c2fb84bb08c9029e37a8401014e41da1ccc3cb014f0db468580488097004428384ff0027004c680838d1a11004e1c483871ae1004605384b30732029c00888970dd2004c4318719009612bc25a81690d0a2f0c1ea89da8733029c00888970dd20e64009c0132479225e05384af095a218c25984b50e3205a45e483d513b9218e57d80108fc3042c01346858d0a107420c8d048d0b1a1468047dd8fba34041bd8d1c8fbb0e041c38cf0893b1bac2d5898d25ae072433f43c382960f0c24e47d3854e35923a2c3110c764ba228ac4650027050c25a4011814e004425784ab095a145425984b50dd61c5438c814302d2004c2a4851908ce3262009c0a7002635c41c092031a4518460b484b48a2b029c0a284b489370f141e386f5029e11a21d4c3c5078e1bc45914391822247e2053c3a9095e12b40538391090e184428a849b15f62efa28ac515095e12b457d8bcc89370e4438a8611237e121c05383a908d6004c008804b095e12b43a28141028605140b5849b092e1f4c37786f107f619e41e4829514a62a545d38b9f053e03e23a2c3910a5b1c5425c45158e1e24c21c8c0a707220ea457a91dd014e11ac00984af095a2f2c4318ba6814f0ea423580130022012c2578481090a1d1429685150fa61f740538897181e152426a87e115ad225e02584850e8a0044009846b0752120429685150fa61f7405384af10ce1c6425c8141244a126c24b869b08ae1f8454c8bd9094a0d8c682837b1a3d1f761e483c5028a0dac25c87190a911456025801100260ea424084850e8a14543e940a7895e12ac0534515a5ae274428a85bb0b5a153c1258ca9197613c45fc86a9196914b693091dd0fa6051444b87dd0a5a0f223eec4af09562f4452a87dd175124c64938b408e8b12142408013095e47745a3874515f62f123a2c01308d6120424291dd168e12bc57d8a50877b16ac1e443a98026004402584af095a18441d183a9077a1d145e584870fa62efa3a2c0130c220e8c25683a9095e24c21dec4af095a))) (q (q (ReplayFast.packedGroup 6 0x1d8c3dd835f081642041bd90aa8f3b0d541ab905d21120dec859477b96722ca23b9c35506b611023aac557040a13d40d2817e8ea71c5c1a24751840a32aa2cec6ef0dce19fa227c51310d106e64848171128d044e126897c810329240dc402180420204907892c80430204496802106aa0d6408980790b320ed2089c081026a24b2040c081115e1a8c3d740818ea223a446c8329022624a45d386ff0b3a113c3a9885b0f3a46c4462808102ae01d443e4081889e044c49486ff0ea2167447488d906522e9c3a9885f01f602023a9c4ab095e248457d891a889f113c0aa8894889f1d441ad8359121a0e4449080fd022624a437f8ba711d22364194859d0956217c040c0810ea61d54227891e8eab0d5c1ad81711206036444a475186b20d6c3458b868b3b23a446c835706b216742d283c51235113e06d8894810323a446c835706b201f4040887d1676246a089c11311d223641ab8359174624945cb891f0ea2247425287551242113c630887d10061f6459d92d312351d560898751123a2e5c48f802506ae2bec48d8895019e03141b38e188ea3121c403444f81fa12ac0ab88e911b201f42d1870106520d5c1ac835b18c20f6c96d880310021d443aa877b0fb20be42279163145e41b41808772974747b45d148ef86ae0d645a048e9938623bc4744bb389c613443128025019a0d541ad844691df01d45d9428782aa23fc7c4828711dd2ece1a58bbb010e2ecc0e1822e9777021c5d98265045d2ece0b385ad09a22ecc92a811925ae0d541ab82009767006c0264baf8e0a01fc1e985a104ae14cc8c34ba982c649525cfc4e309a20d541ad86250881201e012835506b62e823a8c8070ea22e7a5d3c35706b618c4317890302e2247a5d2c129088d2e8e433802106aa0d641da859300f12e860668442973f1b5444a4b978c7612145784b738b6e2dca5c3c90d0d120e444904b7386ae0d6404983cc96db05240a1812a96b743342098e48968f431c82e841121a92d062d583c490a3041c91247af90ce196603b8db88bff241c0b8893881770c8488080bb21f50fde2ff83f68b9714c40ae82ad0cb2172c42786af0f5e21422eac2f30d16175259cc2ff25192ca65ad928c949f0abc1558a4e964f164c8d44b23951647f412d424f8d26093c1fe4af594ea4082574d1fd17da08ba56cc20d063d2b5e290864725252b3682590b9085238ba55cce37082642c254fc06307552946290863b252529265248d8914a12a6e28c89d125250c460b483108abf15742af86fa93af08fc64e811913bd255654d89d684ab255412b825512bd275e5b289d713752a6e54d89b104ae2ada54dc25504b2260254cc5970b12139a353c22524521a9a504d2ad146d281e5038a08952f13349594a9585be0d0437d4a69817e444a533cb4d146e0a7c5b24a0792ca094c525495592aa281c12c8a08934f03844d34a618bee0ff252fc63b14bd297637a86eb0d05295630a861b09cd27de4fb85c91a6d27de82685c720d1275e1298aba930f261c4fb825704aa275a4fbc9f704a62eea46acd731b1a393c67941db9e6a2e82005c1fb0015064e0bb803906ae2352005c2170ab2064c00581da94a713541d549a78c761192429c22f21fe08f650792e083db15840f6423b90a6269c11e823b13a9269e4d38253167129465248e57036e3a72524c1bd1ac1290e2d6824a947b016c1094191881206420f6c6a703da017c1174a1f8ac2083c2cd4a13a20244824f6d13d1e61277e043822e877b02241de49dd8ac2083c0f849d18e2a121468549cf8b1e1c348d4499d8c8e4b1a4c7c4d7099e15224c4c197045d25f60af82fb23d525ce317847325c52536251914e929709644da400783fe13d40d782170b8e001a4a4c7190b261782498c40101aa288a476c25907a6238a469c0e70c8e448414c81970595225e2f480ab1861042e08583ef092d221605880d0859f3c1c79682cf1e7104be0b4805d22d21bac37c85b3244e342a050caf314d1026e04d812f0141218e38287a90f56212441a85d38ba6196a3f0c32701b21d4a0ebc70301fa128c0eb47dd80fe30ca3e5c07f235e28ba3d8c2cb052d1e3e38d83448ee30c4c82b47299f8630d2371ccdd22a91b8626584d70c55018602f80608dbb18f434146d79426287a359cab9157d03ce079815d23691ac604e88ed15b223c2342c0ad20c9192e277817c8bb7403c80583832011173629f854509cd156e26d84d30a9114be52183cf149513b6276899c8a57135426685488a2b0cbc06f922f0c7a0a52276c33312e50f0e33791ce86db0db47229061082643221b6ce0d083e102482c4343838e0992169c4f90ee227a2127c61d11a5086e0558415027b17a41f141398c9605fa098c10702ca04aa053c61f0c2e139a025c3310b6a1bea009ca3b0bc5004625686d7027a04c425584af0dc20044303804b002604e45e384ed090a29545e8821b152e029c15691dd1751086e2578139009612ac00984ad178e121424089cf002104e610d824f002612148ee813906d9093e009821b090a477409c80110d2649840a08c0b21f6115c3148c650a0e14ba10dc04b095e12b45b64139802611ac02580110c0e1b842578131027a1b5c2568481090e2f2c5d3813914a504b628c837080270044009821b06a6141c25a84b302821c5409685f70866188a10dc4af0096) (ReplayFast.packedGroup 6 0x1cfe8b288e68d631bac0a291488d1b01fc72a463388fe18ca17bc8c312560bdc485465b8c1240a232cc487096511b60af846c8caf234430fc86f0033006402445ff94f63ac22a0c177042615bc4a644e38d261b2226fc1770b32084a02cc01b065e039c3238c4116a2016461544d986ce1f52268c2bf009d126e28d81c7231d11f622b8a8a87770b9c17183a98ad21d621c8c47f25790d6e330866b0df50d660fd874a86af006c34c869d0a810d5620e840720a90cde20c84170806416a17cc2f916d108ee11d897e8653254c19b425584aa281a16fc01b0c2e187c0f142198e1232020dcc20b05bd05c60e3854c82d71c4c2a38b26803705ac43b81a3003505ae04a89c2804b18f414b402182d6452200dc01b03721ebc45c821902e20ea427184d10042188c01283551146033c062873f0d6106e60b881b9065212941ab8359065205c425287af11690d6604e84e309a2008431183a902e2182424f90be86af0d641ad839110a222aa194c171013a18241d484e309a2008431190be84330d5c1ac835b0652126c10c432982e20ea427184d10042188c0dc809d06aa13641ab835906b624dc4878609072242c4464893507b61524499886709bd08660b883a903720274010802506b20d6c10c86091232251c45183910f5e253c06789d3117108660b883a909c61344010862306aa0d6c82890b1081642fa0b8c3a903720274010835906b617fc488894107221bfc49d84ab0d120ca40b8892f16e622cc47788dd110224f412285a30a6220c20b8c3a900420d6427184d10c4605c47c4909c82e311f41d4809d0042250437f835b06b206e4488839112761a241ab817120ea123483c417180420ca41ad8359037224441c8893b095617fc04e821906ae0eec1bf8367103624e442381710cb6241c153889a88fb00841ac84e309a2188c1aa83570cae460a194c323065221a21d4c02107520d5c1ac835b08fa126c4978021079e0f4449e91ed110111f601083a906ae0d6423e892f11de2cec49e83d5110111f601083cf07a224f4440848924d10ea627184d10042188c1d487af08fa19641bd8413004200941ab80cf1c3d19661d4835708fa138c26880210c460d6c1bd908688fb1ebc1d48021004a0d5c1ad841108520dec0678e1487530ea423e84e309a20084311835506ae0d641ad88510cae419c8c1905b091a24d44778658875311f427184d10042188c04e835506ae0d641ad83a90d1a1dcc30488b9154e128482a903d07b60ee44a3849b126d1dce1aa835b20ce416c24688b5094a2a9a346c4e309a2008431181b9013a0d5448c89130c12127c83343a989c613440108623037202741aa835706b20d6c1c883a91232243c304918289bf0d5c1ac835b0896126c26f893711621ff444c447d89c61344010862306aa0d6423e8f89208d11f627184d10042188c1ad83590cae4284205847c8caf00847c4447d86aa0d641ad9045213e104485442878c620a8432b41b980361ebc453809d00360a1c23e81b90e0a1f6a23ec35906b61a1c3468495129d06e604e832500360a1c01089410fa611f41ab835906b606e449b8b7311de2bec4728951093623344a785a30ee6251a0dcc01b050e06e43edcba312a106e600d82870372228444541b9895e027400d828708fa0c942d080fb02ae01fc8a981b911451f4e23e821906ae0d641ad84a1129e489424a8afb11422e8c0a486ef0d0e24dc445895108d212bc2d083d30e0a251c3ed881e850f0be404e801b0dfe1a2c07d8021050e22423b9d2d910b91d0e38285310fa517fe04e802106ae0d6c31786310bfd1cfe71b84111c051ac61ab835906b6388c71683b91c290086010801b8036483c024447d86ae0d6c317847c8043008447f44439e0e39dc0ff8f4a80431d0c27184d10c4a22442218021004a0d541ad82891205110e04e82ad0dfe08643a181f50886138c2688625090223c43b9873f0e8e1fcc42686b112e623bc47b474389c6134431288ed00422884460809d1122057482087a90e861dce10c835506b61dcc2238481018623c406d889e91db23b45d94903819a111a476c4d109c6189448188ec920b219c2cd490386aa0d6c5d248eda42a36e2474c0871311095e12b8b3481331cbc04c48cd895a12ac4a148a1a3da2282459c35706b22cea450c0751b712276156915a900f1c642f044df86ae0d6c4828171126506e61ab835b01b603640dc447d8c6206e210cc46b06ae0d6c10c846302862bc437484b68813102482a446d8b4223b210cc46b09c6134426f84d908da2274403821924c62e7c4a2847d1271201e235802506aa0d6c5d0846d1166137c26c84d109c62274012835506b624e406780c51cc63824237c4031c0911b6235846f100e11b2237c46b11d208645cf88cd113611bc45048cd88e22332474c46b24c523661c6903e88db11d4236889a919b11dc49f48c59ad2281474048af880218a244ac4fb23c921f631e829290d323a446e485f93e220a242dc10505c51e76795837b0712422a1f2c4ad09560f92221c01b08860122142c4fb0509110e1aa835708863ae4762837b1dad110e3ce802506aa0d641ad885b2086414c246885f10d2110c066885100e22332434c35906b624ec912849502821b9c25b485f86b60d5482980250802103c0688e0690b7006c02681ad06ae0d6c27d802d02fe)) (q (ReplayFast.packedGroup 6 0xd644ef87af11650d6657b875925ba13542b4857f23da152208fc095069e25840e381ad24fa100466b8da51b4e366c6c88bfd0b8e05bc018851306b2364c0bb80a300d60ebc052889f1b3a491c2648da0800f0ecc4b081c71b6a335c70f8513006236a404a834f035a49f472985c7000e08146dd811f02ee08542b88065069a4a8c44f83ef24c915c64b081ad069e394c2e38da9040a32ac715434f92c2071c0e48cd724fa160c1a7852f887618421a7c1ad12fe25cc20085011b56370c6de8d951ba205bc289834f09f218448f6920f18a2068c21685491b8e17a404e852f089e1db43b387d1105e1d6c4f4817d03ea337440b85711b9d14be15382a10a5d25ce943843f12e5160e4b081c9035a335c93e858312ff100473e8f411ee2371421d843f086a3dfc7c38f7d0ca213e422685e90c1e20f442187e30eca0f844bec0050301206679e8eeb1e9605bc2898f4d10323d1a2c1c58312c2072466b927d22a2224425980490dd21c6407189671e8a0e0479e496793c227241ea896715e6292a4b9cdc90702370a2c1c01912c2072493e850121e236f48ee8891009244742c185490a2e038c5164583912247746de853d0e32160c27384e114592586027927d23da254644885508b07169c2c1494f9e8a3a640d78ef8929b0fb41d5413d89f20b4c4f48005107a1f8c1d7813d091a42624a4ce951e8206bc77b4947a1fe2aac11749458c22013a4a1d0b1086a38da4a0c1b50376396a0e7cd5d039d0d4628983509233159c1d5485f89e21aa442f889a86a3155c1a884f10bd244bc8924357865a0d5c37d48199e7e3d0c264c4f10aae0d4424685e9103213243e68725123124fe76a83811dc124f67688ecf07023afa38dc32b0e36308a49dc06b088a491c01341e78a02079c2d5898c927312d4259814324d924de7e280ed1c050ef65478f2a84a72934100424d87620ef20b5c25304b2093455f8b8915de05ac521894882d70964120824d17122c940b58aee90830af455e41e790823342086c1e7021a4714116493589fa2e4a499c70f096d24462f48910925f04840a8492d925a24bc72084231c0924be205840d1c1d24b64b08e4c834f069c94d82bd2241095e03f85a104ad0a8e27c802925060a8c421876518fd24ae05280a3124e0542494c4f502f9249e09085e4924b43d447d44bf8e2a121425f4923806e071c8f44921a2664492017c02f0c1d160e2c185e092372d841b38b5c908b140c48d45eba2361ecc3c280a90bd6211427b911b02e61ee415392b6923f0a04342491d8a36153248dc5610d8608342cd4919873e245e007813c82e7446c015817281d703ac44a458d89ee469c91c45858486238a04cc15b0131004e2c688ad0026178429e85848b231c342c849158b06162c27349138b0e165447349118156104c1f0490f8c7619fa486c47720d5242e7218e631c111e9e25187a68c572244315490989fe18aa483c4fd0b3501060208b8e8223044434f926507f60b9a0f7c0650ad607ba048c091004d1e9e07e915f0f4e456a006d0f51f850006000800d018d241626d84d30a9d240e37a86eb0cf923fe27388570a91026603f80db09b2026247ec481096e050c91e483382b644fc41941718a3605c247bc51d159d006e00d8a5491eb006c54c48f3803648aa478c01b19a9173600d85cc814f006c05348ef803632c222cc01b08b1043e00d810e8027006c00948ed80362b22475c01b1731239e00d8f0e91cb006c90448dd803640b22c2c01b0b090fd600d83f491a3006c63d48cd803630aa460c01b163522e600d926e916f006c5b340838036020a0f1c01b03c522d600d91429167006c5a740d78036035a458c01b23c122b600d8a3a9157006c50548a980364562453c01b2275229600d914c9147006c87548a1803643b244fc01b21c5009e00d802689cf006c273489b8d5215ea44cc0290bd63e5a449c15d14510d5620c83548ef70ccc3bd463f861a479a0ebc2ff03ad13963828972822b1a4c362402d805a0452270c4e509c1118631f846091231c5432c488b8906297a367c4ef0d9d22060af8bdc8e8b12143a241b980b606e2008c011182d21ee0088cac90ef004467c48758022353a437c0111a9521a60088c6e90bb0044664485b8022336a428c011191121360088c4a906300446a9481b802234b23fec0111a891fce0088d568fb7004468c47d58022351a3e9c01b042a195c8d147af89ca26a23b9c47515451cfe23a91308dab0a6c558455382aa1b522a0c2ad14c913863208a6c88c3135c23044df987a2e3217bc2ad1b090b9614f8d12846f05dc0e7c9c51cf9040e07f8552803f007c09a8102803f073c00f8079241e040a11ac70f228d073e26f8103803e15040fa823700f208dc17282f711fa15048b2865723da068c08181cf121622a448a8917046a05642d185730a62224a081c4d309c215040fa859b046e0b9417b88fd22ca05dc7338f23040a15cc48a88b71246040c9218c54846f01cc32b85410e7e073c0bb82f722ca3c2432b8235046e21ea39fc54103ea134c27089050a82195c8b282e5121608d40bb81fc85cb05e40bb82e3028245b417242f791fa15040fa916502f205dc17e830105ee216c4564541917e1cfc47e80770e0605dc1098773114a05642a088f300ea164c57d887511ea1f74475477385fe22923a5c6e7124d) (ReplayFast.packedGroup 6 0x100474f8e9b1d3213242168e9684cf17a441f417f9f9e3cf41d9817e800f0ebc003413d82ee0d342b58ac324ca029c1f692a30a92052c87f4007800649f42008cd7000e3fcc94384331e823f4474a8fdf1fda3fac7f48029091a113405583df0fda1d941d98ff1040a4422003ccd7000e3cf47a6928707023d12003ccd7000e3f9c7e7928707023f82003c00319ae49f41d9817f077204f40038439085a3a848038ff90b8e081427a8750800f0e040038d17200104f674d813d200505fe7488fdb027b00a42e38754800f0ee41c08ff51ffe12f42e387bf1d32081427a88252249000e93e8cd712c207240018007027a05fc21d843f20020e047ee417f9bba37b494383811bc904f66f0843f1fe5001e0018961038e072493e840119ae001c1d78fdf1bc23bdc7e8843502de144c7f68fe909920ecc7f84007800625840e48cd724fa001c09e816d875e377a09ec43b027a0e041d78fce827b0ebc7f04007800625840e48cd724fa001c7488d9708760e0474c4007800625840e48cd724fa001c6f3843b1fae0e047fd4007800625840e48cd724fa001c0858123086a3f4c1c08ff4824737941c08ddc821743c42168de2800f25840b68003038e072493e840119ae001c8788dad1bba144c1d984c91bd5001e4b0834f0006071c0e4927d0802335c1d9848d02da001c1c08ef906a23ffa003c4f91fb6171c10286a9224a129c407882a80070d3c4b081ad24fa100466b8007087610fc21a810b02460ecc09e800309f20d640bf82670bd21234160908d0ca20e6c41e88430fc61d944be83e2858312341ca83b916de125c0a084b484cf43241c0908482ff423c1c090d28007335c001909107024352001c1ad0006421c1c090ca8007123413385c7040a13d48928825105a1efc3b2839f000605fa133d0950702435a09ec3b30246042c93e8007087e0d3c4b081ad19ae04f4862843f20fe10fc21d840104ce000c00290bf058212341cf87cf0e4a0f7c22690b8858310fc4a1426789ea08140bf875b080242fc4a190b9089a12342b8413d8766048c085927d000e10d421d834f12c206b42008cd704ce13e4160818102fa001410284f9027a42bc328844d0bd245c41f042c189f21d8441782dd027a0b0485742dd8ebe209c3b0882f09f208142ab857d0d5213e409e90ad05831944393426789f204f483e8651040a0e6c16089288247042c93e8007086a10ec1a78961035a100466b812309f20b7413383af20de41b432885e90c1e210c3b2817d040a0ecc838439b8c1e184c2f490830d52421216ec10b024649f4003843508760d3c4b081ad075e0b7209ed0b7215642cc354813c85bb49f420083b305ba194484c42dd89f2425c84d85e9040a2ad449442678216048c93e8007086a10ec1a78961038e06b42008267075e0ecc1c090a484cf13e42e38205125214343ad87610ebe131c2aa85590ece20bc413860f1136194478290a31e520634032834d042a49940f94123a4fa001c21f8cd702460ebc8394123a4fa001c21f843b02460ebc8534123a4fa001c21f8381075e4272085ccd724fa001c21d810b075e24f2085d27d000e10d421f843b069e25840e3840119ae042c09183b305ba3b147658ec11d8619442e3855709e21aa42f4860b04ce15d216ec3b3127e0b747728e5d02de0d4628984c885bb17a42468651089a0f743f1883d0c160e0441141239db23b8c1c08ec682173b3477383811dbd001e1a78961035a49f4085842d07de0ebc0038da11c460ecc1ac8e3e800f335c93e840112c2071c0858439075e001c6d28d9b1b2236a46ce816f0a2613241d98da6800f335c93e8961035a071c1a7810b08720fbc00383af076605b42c181231c9a392c6d98e270b8e08141a8412388020e6c0fa820504060b7487c8c271bfe048c09392328737118c3d78e531c520ee4246817d0eb61efc3f1891707351ebe2e3885f1c560ee43a8d12521e612f22c1ce1d06b23842231c4f509f2394a1f7c10b12c2071c66b8e131b62144c1f783af1c410fbe93e842d1c5a10e471b816f1c62100426483b31c69042e1a78961035a49f4200810b07de118c6cf8e2f1c5a11341d98e311c5a38d410284f5075e388424685710eb605fc0018005073e1e1c1ef45718f7e1f8c1cf800f07bd118e93e8961000e22440e4834b09660124374871901c6259a1f7c007069e258493e83b319ae384c70b88911c3a171c1f7847308fe12cc49c871914c50fbe4f08a43100d042e93e8cd71a2e042c70b8e1f11224a2a085c34f12c206b40858e2f1b460ecc1d78e451c4a0d662e38750821749f468b83d9069e25840d683b3075e042c1c089431c6238d471084f9040a1aa494b817c82170e046cf4007869e25840e38cd7008a001c7098db102de144c6cf927d08020ecc03a80a300d60ebc0528e351c623884102810b087210b471b84c91c59042e60a927d0216345c45f893a821738bc7108e311c2638b4226848d06b2042c24b80270292118c46343599616232c08fc8a108c5001e00392870c21001e00383b3023e13e44b08045069e071c0e481ad19ae01d4051806b014a0d6416e817d0eb61d9c2b883ef02f22334681889e87df0fbc45f80268ae300246098b1918090fbe91a8adf142231440d1917886b3029403580a300ea01140e3927d0a0205dc57b889f127630dc4688151016e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ee00f81fa83d301640f4823304ca07d44ee805b003e06640138109066202943538007816e001c173427384e6139a119c05903ea4b440fcc01f03f207ee429822f0b2a0464459861508a107e6047804883d71af42f941e9840607dc1d98f1900b223e442c8389188a0dec66b8f1a81d34b8428f801b08a101660f580e900b207d40f481fb03f2081c7398c5d046507ee07481e903d601640fa8c3b1d6207ec1198e6683d307ac0748059189a0ecc42c81e9069207e40e485ed06f639aa1a4c0e9189a0ecc0f481eb10b201640e487ae831f1e1c0c741eb81d20d240fa857f03f2081c7398c5d1dd207bc96e875900b607ac26a85150b06182a28ac1f50eb2135496e81ef1dd214542c1d1691dba32841c18eca8aff03a41a481f518763abc75881fb1cce07bc96e875900b607ac26a857f0b06182e0fa807902c60414919457f81d20d240fa8eb103f6399c3ac84d525ba07bc757857f0b0745a47548ca10fd915fe1a4851583ea177c55443bb83f2081c7394349989a216407483b303d20d240fc83891ce10d26626885901d20ecc0f483891d5d09363f68eae83d33a8c0fc8e6881d301640fa820303ee0814074824d03d203a402c81f509fa0eec0b3910522c20d2466e86770a910eee07480590392080c07481e9189a07dc1d98f191a76203c42c424d9e4633b4119d2dd0eb21354266856922ae07242a741e9a2ca03a402c81f50392091a074d165040a080c0fa80e903d207bc62692dd0eb2409c819916909aa0e0c650901683d308140fb82030f9e3c8a074c1f7040607d455485df189a1f3a02cc1f500b207bc11980e91d4e1d440bd860b0b06007c62692dd0eb2016c05280a31d6245a426a8ea91942171c75283b90e4e07a444f92170e4903a6102875102f607d402c81ef0466182c2c1801f15ee313496e875900b60294051824d203645a426a856903d6409c650901707721c9c02281cb03d2227c468857f0a2a491c1dd8151134e03a21a2c78f068a1c5c2a4475183ea016402d80790ea2219c554475183ea1d423aac4251989093601b824c8ea345f41a64727938e2b12126c75900b613543aa81ea80b31f4439382331cce07ec75883b31d463aa402c875106f60934752475184661c9c73380590fa23aa40fd8eb107663a8c1bd8ea50a320d1c4e88f1080b31c9c11987d11d5202943a88eaf03961fb402c8a8a8fdb0e0c75240599f86016494d47d18e4e08cc73381fb1d620ecc7518ea924060dec75247278fa208cc0fb82051e460ecc78c872710b21fb4407c37b049a3c6a3f6c3b31e3213f464181f506f60e1c78d8f1f19ae14641a38f110c7619d4337855f0762166c22891688fa3081411981f71e460ecc78c885924060dec78d47cf9e420ecc78c838910b11d4611987511cce07ec7588ea907663a8c3d7c37b0bda3a923a8c23303ee0814791885907663c641bd85ed1e351c9e102823303ee3c8c79083b31e320e2478e4233840607e410382331ce61c9c3d78751076639a4736837b153639aa3d7c72703f2080c11982071ce61ebc3e783b31cd239b41bd8e6b049b093466b47cf89fa0ecc2a48e690a3239ac1bd8e6c8f5f07e41018233040e39cc3a8ce711cda0ecc1c48e688e4f07e41018233040e39cc73683b31cd20dec9018e6a8467313411981f500b61d642b492dd0b061c9c3a8817b03d11d5600f80270356042413683ba83d3016c0f58759003e011446883bb03d228b23a8c7510b060cd485a475183ea016c8be80788e4f485c39387531a7d1c9e90b8207040631742c18727062315fc188472782f6007c05280a3113e3294392c51514cd08ce2c18203040e1c9c11987248e4f06d492989231cc11c960fa82470f1e21822c1c583040607e41038e65189a3a7a307c0b3004d08ce556817b0465182e2c181bb036a070472c89231d5d160e74781f7040a3c5c6268fbe8afb1aa43578f5e8ae300cc9524555936a256c062896e8a1b42ec85e85c51f01099e190827701be099a253c70b089b2294362443fa45a2baa001d27d1122000a037c78f033a44748914003800647b4001806f07df219c1a6d11d00f10c2604e8309143907a613681e9004d000e1f785010a92145c26d8ae5076601bc001829b068610fc035834c887f152426d84d505360d44024896709da005c0e788f30eb10fbe443800287db1aec61142c18a7a2452037c06f00ea14041a1800305360ecc1cf82c124f90f8e01a807500910e7e00c88a3052e0d441cdc6e90dea1782074c0b701d10d46133834f806a01221a6c8e5145902865798b1101410b061a588911459099e01282970a2e15220b5c9bf02d62da2001c0030392013c00181c9128a19e48f6855080070d0c93e840119ae000c0d6804d0066251c1d983af04ce10e42168819009e01d48f68551165608fa133c00319ae0d0c133894f07022522133ce911dea06bc79e4003875e000a0bfc0f1045e201c55440078dce1d32001c007000605fc74a8fdf07663d0416e875f104e3fc427c8557040a15f43548fec82ff001c1a1800324fa335c0bf82671d263f8c79f82dd0ebe209c16083b31fc90b0635485c7040a15ea133c3b304ce395c77e83591dd5099e1d9816f0a26099c3ad82dd07020b0216ec4f918fd099e289816f08021f8c1c082c104ce10b47ff83591e89099e303881906b23fdc13390028583) (ReplayFast.packedGroup 6 0x1c03782270232012c1238861067e08f4135828d0576270401d428d84d6091c113804b03ea001c0378119047a0cfc4308717229205144e0822c84d7091c113804b03ea001c0378119047a0cfc38b8861066213f400c85610aee239c1f64247809601bc08c800703ea091c19592cd0d39091e025828c824f145414a404ba3ba049c123806f0232176427e800704d6466c5608517058e012a135c1f500de046411385d7048e0cc45fd80070bb213f400c866510ce14ea093c1f5000e089c08c806f048e0cc42ec88670972049c2c78ad8848f477408c81f5044e0ecc003824719d6014a123c1f5044e01bc12381190bb2001c62684b9024f14f42eb85d900320504093826b0b1e245418d860105d50b1e0dc910c82330464113804e851b089c802411983ea001c113828d023108e628a829882330464113823882e710a40b9428d866219ea0cec5f30afd058e0b1819c84d7150c29e86ef11d609ac18d411980de151c0fa8119100d08f627e86e3232a1b044eb832b063a1b8a113c1f5000e01bc38886a7044e08f424d828d0e4e0cc48e981b922ad0a3608c8c1f010e0cc408c82c7045e474c1468a9487db1aec4e086fa844f1c44113435789fa19b218ec3ed22a908f633c823d03ea001c03787110d4e199c2eb85d900e6163c18e8a7f06ad08f6039806f0cf21a9c388800703ea1d44163806b0b1e0c7427e919b120a2b0438d88a304791d463a886a68cf307d403786a70eaa20dc33c81188eab1a9c38882cb0d4e01bc33cc67924d11d4638882ca8e4f283c4c6453b8a760d5c454831a8e4b028c058889e8e2301bc0e486a68df32c7c53e8a1c8de713fc35c8aae8d4f0d2c24d469d89fa3c4466e86c10d762aba320c759039d16b637a86eb0cfd119e34c869d0b990f865349120865b1464233426b865a1bec8a085ac83171e143f1826b0bd2062c1f080ab1ba909ae71f826b1f5d062e379818b25090ee634c82ea83533ae41bd8ec480df01bc027806f0352089e8f691dd1a7501be00381f50c820ee403782270cf501be320858f03ea0ee40038641035201bc08c85e30dda19ee692911d1aa1162e7e2864f20a101be69280190e26178c2c584d100dd162e37c8317063e049c8ae858a8cef239c33d43b98c821c6432081f5077204642f143b98c82177c320858f03ea496c1dc466d8abe166a331c06b114119060d486410471137e26f92751d763b22320c6410696190400383410e9919060d48d428b17162c626806d10e2009a2dac503152e166a2b3c10902a202dc1754451a2422a2a1ddc5fb23110b6e5099112847308e46a6423d8dde0b6c14c41a988a219040d491a1009d06a6228864103ea0eec02791d3197a059c2b381190b6a452c3b4403b800e07d411e87110d760cc4115822d007606a211eccdd047a3dd2023c015008d190e298809c8c831144198800703ea016c891804d04ca341a291c4d723110eee0fa8451193a483c0fa845107763272112c225053106a629181a889f713ec3aa460b884a24b22ffc92d08523e3a2d6c69909cd114622889cf23ba16b22eed2190c86139a2d6c5ad08a1176e4d8895b053e26b22d6c00703ea219c18f458398820b122bfc5fb088d159e8e986eb19ed15768ff82eb0d3a139a2a6c573137d1456322864109cd114628a834b0a2a11440fa82bf0232322c024451f8ace1bea28ad00508a307d4228849b80e607d4895800688a345cc22844938cc619b437d4451a4b604644ef819b0ed20d2a1ddc1f50773338400341ed83da08aa1a4c56109cd093689689de844f1bb437c85dc840f176c515902506fe404a101c08908a907ee473867c83f3051490841f78a4e229202cc63d0cf900fe0c2800902a2228c01f400d8d523aca003c0070406016c02c81f5001a01e48df86eb03d30124023c01711d9003602c800d23fa07e4003820300b6011c0fa8087233e28e41178a0f0b6a29341fa854d049a011c00381f5001a0164043822f141e467c2da820300b628e41fa854d194a47f437881e9149a07e41038b711d960ee4769400d8686001c02c81f9008e00341038eaf07120e0c0fb400d9dd20e241c18ebd001a3b2a0fcc007008e32520fbcea3001a3a92003c05903ea001c0fd81f881d3052c0a2812a800f01640fa8007006e01248d080a503ed001e01b805903ea03a40038048840b1bbc373867c800f307c476833103ea02948e989dd0d4e042400341e98ad60eac0f484930ad645fc0f492af05cd080e02383bb0bfd07ee04381fa81d3007c50781190aba03a20fbc5ad183e23b4198801f13ba1a9c08488a3016e126c17386e70bc507a602d856b22fe49941d5404780b207d410181f7040a07a4791805b044e011c0438349233e08bc61b8a0f131a0fd6378801f014a011446883f505cd0d261138205040607a42288349202111460e390270bda0dec80b4349838e2582023c227040a080c0f48059008e47f41a4800320210d268fe8cd7202e0dec8134047838e011a113c205040607a402c821503ea40cc0de84ef044e47f477f850f0692021c11781190c9211443b388210a7217248134451831a293480b4349840607a41029033204e0e0c9019016844f080c0f48205206607dc7918059044a089c1a49011204e0e0c80b8fc3075e0f221a4c389204d00361d7800c846716b459741e980b207d4119808703d2)) (q (ReplayFast.packedGroup 6 0x49e0938a2c8b17162c8264903950a0ab44ff48d999662d9245bc3c9078e16cc1bb48b1a042409432690288f5f1ebc7c047a78766014a20ac9e7079e276a1dcc3d90f4d0cbe6cf8ed5082a3b7a171cf5b071a3d4a114c199116d07e625981f90969014e0298211839200d2029c053006901c612f822902960ee2034c09103be260a029d1dd042222c4038806911b2081c00f88b1008a166404888d1041e014c1714069916201c406a80690f1e0b12034c32f003e01a2458d1dd116223644c182009163070c10787d3197a4612403c389100d014e05280a31162014c64648f3860e0792475c08d079501a6034803a91cf104c73f48e587aa2de246fd1dd1305236e0f087d291b301d490147df804e02343ef451d8a3a4a4a466c08d11de0f1a465c243163d228e17c929a87ff110445183fe88571c548df42d585aa10aa17cc8f905f1231e7da83891f4d0be617c8fc30996424a45fc481244522ae35b86bd155d228e6aa84488fa71f4c114489992a62f8244bcc9b081e34aa3bdcb7912962d7a17cc8f91f86097c6ac822884732a5c11c82c48013061400440918ef60be4946408d811a0242445cc2322a920f645286c88533228c14c480b88ae202a1fbc69307ed0d5643186da866f0cdc1aa479da23243a219bc3370f3a108c41e479d866e1e748314355968e0d548338405219d1bde37786f50dee15fa41ec40d20a504b62ab812c8d671acc04e47c99f8a10447f442a1813a2d7c1508b4a8ed72b541508ad28cf71dac3af463b8c7647ca310c97513ca128c4f5417f800e05fa196c32d0bc115a635c835a85c30b842b445599ebe3d743548f5888b31564096432da206302218ac6950629069630c862109cd060e19684e708b219ea096c4f5034a060a01ec03d02591a8660c831e8ad315a435045219f8614822dcc6fb184616e23d8cc2309cd148659f8371181a148414b42318b6e024c118475180ba246228ac5150525152e27f854a8acb15942b4910e8c27056c5d7411d81fa0472306c613098218322e8c5d10f9228ba36dc15d12b91a9e334865f115217cc484446f91820f12204ce630812106c23744099cc61024485452d9c0e38e42058e42899f499441e43799bfa0e0c6f842c989ba133a132ca75070e43820fbcac711ae07da123c4f921b9011e2db8378806b013c052852d23ba013c03a804f23da1544052804d0072011c25c86e9006a1d441234035809e02940268265006a12e437487b1059101be35386db043e01ba254c01f025212a22aec1090ab921e62e18dce90e31b5404e4861865e323491a485f899646aa341c3b507962a7a2eec5dd125a109c34148598e2a1c3c31346dd8e2a1b723b9c7050ee5166e281855f0d6e166a429cdc10816371a41fc09d0a6e3a1241ed0e9063120ae7b28aee9047013c8f781a30aa120867a28f3b083e36f240ccdc10712373228fc5630a3d205e48c8c0920291ac61e386b10789203e74a8fc51fe633346f0423f814e240a0e0c1c103763b6a023c0f1008e08fa403c37b1c351fb612d92930b6645a2155c2ab14062adc3e8c2ad0139091e42a87d08097091c3f6804b1ec51fb61c3838b1f050c0618082fb16d119fe33f8e94848f091c7bf47cf865e18f42af46db94321f3a2e7c6db0b9d17ae21485ea8fa33d047a483831e791f3e353821f06be3a2495c8e748f5f37142138f868c0b1bd4378860511811e7620590ca8f1f1c542438d0a8ed321e43b48f6708463e421f6c70b07d91da620e84191ed1133e267859a8dab1b5446d8f490c9a3d323aac8c10795169638385a48ea3099487e47298a2a19f2299c53315251a36381868c8b4b0ab4486409987a202621c7c5a5071d0b7e30f82de849f1a3c1274717800e268a177c2ef25cd0b0638b82c0850f1c1c1434237800e08da393d27311e50efe1e783be83fb001c0fe4725800e33920f1c61f03c5097e30f88aa84bb001c12f41e7800e0972086c1e70005022e045810c8e370f4c8e8402d800e00b2070c0e111151c5e8f680188b9711fc2e5424f8dde093a128c25122891c4620a8896802b005463e449d8dea12721c8c70907211b8e2008a0881e3001c07846c780b6082c954802703cb04240f246a79ede3cbc73d88991b810aee15d8ed685230a5496f88a2824f049c0ba82908d07103c305905a8cff06f47f746558dfe195233ed2df11c919ee2fd846485d3006c33f41e5803e079417442739e920e2479d41e583ca09cc17342f985f22d4a33cc8a108c919de44f88a1248e11a22eecf8f0bfe4674496457f8bba1bea24dcaef0afe2b8a1f6c8e70cee1adc37d422789360fb41134443929225042214667929a139a311c067004d163e2f98c648aff0bfc53945618de21b2a29dd02120260df48054517821e125a1deca8505fa2a3217ac2f515090bbe17782fb15050e061de83810f3a40ec1c1905e870328fc1c088d885570aac04e42af870e447a155c2af055628c224dcf711ec60df47bf44439cfa3bb40d88f4087db0e1c1c08f60867f007c00d86c6865719f49448682863b10e431342eb8996135c31142c7a0fa413c1bf90c0847b001c11e41a983520e041c38eb48577336475b428d8e52267211ec23d1ed909ae1c18f50848f3e4c1c48f66847b001c46f42279ece0dec7b94119800e110a037c02b1b29012e1c68f6a80770294392400783ea) (ReplayFast.packedGroup 6 0xddc1b184cb09a60e0c70f92951c82145c246837488c738dc01c83831c3d0dde2168e37075e38ac7268e41091a39441c18e1f00720ddc24b8517092a052c4b586f121c90dde71b8e510706387c1d98e530b860dd6901837500ea37440038b0e86eb05f41ba88bb1c1d0dd671b82c1871239440becda9006a071c0be8e0f1ba236d401687630f7638dc1c3837b0192391c70f8caf0bfd05f671b824d128e06b46d48dd1000e0ecc729846302fa1d7c4138dd1000e36a427a85c7224a0ebc715419d890a26120a3c5e30b56094a036c3b110ce176425c8143028a051c2a38bfb00da12242c9853d0bae47b41e4830505820dd4789406d8582164c2ec84b9028e175c8f683b300da0672021c503008614941bb845b06ea4a740ba866b0abe139c2fa85f9243216dc0d34129887a035409a87e880db1e640678125024200640368129243e035a2acc5590afa18021ccc07701210a0e37486ef0dea229a067c6ed073100260679185049a029405180d3001221c2101c43b01a90346141843b06c6132c0b0874d03461ba43768489110a080c0684283a30a0a0a028c117084a00ac02846b1809200dc43846758a0607ac455435789fa33741ab8548882f105c212841f1f21105e6e484171b951996591924486af19d4332835689d73eec812864f2051043e08783fc87db29741f6429982aa056450a425d8bd21dd20d9cca10701043628c80af89fe4b12032c50318e64b8424985b48017002c0868942801704347da8fad129201940058fa680cb0434435400b9d1a1e04779810d1f6a06cc2778fad19a60e347d88f37000e002c8778dd7050602bc495400b9f5a04347da85ed1d1a1e040e588c71f6e3cdc2e48007012a3bcc28781b309de1d6c3af875d0ede1d9c3c188270e46002c12e84eb0a723c541998fab0c9205dc03282c515ae0a62289cad705250436086824d0a263e9c28090f1093b000c24e9203003246144754513849a3eb41bd8940821b043409cc24d240504367468fad1f520dec7d3810d09ea252a086ce8d1f5a3ea479b80070f023bcc0d7837b1f4e00c42898dd7005204e410a824d021a000c0e483af16821ac44c1494d842a07ba490c4f5000e248401647818f020254968494b87663eda3c0c03506863ed47d6878112930e0c7d4478183860d0c7da8f3712923edc2e280371d1a06f427780070a4a0ddc890929b042a079c3c0875d02f925264a483b31f4d25261a1886b9f6a0e247d6476b8ed621aa4a3ccb90219231e4638c071287250c7da48c787663eb412688c692873eb41c18941a4063ea20a6d19900660534092915c922f44044ce48a78df60d6c8f188a6910328cc04e82ad16bd040e57389b5163e2ddc5bc810316a911a6234848890e3072c01a47b1835a00d23bcc6730ef11606340887083d71c3427f86b70b02175c0f587b0903b09641ea8566900303f48dd47f581e2485c55443398f5a0ce2397d1ed122e031449d46ad838e47f22dcc2590d4a220213ac15d08ee18bc1568274848b01f42d1824505750d5615683548acf056c23f8707055a3c3472a44d980fe44e426c872e826f18bc34483db24b21fd43fb8801103a04dc8af455b808a00d2218c431251d147e28f85b885d31c2c489858705d114ae21480ea8753245c49d80c50d590c6e79d82851ced0c4623a91c0849b01ac01a91ed049a227c0d1855a849b01d4907831102d200d40e481c7014621841268cbd069612e437386ed0e2a159c1d4807306350ea68f681fd09da2b8421f8f38862301d48f6920f120e068c295424d806a071c126803502ee24fc00e807523da1d644b68af707520c44295493f80b6227a2b0c6eb0ac123f61f388fd096e1bbc93d428b8df60a2c7d048c381e2094a060c14b01811bce3a18af88487230c12186f291f70ecc36646c180b623ea2bfc6c10d7615fa49ec4810af1248e56e8b0304862c52356c007124629da2bec6ad0afa3e8a300cf9b0d563e72170c60105c21bea49dc00723da490248bc007122d24e608a89190d8924b63378e3a887f001c21f41db83b62eda494cf511e9e0df47ab48cb96be232c5bc49279b7e3d542098f4e91cf239c73d492394e229e248bd2d516110c5636283150d99243633785509207132c72f44698dee11a2467c0071e71218e529837089370c0424d459b8dde1b9c2cd46a58a62218a123c181133e091a2dec5bd0d4903060a780c1011922f636c8654812f04ec04b42d59ec60b547bf43eb803a0fac33c486b800e22f2350c35322a21a821dec19723f90c0618083bc8aff161c2bf483381e22aa419886fa8cff254c50042d5883e37120e0c86b05aa182451341bf837e070433f41bf9f0639f40df8f4083cb00740f281f28c17127c4bb41b792060272068c0d1251e24320a6c14d1065002e0db800a881311ac20445ff8c1617fa2aec0230ab9026623a80988c771c5431d460f82f2183a1a4c17706911bce00c91ed119d04f627f813c8d8f05dc36342678bf2099a264c6bf0de500fe0ba803e881b103426443f581460fd2419c141124d0aee1ea8832835306a415d433f8e160cfa2ffc35d0bfd182e1ae860a83db08bc0f6814b231524560038cef15d52436057846892170c246bd82451b010bd607881ed15510bbe1778b5305ea2b8a271c70f09c524260039166920b065c59f47c98f923fca37bc6e90ded))) (q (q (ReplayFast.packedGroup 6 0x108e8d287fc877f1b9c1df4419881e2e421f2d11500a902b62f880ad07c904062558425005613cc3db40c9836203aa02ac7f300aa20c44378419084621dc080880d0f720322211c86f0832015441887f3075e202440d441980aa20c43f986a909e2108c20c842710ee1f5400890f110ea0ebc40d8bf90b8a21ea1fac4af095a291a1b9c4850e2a243a02ac7f306e60ec41d98851103621dc437805508461efc3d980c9819221321b9c87b000e313410784af09560ec487a8b0523b62772077c3450e6203ba082cb5f16aa0bcc5be404180820dc437d810522d50106020837286b3290c2be430f807223aa045c08b0069059e1268cc6811701d458f81670cae01cc0458333061e0d642f7920f063e233c5734359810e277c51c8aa522560fd2187c08702d20a6c035889f061e065c430430f86b228ca045c333176212e4176808b061e2b9c17e8b7c861f0584043830f0fc2227a25cca8705f62b9a1acc29f1695059e58f8b5f02ce021c3a3835924b600d21accb5f0cae01d425c816700d601cc3698007069600d4022808723da17bc8fe89df15d2027437a867706b112e603a91ed16f22b9c003824d0c863732226c6c3003e19d220ac61d16f506e60dc870f251212ca123c33d048d0cc625d875483730ecc90780190662290438786c50d2a06e422688d70d22013c0cf84150422483c46b870f037200642268a41009e067c9018526882b1ca4149801d0e490cc6198889103720d8a198d135058a06e49078049009e480c01980370396000c7e3878c8493222420a421996be26d45bc8a3304322d2a0dcc5950e1e141c36286cd037244d42ca85070d9a1c3c09a850104920bb446b8361241e0ebc25c8145045a0f244c180d50a0e0cc44da8b790fbb2d7c3ee8b6a8663258c3d740cf819e0cc2141c0cf05050fb606783ec86af033c1ab4675819e19d2030c0cf00c1202e06788a680cb033c03241eb819e07aa28fc0cf0a3d15fe067857e8517033c14540d3819e034a170c0cf05c11fd6067888a8fdb033c4054183819e060a2b4c0cf0ad1163e067858e8cd7033c33543bb819e0eea2b2c0cf0ac91f860678c8c8b37033c2cd4677819e19da264c0cf09911a76067869c8927033c2494041819e01023c9c0cf11ed1dae06788fe86b7033c1ad455f819e157a3a3c0cf11091c9e0678d6c8e4b033c5ac45fb819e17ea2f9c0cf0be51bee0678ad08d33033c611467d819e491a06bc0cf01ad19b6067915c8bcb033c42b4539819e22a2299c0cf0bc902c606780b087cf033c37d4151819e05421dfd23d07ce28921bcc54700690dde0c98f591e9e13ec73c435996f22dd41df8b6a868b056c04f40dd81ba1e4c3a391cc830f061c29c430b807600d2184c30b239501ee3cd807a859f0ab45f04291908e14c47ec41e1810e187c55e819710c2078444f426d832e2af40f0867c8453007446d421784521c9a0f9c26d052107be1678532836b107420f817c835f033c27e86690cbe14fc2af801b0cd9064e0da8dfd068636bc6df8d99035e064c6f78df506ee37fc6cc83af06b237ca0dacdf506f20e0c9018df0832706d41a18193036b37f41c48df4832708440c98df106f637d20c9cdaf1b7e37640da8d99005a1d6c3b387e106f20ddc6ff83470bda146459f81f3042e36dc184834503261c940f789211be50c262a18545121507ce2f68dd903e6151418441f38a3237641a28dbf0bda001c1bc837703261fd43b541939b7e36641bb8dff042628f40c981f30ad637cc49085c71be907ce00f84e703e61a640f247e19b5e08548fe818d19ae37c21bcc0751bea36fc45591ed06ee37fc00385c7049a37f41c68df9251205f41bb8dff1bf61b3464f437786ee14146fa83ad0fc218441b18481049a1fb41bc47e186ee0eb46fa8049007215c46f88003070637f21bbc3770b260ddc38c8dbf01e247b42be804e86ef37d46f78dbf000e0ddc1c3837b1bf237c449a8caf035a1f846cc48ab849a0dda04bc7470e66025c07a488987a20f545e1485990b212e20ccc1990fa518363678761105e193c21386a90c1919fe21a927c8aef15dc444867e90d707244b0420381a2080a400c45725951fa612680488fc337bc6fd8df708160a123ddc3851eed1e6604683c68f071bdc33c47818ce60c72193c3270c621442028c4f300a11dd622589108edf1f844279230875347b41d4453394de14cc548475d8c4225ec25089f4874f0e9c21b41918ec220bc3b180290bd2064412e403b819e00ea0a6c0cf02991c8e2508800802b033c00a46ef819e22d2376c70f02291b1e38c91028d4f120447e4109a3da0422341c079024a033c497439f849a0e7a11cc7eb0471052e0a586828cd713fc35346638d8e1d62133c4ff04cd0d461268350807b146401e452d881214b2300c4810c21178e2908c348afb178c03685e082230c2c0884263927a098a2bbc15502ae05644af43318b2a2abc61182e88213184403a920f02d2313404383310afa05dc2bb85050e9a00d449f871513ba042492380b102a2111c33184888bff39f42ecc0eb1ec5175e94486108afb140c9078a1e847b08f41c4871689a7093402544639f86072a1bbcdef071237f21bace95050a3f12160c5b3078a0dbc3ab417d9c6e05f41608e0e82fb05f47288e3706ea0e3472343759ca20ecc7298e370b860ebc2318e4d1c56) (ReplayFast.packedGroup 6 0x782120c241107109f61fd8b3f04f9103634c83c28807484c56d43ff8e0e1c0c5f543f5890e02121f7c4970e96125206fcf7d1f0e39f406f8dc4816b1fec05a43c58c421d74252860a8787153c036854882df00648c2816e8437155c10d42d993220f44583403d878a0f2401e80e101190b5e2808ae5237215220deca59175a2f640ee8bcc830f2fec4a840d181a203520b7c50112c2000c036808d0f1905b607d80e50f3e0b5a091c1bd09de061a085c00712ad02be6f080af1bb605b40578ddb078614041b180af1bb60f0c0b7810b024505be0578ddb078605bc0be92870247140416c81230a320e842a442d9878602bc6ed806d12c105be6f383d9080202bc6ed83c30a02181c2f48445076637ac2ab84f10d5205bc1f785bb00da15d42a788290c920b621f7c4870a9105be1e180af1bb6142c28d83ef02de36b21e1cdbd015e0f0c6ed40af9b7a001c1ae80af06f606b42f68ddc87df0ebc6f3840d1bbd0e1e35e83e6815f376c1c3838906f637946f48ddd0a3232bc0578d970dae0a121e1c3c31bd237841c192031bb90f0e6f4803503a200d402291ed1bc21724003838d070637946ee83a71bc60ebc03a8de70a2e377c2468b0e815f02bc03683c287cb03540be439f800e2baa1a7c593069d0e6e5278a0d055a2b2a1bcc0db24bd05860b0921f003e188a1acc0db02b60c6a1a7c06d0bbd0cb6233917686370f4426c431396ca0bdc51b41098212474a187c89113c10c368ee83d1175a278c12c8bd685a725e44fc89d512ca16a44f741bb837649c2150c4410bf60ffa147c06d10450a2e20b8dc108363d9a13bd11d069e01240198682843713d416e86a90cf5005e00b87ea83cb408c814901f1d52037e01482dd0ec61cec3ad87e305a6086c251911680db47b42a1806d223a07240e3839f03ca07d42a3853d035a0d2c38c86c706b2178400185a704ee28b406f4277a3da447400c91bd17020ed40a0866683cb47b41f7413d91c20a8206fcdbd1cee3cec666831b1e9a004c41040bb83ea1902056c7190af9004e8f683ef23de01b400982130a7a02b42178c2d251247b400c84ff17360ed42b5813d23fa16ac33181e5061d004e8f780ad23da006405d80df0e1a186400940df89fe19bc8f691ef223a037c108862509c2477451640df8176082c8f6911d03ea47bc036853d035a02b4217840104224a2433784ff0636290c03b8591106e037a0a5cb310091037e3f58b9b23da006406f80270c4a2a5c18c84cf0072052c8ba40df8aba0c6205dd1ed00ab4474692912300a902b633780ad12060f0a056c0ad00da1b1c66b839b0a7a47b400c866f09fe1dac2f285f710b2050c23440ad8a8e189a040c98303be242200bc6c3002e1afc3a64017837204d400b830d19ce0c140bc88ef0769005e0dc81350bf209ec6738313041607d400e80bb04ee44042b686bf0d7205e41da832d07ca005c056828b051e191411580df047600b42a5808105560c6a06fc1cb09fe0d4200bc1350bf209ec673820b06260ed405d801d02f209dc1f280df002e1bd42b18c09078223042d981a511f213fc1bc824b04010f9635f86b9202a237440b4397a3da0064456437d842a195c45943798596240c5c241eb8d6e1af40f587f4864f36546e78209032500160028326868700142884243800a1dba09bc005026d051e00285bc827f001493b40e5800a04fa05ec0050dc902d6002881e815b1afc35c83e680cf001c1cb40558cda0122026c0eb1cf900b644b88531935004632b8007048500261d983790b261c4c5ca80f1028d001602a8005001203949438876801302b43ea886f109a001405a851900aa0f0c0d684ff0cde152443d800706b20a1438684010816108a002c343001202b402a8005016a1f543fe8673085e115c2444005800a1f6c056805500721f54426804d0252070c008887b10d217c494f802c8013216c05687d510ea0d0c00280550fb6213401c800900221b3c3ad87e30be21ff421784571002096c05c80bd0e4e0122004c03500aa10f402484a90012019c01d434380aa03949448876843f114445140e58faa02b607280ad071621d2072c24d24060394056841f000a329c6218101800e087a056c87701ca21bc25783b3075e02b4418881b097a1e1c20c40e5802212ec1f28876816b00143ed40838106006405a92b1004d020e05a91ad095204840928623010603940a84005800a0d0c43b837d0fa900161a1805510ee001427f8100800b0d0c43b8005049a04061bf8874800b015400287fd085e0d0c43b801906fe21d433783dd234a19d400886a3106204044374343800a02b602a850706c610cc3fe4005815a1f54002928900a900160028876815b02b4201886e815b02b43f387cd0fca1f0400284af06860ecc418886f075e12f440d434387ea31b41c283431a1102b600280551722004488a8876800b0df43ea80050826100425580ad0fca1f0437d44ab89e600421eec24d2379001600287b30e421f8c1fa837f1722190a002c4ab095a1a9c1ef83dd000a13041af46438c861bee1bf83f500aa21d4616824d180610f48de46a78fca1f041fa837f0c860dfc3f287c107ea01544348c2d10e9190e63a83431ae117c62098b908a4f140c35e85870f26139a1dfc6a70dd20efa279d0e710b912ee1c5837d10ea04e43ed421d9122087225cc401251d)) (q (ReplayFast.packedGroup 6 0x167c366804b02d601340068eac809b00c40c9802916f6167c366803b09a2192493e87b1048e012c261816b24a240d2025cf5f009a3d6201ec59f24fa00f201dc59f24fa480c01d803da02e40cc1c19026807700c40c98b7b24fa00ec1028363099a132c2cf833f0c9200f402690311f7a3ab436784c300950136354842716f9012e018819324fa2dec2cf803b0c9200f43068f58807b40dc7e090351d661b3c2618f5e807700c45bd819306c61334274859f24fa02741d788fb223a13ac025807901d22db401d90371d6600f40ff8f2522de07c201dd27d16f6167c1b184e90062064c1d788fb013a13ac02592bb0076001c02683d50a9901367ad92b50a6e3a3c7dc821b1f79012e04e81f500ee00f401d804d009620b43b288051d5e4ad4747404d8b7614c41ea896320622bec1e2404ba24a226c80c403da06e40d4759901d0b8600a4096403ba0664ad47df403181aa01cc8de401380262432015c4ff0785005601a8001800201347c38b7b0055000673e81ad00023e0c277803b1b8a00a40268f87005610cc7be80ab1f02100400a8f7f22220cf43ad87e3075e3de4246847507bd00060268f870056141c01d8dc5002a3dfc0258f4101da019c0d6806d000649f412681c71a2e100473e80191dda3df400080ab0bf2444446084f5006200f2033c9610055012e435802b8076371400a8f7f009600ac076803503923d02015ce7d009a3e1c02584ff007637147b1802b002a0b547bf80bb1e82019c39c80c70f1202a47be8f31227a089c56b834708be0a5c061c1c7027102ee108804a80cf1d8444a81ad0272110a026c7b1009a00ec1578dc4809b00547bf804d10d63e0c32680350076371473e809d09f200547bf8421035a0af416e8761032220bc7be928313d9013673e84f90076371401480151efe10843038f410b02194407689610a020a8c388806d038e0d44134403b81860ecc02687b1017639f47c184ef002a3dfc06f8f870c9a0584798928310861d94325823700ce073c01a8f5300b600ec40a4161802a3dfc0268f8321ce0e147b880390e3e0f5c0b0920281bf4454061c04d0097005402540bb809a005402580151efe12e47be84070329013600a8f7f01763df40618401080a0132061c211002a2fec0df84ff01be3d8c73e80c301d506fe73e80df1ec602ec7be80151efe3e1c2f482111e8219442c640df81be065688a8f8681bf00543038501049a127205dc67f002a093405d40c3835a247422140bba406089a026d27d1ec500c61d68f84802b1ec401885ff00623d8c02680151b8a10042148f870ce6122402680151b8a08440188f6308263df422b82008063005494487af009a1ec400a8dc51cfa4a247c382dd0ebe209c3ad87670e4208447c184ef005217bc776850f018610dc21683a7099a14147b88f850062113c0c6827f042a02ec16186490912112c1b4853108b244940ec40c38f62005494480de809b005402692890186258493e81ad080210b406fc0df1f01030e02692891f0e39f427c80151b8a3d047c186cf0c9e1d84417825d1efa10dc2828f850c1a3e02026c0151b8a3d8c0ca80c2802b013412680151f0e080c7b181bf082210c47be41bf9cfa00d41018f63035a03aa00ac12925120052026c0492562100421d8f63006a06b402640c386ba0056061803510e2074401b82010092149422e80150075030e0df80c31b890b0e19e8761105e4a0c12e8268855f3d8c21485fe84d327b47be4195832a00d47b18f7d082606b42ff4195832a004c217892c832b1ec473e8f630a563e1a061c0c31cfa3d8c7c1838b1efe17642098f7d252a0802061c2010a4a21c2000cf310502061414d80a9035a072c73e802905863e1c000927d251210cc7bf8f7d0d0a1cdc3c44001850202a40618f63112a1d6c3b187670f0a1cec227868504d23dc47be84c5195e06547bf82d501da000214ec6b7070d0a4e27e83c284c3029c5a182af071a3f2a118c0d50461095606a824d063e47b424d819303b62822118c6d319fe02ba0f0c2ef032505f644f80a30fc105b63138f6502f9059e4c3847f04a904e6147891c814f18447f580a71ffa0e0c9018fd4814f093400c81391f9249f44b0800300da0ebc01e82c105ae16bc05385ac82733fac1bd81391fa903fe60c90f8807b00f416b40e59e72045c7a340e38aaa2ccc12c8a08816f1214931404789aa13341e14025a2e62d94191890516fe065c51b815d01b600945448047137602dc57591fd01fe2af45b881cd03be01fc5ab89a101f605b407286d1067102de51b890516fe45cc5b28007016e077404e40b7808e26ec51b890516fe18f457685b701322dc2023c025151224145bf917316ca065c4748abd03c20ef437a80f115d62dc4071829305f6011c14e83671ea100960b38a37120a2dfc8b98b6500ee2bac484802501b611d444982fd04c100968b98077121226ec4828b7f146e036c5b2815d032e236409a809d0c7a21f401280b708ea0c6c5b887150b6e08c480a82e10d3e1c92130c135171103fe4dd83bd16e201fc8b98b6502be2af40ef8b57120a2dfc0e68197083204d45c482f311b2098404e80ff10fa00945c19101016e1e7220cc9bb077a2dc403f917316ca057c55e81df16ae24145bf81cd032e2a244d080fb04c32d941918a3711b2036c04e80e510fa1e7c13041e19022) (ReplayFast.packedGroup 6 0xaf452d848900a608441a98c1900760c0457a416b82662244029820119ba0a4c1648449090205ac57d8371002105ae8c2816a84031e9c09a834c83ff0bbc34a849a82db1a8c0b641f98d221a3c2e6820483d303542aa80ae838312141d04095931e07c4237403b807602520d7c41705163da20ccc00711c1042e036810b005219a433784b2821701b422685990d86007c0d740ffa3de2aea07bc0fd01fd031e03c804b15520802008c03500f20024100801100960d3c4c1924512c501e60e082008023012c35880c700f200240fa83810022080426f8673119201dc66680f6818f012c09940118022080203cc0c716890026004804b223a01e4085820101e200d45d481e91551042e004804b223a01e4100801101e2461402a88ed22fa2aa2004c04b0402002400886b0818f201c06340f78096447403c80f70096447403c810b0bbe27dc5448b890382260c4aa8b6505fe46140248207041606620e0c1c10695042e00386a30b32177c4fb82c70af620943b3810b0ee207060bf8010821740e4025898312aa08540d6818d009200dc78040f7806a0d3c01a8053009609c2063cb451c020e0c705404b840200d48f680a500ea019c0259255087d012e1008075000e00444b8834b19fd0046008804b00ea019a025c0c701e217bc00891850fa6082c02580530de21bac36580c701e200442f791850fa6077c10591650732081a063d11d230a23b4008404b8466004601a824b015a237c628801100a610fa008c0070702137c03a8aeb13ee314408587b1053611ac14284010022483c8df80c7009607041d486ff01ed07060638609009500461c08489006a092c05686e90e1e1c7425881c1014601ac03a80110ced07060e0890083ef1ae420641e78b8a0e7a0a8c0071602100c19a81e6821f054433e810e83e7007c41e41f18a320a4a0f3c5a30b09063e0c784bc83cb0ef451641db890230620dfc7230db206fa0ecc9830029002600485de83af03542aa81931362262c17d896e839f167c19b41c3a26a0c520c5c4c90051037e21580de810f062c043410b8316042a0dfc47106f1048e23a8358817302e4091400d801a00d20ddc70907fd065600381ba803b00740f9419182ba0b3a0c5c0671275008e01183ea82ff3144268417b89020efa0bcca4103ed05ae45f8448826f127c09b41478b82051a0b0c3d50b710536033872e827316542bf4133829a0122045c5dd088e022a096c12d1c92382c2058e3c825b39bc2128b5a8247117c2918ab2823f173c471410987aa005207fcc5505fe16c42a940e1814e107c05740df9122035202cc71500b103760a78224818f001c49140c19332286c58a86f3162d02ee5b18b69091e2a12027c06d009d02368df80d480c70e941e64027811a009c03183c8816314fc33540a989360c7c000406380c6054204ac6d307c9012e0038b1311aa2c040258d0e810f001c5508a1680cf483c025cc5101e2474c02d861f006a227c10a80f10212021c4ef818500ce02a405d800711d20a942f7824d23da02540d6816901621f8433e8d7715fe2c5458981e702ba0b94025847f0efe0bcc30486ab01ba062a05dc007142102a601a80f102121e3c05440b18162227a054d25b00e60952033c00701e200d44748ade80af23444508150809b217c015404ba49a1e44423847f10ca0a1c57f403b90562b9a014c98f236500360bc80568003000494486110052000494483b3001a03fc0fe400d876600ec00181db0bbe003400084332512007c4ca8b07142e480c88e8099023e2c32014c04b001a00042839289003e17bc1f191dd11220d4c11c4001809a0004014807723b10136000827700530004297800c800300a4000861080530004025829b0076000c1d9800d0802007c8b285df03b600a460c804d128a0c3c0e184b3223a480c2bb81f90dd2197403389590b4a2692026c03b0006000405440298326076c7549029204a22c400a8029000e048c2628f968003012c14d803b00060ecc00687b10bde00d40268049240600cc2168193080207948b284810d9a10b42358f350bbe0004187817f00ee0ebc2bb82d307de0c3403388990f5a1d3c05d83d114ad02ee17b85a502662a7492b8be280cf2ed4525873f1755013601d8035001a000c1d991ed0902121c12d81db0002001c03a8b13161a285c2d2916515fd012e01d80030d620ecc006804b25121b34216803b0006007c8f6855b075e01d4039851702f6076c5758b6515122e0c5c4800703ad012e01d80030c221ac201dc00d003e00ec025806706c20132054c2e31ead01361d788c10ae2013422283f107d2023445b404d875e15c437a84350c0a0134059851d1199019e025803b001a007c2168361075e18142b880350092015e052806b02f9012e1d785710ead00ee1d9800d003e4a2488a8d170a0e0ebc2b8803b05824a4c02686f50095013633c806b0295012e00f80570fbe19e43c180e1243a2a5a01ec007002900ee23783c70bee17e40604031813a28dc5b285a516fd003601881930b3e2dec00680071eba23ec025400d801a00c42cf927d23da064c0ed80751612285c062807314e5003693e8b7b001a480c02780310b3e076c2ef8001075e001c36691850326007c3cc803b00ee2822000cf5b04d6000201dcb15132a2c4c16c865b16110036901803b007a00c45bd84d10326)))) (q (q (q (ReplayFast.packedGroup 6 0x26ca05cc00d137502a6006896e814b00344e540a3801a27ea050c00d13f1024600689f2811700344ec4089801a26e200cc00d003101d68fd821280e703f424887ff023501be1dc846480d71c542308c91028a078c16f85451ddd015e2d785b3047d012e01c8049801a0122022c751076900fe19792c91da9003603a800d007e012c02281290122134a025c5d70019011600680730bae483c628831f012200d40d6920f18a2126c1bb400da41e00340398c510151003605180a500e614cc006803f00120ed405180a5006a01141268447089219f447784db252a0042006c00d007e028c039804b014a00240488015049a47b40698a2316f208f403785310c05012e05180a5007e002401a804502ee1bbc02d889f0cfa06d4045403f8346024400a803f049a015c025825b19421484300920f05d60934025803902d20244051807301a60d2c13980b90279015e0448169007e0934025806b006a04bc0e8834b02fa015c360821f0a2628b202bc08923ee015c591406b807e09340488272807f0d2c126803503a221c41d9811923da05340358aeb01421c5c663819f007d01ae1d9824d01223e7c01a81d1002a028c05283cf001a01ac1d78f330616227c7cc8f7b1b9a19f47c5840f031d05361a5824d10e2024400a80a307660e0c0a685c31eee003403583af1f86249410f414da3da32dc08c403f8146029401a805b007e31e208cc091049a47b41d980a31e9600547a488710b862bac1c181191e7a016c1d789251f8500060a88001029905460488f5a829f06b427d414da4060042027cab9082210a4716401fa3da013c00f410182020052036c15905e20cea00fc0650bbd006e361801f0d6e1af40858699003607aa032c065006a01b41d9801080cb00d403680650012118a032c065006902ce1ad83a0815b167c21c80ad0216061a056c59f087202b40048271128902b6282836308721842048c07518a20802047cb3f07f621f2043c3190122064a033ca5b014d01863568cd680bf017c01c80670091017e01a805f069e021c030806703b1021e4438fc503920042030c035035a3adc10a903900ce005400380870d6201840e38f0123920632043c2110021018627a84f900c1019e03a805f802a001c0a78a73011e079c82780091f8a413402f80ad15d6021c0338207053214c40a840878266021a056c015006a03c4056405f810e023c00a805f002200dc0ba80f10a4a2a2c65087df0166069c0338048810f0054003814f14e6023c0f3904f0012017c0788e03040e08645ca8087018a24dc82580111516120c0a689928433001c827800919fe3f12103c08f03ce413c0cac0090695053e4338015029e058e1008908829f04d404781e7209e002401a8163175216d42c5809c811f00d40e3805e80c34144085904e80bf005401a80f1040e0864115822f028a053c047805f039247f410a824d00323adc78081ad002a3f1466b9039031a1db43b3878b0eb60654701806111e23e9448f90488433005401a820700da093448a4207806a079c82782058012072a0f3c56f002a41342ef81e6821f12cc25a86e90fe100fe468803e8173136c26b80b9021d080e5458010840347b4033843e80c302cc30780610fa507de26e85f50bf2325a014c7eb152e00a20f9c4b3096a1ba466041c591ba14e20c5c625012217d4173410d8c2a0df429c404d8ce2013427f83c310be240c0e2800900261c3c8a8921b096e0b140a1925d03723522026c671031619c427f806d05960d040fb804c8053145451640138026042c0369287076a0174337804700520eac0f984c9046900a6009806d049a0064337898f021a13fc198870f005107ce337801300da00a20ebc23b002906d64a683b4833309343b8828f130505ae0bf834a811b035450480ae80cb01b459b40098012164c0324079833647f2032c3b3006a00240368b37118602b2029c845132d00ee0da8acc80130ecc004874d0dd605a425a920f00a633741ab83b122d232840254009801200d4281803b00a616648ee8781074212d425987eb058a050c3748c40807700ec0dc8587226a002401a850300320d4c9308673028601943bc84890dee160a032c59b006a042c00c86190a4e004201dc06500130ecc0298009226a02348a8835702d600d415f84890e3a46fc03c80d50076115c0cc408d801205ac38e808d02d600d40048a3300a644d48a8835705720afc37e803b000e075c40c801483af28242aa8a810e8602720d9c2ed03fe1b22004c16b036604d4029803503920354004801906a611ac1629185122612fc0eb85dd132608620ebc70f07ee0eec1fc883315f6094a0d9c009058a0e8400482c500a63374242835702734a4c008400980a606cc101813919ba0d5c6508008827304e410181b308d608040738035057a05ac029829b0ade1c3c09a859503e6138c36480d503ae067c92e869503fe064c13182f514122ccc2ee832908da09243528bc48273080c1008647006a0af402980190d3a081438786bb027220cc1294205806a0af402982030402039c18f8165062e2f5466e84550d3a0022101c201036600640298035057a080c00884570c8e052a101c4fd06ae07c44c7870f066106ce10080e70c8e00d415e816b00a630d488981f103662bec2bc8c4083670d4c66e81b2840300d415e816b00a61224350816b006a) (ReplayFast.packedGroup 6 0x74017800100ca00240098037003216dc0ca800d0066010c2cf8010806700040098204804b0194000835700550076004834b004a000400e80130766004424384850dc24a4a012c01d0002217c313848100490076017801d085600cc015c3b30055011e65b83d5039100ce03284fd07620252012c3b3052604e200ec065009a00bc00080090ade09a40238033090e035401f803b015e021c14f82a9003a0f545c48a8914ce2aec57d84a505fe00945c181d103a5007600084850e2a121c017800902b204f43e7863d00b22bec00e81e3049a0fe4793403f96f20f540be403380ca011c0268001001200fc3e88481011a0f54019404d82d20f545b2403f808e00fc10f83d51399011e51b83d5029900fe04e81910fa21ea4424803107aa13940a8403d807a02841e88bd6807b0f541e7811880771b8c1ea8200805f00bc0328276806707240f4402f8266002c1d980350012118c008402b8096004200dcb790fba05f2000c19500ca00cc0b1802f001200040158373010a18e41a384fd0c6e0d242ce8033032a006c1259263076630e424d8928805700cc0ca802f09fa000400d806505264b5c023869d0186000c66e802b026a1c3c27181ed111e050c0b181b30ed2060c1508102806700bc01981f10006089c01784fd0066019406192d7032a0744107822a8067000400480850c6e18e40f5402f80020654004868100ca027436a81e70066072a000c195005e04d400091990091000601786c3007602b435b86bd026a140c03280090b0e033c130801b0012096c04e8065007a462c17781e10002194c41f8eab201a053c815403d8292049a01dc599005f019401d85030c4a263c2fa802f0036002460c84b5145a0504029818b1f760ecc132403b80ca00ec08589ab030e1b8201dc00914ba00de38a85f3043900be00d8009021d006e00d823b04f217f426b8b8b00ca00241a58085052600cc0e58855005d00ce01b8048805f029c0b3858080370d4c004801b0dba21fc60c802f006602fc1d980cd089100ce38f8444805f12cc8a8800900361b7401785e307c20b6c889874104de0ff2017c00907f6073c017401b801213f4019863d0e2a02142af85f9003618aa019c2930012146c0f9402f9102019a015c0651266241a00bcd3103ae3732007c5c30029002e01a800b009a004c00f800300be06b40e3810b13fa003c00b864900563a546cf8ed71dba396c74580ed083e0a0442582b50f2a1ed2015c1ad003e000c02f80eb080200ac005800f009a005400b853f0cbe071c27f80b1005e03c40868198805f06b402f80eb0802007c0098015002e13fc05880f1005e45440e8402f80ee00bc8a88318805f077c038402b803e000c02f800b035a004c0268015002e14fc32f810b09fe1d4c0b181d104260184086807700d214ea00bc4ff002600ac4c78519035222bc075400f8016071c0d68015003e000c00784ff002e0054003804d0026017c0158519035214ec0758895080203843b082eb066a1e84351830300ae0b3413e8408801f071c27f804d06a217e427f81e30aca097c29f804d0026099c0e8823d171609c4479400b8422000c02f802f001e208c0d681c7002a00cc07588950802013c3ad8761195e1d9c3cb803b007a00fc005818c807f41fc2148e12807b2cfc047848880170854027801f227a0744199800b05020ac41598b4d048a056201dcf03085236c2005c00b0852374a019c00f1046071c0d6802f0006017c4fe8edf1b3e396c27b911b0bd61ecc3de87b91d161d9c39e882f00663b04227827f227a3b5401f82a704b900ce001805f22361ecc3f18caf068e1dd476a400f8006017c01d81010006017c0178edf001e3b5a017c003007a203a007c41d09ee19441ae846b13fa00bc1af87bd0e5a1d94019806301da003a031c1011b3d003e27b89fd06be1ecc3df835d02e6003c08085e7098e06a466b83b7073a3b3c1d281e3006900ce235801f0aa20dac0d680150302367c0d480ed19ae0adc8fe8333036900be27b802e80072584001850110d649f402587e902de00cc29f80630c6e185c1fa40638252069c03141d790f2005202bce2f084a42ca00cc01900ad003600681d684ef00344b1410d80320432014c0190051071600c81c484e700341a64095803202520f4c00d03d107e600c81f88267003409940b1803202c2013c019004d030600680c084e3006419640e3801a038a0b3c00d02cd05be006816e84d7003413b4055801a0152040c00d0101052e006814a820700340814269801a15da067c019019d01a6006806884c70064141425b80320fb212ac00d0d61094e00c880a849b0064233424b80320ba20bcc01902f1092600c84a6848f0064489423f801a20ca11ec00d122908ee0069184847300644754237801a1dea119c00d19cd060e00c8182844b00341e241a58032069210fc00d10d9086e00690f8843300341824207801a176a0fdc01903f50806006855483d7006447a41e7801a25520f1c0190b99076600c88dc83a300344c141c9801a11e20dac00d144d069e00c88c08347006445c40d78032035a0cfc0190a71063e00c88a482fb00344da4177801a26ba0bac00d137d05a600689b082b300344d64151801a26da0a6c00d12b504f60068980825f00344c541298032139a08dc00d1335046600689e281fb00344b440d3801a)) (q (ReplayFast.packedGroup 6 0x29aa02bc01f1779014600f8bea809f007c5c1403d803e00f2026c25902e9011605580508083007c7a480e503dd00e600f80e2800700e47438003006a06b40208401087603ac7b64041807201041ee8f9e808300e4001804b1eee03441bf8f6c8007000c0258f7680073e540208f6d00060e147cf4041807201047d18045080a4a447c64045803e01347a580411f463a1c02284ff009e06c40b88ef0809f03ac743404180823d2c026c211008b0e2c7cf404180823bc420e80c91d0d01061c58035038e3e7a01ccdcf006a00e47ca80411f3e012c3dd4041835a000c74380411ed900e60228003007101167cf801500960e0c7bb4041883e03aa01cc0410f7a1d946e78f6d1d0e00e40098fa30f620b72020cf6d1b9e446c7d1801300733e7c1c480148067245c889402782ba1a2438182ff018a0472011c2390072009a006c041004600340b4801f16ca00cc1e98b3301aa38c2020c04100462d7c0068a8500660edc0178169003e2d941e984a1094a10945b18b690dda08d402284c9013a14c406a8e328083008c5af800d150a00cc00f8b6502d20f4c02084a516d206e402f4041809a2da4027802324fa0102027c033003e2d940b483d300bd0136011800d03722ccc06a8e088083008c5af800d150a00cc1db802f003e2d940b483d3094a1432011c033076e00bc00f8b650b4205a403f804116d228c4022809d0c661d0c12282bb16c22d2458e816309021184323828d034618fc011827a808305a40068a85006601042518b6302f62d8404c8a30808305a400f8b6500660f4c03f8041009a2d8463487d70f8a28c409185c506210136019801f16ca05a40068a8502ae1c0412b8ab707a601fc2d0825115c61204027809d1462007c5b2853102d211fc3a18245009a4342027c169001a2a140ab801f16ca00cc1e983b7192201ac0a181d1033a0d943e540418066007c5b28169001a2a140ab870104ae2adc1e9807f0b42094457183b7005e010424090d3009e02740358a3103a232141a2404f88fe28c2020c033076e00bc00f8b6502d2246c2e8908f16460742006c00d16be31245188033003e2d942d0816900fe027415d807702c500360b4801f16ca00cc51880410c26027400680b716c1010655b800d16c21004518801f16ca05a409a8b6900822d8c24f80b7013a189c7b28531048a1d0c86c804d963a2d241088904808300345b080b7020e00345b08a31003e2d9401985a102d201fc04e82450e860aec58e8b4902c60754469823b246d00360b48a310066007c0208ab7001a058c0914041803e2d9409a8b690e0205a4518815b04ae00ca006c13516d200345b1844b080204445a9868b064a007c5b28701146211c406d80330b4201041ec804d016a114a026c401146200cc0b4862f0c6a02745a482bd011e065c1c78b1c8083007c5b2813516d21c040838a31006616840b4849721d20e5434b869b0e361f6405e862f0c6a02745a481e3008207440914041857a331a006c00d013a00cc1db848b07b6112c200813502ca1c545b48041093e0d9c841823b07f10036518801f16ca00cc2d0800d00ad00ce00f804d16ba01640b480450016007c5b28a3100c614a429a8ab70e2a22445af847b237e2ccc0328b1d03a201f4019804f01b218ec15e8b4880cb2da400f8b651666035404389bd15c60c7c24d8573204d018e0b48a31003e2d940228b690e02018c3e3883524d62c74922889106ca2d7c23d839280c705a402287f910061c5457d91bf11222d8c05d8a8516be0f640df874516c1016602c8b5c80c314c4382847f00c220ec42785d280c31cd43a48345027603d202cc01f16ca02740b48a31048a1d0c58e8b49077a00d202bc13516d1014e38a801b062901160228352809f2d8459980db0065011600f8045026a006c24381b9002a24c44724045803e001c0228cfb073d01160e88037008a00d400d804f097e2c8c0dc801b0a1205e40cd8248809f006c01a853f0a8a0922022c20d11f200ba01bc037003600243664037806a006c38581f90d91006e00d803706b61a4c330829d2512011400d8135006e0d6c34886950c3619840cf8569053a09cc109803500f24aa201bc6f100364a24009804f0021006e30a861b0e16000402986f50de2069c1be83970036297401b851f0769006e02986150c360e5c1be801b0c3a04d406a817f082a07440d740538c3618741b1801f026a1874029825501aa006c249823b049e14b4096800106da28242e281ae80a718740588034809f1c2c3c98ca114a2013a00dc61d02d604d45438b5f00360bec1788ae718b22d5200dc01f00a618740b5801b03b202ca029c61d02d604d434a817d16be007c5bc82370e12014c3d6873307aa026a029ca8700da2d52027c61b0389010e200816c806f000c195403382b603ba014c15b012d00962988772803b001c193401980120c22006c6ff026d002e0ca87b1001600940fa801d00020024006850300260c74313840109020dd41018028801b0034005801d005e019400c801503ca074200cc01d00ca00cc012801d005e000400480930b6e47f44de90f5248a08b433283ad08fa083424087c9020a3eea006c7b1001600740178001001200348fe92451516120415586270d663fca006c065003a0032005c019004a007400487150b12165c06f800b03f500ce0e880148033) (ReplayFast.packedGroup 6 0x5dc34580fb0a6211fc7ec8005048601ec423401d813a003c3e181590c624594034800902ea1c042d18007029a04bc1838177027e0a4200dc87302a10066785800e802f003c0098289015205540a64013800e04ba007c069002200240ba800d002604bc04b857305fa047c0ae800e8027004c006800901520274034801102ea05340e4889d002e0b1405780a9010a023c0cb800902ea00341f9817d0b5205442408033186a020417c4017801205d41f9817d08fe16a4053848102a1004e006809d029a0724009808f010a005c23f801902b205340ae8069017a0bb43f74019829a01a41de819701a602ec240802502a1005e0a6815d013a01a4008800902ea05f43138f651fe600640bb868b05e61952009c1c9029a003404e8069002202bc36d401187aa004404e80b9029a002438a816b02ea46fc006889115f602a4112817d0112009c2e380f68023192438283d5001205d400881510c5e02e4298847315f6022434491dd029a003402381dd064616fc1a1401187aa00240ba86490016004c0be8017017205342988afb0112127c00d86fd004600340e485c702ba004200dc03b01aa010a00bc3d5001205d4009817d18324544054800d07e60532009c00902ea19248ee848102f600340e48c19011212cc25a80a90dd2050c0374011813a00240ba846b0902220c7b2817c801f057c0a640098e1e06e4930814500120ed402e800f11ae24e402583ca801f0d4c00b8481037200241da805d001e49840a0870f085e1ae487d80110f26218c1d281a4802306e41a980130021005e0dc8009076a003c930814502820d4c38780170382291400d80130d72004422b845b21f600fc1f3401b876a017452088d7022a24e41e587ed0295005e09a80d5037200241a9870f0036005c36283f70bb9006e004800f0036082c930814506a644d400b88d7045a023400f8014803700241a98135007a005e00d84888013003c1a981b9226a1c3c09a802f0b321aec57d802901aa002412384850132001c0168ae6801316640048044801f49840a28353037200dc0078481002e00bc2cc802b005e00d43328205151602d200bc00f24c205140dc870f076a08d436585610d9a017448c83cb0d2206941b78048801f00dc1a991350e1e04d406a801d0326003c2b086cd2436163c00b807e801f00dc2ca859903660bbc0ff800f03ee18a200ec135003a31dc00386d2803b00dc930814106a61c3c8f1801d0d2a486c62c9181001e1d6200ec70f037200dc1a98135226a00e45998201015649840a1801d0b2a0ed411a86cb243a0e5402e89190d0e010463883210466013414b818500a21be4136803480a31c2413485a304461df43bb87a30f4a088412081b70fa2045c4098a34809b34841de8074808301046908c41180101062358295145a058404e401d806e240c00980390c52098c0c785f90d9600242cc800f13ba0a5410c81ab003a08140204045800e08c2015c4fd0135008e3138f6521b5007600384ec801f140c01785b704a5001e007800b03ea01340fe80510046001c21c801c800f001c02681fd03ea007660c821a800f01340118053003a0144003842f008a00d40d68376804701445bd80070006008c2b980b700a201340fa802b04d608ec02a813114c100ae026802a808b0134003800304120112011c04d03fa07d4011821a80ab013400e80070006249c10488e6808b39e473d8e83008a39fa028c1f5009a07f410d804d000e0142029c04d03fa016c01581210196049406b40518ab2008a026c1f500a900ae0fa821b03f9003e015813503ea003c235804d22a2014c23f809c801f003c026c067029a001c084400f805604d4007804d090e120404e800703ea44d401e8269001a181c3e88275110614c4032400f837200ac0078135000e24c400d809d0c0e000c00a885923ba054c00687d10e0e220c2e180ab01e5003e0038003026a07d405b8a87226a00f40aa800d0c0e006c3e8809d001e220a026c02b026a07d410d88c4807b1c3c0e1402b807a006c226802a807b001c1d98135002a24c400f8029800200bc2439261028a165404d802a804704d4026842b0046028c08480508047016421586fd009a04d40118057011609143a183d5167a2e74030829b073624141de81bd02462ee2011c029007a04d421580ad009a01640ae82ad04421ea4424816500c607741c891bf0122029411d86eb01ce008a031c029103a0162014c135085602b4026805902ba0ab411087ad00c611fc014403d826a10ac0568059009a00f405f856700c502fe01e815d055a0884057c47f0d4900b60168afd14450166026813500b2042407e404d826a001c026834b051200d415f82b9015d02f60b2921f0e56085a026c00d026a013402f40bb845246dc37486eb034208ac11780dd0c1e082c074403f87820b445f6401f803e00fa023c01f008d00ee00f803a8173007c13b40b7803e2de205ac01f018d02ce00f839e8163007c5754031803e00c2057c01f018102b600f81ba8157007c5044081803e0202050c01f0625026e00f878c8133007c11f4097803e058a04ac01f11b1024e00f8a66811f007c0f3408d803e232a042c01f03a101fe00f8b2c80f3007c5444071803e2d32036c01f164101ae00f8b7080d3007c05c4067803e28da032c01f16fd018e00f80a080bf007c5c44059803e))) (q (q (ReplayFast.packedGroup 4 0x4004805f0d1a01aa000c035000610ac0004003801205d40548003000a05f410080d5094a372a001c0010e2a1964000816b010a000c004803901aa07a4043820701022102001c003000b22440004003853600040b5800d029a1c54004817502fa11ec07c91bf015100060a68005013a01a400481750e02001c0009151001a0724191800b000602a410f84a5113a128c0be87a90f4a0224424817b02a211dc3178efb2492051c8174003801600140039151001a00040048175236e003c17e82f30d5e04bc0bb91df010a000a007c007236e1bac3738165001645440e4800d00020274004817503221e943cd8013012e021410986b50c5a07340bb91f1001e17540448151093204ac60d80828027001c8a881c9013a01a400880ae8017001c60c800a801f06443d4884909ca01a2005c09d000a001c8a8800d05da06443d487f7001205d40548319094a128c0be808902f6006a003c005013a00240ba8069000e002c05484a5094605f4044848115f6054406988870049002e1448012800f027403485310012002c2358005002205d40068355012e021400382ed05e6084c0ef8176800f14c4380854103221b7c3d5888d0b95001601a8019002e003c38e809d00d200240ba870122ca1f0c0ac801d02360084003829b029a04bc14483070152) (ReplayFast.packedGroup 3 0x2c00bc1db016d004e004805f05fa01dc058400f917a0622005c00900be127c57d804e8007001404e806708fe00041998095017201ac00192c301660194003807700f1001e0338333012a002402f83f305fe456c05b80a10f5a12040bd80d90f46013c038848f07b2444a002c7150012017c38187b101fe0004033842b00f2001400381130162196419980d5015602dc043847b03be03e44208092800f001421580790012017c000815f017243d41ca83a31122013c05584a300e50016004805f085601e417f80010e06057c199806d010a01f412087ad0e66027c05c889115f6002402f806700f2013c07b80b68007)) (q (ReplayFast.packedGroup 1 0xccc004805f000a02740338003000e019401885a9002601e2003c06708fe0ccc04a800900be001c03c80130016182400b400b8012017c000815f001e) (ReplayFast.packedGroup 0 0x123ba0032000c0010006096400880148007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26769 : (runProg 6 (evenMask 217) (s26769,get4 s26769 0) p26769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h68 h70 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7681,(R u1 Z3 1)⟩,⟨Z1085,(R Z4910 u76 76),Z1085,Z1085⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z7128,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4024,Z7782,(R u15 Z320 15)⟩,⟨Z1343,(R (R Z5102 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u112 Z2269 112),Z6302,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R (R Z7210 u82 82) u88 88),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,Z5371,Z1520,Z1520⟩,⟨(R u113 Z2570 113),Z6551,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),(R Z7355 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4770 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1823 36),(R (R Z5575 u26 26) u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2781,(R Z6698 u110 110),Z2781,Z2781⟩,⟨Z3546,(R (R (R Z7548 u88 88) u104 104) u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7713 u104 104),(R u65 Z30 65)⟩,⟨Z1153,(R Z4955 u76 76),Z1153,Z1153⟩,⟨Z2152,(R Z6155 u110 110),Z2152,Z2152⟩,⟨Z3008,(R Z7145 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),(R Z4116 u76 76),Z7807,(R (R Z379 u4 4) u6 6)⟩,⟨Z1401,Z5193,Z1401,Z1401⟩,⟨Z2355,(R Z6362 u88 88),Z2355,Z2355⟩,⟨Z3175,(R Z7237 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z702 70),Z4536,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1553,(R (R Z5428 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6590,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,Z7441,Z3318,Z3318⟩⟩,⟨⟨Z960,Z4805,Z960,Z960⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z7047 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3602,(R Z7565 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7740,(R u65 Z129 65)⟩,⟨Z1190,(R Z4989 u76 76),Z1190,Z1190⟩,⟨(R Z2183 u110 110),(R Z6198 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3057 127),Z7162,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R (R Z4260 u26 26) u90 90),(R Z7830 u104 104),Z455⟩,⟨(R (R Z1441 u76 76) u90 90),Z5236,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3218,(R (R Z7258 u82 82) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),Z4672,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1645,Z5496,Z1645,Z1645⟩,⟨Z2684,Z6627,Z2684,Z2684⟩,⟨Z3433,(R (R Z7505 u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z988,Z4827,Z988,Z988⟩,⟨Z2015,Z5818,Z2015,Z2015⟩,⟨Z2870,(R Z7085 u88 88),Z2870,Z2870⟩,⟨Z3644,Z7642,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3883,Z7761,(R u65 Z237 65)⟩,⟨Z1235,(R Z5042 u76 76),Z1235,Z1235⟩,⟨(R Z2236 u111 111),(R Z6230 u82 82),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3100,(R Z7186 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z551 79),Z4362,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R (R Z5328 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6490,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3242 63),(R Z7278 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4744 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1755 102),(R (R Z5536 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2733 113),Z6662,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3493,(R Z7522 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z1052,Z4881,Z1052,Z1052⟩,⟨Z2107,Z5850,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7111 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3694,Z7662,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3742,Z7688,(R u1 Z7 1)⟩,⟨Z1094,(R Z4934 u76 76),Z1094,Z1094⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨Z2977,(R Z7133 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R Z7787 u110 110),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5112 u26 26) u90 90),Z1366,Z1366⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6323 u104 104),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3127 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4468,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z5400,Z1530,Z1530⟩,⟨(R Z2593 u82 82),Z6559,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),(R Z7400 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z925,Z4784,Z925,Z925⟩,⟨(R u36 Z1830 36),(R (R Z5585 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u102 Z2789 102),Z6706,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3557,(R (R Z7553 u88 88) u110 110),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R Z7717 u104 104),(R u1 Z43 1)⟩,⟨(R Z1176 u88 88),(R Z4964 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6163,Z2156,Z2156⟩,⟨(R Z3015 u90 90),Z7150,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R Z7814 u110 110),(R u1 Z414 1)⟩,⟨Z1411,Z5205,Z1411,Z1411⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6371 u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3194,(R (R Z7241 u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u70 Z714 70),Z4548,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5435,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6599,Z2647,Z2647⟩,⟨Z3326,(R Z7479 u110 110),Z3326,Z3326⟩⟩,⟨⟨Z967,Z4811,Z967,Z967⟩,⟨(R u102 Z1905 102),Z5727,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),(R Z7052 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z7604,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),Z3860,(R Z7748 u104 104),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1194,(R Z5007 u76 76),Z1194,Z1194⟩,⟨(R Z2188 u110 110),(R (R Z6206 u82 82) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3071,(R Z7167 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),Z4292,Z7835,(R Z484 u26 26)⟩,⟨(R Z1445 u76 76),Z5266,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2524 49),(R Z6423 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3226 u110 110),(R Z7262 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4697,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R (R Z5510 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2694 u100 100),(R (R Z6638 u104 104) u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3439,(R Z7509 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u68 Z1016 68),Z4836,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5825,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2878,(R Z7090 u88 88),Z2878,Z2878⟩,⟨Z3661,Z7647,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3974 u76 76),Z7766,(R u70 Z276 70)⟩,⟨(R Z1259 u26 26),(R Z5054 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2241 u111 111),Z6246,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3108,(R Z7192 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4380 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R (R Z5334 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2541,Z6515,Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R Z7290 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4750 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1791,(R (R Z5541 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6670,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,(R (R Z7527 u88 88) u110 110),Z3500,Z3500⟩⟩,⟨⟨Z1069,Z4887,Z1069,Z1069⟩,⟨Z2112,Z5866,Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z7115,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,(R Z7667 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7695,(R u1 Z15 1)⟩,⟨(R u70 Z1122 70),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2144,Z6131,Z2144,Z2144⟩,⟨(R Z2990 u26 26),Z7137,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7793 u110 110),(R u79 Z344 79)⟩,⟨Z1388,Z5135,Z1388,Z1388⟩,⟨Z2319,Z6338,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z7229 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4488,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1540,Z5411,Z1540,Z1540⟩,⟨(R u49 Z2607 49),Z6567,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3294 127),(R Z7408 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z939,Z4791,Z939,Z939⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5600,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨Z2794,(R Z7037 u82 82),Z2794,Z2794⟩,⟨Z3572,(R (R Z7557 u88 88) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7727 u110 110),(R u1 Z104 1)⟩,⟨Z1181,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1181,Z1181⟩,⟨Z2166,(R Z6170 u82 82),Z2166,Z2166⟩,⟨(R u63 Z3025 63),(R (R Z7154 u104 104) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4160,(R Z7822 u104 104),(R u65 Z437 65)⟩,⟨(R Z1415 u26 26),Z5214,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u112 Z2499 112),(R Z6379 u88 88),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3199,(R Z7246 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z730 15),Z4626,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2664 36),Z6610,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3394,(R (R Z7494 u88 88) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z972,(R (R Z4815 u26 26) u90 90),Z972,Z972⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5735,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2847 127),(R Z7061 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,Z7626,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3866,(R Z7753 u104 104),(R u1 Z206 1)⟩,⟨Z1198,(R Z5029 u76 76),Z1198,Z1198⟩,⟨Z2211,(R Z6214 u82 82),Z2211,Z2211⟩,⟨Z3087,Z7171,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R (R Z4314 u26 26) u90 90),(R Z7843 u110 110),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1464,(R (R Z5313 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6442,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R Z7267 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4728,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5520 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),(R Z6646 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3458,(R Z7513 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z1031,Z4853,Z1031,Z1031⟩,⟨(R u36 Z2037 36),Z5830,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2883,(R Z7094 u88 88),Z2883,Z2883⟩,⟨Z3668,(R Z7653 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3990,Z7774,(R u70 Z287 70)⟩,⟨Z1277,Z5073,Z1277,Z1277⟩,⟨Z2246,Z6270,Z2246,Z2246⟩,⟨Z3112,(R Z7199 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z588,(R (R Z4400 u26 26) u90 90),Z588,Z588⟩,⟨Z1503,Z5341,Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6535,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R Z7318 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4755,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z5563 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2762,Z6679,Z2762,Z2762⟩,⟨Z3521,(R (R Z7532 u88 88) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z1074,Z4892,Z1074,Z1074⟩,⟨Z2119,Z5907,Z2119,Z2119⟩,⟨(R u49 Z2932 49),Z7119,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3715,(R Z7671 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7708 u110 110),(R u65 Z26 65)⟩,⟨Z1135,(R Z4950 u76 76),Z1135,Z1135⟩,⟨Z2148,Z6146,Z2148,Z2148⟩,⟨Z2997,(R Z7141 u110 110),Z2997,Z2997⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),(R Z4092 u76 76),(R Z7798 u104 104),(R (R Z375 u4 4) u6 6)⟩,⟨Z1393,Z5170,Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u111 111),Z6347,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3163 127),(R Z7233 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4512,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1549 u90 90),(R (R Z5418 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2623 113),(R Z6575 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7434,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z949,Z4798,Z949,Z949⟩,⟨(R Z1892 u38 38),Z5605,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2799 102),(R Z7042 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3587,(R (R Z7561 u88 88) u110 110),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3831,(R Z7734 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1186,Z1186⟩,⟨Z2176,(R Z6186 u82 82),Z2176,Z2176⟩,⟨(R u127 Z3049 127),Z7158,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R Z7826 u104 104),(R u65 Z447 65)⟩,⟨Z1425,(R (R Z5228 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z6394 u88 88),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3210,(R Z7252 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z734 15),Z4652,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5461,Z1629,Z1629⟩,⟨Z2669,Z6619,Z2669,Z2669⟩,⟨Z3417,(R Z7501 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z979,(R (R Z4821 u26 26) u90 90),Z979,Z979⟩,⟨Z1978,Z5742,Z1978,Z1978⟩,⟨Z2855,Z7080,Z2855,Z2855⟩,⟨Z3637,Z7635,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3879,Z7757,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1202,(R Z5035 u76 76),Z1202,Z1202⟩,⟨Z2219,(R Z6222 u82 82),Z2219,Z2219⟩,⟨Z3095,(R Z7177 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z518 15),Z4328,(R Z7850 u110 110),(R u15 Z518 15)⟩,⟨Z1478,Z5324,Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6462,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6654,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7518 u88 88) u110 110),Z3467,Z3467⟩⟩,⟨⟨Z1045,Z4858,Z1045,Z1045⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨Z2896,Z7107,Z2896,Z2896⟩,⟨Z3684,Z7657,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3998,(R (R Z7778 u104 104) u110 110),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1285 u90 90),Z5085,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u36 Z2256 36),Z6286,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3117,(R (R Z7204 u82 82) u88 88),Z3117,Z3117⟩⟩,⟨⟨Z618,(R (R Z4414 u26 26) u90 90),Z618,Z618⟩,⟨Z1510,Z5351,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6543 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z7338,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4765,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R (R Z5569 u26 26) u90 90),Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z6687,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3538,(R (R Z7539 u88 88) u104 104),Z3538,Z3538⟩⟩,⟨⟨Z1078,Z4902,Z1078,Z1078⟩,⟨Z2131,Z5943,Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z7123,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3721,Z7677,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7683 u110 110),(R u1 Z4 1)⟩,⟨Z1087,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1087,Z1087⟩,⟨Z2137,Z6107,Z2137,Z2137⟩,⟨(R u113 Z2958 113),(R Z7130 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R Z7783 u110 110),(R u79 Z328 79)⟩,⟨Z1355,(R (R Z5103 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2271,Z6306,Z2271,Z2271⟩,⟨Z3122,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),Z4428,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1522 u26 26),Z5372,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2572 113),(R Z6554 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R Z7382 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z889 u26 26),Z4773,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1824 36),(R (R Z5578 u26 26) u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u102 Z2782 102),(R Z6699 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3547,(R (R Z7549 u88 88) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R (R Z7714 u104 104) u110 110),(R u65 Z31 65)⟩,⟨Z1154,(R Z4959 u76 76),Z1154,Z1154⟩,⟨Z2153,Z6158,Z2153,Z2153⟩,⟨Z3012,Z7146,Z3012,Z3012⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),(R Z4120 u76 76),(R Z7808 u110 110),(R u70 (R u68 Z380 68) 70)⟩,⟨Z1402,(R (R Z5194 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2358,(R Z6363 u88 88),Z2358,Z2358⟩,⟨Z3177,(R Z7238 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z705 70),Z4542,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5429 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,Z7442,Z3320,Z3320⟩⟩,⟨⟨Z964,Z4806,Z964,Z964⟩,⟨(R u102 Z1899 102),Z5693,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R Z7048 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z7566 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,Z7743,(R u65 Z130 65)⟩,⟨Z1191,(R Z5004 u76 76),Z1191,Z1191⟩,⟨(R Z2184 u110 110),(R Z6199 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3061 127),(R Z7163 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4270,(R Z7831 u104 104),Z459⟩,⟨(R Z1442 u90 90),Z5245,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2514 49),Z6411,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,(R Z7259 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1653 u88 88),Z5506,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2686,(R Z6630 u104 104),Z2686,Z2686⟩,⟨Z3434,(R Z7506 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u68 Z1004 68),Z4831,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2016,Z5820,Z2016,Z2016⟩,⟨Z2871,(R Z7086 u88 88),Z2871,Z2871⟩,⟨Z3652,Z7643,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,Z7762,(R u65 Z238 65)⟩,⟨Z1247,(R Z5044 u76 76),Z1247,Z1247⟩,⟨(R Z2237 u111 111),(R Z6231 u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3101,(R (R Z7188 u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R (R Z5329 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6491,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),(R (R Z7283 u82 82) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4745 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5537 u26 26) u90 90),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3495,(R (R Z7524 u88 88) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z1053,Z4882,Z1053,Z1053⟩,⟨Z2108,Z5854,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),Z7112,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3697,(R Z7663 u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R Z7690 u104 104),(R u1 Z8 1)⟩,⟨(R u70 Z1110 70),(R Z4935 u76 76),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2141,Z6122,Z2141,Z2141⟩,⟨Z2986,Z7134,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),Z4048,Z7788,(R u79 Z340 79)⟩,⟨Z1371,(R (R Z5113 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,Z5403,Z1534,Z1534⟩,⟨Z2594,Z6562,Z2594,Z2594⟩,⟨(R u127 Z3291 127),(R Z7401 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z926,(R (R Z4785 u26 26) u90 90),Z926,Z926⟩,⟨(R u36 Z1832 36),(R (R Z5586 u26 26) u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2791 102),Z6707,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3559,(R Z7554 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z7723 u110 110),(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),(R Z4965 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2159,Z6165,Z2159,Z2159⟩,⟨(R Z3016 u90 90),Z7151,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4144,(R Z7818 u104 104),(R u1 Z415 1)⟩,⟨Z1412,Z5207,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6374 u88 88) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,(R Z7243 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z720 u110 110),Z4550,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5436,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2655 36),(R Z6602 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3327,Z7481,Z3327,Z3327⟩⟩,⟨⟨Z969,Z4812,Z969,Z969⟩,⟨Z1923,Z5729,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z7054 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,Z7611,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z3861,(R Z7749 u104 104),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨Z1195,(R Z5009 u76 76),Z1195,Z1195⟩,⟨Z2189,(R (R Z6207 u82 82) u104 104),Z2189,Z2189⟩,⟨Z3084,(R Z7168 u110 110),Z3084,Z3084⟩⟩,⟨⟨Z492,Z4294,Z7836,Z492⟩,⟨(R (R Z1446 u76 76) u90 90),Z5267,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6434 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3227 u110 110),(R Z7263 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4699,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R (R Z5514 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2695,(R (R Z6639 u104 104) u110 110),Z2695,Z2695⟩,⟨Z3451,(R Z7510 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z4837,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5826,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2880,(R (R Z7091 u88 88) u110 110),Z2880,Z2880⟩,⟨Z3663,Z7649,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),(R Z3976 u76 76),Z7767,(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1260 u26 26),(R Z5055 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨Z3109,(R Z7193 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z577,(R (R Z4390 u26 26) u90 90),Z577,Z577⟩,⟨Z1499,(R (R Z5337 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z6518 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R Z7308 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4752,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1808,(R (R Z5559 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6671,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R Z7528 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z1070,Z4888,Z1070,Z1070⟩,⟨Z2113,Z5872,Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z7116,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3704,(R Z7668 u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7698 u104 104),(R u1 Z18 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4939 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R Z2991 u26 26),(R Z7138 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4078 u76 76),Z7795,(R u79 Z346 79)⟩,⟨Z1389,Z5136,Z1389,Z1389⟩,⟨Z2339,Z6339,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z7230 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨Z1541,Z5415,Z1541,Z1541⟩,⟨(R u49 Z2610 49),Z6570,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z7409 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z940,Z4792,Z940,Z940⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5601,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u102 Z2795 102),(R Z7038 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3578,(R Z7558 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,Z7730,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1183,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1183,Z1183⟩,⟨Z2170,(R Z6174 u82 82),Z2170,Z2170⟩,⟨(R u63 Z3036 63),(R Z7155 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R (R Z7823 u104 104) u110 110),(R u65 Z440 65)⟩,⟨(R Z1416 u26 26),Z5219,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R (R Z6386 u88 88) u110 110),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3200,(R Z7247 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,Z5447,Z1606,Z1606⟩,⟨Z2665,Z6611,Z2665,Z2665⟩,⟨Z3397,(R Z7498 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z974,(R (R Z4818 u26 26) u90 90),Z974,Z974⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5738,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z2849 127),(R Z7064 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z7630,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3868,Z7754,(R u1 Z211 1)⟩,⟨Z1199,(R Z5030 u76 76),Z1199,Z1199⟩,⟨Z2212,(R Z6215 u82 82),Z2212,Z2212⟩,⟨Z3091,Z7172,Z3091,Z3091⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z4315 u26 26) u90 90),(R Z7844 u110 110),(R (R Z510 u66 66) u90 90)⟩,⟨Z1465,Z5314,Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6446,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R Z7270 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,(R Z4733 u76 76),Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5521 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),(R Z6647 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3460,(R (R Z7515 u88 88) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z1032,Z4854,Z1032,Z1032⟩,⟨Z2040,Z5831,Z2040,Z2040⟩,⟨Z2884,(R Z7100 u104 104),Z2884,Z2884⟩,⟨Z3670,Z7654,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z288 70) 102),Z3992,Z7775,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1280,(R (R Z5074 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u36 Z2250 36),Z6274,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3113,(R Z7200 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4402 u26 26) u90 90),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1504,Z5344,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6538,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z7331,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5564 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2768,Z6682,Z2768,Z2768⟩,⟨Z3524,(R Z7534 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z1075,Z4893,Z1075,Z1075⟩,⟨Z2121,Z5915,Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z7120,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3716,(R Z7672 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,Z7710,(R u65 Z27 65)⟩,⟨Z1136,(R Z4951 u76 76),Z1136,Z1136⟩,⟨Z2149,Z6150,Z2149,Z2149⟩,⟨Z3002,Z7142,Z3002,Z3002⟩⟩,⟨⟨(R (R Z376 u4 4) u6 6),(R Z4096 u76 76),(R Z7801 u104 104),(R (R Z376 u4 4) u6 6)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6350 u88 88),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3164 127),(R (R Z7234 u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4524,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1550,(R (R Z5419 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u113 Z2624 113),Z6579,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3299 127),Z7435,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z950,(R (R Z4799 u26 26) u90 90),Z950,Z950⟩,⟨(R Z1893 u38 38),Z5606,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2801,(R Z7044 u82 82),Z2801,Z2801⟩,⟨Z3589,(R (R Z7562 u88 88) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,Z7736,(R u65 Z126 65)⟩,⟨Z1187,(R Z4980 u76 76),Z1187,Z1187⟩,⟨Z2177,(R Z6190 u82 82),Z2177,Z2177⟩,⟨(R u127 Z3050 127),(R Z7159 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4190,(R (R Z7827 u104 104) u110 110),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z5232 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6395 u88 88),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3212,(R Z7254 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z735 15),Z4656,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1630,Z5462,Z1630,Z1630⟩,⟨Z2678,Z6622,Z2678,Z2678⟩,⟨Z3418,(R Z7502 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z981,(R (R Z4823 u26 26) u90 90),Z981,Z981⟩,⟨Z1989,Z5750,Z1989,Z1989⟩,⟨Z2859,Z7081,Z2859,Z2859⟩,⟨Z3639,(R Z7636 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3880,Z7758,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1204,(R Z5036 u76 76),Z1204,Z1204⟩,⟨Z2223,(R Z6223 u82 82),Z2223,Z2223⟩,⟨Z3096,(R (R Z7181 u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),Z4340,(R Z7851 u110 110),(R u15 Z519 15)⟩,⟨Z1480,Z5325,Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R Z6467 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5531 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6655,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R Z7519 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1046,Z4876,Z1046,Z1046⟩,⟨Z2084,Z5838,Z2084,Z2084⟩,⟨(R Z2906 u104 104),Z7108,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3686,Z7658,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z300,Z4006,(R Z7779 u104 104),Z300⟩,⟨(R Z1286 u90 90),Z5087,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2257 36),Z6290,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3118,(R (R Z7205 u82 82) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4416 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,Z5356,Z1514,Z1514⟩,⟨(R u49 Z2551 49),Z6546,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7340,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4767,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1819 36),(R (R Z5570 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2777 u38 38),(R Z6690 u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3540,(R Z7543 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z1080,Z4903,Z1080,Z1080⟩,⟨Z2133,Z5951,Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R Z7124 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3722,(R Z7678 u110 110),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7685,(R u1 Z5 1)⟩,⟨Z1089,(R Z4924 u76 76),Z1089,Z1089⟩,⟨Z2138,Z6110,Z2138,Z2138⟩,⟨Z2961,Z7131,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4030,Z7785,(R u79 Z331 79)⟩,⟨Z1356,(R (R Z5104 u26 26) u90 90),Z1356,Z1356⟩,⟨(R u112 Z2274 112),Z6310,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3123,(R (R Z7212 u82 82) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),Z5392,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2573 113),(R Z6555 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R Z7388 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z917,Z4781,Z917,Z917⟩,⟨(R u36 Z1826 36),(R (R Z5579 u26 26) u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2783,Z6702,Z2783,Z2783⟩,⟨Z3553,(R (R Z7550 u88 88) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R Z7715 u104 104),(R u65 Z32 65)⟩,⟨Z1167,(R Z4960 u76 76),Z1167,Z1167⟩,⟨Z2154,Z6159,Z2154,Z2154⟩,⟨(R Z3013 u90 90),Z7147,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u70 (R u68 Z390 68) 70),(R (R Z4134 u26 26) u90 90),Z7810,(R u70 (R u68 Z390 68) 70)⟩,⟨Z1403,Z5197,Z1403,Z1403⟩,⟨Z2367,(R Z6366 u88 88),Z2367,Z2367⟩,⟨Z3182,(R Z7239 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u70 Z708 70),Z4544,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5430 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6594,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,Z7443,Z3324,Z3324⟩⟩,⟨⟨Z965,Z4807,Z965,Z965⟩,⟨(R u102 Z1900 102),Z5725,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),(R (R Z7049 u82 82) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R Z7590 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R Z7744 u110 110),(R u68 Z173 68)⟩,⟨Z1192,(R Z5005 u76 76),Z1192,Z1192⟩,⟨(R Z2185 u110 110),(R Z6202 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3062 127),Z7165,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4272,(R Z7832 u104 104),Z472⟩,⟨(R (R Z1443 u76 76) u90 90),Z5260,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),Z6414,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3224 u110 110),(R Z7260 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z744 79),Z4688,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1654 u88 88),Z5507,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2688,(R Z6631 u104 104),Z2688,Z2688⟩,⟨Z3436,(R Z7507 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z1005,Z4832,Z1005,Z1005⟩,⟨(R (R Z2024 u104 104) u111 111),Z5821,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2872,(R (R Z7088 u88 88) u104 104),Z2872,Z2872⟩,⟨Z3654,(R Z7645 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,(R Z7763 u110 110),(R u65 Z239 65)⟩,⟨Z1248,(R Z5045 u76 76),Z1248,Z1248⟩,⟨(R Z2238 u111 111),(R Z6238 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3105,(R Z7190 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z556 79),Z4368,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R (R Z5332 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6494,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),(R Z7285 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4748 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1765,(R (R Z5539 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6666,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3496,(R Z7525 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1058,Z4884,Z1058,Z1058⟩,⟨Z2109,Z5855,Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u104 104),Z7113,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3699,Z7665,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,Z7692,(R u1 Z9 1)⟩,⟨Z1111,(R Z4936 u76 76),Z1111,Z1111⟩,⟨Z2142,Z6126,Z2142,Z2142⟩,⟨(R Z2988 u26 26),Z7135,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4062 u76 76),Z7789,(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5114 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2300,(R Z6334 u110 110),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7226 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4472,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1535,Z5405,Z1535,Z1535⟩,⟨(R u49 Z2597 49),Z6563,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z934,Z4786,Z934,Z934⟩,⟨(R u36 Z1835 36),Z5587,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2792,Z6710,Z2792,Z2792⟩,⟨Z3560,(R Z7555 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,Z7724,(R u1 Z45 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2164,Z6166,Z2164,Z2164⟩,⟨(R Z3017 u90 90),(R Z7152 u104 104),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4146,(R (R Z7819 u104 104) u110 110),(R u1 Z426 1)⟩,⟨Z1413,(R (R Z5208 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6375 u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,(R (R Z7244 u82 82) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),Z4552,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5437,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2657 36),(R Z6603 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3328,(R Z7489 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z970,(R (R Z4813 u26 26) u90 90),Z970,Z970⟩,⟨(R u102 Z1956 102),Z5731,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),Z7056,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,(R Z7617 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),Z3863,(R Z7751 u104 104),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1196,(R Z5010 u76 76),Z1196,Z1196⟩,⟨Z2191,(R Z6210 u82 82),Z2191,Z2191⟩,⟨Z3085,(R Z7169 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z4296,(R Z7837 u110 110),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6438,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3228 u110 110),(R Z7264 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z749 79),Z4702,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5518 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R Z6642 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3452,(R Z7511 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z1023,Z4851,Z1023,Z1023⟩,⟨(R Z2029 u111 111),Z5827,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2881,(R Z7092 u88 88),Z2881,Z2881⟩,⟨Z3665,Z7651,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z282 70) 102),Z3986,Z7770,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1273,Z5057,Z1273,Z1273⟩,⟨(R u36 Z2244 36),Z6255,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3110,(R (R Z7195 u82 82) u104 104),Z3110,Z3110⟩⟩,⟨⟨Z581,(R (R Z4392 u26 26) u90 90),Z581,Z581⟩,⟨Z1500,(R (R Z5338 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6526,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4753,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R Z5560 u26 26) u90 90),Z1809,Z1809⟩,⟨Z2750,(R Z6674 u110 110),Z2750,Z2750⟩,⟨Z3503,(R Z7529 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z1071,Z4889,Z1071,Z1071⟩,⟨Z2115,(R Z5887 u82 82),Z2115,Z2115⟩,⟨(R u49 Z2927 49),Z7117,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3706,(R (R Z7669 u104 104) u110 110),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z7702,(R u65 Z24 65)⟩,⟨Z1129,(R Z4941 u76 76),Z1129,Z1129⟩,⟨Z2146,(R Z6142 u104 104),Z2146,Z2146⟩,⟨Z2992,Z7139,Z2992,Z2992⟩⟩,⟨⟨Z353,(R Z4080 u76 76),Z7796,Z353⟩,⟨Z1390,Z5166,Z1390,Z1390⟩,⟨(R (R Z2342 u110 110) u111 111),Z6342,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u127 Z3154 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z683,Z4502,Z683,Z683⟩,⟨(R Z1547 u90 90),Z5416,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2621 113),Z6571,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7422,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z941,Z4796,Z941,Z941⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨(R u102 Z2796 102),(R (R Z7039 u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3582,(R Z7559 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,Z7731,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1184,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1184,Z1184⟩,⟨Z2171,(R (R Z6178 u82 82) u88 88),Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R Z7156 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R Z7824 u104 104),(R u65 Z441 65)⟩,⟨(R Z1418 u26 26),(R (R Z5222 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R (R Z6387 u88 88) u110 110),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3201,(R Z7248 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1617,Z5457,Z1617,Z1617⟩,⟨(R u36 Z2666 36),(R Z6615 u110 110),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3399,(R Z7499 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z975,(R (R Z4819 u26 26) u90 90),Z975,Z975⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5740,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2850 127),Z7067,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,Z7631,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,(R Z7755 u110 110),(R u1 Z213 1)⟩,⟨Z1200,(R Z5031 u76 76),Z1200,Z1200⟩,⟨Z2214,(R (R Z6218 u82 82) u110 110),Z2214,Z2214⟩,⟨Z3093,(R (R Z7174 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),Z4318,(R Z7845 u110 110),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨Z1468,Z5316,Z1468,Z1468⟩,⟨(R u113 Z2530 113),Z6447,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4734 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5525 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6650 u104 104),Z2700,Z2700⟩,⟨Z3462,(R Z7516 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z1037,Z4856,Z1037,Z1037⟩,⟨(R u36 Z2049 36),Z5835,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2885,Z7105,Z2885,Z2885⟩,⟨Z3680,Z7655,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z289 70) 102),(R (R Z3994 u26 26) u90 90),(R Z7776 u104 104),(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1282 u90 90),Z5075,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2251 36),Z6275,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3114,(R (R Z7202 u82 82) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4410 u26 26) u90 90),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1508,Z5345,Z1508,Z1508⟩,⟨(R u49 Z2548 49),Z6539,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z7334,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4761,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R (R Z5566 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2774 u38 38),Z6683,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3525,(R Z7536 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z1076,Z4897,Z1076,Z1076⟩,⟨Z2125,Z5931,Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R Z7121 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3718,Z7673,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,Z7711,(R u65 Z28 65)⟩,⟨Z1141,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1141,Z1141⟩,⟨Z2150,Z6151,Z2150,Z2150⟩,⟨Z3003,Z7143,Z3003,Z3003⟩⟩,⟨⟨(R Z377 u6 6),(R Z4098 u76 76),(R Z7802 u104 104),(R Z377 u6 6)⟩,⟨Z1399,Z5180,Z1399,Z1399⟩,⟨(R Z2347 u111 111),(R Z6354 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3165 127),(R Z7235 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4528,Z694,Z694⟩,⟨(R Z1551 u90 90),(R (R Z5420 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2632 113),Z6583,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7437 u104 104),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z951,Z4800,Z951,Z951⟩,⟨(R Z1894 u38 38),Z5607,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R Z7045 u82 82),Z2806,Z2806⟩,⟨Z3591,(R (R Z7563 u88 88) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R Z7737 u110 110),(R u65 Z127 65)⟩,⟨Z1188,(R Z4986 u76 76),Z1188,Z1188⟩,⟨Z2178,(R Z6194 u82 82),Z2178,Z2178⟩,⟨(R u127 Z3051 127),Z7160,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4254,(R (R Z7828 u104 104) u110 110),(R u65 Z450 65)⟩,⟨Z1429,(R (R Z5233 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u49 Z2509 49),(R Z6398 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,(R Z7255 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),Z4664,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1631,Z5463,Z1631,Z1631⟩,⟨Z2680,Z6623,Z2680,Z2680⟩,⟨Z3420,(R Z7503 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z983,(R (R Z4824 u26 26) u90 90),Z983,Z983⟩,⟨Z2001,Z5751,Z2001,Z2001⟩,⟨Z2860,(R Z7083 u88 88),Z2860,Z2860⟩,⟨Z3641,(R Z7639 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3881,(R Z7759 u110 110),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1205,(R Z5037 u76 76),Z1205,Z1205⟩,⟨Z2224,(R Z6226 u82 82),Z2224,Z2224⟩,⟨Z3097,(R Z7183 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z531 15),Z4344,Z7852,(R u15 Z531 15)⟩,⟨Z1481,Z5326,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6478 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3239 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4738 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R (R Z5534 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6658 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R Z7520 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z1048,Z4877,Z1048,Z1048⟩,⟨Z2104,Z5841,Z2104,Z2104⟩,⟨(R Z2907 u88 88),Z7109,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3690,Z7659,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4008,(R Z7780 u104 104),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5088 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2258,Z6291,Z2258,Z2258⟩,⟨Z3119,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4418 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,Z5366,Z1515,Z1515⟩,⟨(R u113 Z2568 113),Z6547,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,Z7341,Z3264,Z3264⟩⟩,⟨⟨(R Z886 u26 26),Z4768,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1820 36),(R (R Z5571 u26 26) u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2778 u38 38),(R Z6691 u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3542,(R (R Z7546 u88 88) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z1081,(R Z4906 u76 76),Z1081,Z1081⟩,⟨Z2134,(R Z6102 u82 82),Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z7125,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3724,Z7679,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7687,(R u1 Z6 1)⟩,⟨Z1091,(R Z4926 u76 76),Z1091,Z1091⟩,⟨Z2139,(R Z6114 u88 88),Z2139,Z2139⟩,⟨Z2965,Z7132,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4042,Z7786,(R u79 Z334 79)⟩,⟨Z1364,(R (R Z5108 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u112 Z2280 112),Z6311,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3124,(R (R Z7213 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4444,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1528,Z5394,Z1528,Z1528⟩,⟨(R u113 Z2575 113),Z6558,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),(R Z7399 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z922,Z4782,Z922,Z922⟩,⟨(R u36 Z1829 36),(R (R Z5584 u26 26) u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u102 Z2787 102),Z6703,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3555,(R (R Z7551 u88 88) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3813,(R Z7716 u104 104),(R (R u65 Z34 65) u66 66)⟩,⟨Z1168,(R Z4963 u76 76),Z1168,Z1168⟩,⟨Z2155,Z6162,Z2155,Z2155⟩,⟨(R Z3014 u90 90),(R Z7148 u110 110),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z406,(R (R Z4136 u26 26) u90 90),Z7811,Z406⟩,⟨Z1404,Z5201,Z1404,Z1404⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6367 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3188,(R Z7240 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u70 Z711 70),Z4546,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5432,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6595,Z2645,Z2645⟩,⟨Z3325,(R Z7472 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z966,Z4810,Z966,Z966⟩,⟨(R u102 Z1901 102),Z5726,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R Z7051 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,Z7596,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),Z3858,Z7747,(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1193,(R Z5006 u76 76),Z1193,Z1193⟩,⟨(R Z2187 u110 110),(R Z6203 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3063 127),Z7166,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4290,(R Z7833 u110 110),(R Z483 u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5265,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),(R Z6422 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,(R (R Z7261 u82 82) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),Z4692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1655,(R (R Z5509 u26 26) u90 90),Z1655,Z1655⟩,⟨Z2691,(R Z6635 u104 104),Z2691,Z2691⟩,⟨Z3437,(R (R Z7508 u88 88) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u68 Z1006 68),Z4835,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5823,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2875,(R Z7089 u88 88),Z2875,Z2875⟩,⟨Z3656,Z7646,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3886,(R Z7765 u110 110),(R u70 Z275 70)⟩,⟨(R Z1256 u26 26),(R Z5048 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2240 u111 111),Z6242,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3106,(R Z7191 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4378 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R (R Z5333 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6502,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R Z7286 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4749 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1770 36),(R (R Z5540 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z6667,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,(R Z7526 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1063,Z4886,Z1063,Z1063⟩,⟨Z2110,Z5856,Z2110,Z2110⟩,⟨Z2912,(R Z7114 u110 110),Z2912,Z2912⟩,⟨Z3701,Z7666,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,Z7694,(R u1 Z12 1)⟩,⟨(R u70 Z1112 70),(R Z4937 u76 76),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2143,Z6130,Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z7136,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R Z7792 u110 110),(R u79 Z343 79)⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨Z2318,(R Z6335 u110 110),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7227 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4484,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z5409,Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6566,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7406 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z935,Z4788,Z935,Z935⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5591,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u102 Z2793 102),Z6711,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3561,(R Z7556 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7725,(R u1 Z100 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2165,Z6167,Z2165,Z2165⟩,⟨(R u63 Z3024 63),(R Z7153 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4148,(R Z7821 u104 104),(R u65 Z434 65)⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,(R Z7245 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4624,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5440,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2661 36),Z6607,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3392,(R Z7491 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z971,(R (R Z4814 u26 26) u90 90),Z971,Z971⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5733,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2846 127),Z7057,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7621,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),Z3864,(R Z7752 u104 104),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1197,(R Z5011 u76 76),Z1197,Z1197⟩,⟨Z2209,(R Z6211 u82 82),Z2209,Z2209⟩,⟨Z3086,Z7170,Z3086,Z3086⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4302,(R Z7839 u110 110),(R (R Z507 u66 66) u76 76)⟩,⟨Z1452,Z5310,Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6439,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3229 u110 110),(R (R Z7265 u82 82) u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),(R Z6643 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3456,(R Z7512 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z1025,Z4852,Z1025,Z1025⟩,⟨(R u36 Z2036 36),Z5829,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2882,(R Z7093 u88 88),Z2882,Z2882⟩,⟨Z3666,Z7652,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z283 70) 102),Z3988,Z7771,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1274,Z5061,Z1274,Z1274⟩,⟨Z2245,(R Z6267 u104 104),Z2245,Z2245⟩,⟨Z3111,(R Z7197 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R Z587 u4 4),(R (R Z4396 u26 26) u90 90),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1502,(R (R Z5339 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u49 Z2545 49),Z6534,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3253 127),(R Z7317 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4754 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R (R Z5561 u26 26) u90 90),Z1810,Z1810⟩,⟨Z2753,(R Z6675 u110 110),Z2753,Z2753⟩,⟨Z3517,(R Z7530 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1072,Z4891,Z1072,Z1072⟩,⟨Z2116,Z5903,Z2116,Z2116⟩,⟨(R u49 Z2930 49),Z7118,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3708,(R Z7670 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z7703,(R u65 Z25 65)⟩,⟨Z1130,(R Z4949 u76 76),Z1130,Z1130⟩,⟨Z2147,(R Z6143 u104 104),Z2147,Z2147⟩,⟨Z2994,Z7140,Z2994,Z2994⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),(R Z4090 u76 76),(R Z7797 u104 104),(R (R Z374 u4 4) u6 6)⟩,⟨Z1392,Z5167,Z1392,Z1392⟩,⟨(R (R Z2343 u110 110) u111 111),Z6346,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3162 127),(R Z7232 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4506,Z690,Z690⟩,⟨(R Z1548 u90 90),Z5417,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2622 113),(R Z6574 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),Z7423,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z948,Z4797,Z948,Z948⟩,⟨Z1885,Z5603,Z1885,Z1885⟩,⟨(R u102 Z2798 102),(R Z7041 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3585,(R Z7560 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,Z7732,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1185,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1185,Z1185⟩,⟨Z2172,(R Z6182 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z7157 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R Z7825 u104 104),(R u65 Z446 65)⟩,⟨(R Z1420 u26 26),(R (R Z5224 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z6390 u88 88),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3208,(R (R Z7250 u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z733 15),Z4648,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1627,Z5458,Z1627,Z1627⟩,⟨(R u36 Z2667 36),Z6618,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3412,(R Z7500 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z977,(R (R Z4820 u26 26) u90 90),Z977,Z977⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7071,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,Z7632,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3875,Z7756,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,(R Z5033 u76 76),Z1201,Z1201⟩,⟨Z2217,(R (R Z6219 u82 82) u110 110),Z2217,Z2217⟩,⟨Z3094,(R Z7176 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4327,Z7848,Z512⟩,⟨Z1471,Z5320,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6454,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R (R Z7273 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4735 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5529 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6651 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7517 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1038,Z4857,Z1038,Z1038⟩,⟨(R (R Z2054 u38 38) u48 48),Z5836,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2886,Z7106,Z2886,Z2886⟩,⟨Z3683,(R Z7656 u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z3996 u26 26) u90 90),(R Z7777 u104 104),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1283 u90 90),Z5077,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2252,Z6282,Z2252,Z2252⟩,⟨Z3115,(R (R Z7203 u82 82) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z591 u4 4),(R (R Z4412 u26 26) u90 90),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1509,Z5350,Z1509,Z1509⟩,⟨(R u49 Z2549 49),(R Z6542 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),(R Z7336 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4763,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z5567 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2775,Z6686,Z2775,Z2775⟩,⟨Z3536,(R Z7537 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1077,Z4901,Z1077,Z1077⟩,⟨Z2130,Z5935,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z7122,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,Z7676,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7712 u104 104),(R u65 Z29 65)⟩,⟨Z1142,(R Z4953 u76 76),Z1142,Z1142⟩,⟨Z2151,(R Z6154 u110 110),Z2151,Z2151⟩,⟨Z3005,Z7144,Z3005,Z3005⟩⟩,⟨⟨(R Z378 u4 4),(R Z4100 u76 76),(R Z7804 u110 110),(R Z378 u4 4)⟩,⟨Z1400,Z5184,Z1400,Z1400⟩,⟨Z2354,(R Z6358 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z7236 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4532,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1552 u90 90),(R (R Z5424 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2633 113),(R Z6587 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,Z7439,Z3317,Z3317⟩⟩,⟨⟨Z952,Z4802,Z952,Z952⟩,⟨(R Z1896 u38 38),Z5626,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z7046 u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z7564 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,Z7738,(R u65 Z128 65)⟩,⟨Z1189,(R Z4988 u76 76),Z1189,Z1189⟩,⟨Z2182,(R Z6195 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3056 127),Z7161,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4258 u26 26) u90 90),(R (R Z7829 u104 104) u110 110),(R u65 Z452 65)⟩,⟨Z1438,(R (R Z5234 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u49 Z2510 49),(R Z6399 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,(R Z7257 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),Z4668,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1644,Z5491,Z1644,Z1644⟩,⟨Z2682,Z6626,Z2682,Z2682⟩,⟨Z3432,(R Z7504 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z985,(R (R Z4825 u26 26) u90 90),Z985,Z985⟩,⟨Z2002,Z5817,Z2002,Z2002⟩,⟨Z2869,(R Z7084 u88 88),Z2869,Z2869⟩,⟨Z3642,Z7641,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3882,Z7760,(R u65 Z232 65)⟩,⟨Z1208,(R Z5040 u76 76),Z1208,Z1208⟩,⟨Z2230,(R Z6227 u82 82),Z2230,Z2230⟩,⟨Z3099,(R Z7185 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),Z4348,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R (R Z5327 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6486,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4740 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1737 u38 38),(R (R Z5535 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6659 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,(R Z7521 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1051,Z4878,Z1051,Z1051⟩,⟨Z2105,Z5845,Z2105,Z2105⟩,⟨(R (R Z2908 u88 88) u104 104),Z7110,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3692,(R Z7660 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4020,(R Z7781 u104 104),(R u15 Z309 15)⟩,⟨Z1341,Z5089,Z1341,Z1341⟩,⟨(R u36 Z2262 36),(R Z6294 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3120,(R (R Z7209 u82 82) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4420 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5370,Z1516,Z1516⟩,⟨(R u113 Z2569 113),Z6550,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),Z7351,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z887,Z4769,Z887,Z887⟩,⟨(R u36 Z1821 36),(R (R Z5574 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2779 u38 38),(R Z6695 u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3545,(R (R Z7547 u88 88) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z1083,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨Z2135,(R Z6103 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z7126,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3733,Z7680,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26769 ok26769)
