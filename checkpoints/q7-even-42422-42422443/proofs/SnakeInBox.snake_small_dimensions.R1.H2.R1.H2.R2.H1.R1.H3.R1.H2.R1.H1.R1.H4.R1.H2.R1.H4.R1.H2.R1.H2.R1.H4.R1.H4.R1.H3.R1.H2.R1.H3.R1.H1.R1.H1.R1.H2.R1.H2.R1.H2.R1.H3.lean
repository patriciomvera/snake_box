import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s35264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 91266445082662) (lf 57349)) (node (lf 1237135) (lf 119852807585816) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 1135030263480287284) (lf 13893197963) (lf 13893197963)) (node (lf 8255348851) (lf 1004418178912763974) (lf 8255348851) (lf 8255348851))) (node (node (lf 900799099506311300) (lf 3441009) (lf 945857082321141816) (lf 900799099506311300)) (node (lf 16040452267) (lf 7379508363183486566428) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879316) (lf 8855419050058031251528) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 8117197971152999383048) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956873) (lf 688195) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 138550545711156) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1004403881100640264) (lf 778331) (lf 778331)) (node (lf 974943) (lf 74773770665992) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598984) (lf 119856431841296) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 98961684070444) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 1098983322371915796) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 9003074034455920082956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3260753) (lf 8117459198623085019178) (lf 1204363)) (node (lf 15100813457) (lf 123157785034776) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 1117015865104990262) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 122609103339594) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 3187075) (lf 1062958370958999622) (lf 11476787339)) (node (lf 131954281660560) (lf 9298059818845317169180) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101255881) (lf 1008926177123582030) (lf 15101255881) (lf 15101255881)) (node (lf 8389615707) (lf 6789149491433807593480) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 1135006073083625524) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (node (lf 13060808272824844976194) (lf 1098953083654234120) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 9445859000902036996286) (lf 7748299120674179547148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 900799095949033488) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 981894675969933356) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 1004418176765280294) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473695) (lf 828743700665794580) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3490135) (lf 1062942977796407338) (lf 1220741)) (node (lf 1324114369164140550) (lf 123159127375896) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 62127843434513) (lf 9150485886046581620800) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576181) (lf 129757338239056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940491) (lf 734172510832263184) (lf 1062964968028782672) (lf 9731940491)) (node (lf 8929061901273753084066) (lf 1117015863360159772) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 131956428636244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 9002776794681489833992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840614172431630340) (lf 1117005968225271886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136352328261812) (lf 131954818023496) (lf 136352328261812) (lf 136352328261812)) (node (lf 7852630117) (lf 1004413776973873164) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 765688909446594572) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361549) (lf 8855419019271705673744) (lf 10537361549) (lf 10537361549)) (node (lf 127007486189767) (lf 131956428636204) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484325) (lf 122606955855914) (lf 16980484325) (lf 16980484325)) (node (lf 3359023) (lf 990873288056635412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 97863514849330) (lf 13355835527)) (node (lf 102816082649227) (lf 100066027552796) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 1080987068757049408) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 1099000919389798492) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 131952334995480) (lf 11745239183) (lf 11745239183)) (node (lf 12416622771) (lf 113261375242286) (lf 12416622771) (lf 12416622771)) (node (lf 1567320846287716436) (lf 1135043460572610680) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719069) (lf 9002839845076273135624) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 1135043456478969976) (lf 12282159251) (lf 12282159251)) (node (lf 16980123835) (lf 15034138710) (lf 16980123835) (lf 16980123835)) (node (lf 15503777959) (lf 1004396185324437524) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 909804095912099852) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 12482723864) (lf 221199) (lf 221199)) (node (lf 1477224663142154248) (lf 1008911881727377460) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040911023) (lf 891813887665029176) (lf 16040911023) (lf 16040911023)) (node (lf 3391803) (lf 765703201487142950) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3195211) (lf 6789203553321033809962) (lf 90119)) (node (lf 8191210140627507527822) (lf 123156979630104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212746) (lf 1008911881861595190) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7718199347) (lf 122608834904134) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 3539313) (lf 1098979471933440056) (lf 1138699)) (node (lf 131403384971431) (lf 7379562406379015110684) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 1135030264822464584) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199416) (lf 6124985639985762959368) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 720655664502898824) (lf 1835075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617327796375) (lf 12214501430) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 1004413776705437704) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 945830695518486536) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 138548129792016) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1116992771199516716) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 860285396503117862) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 6789167512429386874900) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3195219) (lf 909820590197129258) (lf 1089541)) (node (lf 1400995) (lf 123158187737112) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 1008916280176607290) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 1099000918181838922) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624500363) (lf 3416479) (lf 8707854103567829532742) (lf 13624500363)) (node (lf 11289920815357227335731) (lf 8855364982673246896156) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 136354475983048) (lf 1080987069696573518) (lf 136354475983048) (lf 136354475983048)) (node (lf 8255135803) (lf 747672311913824264) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 963875884313002048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 12885590080) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 1004384090159480844) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 9002677717688710758412) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069837) (lf 927820693713305616) (lf 51129237069837) (lf 51129237069837)) (node (lf 1876101) (lf 113255335444524) (lf 1876101) (lf 1876101)) (node (lf 68727060930605) (lf 1062954526560845862) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195173) (lf 8707691946493453205524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 828760193340211250) (lf 2617319431)) (node (lf 127005875298439) (lf 119852807913496) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396716465226540187664) (lf 8043708263219759530048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104664461493) (lf 1004423677276291154) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537279629) (lf 927831143100301328) (lf 1098999263142838352) (lf 10537279629)) (node (lf 1482805) (lf 12214255660) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 8855419057754612645974) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 801715505831755784) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339626117) (lf 136350381572180) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824107) (lf 117661569302606) (lf 12550824107) (lf 12550824107)) (node (lf 1941733) (lf 945832893937762316) (lf 1941733) (lf 1941733)) (node (lf 3195139) (lf 801717704855011340) (lf 3195139) (lf 3195139))) (node (node (lf 10805813389) (lf 1117015862554853392) (lf 10805813389) (lf 10805813389)) (node (lf 127008023109831) (lf 1008911881324724270) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1004403883919212594) (lf 7584211047) (lf 7584211047)) (node (lf 3162419) (lf 8117513229723985657876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 1098976173398753330) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 10469670940) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361344659) (lf 7896134315027861192776) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 134155384815720) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 927831143905607708) (lf 11745222791) (lf 11745222791)) (node (lf 16443154611) (lf 136351119769646) (lf 16443154611) (lf 16443154611)) (node (lf 15101305051) (lf 105015306608690) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 8117459179931387346952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 702640712344371216) (lf 14429905047) (lf 14429905047)) (node (lf 12953493661) (lf 15034171482) (lf 12953493661) (lf 12953493661)) (node (lf 66528037642341) (lf 909808494965243924) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 990868890010124300) (lf 3244301) (lf 3244301))) (node (node (lf 778263) (lf 688152) (lf 778263) (lf 778263)) (node (lf 13490512009) (lf 9298059832039456702516) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 122607895183416) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375425) (lf 9002812839971183280166) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 9518817189505810874372) (lf 3342667) (lf 7453313361573549899818) (lf 9518817189505810874372)) (node (lf 4362346525) (lf 1080962874132037656) (lf 4362346525) (lf 4362346525)) (node (lf 15906611403) (lf 7896107283534492270646) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 1099000917913403462) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 3342709) (lf 9003002001051137835064) (lf 5033271307)) (node (lf 12953444497) (lf 8043645193033766928412) (lf 12953444497) (lf 12953444497)) (node (lf 12618104422856248573974) (lf 1080977167783460942) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 7305577260705321746440) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570207763) (lf 15033720876) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304993) (lf 1004418174752014344) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 9003001974662858768392) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 1116971880478507024) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 927847081589604396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726059) (lf 891817740720455718) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 8707628896098669903892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 93465468338218) (lf 1409392645)) (node (lf 160535408902148) (lf 963880277192015896) (lf 160535408902148) (lf 160535408902148)) (node (lf 113813078204559) (lf 8043744288718243676218) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 120952453726271) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 24740957921293) (lf 3539325) (lf 945866977925791818) (lf 24740957921293)) (node (lf 100617462112403) (lf 123155771981852) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354475983048) (lf 9298239990318203011150) (lf 136354475983048) (lf 136354475983048)) (node (lf 16980598971) (lf 6789167505832317108232) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 927851485340483656) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 765688908842614796) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 747674509326467084) (lf 17249050865) (lf 17249050865))) (node (node (lf 10477894764999764770828) (lf 981863889644453904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834057990151) (lf 131948912214060) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590572) (lf 1099000915765919782) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326245) (lf 8117459186528457113620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 9002839868166017318962) (lf 4764917767)) (node (lf 1035927981061849222) (lf 1080981565829988376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 9298086860234290741312) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 1062972121699680338) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3154255887) (lf 123156242235408) (lf 9003002015344788996178) (lf 3154255887)) (node (lf 3557187605) (lf 688172) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675162) (lf 1117015867252473942) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675347548) (lf 9002812823478508863496) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98966046916740) (lf 1080983768276009050) (lf 98966046916740) (lf 98966046916740)) (node (lf 16845856939) (lf 138552290541646) (lf 16845856939) (lf 16845856939)) (node (lf 7986815079) (lf 76972794044428) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 828739302619283468) (lf 3285391) (lf 3285391))) (node (node (lf 14832345237) (lf 900805692213133336) (lf 14832345237) (lf 14832345237)) (node (lf 1035941177416278150) (lf 9150566940944269787182) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449731119) (lf 1004423675128807474) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 990873288862040084) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 8117459206319666413624) (lf 40133852274697)) (node (lf 59926403964941) (lf 131951865233436) (lf 59926403964941) (lf 59926403964941)) (node (lf 133055538421906) (lf 9150512912042392404040) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577650871) (lf 6124949611188743929864) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (node (lf 16443154581) (lf 109963242962996) (lf 16443154581) (lf 16443154581)) (node (lf 14832853149) (lf 122610311200831) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 909801896888844296) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759301641) (lf 9664036880) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565599989916) (lf 16107962480) (lf 105565599989916) (lf 105565599989916)) (node (lf 108807751488355205487820872) (lf 122605479264276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375377) (lf 8117513225325939146764) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 16107044888) (lf 1319063) (lf 1319063)) (node (lf 58829174300683) (lf 1008919578308886580) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242088) (lf 122607895380024) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506497) (lf 8707691956389057855526) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 8707691958588081111082) (lf 1335429)) (node (lf 10805813393) (lf 927841584031383576) (lf 10805813393) (lf 10805813393)) (node (lf 1810573) (lf 1008923976489680950) (lf 1810573) (lf 1810573)) (node (lf 16846315699) (lf 1004418179181199434) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 3424633) (lf 909835981749305414) (lf 9597722763)) (node (lf 12886327440) (lf 900805693018800156) (lf 12886327440) (lf 12886327440)) (node (lf 16577650887) (lf 1008923978100293710) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315284664) (lf 8117233999950018412552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 963869287243235380) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 12482936890) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 74773770788872) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 6272559594774731063308) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 8855247882485865283600) (lf 12550627475) (lf 12550627475)) (node (lf 2105537) (lf 1080969471201902636) (lf 2105537) (lf 2105537)) (node (lf 16846250155) (lf 91264834330662) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 801722102901522452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 8707809052178392956970) (lf 10000343173)) (node (lf 30239724199943) (lf 1117002666804314136) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 900825484228100160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676543674628493180980) (lf 6980100176) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887652997286160605194) (lf 3441023) (lf 1098989367538090058) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 1008923974744850460) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 1135024762163740756) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 7748398197666958622728) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801155093) (lf 963883580894396494) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897460) (lf 13422461000) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 1004403881369075724) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 6789167508031340363788) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164980977407000588) (lf 8043744265628499492880) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 123159664312364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484331) (lf 122606955659306) (lf 16980484331) (lf 16980484331)) (node (lf 3326247) (lf 909808493958610964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 909824986633027634) (lf 10134560903)) (node (lf 58827026571307) (lf 136354475212824) (lf 58827026571307) (lf 58827026571307)) (node (lf 102158438020456222141603906) (lf 8043744292016778559552) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 122610311299164) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301723143) (lf 1335320) (lf 5301723143) (lf 5301723143)) (node (lf 7852204085) (lf 16107044908) (lf 7852204085) (lf 7852204085)) (node (lf 68725718605909) (lf 1135030266030424154) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599029) (lf 7748461248061741924360) (lf 16980599029) (lf 16980599029))) (node (node (lf 3691192343) (lf 136354475565176) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 16107044948) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 1098955282677751820) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 891789697402585100) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 360472) (lf 270359) (lf 270359)) (node (lf 57729796874311) (lf 8043600170231632674868) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194287) (lf 1062972119552196658) (lf 16175194287) (lf 16175194287)) (node (lf 3473719) (lf 1098959680724336660) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205143287027277830) (lf 3260781) (lf 909828285167910968) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 900805692213264412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 123158724771912) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393785) (lf 7305541231908302716936) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10035172900632860393480) (lf 12886237248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218653) (lf 666607518017028104) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 8707773004689676255240) (lf 1007735) (lf 1007735))) (node (node (lf 31338296188937) (lf 109960827043856) (lf 31338296188937) (lf 31338296188937)) (node (lf 138551351476380) (lf 138554572243056) (lf 138551351476380) (lf 138551351476380)) (node (lf 13282196226605860044872) (lf 81370840555540) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522833) (lf 8707854071681992327180) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 100059182366744) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 8043744285419708792884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 1004413780866187334) (lf 17248952557) (lf 17248952557)) (node (lf 3211591) (lf 8707755006783841157158) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 1062940778772955174) (lf 90117)) (node (lf 1826967) (lf 15032746008) (lf 1826967) (lf 1826967)) (node (lf 15772377291) (lf 7084387493895012302902) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251))) (node (node (lf 109960357789828) (lf 3457393) (lf 990893079265935416) (lf 109960357789828)) (node (lf 11745419407) (lf 1008905283046899740) (lf 11745419407) (lf 11745419407)) (node (lf 1531287650685304852) (lf 9150566955237920948296) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 13872528070710259515448) (lf 630578721601978376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731940489) (lf 14362632278) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 891787499385962504) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1062924286098538504) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345582600) (lf 15033565200) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1581247) (lf 123157382332460) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 1098959680724262932) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 6789149498030877360148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3293521) (lf 891806191687614506) (lf 1335435)) (node (lf 15101075617) (lf 900825483422728216) (lf 15101075617) (lf 15101075617)) (node (lf 61028331806795) (lf 1135030263614505014) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306159701) (lf 1062960569982378058) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 3219847) (lf 1098987168514834502) (lf 13624270987)) (node (lf 16107700368) (lf 927827290783072284) (lf 16107700368) (lf 16107700368)) (node (lf 16711950551) (lf 8855419053356566134862) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 747672310303211528) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 927841589735833654) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1098953083654496264) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8117234002149041668108) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 8043681215233716191248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 123158724673580) (lf 680003) (lf 680003)) (node (lf 62129722712109) (lf 990896932522786854) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490079) (lf 7748461254658811691028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1098971775352242218) (lf 1105927)) (node (lf 100617059360903) (lf 1080977167783411736) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843385361) (lf 9298059838636526469184) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028069) (lf 134148203995216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246859) (lf 10939924496) (lf 1098993765584617552) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 1135030261869674524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439131) (lf 136354475212884) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 6789203534629336137736) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 83418980840616371454885892) (lf 1135020366734786638) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 893029) (lf 76971183169548) (lf 893029) (lf 893029)) (node (lf 9482761497348356702400) (lf 9002776796880513089548) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14832345243) (lf 9150566924451595370512) (lf 14832345243) (lf 14832345243)) (node (lf 113812943986823) (lf 136354475212844) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399416036) (lf 1062942977796333610) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457327) (lf 81370840432660) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1062947375842721842) (lf 11208417415)) (node (lf 837765199679471754) (lf 102265050841116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 1117015865776078912) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 129749620686943) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 10940022812) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 11677630510) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567303803656110108) (lf 105013293342740) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17249050869) (lf 7453376393276635529224) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642899) (lf 9663873040) (lf 14429642899) (lf 14429642899)) (node (lf 12550840477) (lf 131955757547606) (lf 12550840477) (lf 12550840477)) (node (lf 1108016365720617126) (lf 1004400583371014164) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293449) (lf 909804097522712588) (lf 3293449) (lf 3293449))) (node (node (lf 516123) (lf 12885426200) (lf 516123) (lf 516123)) (node (lf 1477237857281687560) (lf 9150449850652492824628) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040714415) (lf 1004411580903374904) (lf 16040714415) (lf 16040714415)) (node (lf 3473723) (lf 765703203097755686) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 801734197529428010) (lf 155655)) (node (lf 1318945) (lf 819754091852234776) (lf 1318945) (lf 1318945)) (node (lf 1810635) (lf 8855301946572114755638) (lf 1810635) (lf 1810635)) (node (lf 16577896691) (lf 1062958370959122502) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 3178869) (lf 945857083797553208) (lf 1006739467)) (node (lf 131403384971407) (lf 7600923335263932383260) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 963883575726997582) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 6272559592575707807752) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 15033876534) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 74773166686216) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 9002956938666584981512) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 900799095143497744) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 102260219002924) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 765693305882492948) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3227987) (lf 8707773023381373927466) (lf 872488965)) (node (lf 1466531) (lf 1116998268757737496) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1008919578711539770) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306044981) (lf 115454224498751) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 1062958370959196230) (lf 7453250302387237781643)) (node (lf 11289920813158069854226) (lf 9150512887853136592924) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 15034138824) (lf 1117015866715603022) (lf 15034138824) (lf 15034138824)) (node (lf 16980599027) (lf 8707610875103090622472) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 981890282822516800) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 117660629778496) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 860278797688422412) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 6272640659568023879692) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 7896134284241535614992) (lf 18143888187405) (lf 18143888187405)) (node (lf 15302459524) (lf 123159127375916) (lf 15302459524) (lf 15302459524)) (node (lf 13429788193594314408036) (lf 1062940778773078054) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227941) (lf 9002839851673342902292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 8117396152626348228658) (lf 4764803079)) (node (lf 819750800901554310) (lf 15033073688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271052884099088) (lf 1008919579114192960) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135043461982863588) (lf 115455701016658) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 89619862028304) (lf 129749620686928) (lf 702640716170477700)) (node (lf 3825639475) (lf 12885426220) (lf 3825639475) (lf 3825639475)) (node (lf 138003407855771) (lf 9150566962934502342742) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619436) (lf 7748434226463977652232) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 810733704834072708) (lf 138549404860500) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824091) (lf 119860592590926) (lf 12550824091) (lf 12550824091)) (node (lf 2007269) (lf 1004418175020449804) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 9002812825677532119052) (lf 3219847) (lf 3219847))) (node (node (lf 14832378013) (lf 1135030261064368144) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 123156979941422) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 1004411580500721714) (lf 7584211023) (lf 7584211023)) (node (lf 3195187) (lf 945837292588253204) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3228009) (lf 9003074055346641010738) (lf 1122313)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133055538446547) (lf 8043708267617806041160) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880247) (lf 1099008059235991647) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 123156242333724) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 138550143057966) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218715) (lf 105015709261880) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549869) (lf 891787499989942280) (lf 16980549869) (lf 16980549869))) (node (node (lf 963870385950048390) (lf 8043483056850111528976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123829) (lf 131956025983066) (lf 16980123829) (lf 16980123829)) (node (lf 62129454227529) (lf 1004413777510744084) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260685) (lf 76972793921548) (lf 3260685) (lf 3260685))) (node (node (lf 516111) (lf 14362001432) (lf 516111) (lf 516111)) (node (lf 1646729) (lf 927840484922605620) (lf 1646729) (lf 1646729)) (node (lf 70926084186217) (lf 1004418177973239864) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408193) (lf 7305739406784581795878) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 828755795293700138) (lf 1106053)) (node (lf 2214797329) (lf 1116991671687872536) (lf 2214797329) (lf 2214797329)) (node (lf 14832722061) (lf 8043681236124437119030) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 111057050402890) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033287691) (lf 3252619) (lf 1062950674377801784) (lf 5033287691)) (node (lf 16174817455) (lf 1008911880116764700) (lf 16174817455) (lf 16174817455)) (node (lf 14430134471) (lf 1117005965339295822) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283577) (lf 7453151213295266594824) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570256915) (lf 900818892459933748) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 105565599039546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564941984) (lf 990866690986729480) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 1062924286098735112) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 7379508356586416799760) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865320480) (lf 105558753935404) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943819) (lf 1004411579695415334) (lf 16040943819) (lf 16040943819)) (node (lf 3440925) (lf 9002776801278559600660) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3424597) (lf 1062942977796210730) (lf 106501)) (node (lf 160535408967684) (lf 981894675969933336) (lf 160535408967684) (lf 160535408967684)) (node (lf 131405532684431) (lf 1008926175781404730) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389300) (lf 120952655151184) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 24740957888517) (lf 3359103) (lf 990902974870585418) (lf 24740957888517)) (node (lf 133602945179827) (lf 1080949679992766492) (lf 133602945179827) (lf 133602945179827)) (node (lf 16644833480) (lf 9298276019115222040654) (lf 16644833480) (lf 16644833480)) (node (lf 16846315739) (lf 7305676339897124077576) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 123158725419080) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297269) (lf 136352327729216) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925283) (lf 1004396184787566604) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 747674510937079820) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127537679366701088780) (lf 123154966675472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 136347495596076) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314358828) (lf 1004411579963850794) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162407) (lf 891794097059708948) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3293533) (lf 891810588123512882) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 123159932780568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757764691) (lf 981890277923520576) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980596) (lf 1098993765584724050) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 1116982327450206224) (lf 1062964968028962898) (lf 5301739535)) (node (lf 7852171315) (lf 14362001452) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029609626) (lf 1135030265761988694) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498824900700) (lf 7305739390291907379208) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 810733704834072708) (lf 1080983764853276739) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16845856923) (lf 14362001492) (lf 16845856923) (lf 16845856923)) (node (lf 7047274567) (lf 122604942589964) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 828739304229896204) (lf 3293443) (lf 3293443))) (node (node (lf 14832345229) (lf 927827290380009496) (lf 14832345229) (lf 14832345229)) (node (lf 1035945575462789254) (lf 9298140893534214635566) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194347) (lf 97863514972210) (lf 16175194347) (lf 16175194347)) (node (lf 3424565) (lf 8707854076080038838292) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 891813888269008952) (lf 9739988966106397196292)) (node (lf 7315234829) (lf 136349911810076) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970954113170) (lf 9298086864632337252424) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150697582724241866934) (lf 6272523563778688778248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 12080930868) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476296319124) (lf 113261777895476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766813) (lf 134153237332063) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 7748542312855034740744) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 98965710602256) (lf 18143619751945) (lf 18143619751945)) (node (lf 138551351525556) (lf 16644833400) (lf 138551351525556) (lf 138551351525556)) (node (lf 13282196226605860044900) (lf 945837291984273428) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 945832894541742092) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 16643981336) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 981883680853753908) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242064) (lf 1062972119954849848) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3522881) (lf 9002839861568947552294) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 9002839863767970807850) (lf 1138823)) (node (lf 12953329821) (lf 981884780365135896) (lf 12953329821) (lf 12953329821)) (node (lf 1941645) (lf 8855401025763917086774) (lf 1941645) (lf 1941645)) (node (lf 16309182643) (lf 990902975072010314) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 3449251) (lf 945864778902536262) (lf 10403029131)) (node (lf 16107700398) (lf 8043681221830785957916) (lf 16107700398) (lf 16107700398)) (node (lf 14430036119) (lf 8855401038958056620110) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 666607518621007880) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 981883685752750132) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 119859250413626) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 122604674154504) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 6567707499954620760076) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 1008908580776525840) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 1116998268757737516) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 105014501179430) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 9002812830075578630164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122437) (lf 3408215) (lf 990885383489945642) (lf 1122437)) (node (lf 56628003266567) (lf 1135017065582231576) (lf 56628003266567) (lf 56628003266567)) (node (lf 1071978770998018190) (lf 7896107289032050409536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187076642734132) (lf 14966128720) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9887652997285959254020) (lf 3506559) (lf 1062960569982451786) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 1008926173768138780) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398212635) (lf 123159932780628) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 8117333079141820743688) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 981897979403911246) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 117661166649416) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315726437) (lf 891789698409218060) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 7305676342096147333132) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164982626875768844) (lf 1008923973939544080) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217821732469624815622) (lf 1117010363385823276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091621) (lf 990885382885965866) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162411) (lf 8117477200926966628372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 9002920932959310135346) (lf 11208302727)) (node (lf 32438747488267) (lf 138553498501144) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 1008923977160769600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 1062970465587028060) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 105564055535640) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 16643981356) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 9150666044325327929434) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599021) (lf 8117396129536604045320) (lf 16980599021) (lf 16980599021))) (node (node (lf 5838675991) (lf 138553498820732) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 16643981396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 1099000914021089292) (lf 16040911015) (lf 16040911015)) (node (lf 3457287) (lf 891789699013197836) (lf 3457287) (lf 3457287))) (node (node (lf 270351) (lf 11677319192) (lf 270351) (lf 270351)) (node (lf 44535120453641) (lf 1008906384169156660) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823)) (node (lf 3506487) (lf 9003074038853966594068) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205143287027277828) (lf 3342701) (lf 8117477220718175928376) (lf 9740205143287027277828)) (node (lf 11142328850567594819598) (lf 85767544471580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 1135017065582329928) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 7453115184498247565320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035389081661512728588) (lf 13423108168) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 15033860148) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 1004384089891045384) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 9002920909869565952008) (lf 1007727) (lf 1007727))) (node (node (lf 10330320810210796666888) (lf 113259361976336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 138555109113976) (lf 532543) (lf 532543)) (node (lf 13282196226605860028488) (lf 122605479460884) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178773) (lf 9003001976861882023948) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 109955994976280) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1008923976355463220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 108858027147334) (lf 140753663541484) (lf 140753663541484)) (node (lf 3227975) (lf 909818389563260966) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3539273) (lf 1098969576328790054) (lf 155653)) (node (lf 1564815) (lf 136347495268376) (lf 1564815) (lf 1564815)) (node (lf 14698504331) (lf 7600923349557583544374) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 1004423676470984774) (lf 7852679219) (lf 7852679219))) (node (node (lf 109960827576454) (lf 3482023) (lf 101162049732664) (lf 109960827576454)) (node (lf 16040452263) (lf 8855247889082935050268) (lf 16040452263) (lf 16040452263)) (node (lf 1531287651155091476) (lf 9298140907827865796680) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 13872496543863466164280) (lf 8707493781512778776584) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805715085) (lf 14631067738) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1004411577682149384) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1098953083654373384) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 131951059927056) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 864791188308672556) (lf 1564859) (lf 1564859)) (node (lf 7449960523) (lf 1099000914557960212) (lf 7449960523) (lf 7449960523)) (node (lf 3408153) (lf 747678907372978196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3342673) (lf 8707755008982864412714) (lf 1335443)) (node (lf 1008911880453062800) (lf 927847081589604376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 61028331806791) (lf 1008911882130030650) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329415253) (lf 1062972121162809418) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476885643) (lf 3375485) (lf 945864780378947654) (lf 11476885643)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 16711868617) (lf 9150566958536455831630) (lf 16711868617) (lf 16711868617)) (node (lf 8255266907) (lf 7748380183268449107976) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 1099000913752653832) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 666609717644263436) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 1008916277358034960) (lf 1286173) (lf 1286173)) (node (lf 1876169) (lf 1117002666804314156) (lf 1876169) (lf 1876169)) (node (lf 68726792478765) (lf 1004423674323501094) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522847) (lf 8117396136133673811988) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 9003074050948594499626) (lf 1006706695)) (node (lf 127005875364007) (lf 1117005965339246616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884099144) (lf 927847081992372288) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139104933028021) (lf 134155384815696) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321394720901) (lf 864780748316999696) (lf 120953259130960) (lf 86321394720901)) (node (lf 8929061900174174208146) (lf 11677319212) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139083) (lf 138553498501204) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 7305712368694143107080) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980840616371656237060) (lf 15033720916) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751532957909018) (lf 138551887888456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 958565) (lf 76972189941772) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 6789203536828359393292) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 9298140877041540218896) (lf 10805813397) (lf 10805813397)) (node (lf 127008023060679) (lf 138553498501164) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1062972119015325738) (lf 1957999) (lf 1957999)) (node (lf 3506479) (lf 1062930883168305172) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 1098976173398556722) (lf 13355901063)) (node (lf 1053944579064422562) (lf 109961632350236) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 1135030264285593664) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 129757338239080) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 810737553593761820) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 15033810990) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567320846287716380) (lf 122606687084582) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050861) (lf 891787498379329544) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282159239) (lf 123154966183952) (lf 12282159239) (lf 12282159239)) (node (lf 16980074677) (lf 136353804124246) (lf 16980074677) (lf 16980074677)) (node (lf 66528037642343) (lf 891794096455729172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 9002920912068589207564) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 13422362648) (lf 778267) (lf 778267)) (node (lf 1646791) (lf 8043681235024925491252) (lf 1646791) (lf 1646791)) (node (lf 8855513644349823500462) (lf 1004413779926663224) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506491) (lf 8707628905994274553894) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3260747) (lf 9002812842170206535722) (lf 548871)) (node (lf 2214830105) (lf 864790088797028376) (lf 2214830105) (lf 2214830105)) (node (lf 1941707) (lf 9150449851752004452406) (lf 1941707) (lf 1941707)) (node (lf 16846332147) (lf 1062972120894373958) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812045835) (lf 3277173) (lf 990893080071340088) (lf 1812045835)) (node (lf 131403384938639) (lf 864776895999770652) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 981897974504915022) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775554745) (lf 6567707497755597504520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 16644333688) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 122604673957896) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 990866691792273416) (lf 2105535) (lf 2105535))) (node (node (lf 3959644171) (lf 79170474704912) (lf 3959644171) (lf 3959644171)) (node (lf 1441187619047669792) (lf 123157785034796) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603)) (node (lf 3522841) (lf 8117333085738890510356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 945849385739747370) (lf 1409359877)) (node (lf 160532187676676) (lf 927851479636181016) (lf 160532187676676) (lf 160532187676676)) (node (lf 100949364644900102929432590) (lf 123157785247802) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 115455096930384) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155085) (lf 3473789) (lf 1098987168515031110) (lf 1155085)) (node (lf 11289920815357093109778) (lf 963856087936303132) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16644833494) (lf 1135030265225117774) (lf 16644833494) (lf 16644833494)) (node (lf 16980599019) (lf 9002758780282980319240) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074131) (lf 1080969474624847936) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 119859653066816) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 747674510333100044) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 6789149493632830849036) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521677) (lf 8043708236831480463376) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630279) (lf 117653516222508) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 1062972118746890278) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260709) (lf 7453376399873705295892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 828760194950823986) (lf 2617368583)) (node (lf 1035927981531652258) (lf 981902372551442456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1513271052884049936) (lf 8855365002464456196160) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 9298276040563618513076) (lf 122609640210514) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1171471) (lf 963859940119330832) (lf 134148204068944) (lf 1171471)) (node (lf 31339638579221) (lf 13422362668) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 9298140915524447191126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 8117369107938839773192) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85771907383428) (lf 1080981569252753494) (lf 85771907383428) (lf 85771907383428)) (node (lf 16845856947) (lf 15034073166) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907))) (node (node (lf 10537312397) (lf 10469212184) (lf 10537312397) (lf 10537312397)) (node (lf 1035945575865450695) (lf 8043744282121173909550) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584210991) (lf 1004413779524010034) (lf 7584210991) (lf 7584210991)) (node (lf 3227955) (lf 8707809040083765051412) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 891813886658396216) (lf 13745036271623)) (node (lf 3020251149) (lf 119857237147676) (lf 3020251149) (lf 3020251149)) (node (lf 119861130453138) (lf 1008919579651063880) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577781975) (lf 1099008066416705644) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1080953531236483100) (lf 13892968591) (lf 13892968591)) (node (lf 12416622741) (lf 100067638165556) (lf 12416622741) (lf 12416622741)) (node (lf 123709890977949) (lf 122608834625599) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549853) (lf 8707754990291166740488) (lf 16980549853) (lf 16980549853))) (node (node (lf 13745439023113) (lf 1008892088101863440) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123805) (lf 136354072559706) (lf 16980123805) (lf 16980123805)) (node (lf 66527500738633) (lf 81369229680660) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293453) (lf 1062926485121794060) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 14630469656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 7896134304032744914996) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 1004423675531460664) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440961) (lf 828753596270444582) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 8117396148228301717546) (lf 1138821)) (node (lf 4362346521) (lf 864791188308672536) (lf 4362346521) (lf 4362346521)) (node (lf 15906463885) (lf 7896134305132256542774) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 122609103142986) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033385995) (lf 3375481) (lf 1098979471933636664) (lf 5033385995)) (node (lf 16174669969) (lf 8855301932278463594524) (lf 16174669969) (lf 16174669969)) (node (lf 16577650899) (lf 1135020364117213262) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 666607517010395144) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570453523) (lf 927840490224205876) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 109963645616186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 990866691188293640) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 1098953083654569992) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 810727103401459728) (lf 12550643867) (lf 12550643867)) (node (lf 1581241) (lf 963875879145439276) (lf 1581241) (lf 1581241)) (node (lf 16040943787) (lf 909832139229970470) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 6789203541226405904404) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3490133) (lf 1098971775352045610) (lf 172037)) (node (lf 1315106070263595012) (lf 123158724673560) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1071978770998051014) (lf 9150566947541339553850) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582258228) (lf 122610311200848) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 111057654382666) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 1134992876326518812) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 981902372551442516) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 7453250292487068925960) (lf 16846315707) (lf 16846315707))) (node (node (lf 29138736029701) (lf 1080973872671359048) (lf 29138736029701) (lf 29138736029701)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 801717705861644300) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 8707610877302113878028) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626875818004) (lf 1080943082922999824) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768226848834) (lf 138546787287084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091627) (lf 1004413778987139114) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211559) (lf 8707754996888236507156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79187223900077411688054791) (lf 3342685) (lf 8707755013380910923826) (lf 79187223900077411688054791)) (node (lf 1400875) (lf 1117012562409111576) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 123158187900992) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982748852) (lf 1099000918718709842) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5301723147) (lf 1134996725959720976) (lf 1062970465587101788) (lf 5301723147)) (node (lf 64324987412501) (lf 14630469676) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 1080987070501879898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 7453313342881852227592) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966516703364) (lf 1117012562409111619) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 14630469716) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 1062926485121916940) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 8707691942095406694412) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 123155771523096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442438) (lf 6863008549512073887796) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194343) (lf 122607492726834) (lf 16175194343) (lf 16175194343)) (node (lf 3359031) (lf 9003001981259928535060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 8707755016679445807160) (lf 9740205138888510980100)) (node (lf 1351139264859291660) (lf 138548935098396) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 64327672045651) (lf 963880277192114248) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 6567671468958578475016) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 12215148598) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 12080283700) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 630578720997998600) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 8117477194329896861704) (lf 1056887) (lf 1056887))) (node (node (lf 31338296188949) (lf 102264245534736) (lf 31338296188949) (lf 31338296188949)) (node (lf 138551351525532) (lf 16913268860) (lf 138551351525532) (lf 138551351525532)) (node (lf 13282160193960349040712) (lf 1004418175557320724) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457297) (lf 9002956940865608237068) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 16912449560) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 123157382594612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323209296) (lf 1098979471933562936) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3547567) (lf 891803991053746214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 7453376411968333201450) (lf 1204359)) (node (lf 15100813469) (lf 123157516566552) (lf 15100813469) (lf 15100813469)) (node (lf 129757137682572) (lf 1008926175512969270) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224480056519836713138) (lf 1004423676739420234) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 3506553) (lf 990900775847329862) (lf 11476770955)) (node (lf 16107552912) (lf 1008916278163341340) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 9150548944137946316878) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 8707529810309797806088) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 123157383241780) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 15033909306) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 1062924286098661384) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 6789068428839538032652) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 8043645186436697161744) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 927851479636181036) (lf 17248559289) (lf 17248559289)) (node (lf 9224444023324234301610) (lf 122606687223846) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 7305739396888977145876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 8707854088174666743850) (lf 10000375941)) (node (lf 1324087980348203014) (lf 113255335444504) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 62127843434569) (lf 8043681241621995257920) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028083) (lf 129749620490303) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997286160605188) (lf 3539327) (lf 990907372917112912) (lf 9887652997286160605188)) (node (lf 133603213598867) (lf 9150566931048665137180) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 1080983764853276756) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 765686710423339016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 123159128072270) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136351858475188) (lf 119860189937736) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852597349) (lf 1004411577950584844) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 765688907835981836) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361557) (lf 8855401004873196158992) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 123159932780588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 1004423674591936554) (lf 16175177957) (lf 16175177957)) (node (lf 3309867) (lf 9002920916466635718676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 945853783786258482) (lf 13355786375)) (node (lf 10994736874783114616842) (lf 10469343260) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 102158438002440724053245970) (lf 8855401031261475225664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 1062972122370768988) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 113260637044760) (lf 9731956875) (lf 9731956875)) (node (lf 7852171285) (lf 16912449580) (lf 7852171285) (lf 7852171285)) (node (lf 68725718605853) (lf 1117024664016584816) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 828737105206640648) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838659591) (lf 1117024659922944112) (lf 5838659591) (lf 5838659591)) (node (lf 12953542837) (lf 16912449620) (lf 12953542837) (lf 12953542837)) (node (lf 16577781959) (lf 860278798225293332) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 8707754992490189996044) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 12080021528) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 9150404814656219037748) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1099000916571226162) (lf 16040943791) (lf 16040943791)) (node (lf 3277113) (lf 6789167522324991524902) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 909828286778523704) (lf 79174032212100)) (node (lf 11745452199) (lf 123155771654172) (lf 11745452199) (lf 11745452199)) (node (lf 1531287651155091538) (lf 8043744296414825070664) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 70926621122617) (lf 630578719991365640) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035389081661512728584) (lf 13825761358) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 860278797419986952) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 945830694042075144) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598996) (lf 9664364560) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 819754091852234796) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 1062930883168428052) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 1062926485121990668) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 5637505048) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 1008926175378751540) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 122608834707526) (lf 1990771) (lf 1990771)) (node (lf 3260743) (lf 945847186716491814) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 1062940778773151782) (lf 548869)) (node (lf 1826959) (lf 138546786959384) (lf 1826959) (lf 1826959)) (node (lf 129206509461643) (lf 8043645207327418089526) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332435) (lf 108858631249990) (lf 8255332435) (lf 8255332435))) (node (node (lf 109960827576452) (lf 3506545) (lf 1062950674377605176) (lf 109960827576452)) (node (lf 96218744414351) (lf 8043600157037493141532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1080987069293920328) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 9002641686692668473352) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805715081) (lf 1835171) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 113261912113206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 909801897895477256) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 8117513223126915891208) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 136349106503696) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 963870381587218476) (lf 1564855) (lf 1564855)) (node (lf 8255266891) (lf 860280998456541222) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 729663413244969092) (lf 3162451) (lf 909820588586516522) (lf 729663413244969092)) (node (lf 1368227) (lf 981890277923356696) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 900822185693216826) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 1098989367538212938) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 3391869) (lf 990900776652734534) (lf 13624369291)) (node (lf 11289668611578937106450) (lf 1008919576698273820) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16711950537) (lf 9298140911126400680014) (lf 16711950537) (lf 16711950537)) (node (lf 8255266875) (lf 8117315064743311228936) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161436819) (lf 105564055699520) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 113262583201856) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 8707529812508821061644) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 9150485859658302554128) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646725) (lf 1135017065582231596) (lf 1646725) (lf 1646725)) (node (lf 62129722662957) (lf 105014501376038) (lf 62129722662957) (lf 62129722662957)) (node (lf 3178789) (lf 828743702276407316) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 7453313365971596410930) (lf 1543577607)) (node (lf 127005338427527) (lf 1135020364117164056) (lf 127005338427527) (lf 127005338427527)) (node (lf 1513254010252492816) (lf 7896134310629814681664) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905641205941) (lf 990907373118521426) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731940485) (lf 900809545336029200) (lf 1062970465587003472) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 12080021548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 1008926177660452950) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 7453286321284087955464) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516339626131) (lf 131952334995540) (lf 99516339626131) (lf 99516339626131)) (node (lf 11585104751532957843482) (lf 13825114190) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443613413) (lf 122604942393356) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 7305712370893166362636) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 1080987065535823888) (lf 121506840682645) (lf 121506840682645)) (node (lf 118210990497927) (lf 6715425586424339398702) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 1098971775352168490) (lf 7584211051) (lf 7584211051)) (node (lf 3522863) (lf 1098959680724140052) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1062947375842918450) (lf 13356032135)) (node (lf 1053937981793255562) (lf 113260167282716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 927851480038883400) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 134148204068959) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 864780749122306076) (lf 13892706443) (lf 13892706443)) (node (lf 12148170901) (lf 131953073193006) (lf 12148170901) (lf 12148170901)) (node (lf 12839492372788973043740) (lf 105014769737770) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050845) (lf 7748524298456525225992) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429642887) (lf 85771570872336) (lf 14429642887) (lf 14429642887)) (node (lf 16980074653) (lf 138552827412566) (lf 16980074653) (lf 16980074653)) (node (lf 66527500755017) (lf 1004411578487455764) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178765) (lf 945832893065330700) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 13825064984) (lf 188431) (lf 188431)) (node (lf 13490512009) (lf 1008916279773954100) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 101160438980664) (lf 1974385) (lf 1974385)) (node (lf 3350935) (lf 801731998506172454) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 7305739408983605051434) (lf 155659)) (node (lf 2214830097) (lf 123157382332440) (lf 2214830097) (lf 2214830097)) (node (lf 1663117) (lf 900819986669961270) (lf 1663117) (lf 1663117)) (node (lf 16443662547) (lf 1098987168514957382) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 3309941) (lf 8707854095871248138296) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 7896071240443822080028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 123159127425102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 6789068426640514777096) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821469) (lf 945830694914506760) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 8707854069482969071624) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 123154966347792) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320504) (lf 900825483422728236) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 765693307493105684) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73733) (lf 3293523) (lf 990885382684540970) (lf 73733)) (node (lf 160535408967724) (lf 109956800512024) (lf 160535408967724) (lf 160535408967724)) (node (lf 131405532717255) (lf 1135009369000935482) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 122609640030288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957888523) (lf 3506557) (lf 9003074066341757288518) (lf 24740957888523)) (node (lf 102816619602099) (lf 981870486714220572) (lf 102816619602099) (lf 102816619602099)) (node (lf 16644751560) (lf 9150666037728258162766) (lf 16644751560) (lf 16644751560)) (node (lf 16980599003) (lf 6567806576947399835656) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801122323) (lf 1135012670153392192) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511308769138242387992) (lf 15033958464) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1892515) (lf 1004393985764278284) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 7305658327697637818380) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 1008919575892967440) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 15033073708) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314407980) (lf 1098983323579875366) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309861) (lf 891794095449096212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 8707691962986127622194) (lf 4764852231)) (node (lf 1035923583015338118) (lf 123159664312344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 9150512907644345892928) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 1062964968028889170) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1140973579) (lf 981874338628845584) (lf 1099008059235991632) (lf 1140973579)) (node (lf 64325255864371) (lf 13825065004) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 1080987070233444438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553884) (lf 8707664918298619166728) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 98966516703378) (lf 123159933378650) (lf 98966516703378) (lf 98966516703378)) (node (lf 12550758555) (lf 136353267253326) (lf 12550758555) (lf 12550758555)) (node (lf 7449944167) (lf 1004423672578670604) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 7453313345080875483148) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 85764859985944) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583378350214) (lf 1008923975952810030) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7449960527) (lf 97862910869554) (lf 7449960527) (lf 7449960527)) (node (lf 3309875) (lf 9002956945263654748180) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 7748524324844804292664) (lf 40133315338247)) (node (lf 7315234859) (lf 15033663516) (lf 7315234859) (lf 7315234859)) (node (lf 133055269986450) (lf 8855365006862502707272) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577781943) (lf 5460866824533992112136) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 1335340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 105565196386356) (lf 16443187381) (lf 16443187381)) (node (lf 16980353243) (lf 115461539487826) (lf 16980353243) (lf 16980353243)) (node (lf 16980484317) (lf 9002902895471056437256) (lf 16980484317) (lf 16980484317))) (node (node (lf 31337759301653) (lf 9297861653864642740240) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980025501) (lf 138553095848026) (lf 16980025501) (lf 16980025501)) (node (lf 66528037642313) (lf 81370236452884) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326221) (lf 1098955282677628940) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 1835032) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 8043708256622689763380) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084153425) (lf 101162049855544) (lf 70926084153425) (lf 70926084153425)) (node (lf 3473729) (lf 8117396146029278461990) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 828755796904312874) (lf 1204357)) (node (lf 4362346513) (lf 900819985864507416) (lf 4362346513) (lf 4362346513)) (node (lf 1941725) (lf 1008919578443104310) (lf 1941725) (lf 1941725)) (node (lf 16846315731) (lf 945866978798223434) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 3408249) (lf 9003074058645175894072) (lf 5033517067)) (node (lf 16174817425) (lf 7600959364060951412764) (lf 16174817425) (lf 16174817425)) (node (lf 14430134423) (lf 8043744299713359953998) (lf 14430134423) (lf 14430134423)) (node (lf 17249018041) (lf 7748299118475156291592) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659219) (lf 98966985932852) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 113262180548666) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 1004423672310235144) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9003074032256896827400) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 1008905282241593360) (lf 14698127515) (lf 14698127515)) (node (lf 1581217) (lf 123158187737132) (lf 1581217) (lf 1581217)) (node (lf 16846250187) (lf 1004413778718703654) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 7305712375291212873748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 945849387216158762) (lf 9463472261)) (node (lf 1368103) (lf 1080973869248479256) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 1080987068354396218) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434528969722038816768052) (lf 6979977279) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 1062960569982255178) (lf 9887652990688889487364)) (node (lf 133603213615283) (lf 8043744272225569259548) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 123159664312404) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 765686708812726280) (lf 16846250203) (lf 16846250203))) (node (node (lf 46730922074117) (lf 113260637093966) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184565) (lf 113263120072776) (lf 136902151184565) (lf 136902151184565)) (node (lf 1089999768121016482) (lf 1004400582834143244) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17249018097) (lf 9002758782482003574796) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875817996) (lf 1134986279256752144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98530627489893313900199942) (lf 981902372551442476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177963) (lf 93464864358442) (lf 16175177963) (lf 16175177963)) (node (lf 3309863) (lf 9002902902068126203924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9002902918560800620594) (lf 9597689991)) (node (lf 32438747504683) (lf 131956428636184) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026183699) (lf 1135012667535818816) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147507) (lf 120953259155548) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239495) (lf 89620666875928) (lf 1099008059235991656) (lf 3154239495)) (node (lf 3825639445) (lf 1835052) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 1117015867520909402) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 828737103596027912) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 131956429054064) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1835092) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 1062972117002059788) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 9002839847275296391180) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 1080949679992307736) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 7084369478396991160372) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 1062947375842844722) (lf 16175194319) (lf 16175194319)) (node (lf 3424567) (lf 1062930883168501780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 9002902921859335503928) (lf 9740205143286557491204)) (node (lf 1433647) (lf 810733698323677212) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 981894675970031688) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 6789032397843495747592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361882121) (lf 12483584058) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 117659824472116) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101304989) (lf 1004379691844468744) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 909801898499457032) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 105562780467216) (lf 31337759285257) (lf 31337759285257)) (node (lf 138550948823196) (lf 136355548954736) (lf 138550948823196) (lf 138550948823196)) (node (lf 13282196222757368004680) (lf 1004423673115541524) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490065) (lf 990868890815528972) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 98959536521240) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 1080962874132299828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 909835982755938374) (lf 16175194349) (lf 16175194349)) (node (lf 3162439) (lf 8117459196424061763622) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 891806190077001770) (lf 1335431)) (node (lf 12953329809) (lf 1116992771199516696) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 111057654505546) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 3539321) (lf 108858631127110) (lf 13624254603)) (node (lf 131954281660560) (lf 9150485866255372320796) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 9298122896727891165262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 9002677715489687502856) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 1080962877555081268) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 1062972116733624328) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 666609716033650700) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1008911879311458320) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 109956800512044) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 945860936248999974) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155205) (lf 3473751) (lf 9003001993354556440618) (lf 1155205)) (node (lf 1324114368627269638) (lf 963883575726948376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535523123217) (lf 8855337980866691924032) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320629) (lf 129749620613200) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321394720907) (lf 89619861536784) (lf 115455700910160) (lf 86321394720907)) (node (lf 6863008549520194945170) (lf 1080987066341130268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 1117012562409111636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 8707628889501600137224) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371656237074) (lf 1080977171206242382) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136352328261814) (lf 15034024008) (lf 136352328261814) (lf 136352328261814)) (node (lf 860261) (lf 909804096918732812) (lf 860261) (lf 860261)) (node (lf 17248952513) (lf 8117333081340843999244) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230805) (lf 1008926172962832400) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 1117012562409111596) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517101) (lf 93465468461098) (lf 16980517101) (lf 16980517101)) (node (lf 3457325) (lf 945837291111841812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 990889780731052082) (lf 11208351879)) (node (lf 10994736881380184383498) (lf 98966515908636) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 102158438020455122562727954) (lf 1008926176184057920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 1098999263142862940) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 15033720856) (lf 9731956871) (lf 9731956871)) (node (lf 11363716797751741530132) (lf 109962840309806) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 1135039062526099568) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 8707691939896383438856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 1135039058432458864) (lf 5838921751) (lf 5838921751)) (node (lf 12953542813) (lf 119861129461846) (lf 12953542813) (lf 12953542813)) (node (lf 16577781927) (lf 1004393986301149204) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 9002902897670079692812) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 12214255640) (lf 221207) (lf 221207)) (node (lf 57729796874249) (lf 7600923348458071916596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 891813885987250232) (lf 16040911055) (lf 16040911055)) (node (lf 3359035) (lf 7305676356389798494246) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3375473) (lf 9002920936257845018680) (lf 900799099506311300)) (node (lf 11745452175) (lf 1008901984511967260) (lf 11745452175) (lf 11745452175)) (node (lf 1531274456545771540) (lf 1008926176720928840) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 66528306077753) (lf 7748263089678137262088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956877) (lf 1335380) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 136351522422836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1004393985495842824) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 990866690986868744) (lf 974959) (lf 974959))) (node (node (lf 10330428896601853558792) (lf 117657408552976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 900818886352863276) (lf 516151) (lf 516151)) (node (lf 8255283307) (lf 1062972117538930708) (lf 8255283307) (lf 8255283307)) (node (lf 3293461) (lf 1098955282677825548) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 117653515894808) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 1080987067951743028) (lf 15772278987) (lf 15772278987)) (node (lf 7986913395) (lf 945864779774967878) (lf 7986913395) (lf 7986913395)) (node (lf 3293511) (lf 990883183661285414) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p35264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e645a8838902722d440947df916a1f7a3eac8b50fa921f643e888c90a321f442847dd90fa1f72427c893109d207e449881e9017224c405476991261da240ec8a310391e9645087a48e8b22843a248279142209a381c8bd0e05219645b870290c722ec381486191721c0a42fc8b30e051486430852090bb217c290485b90ba14823d2c85b0a411e8e43285208f43218c29041ed8f4607b23cfc7a103d91e6e3d281ec8eb71e7c0f647578f3607b202ac75b00a900463ab80108ea71d4c008474f8e9e00423a6c74d00211d263a480108e8b1d14008434586fa0d121a3c37d068d12fe28084be891b140c246448f8a06123a248c503092110b6282842c87eb0e841fa43f987420fe21f9c3a107e5117e1d1845ea31b08a48dd41558a1205528bfc227231945762b0915c848f16248bf40e981d2091a8b0c61b22c144ae2a1912aa2ab0df48aa5147873e451a147c389051d098e114826284cf08a4133426584520992266c509099910de2868436886b143421a443b8a1a10ea188c38706210c561c38314862f0e1c18b435b870a0d6a128c22704a10936113824c84a7089c1294269845209a2143c0a1050d0afe11582be858708ac161424b844e092a24fc50b093d0c3e1c3830e86270e1c18942c784560b1a160c22b05810b1611582c484d708a413544d58a121352268c50909a1133e28484ce89a7142426945138a0e144a5eec22917b94536115914ca22f0e1c88b51c19152229c36651bf83a2053a3c3c89b0f0d093e2b0824e8f3b1e740f651bd8fb6210642c88408faf226c3eb51bb84fe028413351b98efe223a8dbc55f0d310a36390828d041146d6033856107a9039607480e5004d46ce8d385faa3632c944f28321160946be1088189036946b60cf80dd041146ae0c48503235611444228847116a22a43c7883b036a076424747998fea1e628d5c18f0d52114425f51a980760eaa254c50b0a0e12a28d3c5d50ba614da44cc89b113146968d289e30646277a8d2c32d064a2c0a8d1c05b007201f28d0c27d04c9467e383870f0de1467630d919ca327464c4f9519d824e11ba8cdc4db19ad46663989151232f2efc29b5195807a021a8c9cb3306422c3a8c8c11d08e1463e28585070959463602d8250a3171424285846a977f157c2ad872097772eec2288bbea313047423751518e6245428c3c553009615dc03b918590de1d8e42b8762a30700e40414f65862a05940414be39ebe3d942108f6e97bb166c054826897af1c8c31486cc942717842ee853684bf023c12f4a0d977e2af405889c2941728545058a0d17ae0cb45ee4a0d86420c945f14a0b942a284c5058323141946061c2860d0c220d6a8bfc09704bd1dfe42b877ea2fb1bb432747818fce1e028bdd17b08f611dc785517b9e0e11e478851798a5614b435e46558ac219528bbc7150e221c3c122831704020a3a123c7150e22091c14744398a0e038c21c51758e82144a8b9c5cd0702034413c51718b9a16a42f9516f8e4e0e428b6c5430b06023c895825d22d71eec3d351698d561cbc39051678a1a142c1ea5165812e09723e4c8a10f91458e0718108a2c3049c23942fd86fe0bf28afc06101da0f52127c22700ce0a14127515d860219523e0c8b50f81456e0fa820502111e4645487908d571ab43558536a2b3164c2f25157844e093a32ac2270ca943ae28680ed21d54556354818f0689454e1c286b922a3174c390514f8a120e1435d8720a29b186c09382c2a297182c29b86630ca1452629f8232a28f155c02983baa28b08c48a1c07522831ea43afc8a30ebd44fe081807ca27b046c01e81cd029544ee39886f0a27308c42d7913790ee1eaa89ac839116a1e0a899c6c70b6144c601580f7016d44be29088731142216a896c6c708f618e2895c03304e608d2894c273224f17b4892c5810b59448e0d28142a243160c13885aca23f0d3c1044877912621da88ec27701e2179c14e511b834a053288cc7af04611d463a8888d0c71445e33881690625201e40388a10f4d445623c81110285444e2a282dd046944460a1910f8f5a1df643e877ca21b06bc05e510b83021a1c884c78b10b222722d9c7d5116a22520aac6af09a1053e0aa8017029d021e04e80ca810b021c00980848b5f16cc28b85aea20f43ec0a551058b0216c2881c51b0ae9440600290f8a1ff027413e8266a1fb052c01090fb020a032a87dc119022e0822879c5770f6743cc3d947558aa61d5487650eb8bc610e286ec22b05d64372003c007000643aa87cc60505551ee628684388eb31d643dc47ff90ae1ffa87bc7030bea22cc45a887e8fef228440347478e8e1fda87ac7f721e7228443347bb91421eea3aac7ff0aee1d5443750f18ff22022877c395068120b63a8882ca1db001c00088698aa60ee23a5c74b10d11fe63a587f8a1d716041fb50e99016224c41547b58f6a228c3e547bd901e1ef2873c5b121cb201c4508872a1c7228c3da50e18236054a407c755101d437e45087b2981b15542bb4a2b823a054a3bac8850ee9059e0b18167004d287e0b28161004d1956033825083d707ac0f086a3068e1b3c3ef88b511490e4e1bd83928c9f1954293864e942b287c515832b063e2852515ca1f181a0c745154a1f86520c6c1938a1e850f089c1438262a1bb046c30882c2a1b7017c0318208a1b300bc01a80331cdd) (ReplayFast.packedGroup 6 0x4b9e01a814125cb443c11952e389264622970c609022a117296fc03925bb04740a852db8a9649fe1f591a8978f00e42a583eb07552df65e38d8924fe2df296ac23525a718dc5eac87d0f592f1e1c3838325a62df61c3838925aa2f1c1c28bd516fa095c6c3826504c6164404e92d99b5209cc69552d5870e0e0c19c92d4a5af181431b52d5a5aa0e0c6c68aef93ba0c8457752d5a4fe36241c3838325a70b2c19c8d8ca4ff0e141c382c124fe18446ae82dd1b5d4b461c38389259f016c12552cd86fa1a8c42f51bb8e5a321e10b91ba934b321c63684411349119e233849e8c2b186430a52cb8d461b3a964cfa105ba4222963c73d238548e606d9238a58b01dc961d14104654b060d086bb09a14afe06e80df004d49463999250a57b06243518344a577088c44952b98cde0c5a95bc65f02be0bfa95ac257244d4ace0ad865b091d4ac63d887a2a55f134c53652ad943e009c1588312a557137426d8cc4a5530c940ac865d05fd4a9e2d486d2a54b05a424f52a38cb61a0a5c3c15902b62e1a090c12502420822950c2150e4e0c9c1c8529f870a0654104525d832e100c269524980e2492266ec2670bb649724e4ccdd13921104655529d8bc603b421d529b84ae47da94cc1c521f54a5e0b58208a52b01040a852938fc21faa948c09d251d473e8e78274a51f1644133487f90be21fa921d24301f54a3601b80caa5034a040cd82bea5170124120528980e20602940d14d25020b02943c59904d14a16098820d03694a0e35086cea4e749cc0da52818c32134293fc11b057d07ae12b81eaa4fb10140cf84d2a4f70ff493d48198c5e04ec7ea479b8f36206293dc7050e1249e6269927783f61ee293ad1fd036d49ce3cb87e4a3ff062435191ff036d1d6e3c3875aa4e347f4366526f807a032a936c18b097d49ae0fd84d2a4d31d2c42d5267843a4892932d0fb02a1498e01c916d004d498606d8255246d497e3c387ed072149762cd87b8a4b715741e951e58d5e47921e1c3c3086d49663c881b6a4af16fc2fd525580720542929c5250a6219428ccc5cb01a64664215525189ea144a927c21d09ee4892926c393036e492e3cb87f089f31ccc27c41918322064c013524982b20602923c60f231149161048309051d490e3ba879e90ff21fc2f952418a96194291fc76f10f548f639391baa47719a439052398ba210aa30ac6150e4148de2e88278a46b15dc919c74b0f5148c630287a4a45f203c3d0522d8e8a1e9c11a5199a33203ea915c0d101f548a638b828ea44f06243518346a44b1cf428952238b220992910c54b0755487e393921d87261b3c90dc88d0fd5486612b8346a42f218441e849081fb01c407e521587da10aa908c0b1242148163969204a4271ccc27a91c2a423034412b80fb22e61f043b8520f872246b40c0520d943e0c52905c6bb09a948263ba80faa40f057c24851bb872646ec07d42bd8d6a066415e835aa40b475444485f2a40721143c748bd8266197c45e52018f221e728ffc6cf23fb1e6445851fb815a09cc136841d17ba40ca8fcc2731e7947de0c786a9068d45d60db917501f547d602d9156a3e7056c0c051f18e4e0e4a8f7c19709a547b62e5842aa3d715841e951e983f60422260c18b09ba1a8426051e78fce22ba8f2c3fd09a5478e2a191e184e644ac8efd1370b6122d61fe90ea83c31a8c45a85cd04ae21fc3e087df03c209e20f5c6a30d9e07ac45287c104f1477610e84f70a25476e0d086bb09a547661df8436a3af04cc0da484b82f61e3442551d58422474e3968392a3a317642fd51bb8eee1fc227cc4f92375473e3df87eea39b43ac14e51cb8fd60e4a8e4c8830be9471e0c481b6a38b172c1d7842c91131fcc44451c38442144a8ddc21d0a2546b63c587f0a357074c28941e183c20d1a8d2c18b0d42468622884bea333204c3b85193872a0de28c3c5d104f545d63ba8794a2e31a8425f516f819207528b6c05700b208228b2c1ed10c51de607d85f30ef222228a8c5d70875451601b80cb003601f2899c5d70bf544b606980fca227061c3a2510d824e186c16250ff802600740a950fd844e46627b2c03d21f90a361c4828c917b136c8d548bb870e3d9245cc3dd230d22de0179144916b1c948b848b380624432454c5412259229e2a09132914714248d646ad8d5a4542450c2272341226e8d291929127141c8ba488586f645ba434c27322d921662c4916490af0e7c4344849806a444a3fac22921fd09e61c0827887f70e841fd43b5873e0ed21ddc39f07750bfe1bf82fe84f70e0413d43f787420fda1c8c37b07210e3e1bd838e871b0dec1c6445d874611721dbc39f076d0ee61cf83b8877b0e7c1de445987461162230c3a308c1116e1d1845a89831404260442b8a0a10aa3cdc7f50f351fce3fa87f28f8f1fd43e3478d8fea1e323bcc7f50ef107b642c81ec906b216441a479790b21e5a40bc859102d1f9e42c88488eef21643bb478b90b21e2a008c7e700211ec63f387b08edf1f9c3b747658fce1d923e8c7e70fa11d4e42b875290a7215c429482390ae208a3b6c8570ed920be42b882e80ab221402a4883910a220a40ac8851029200e44288028f8722143e147bf910a1efa419c89b10651f4e44d87d2907b226c41e488d9152229a423c8a9108d1f8645487e090bf22d442f4757916a1d5a422c8b51089)) (q (ReplayFast.packedGroup 6 0x44be01d804104e6102c74a8e930b0244ba8aec03b008209cc3018545074e004c1d1915d08ea3a642058e951d261604893912f10e615343fb93bf07a1457601d804104e6180c2a283a70052004c1d18e950bda457489785811d26102c74c91398d8e44e28aec2730c06151428d854d0aaa4c341e98e8910e621ec24388270f621174895811505b23a348ae8e8ea7ab1c5c2fd53d384e64f0a897d12f26194f461a48268a79f1abc26653cd84fa4a3a9e5c7a704614f2629f8230a7433ab418093a10a5a09429e3c2dd22914f162959156a78714ec994923304614f0607b80bca77f107c9d553bd812202da9ddc3a3022602343a253b989664ed439b8720a76f065c26a53b58966199425553b384fa099a9d8c555009208fa6c3c603022a361c96c53af86920b129d6c2d31f314eae048858107ed4ea62a983dd00960ee2876c55307ba43b212fc58304e2097a9d3c55525154e962a983dd0aed4e8e1ef85ed0ae945ae13982c905a23b441628343069245ac76053a185920b5c16183011dc14e7e301811104e60b74424939d8f4e1eb4413887d2737117431b8487273319d4257516b8b0608c48b5825ea54b19c495250e78122160487383f6a72f438c3d453958a8a181411982ab27271f243d3539185de193a9c7c2ef0d2a45f29c6c2ef25ed4936108924ca5cb4b940a1538b822a182422f4d899b12218a9c4c5470ca509ae044826aa70f1a5432853858d2a193a9c1c7f3113d4e063e887a2a6ff1cac9bec683113e1fcc1c8537b8e560e4297cc2ed25f14de608e814ca6ef14949bac5310c954dce178864ea6e312dc22f523d842e48f29b7c88b0c654db686f823ea6d7160c2d65369809205dc03953678cfe18da9b2c27304614d8e2c188a6a6c312dc1fc535f87be154c025857500ea11041dc535da26e16b2876c04b21d94d461ee933896fb2df420d871f0e1a17ec9a853298aa617b41ec8574a1e301d48c28574a1db10841dc40078842001c87890eca5a31d1c433857496fb2df4968915b26514d6e2a98574a6b31d9c3fb83f6a6af43c41fb535580260eaa9a9c76d25fd4d461c4838305354d3e307846ea69b007400982f102a14d2e16c8232a6931ffc3d05347864a0cb45c24cfd84ca33f413153458ec64ce29a1c815107d4d063a58572a67f04543a2533d82b64a8c99dd10902f91ba62a386e90c952bbe5778aeca673012c03b5337806a05dc962464d8a62193299ac013266700740a853318dd6194a997d2330ae54cb6025817700ed4c5e04780b6a61f1d2c2ba52fd870a0e242cd80a904d54bc642088629b0f361c22e52d9805e0b4c8a448a997aa22a26d7d2690aed36a691985749b47160c3d24d9f8b120fda6cdc7a70465365629f9235229136468a082309b13141406d81ec9b0f20bc3d74d5d870e0e242b0806704a534ae01a82d702ee4bc267ec52b0036094a5becb7d006634ac20d8da90a864bf46d78cfd0fee21cc99785b099fb2df40198d2b083636a497e81fd261e1c5420784d31b2a00bc67e80031b36368c6c48d5d07ee0fe421084b71b22367c1f391910a4e46a25bec38507122df46d48549083610346958d9525b24cb42be858904ca361a96ccd2b25b24c5a996d2d90122366c3d387af0fee1db41fb80b7084203dc6c88cfd26570f9c8d452d9a5b209b46c34b7d96fa0b249958d2b081e36546d7932d265f4b641378d86a65b150c11a9137220936be9878da31b1235745be86c71b5d4cae97e930f1b4636246ae8b7d059209cc89587ab10ee229c6d7532987120e0c14c4daf85e236ba993c5ad10f61ec4117530f9b364c3c5be82c9082e102c20c8da91b2a34ac2a192fd006644ac048931f8f4e1ebc3d587f70eda21dc1fb80b7088216b298dd24b03694c6633a84b2a26302446d3c7af0eda02ea6c6c553076936266cd8d891b1a36bc89885491b524bf423d8da3261e4c6c6d387ab10ee1514986c5ed0b5944c66c48d8d1b5e49fc67e847b1b461064695931b0f5e1db498791309b1b3624986803516fa0b2438a870d03ea07f46c6931f1b464c643d7877f027a06bc26d8d2b081e134c2898a52a63f152c98f532589264c8e02e83d2a643025c2c483f8a63f4c6c3d7876d261e106493f8d2b19fa44c62058d951b3602448984d8d96fa0bbc6c6531d812202ea6c6cd8d02ee4b6c67e531ba61e00d498bcb7d05924c6c11a530f870a0e0c96c8d8704de09b46d48d2b0dde074c1ba4d89806a2df416493171b5e151411993171b5e36242a2930d006a2df416487af0f5a1dfc43e930ea62f4c3401a8b7d05924b6c67e93190f5e1dfc0a08177262d4c6601a9319263714fc6d3531996fa0b24119531785de363298ac1d5035e2ac2987c1430c721afc98753138fb61e2c0be53118f5a4c1643e8632a5b34c1498192d8a61f06941c2838306e94c26307864a9b1318149848d88a61b04440878d9f1b120e141c3930b824e186c1635309870a0e1c2fe8603058e049c6cf52fd8b064bf46c35307845a4bee97d80b6a60b0e141c492f297371c3438d869897132e6c1908b88a6070e141c49222a603184416052ff811e02ea97ec385071215f42c0826b0152365297dc7690f554be61c3838325ef1a5419d51bda37a4ada97ac38507060dca979c09d04c54bc60a0910f22914bbe33a833aa5db0f742a992eb80960eea974c54b2351) (q (ReplayFast.packedGroup 6 0x37c468d802b07ca38ec70480f7009601d43ae87450122023c6e04e2181ee26ca6f8d2db0259036609680d90a0e142c96d84ad1a361a540bb8df09b8337047104e5980a6155c1dc412da816106472c812d1cd21c4c38585070836399437886c71989502ea05940d8a0e142c1f584aa8e9f20b43a7540b9a36354c096820703ee38ec08480f70a0e26caa04c50b0a1211b48c5801d0a5a459aa03c5070a1226fa096ce6901b2141c28594071af604dc23d812d1cb212ac20b841907ca0fac732840b1aa638ec7048d1b1c420e7c025809108421d3440593aaa80f39a410385070a1607dc9ed8e4d08ea3964255841907ca0fac6a98e3b0212382468d80f7135a10842058e20935b142c284850d135611444d64dc1a7fe3702a02c04f0e89500e285850d00ba0f9c1e7540181ee10844d64aaf815a07dc0ff8509025606bc0ea84b708ee2aba9b1c27126c54ffe284850d27e302a42cd8408a7db184416253e581ee25a26eac6ed09f9122e35f84fc8913122c2448429084e4592527c01b0195036652780d927da393206cd3e501b210646a940d98a12462c298850d0a1611b401084091c420e84296801d22ce38249ed8d7b0c1e39a48ce8dd505aa042c293850727ca036435f84fd034a00c4048813d0ef61d14025927f1a354fb69f8850708a2292a06cd3ed27ca1c7438585070a1a38ec2fd84190816388452082070a0e07dc2108e0914ae110421e8965146a0f9c08440d581aa03643a253eda7ca1bbc2838a5aa7cb4f9472c85070a124fb452953eba4361b2a9f3c34906e54f962838a5b1cb24f946bd93e727d60b446ea93fd1c9a11dc4f453fd8a1614248b053fb8a16142428683cd079e14ac00d8408a7cb4f9c9f2814ea7f30d241b853e5a7f237540e68d5327ce141c9f582d31cd21bac9f28e64a7f34f9c9fbc11b25294fce08d8150a7cf4f9c72c93f305921afc17086eb05da37547348d7b021e181423d8545006a05048dcd1b90c714fce389870b27df0bbc37853e79cb24fbc9f3836f0a0e14244ea8a5309b6292a9f3d3e71cd237c428382d9141d4fbe72c850727de4fc6283850914a54f9e72c85070a124f9c9f593f127e64fd64ea8a5309ba296a9f9c5070a16191425653f1a7ce4fac72c85070a120dbc529850727df296c9f6c4d914954fae2838a0ea7cf37c428382c927ce0b5c1658d7b1baa0734308811b1aa60b141a48dc104da280a9f4c6110ca54f9e1648df105ae053c6bd53e584e6280a91bc0db246d4f8e3b48760a7c3141c2858509198d4f7e396838e949f141c2858a4ea39347243f753dda4361b32436c87d10d94f6e285850927a14f6634c918ea7af183c8c553d1823a11b29e3c6ef03a213f29dfc2dd04654e8633a918ea6c30e5419d531f9a7a46d4697521d8cb6056c395832d07221fb43c3883d1132060424883dd0d0d47ae39386a1243947a603391eaa2d70484237512f83de47a2888c739238534861a182689123014c11f477d81224d823b5c27310911d9e1368ebe87670b4c16e8e8c82bb147c22f4055807600a4227912f112201548bd841708163c1478b8efb04e6150c06b93c91e29035e0488581263d015601d8891225e04440148017002a01542fe86091da20ecc0ae8efb081a102c78b8f11035e4f1c888876705921eec16283430692035a1d9c27304da3c5c760823b8b224f420aec091112200ec014912f00aa14642fe851f002e08ec0d78f11082e3c1478b916b02b908ee04883ed112200ec014912f022201543048ed10bfa147c00b80bb0ece1dac3dd87f70efa0fe40a184b705923c44162841704760d0c78b80d784be3b0202ac03b1122015476093d71df644bc0888029002e00541d982731e2e105c06b8f11035e12dc9df8142876700ec44880551d824f5c77d8091225e0444014823b1e2206bc25b93d9017508ee01d8efb012200a400b8015082e3c1478b85430b02035c0aed31f2255035e16482d11da20d24162853104d1015601d889127ae3bec6908d23225e04441d38029002e004c1d1826d27b63c4420b8f1700aa0b449d08ed080ab150c2c4826d012204441d1912b222221a43d381ab034e209c3a287a5047611740ae80d7076601543cf53db822206bc25b92ff27b3117c4138766a7430b5c77084171e0a3c5c9d085430b1209b4048823b0ece21cc05d80b70b5a04c42218a2e847716243dd87450f4a08ec42c53d7807622448978111005210342058f171e2209cc2a181af22220b4476893c722331db488c53c7835e4bfc760939d86922f72888d111225522468978111074e00ec01480150c064e74206841705ba22440d793c7222a1dec3be87c90f5a21241368eb50b2209a41a18349055a3b1a448c54505ba11e4301811127ae20c4448939aa7af0b7430181110fa21ec4424826d1d761644134834306920ab476653c788f2180c08881af096e44549dfc45f104e1dea9ced12f074e00ec01493bf1e26151416e84790c0604449ce93c6a77f44bc23c83a70a824e7a897c03b00823a6c01d80411d3e180c2a283a7002a004c1d1912f1d3a103420b8e931d32024425b8475277e0fe4405882b10ba11642a68553090e0f4c74853bf8c0615f42c48e8b04d20d0c1a48e8d05a60454156938b22bb20bc3e7512f8076010474f86030a8a0e9c1d1827322ba3a442a9912f1d3211d474a83d9173d) (ReplayFast.packedGroup 6 0x34a406c871d0e16141c28484191aee103c6b584b70bf635c42f68cd4a85f142c28486030c0a35d48b08d6298df1084637542d9a664ffc6a0542b87ca0eaa6d1c53b1b45509e1939413a4be05f2a08ce25096e39429f4c021002a05324dac5ed01ee26d29e5d3d71ae936e62f68cc08c631b1c3184d5f8c0618da22ac45501b24fa46dc8d5f1afe4fec9e593db1ca14fee285850d0aaa154ca0853cba7f64ffca1080332796347ca0993c90f5e1d8c03a80f71c814f2e284850d0a7e4ffca1093cb0e8e4fec019850704621ebc3d4876d0e964c5c2ba94031c82383422083b51942114464753cba7fe5084019853f27954fee1eb93fb1c1a0f647205423809222da6afd42308aa4ffc9f4942101b21c743858d710bda17ec6af54239b7211549ff93e9284200cc06c853f28460694a1354239b7211549ff93e9284200cc06c853f2846509e97f876d0f5e4d92a11c45527d2508c6dc5425872a0a82a11c583011e4ffca10803301b214fca1189bd2855508e2c193ff284214fca12930d0b62508c71a5425806614fc43d87b126c9508e283850909ba2ef26dcc45527fe4fa46dc8d609b8b16bc89b912a9b734ffca108dc501b2509c2058dbd28461c7438585fb1b7217b4a1285af10f61ec4a15d12b28530b240a754258a0e142426e8cd4a84700cc29f85090a1a508c3d787ab0eda21dc05d8089081215f49ff9424a84f00cc29f93ff0a1214340d282310f5e1eac3b6887701760224204857d284b4c346dc5423806614fc9b2542184e609b46e253e9881a1152710c5470dd64fa26ecc395054616fc1bc4d5f8a0e2f024dac50b0a1226d24e0c115055926ee2108e5888ab26ec22a8e211abe37644e08581012200cc06c853b137a4d92a0fc53b1c8a36c48938421283b21cca0dc7f7275526f628385090f5e1eac3b689bc938300cc6ec8dd527b6386406c853b1382505e0e88bbb85da053a4e0ce290c060364385850b0e3214246f286990cfe0b641188bbb25a526f643b80bb0b62122e0d2848a936b26d44e084511379333e29d85070a1634246888d0d012216042f6912710e61fdc1fc8cc108a2333a6ecc033282e347c7128dd901b214fc9e5941301220e843a2810b2529505e71280391bb24cce9999416a833182417b82aaa82f00e4a00c3eb0105376604883a127b6394406c82c928020b8c6ec80331af604543d387af0e8a1db402194131a3e00e403e80f1016d504e285850d00960124a08ce0d236a36b2a00c2f1278f1c2c38c93d89be70c4c44d4d5f9c4226ec22a827327b6394406c80330a0e14240e88dd51cda180c27e86bf029e14f416482ed1be6357c33f93109bab074428385091ba9001e1ec80069c43115471089ba9c9b0e5417683789c43141c28493c69abf0b248a44d018b2209a2407c3d70955115e2c88349114111564dd8d6b08aa115a3d0c395054511561d080d91c121c74385850b0a1214346b8842107b2105c6bf85fb0a7616042f693ab18de328c64d88090fee203c1d2874b10e61e8464885710b5617f422a86230cea1afc8c5864b1f9d115e6b589bb01b2359c6808457082e35fa22bc50d0a1646d46af940319f6012401594091aea02441d08e090a76160422b8867274635c222bc74508ae1e92680cd67280633ec05680d90e3a081c38581f70a12105c6b881091afe17ec07b85ed138126ee4dd8d771a0235aa704c50b0a1a15542a98d5f236a359a680c0d91a0235d425b80ad040e07dc2848d711c1238846b3940319f604241ef94109c43142428683d9084231aa704cd71015a081c0fb85090a1a0f941f58d6719f60424a004d0181220e842858509231611b429685270216007493f916719f6359c6b8802b0842012c3a487f9275126ee4dd80ad040e141c0fb850d1c9a4f6c680941507ca0fac0848e091376393468094151c4211d4a0954158a0e142c25554139c8a02b410381f707ca0fac70881091a4a26b621080f7135938864dd8e4d1c423402a08c0f7134538562108c8c9a034f6c70c8e2908ea02b468085490839340670a80ad040e141c0fb927f1a011e6e3cd842a93531d6c0bd40f5835a03d44d480b4a81f00e4a05c05b0105501e25b8cba9b63142c2868db1236a38429f1cd1728063812726c0ad083a4f6c7248e1d015a081c0fb850d008215241d58e3524fe0f940848e4c9cd3142c28685550aa637c66d291b51c0926ee4dd8df09ccb16442e14e3b88423282710c4b70a122d52680c1091c4234224ddc0ad083a4f5c103850703ee4b6c0848e3b1c3238546848d0101ee26cc283850b08a226ea71dc0ad040e07dc96d81090a9601041d583e527ae143471d8e491c6a393668b812d1c0938ee056820703ee4b6c084854b00820eac1f293d70a0e143468084b71c1338bc6888e0101ee10844d74d01815a081c0fb92db0212501c96d854b0406141c38c850905e21bac32786530d2a18441898bfd14a6307418e8de901ee34026f8d3d7015a081c0fb81ff0a1235dc6b581d51aea12dc6f88e0925b633ec6b8810901ee25aa704cd6b1aee4f5c6ba84b7015a02c4103850703ee14244df854b24fe04226f8c4b71b83141c2848bbc9af714fc01982349aa712dc9c54d1b8c22046c17582c493534f8c03a412d81ee10844d689a881b304b42a593d71c9a0e8c06c8d7b00820bc41d58151029e0f5c08581cd1aa6)))) (q (q (ReplayFast.packedGroup 6 0x103c20d8e5d1c4a504470a447d88e64f5c28385090a1a1154962847d1c82355c20c840f1cba3894a088e3a88fb34a4a1a8455155e11f46a38cff85e250ba23ec53b08e611f4994886710e21d1c3d893a9084233fc6a0802f04624ffc1378d3299ff14ec2078de5005e08c4119826f059636d467f8dcc955f4b6c9eb84730a1214346888aaf08aa33dc20d8419081e34f468f8d171a1234342f68421096e328a557d3d725b634441dd8d0d155e347c69e85ed1b592abe20d8417081a33dc68b8aaf1a1136b62838cc09b43141c5ab4d9d81ee25f26cbc5470b2245fa6c9c2d7046534be17790ee99ff0d2404e827d04c5057625b815d0ef9333e0d793e4997b197c0af91bd091d26b62858509231611b42938017075511f623e8d2f135a365c23985070a1a106c6d68d3d1b3a17b42108ca888fb26b46cb847308aa0eec23e49ad8816103c6978455077604ac6d2850703ee07fc20793151a5d11f6283850d1b3a108464743f18d2a0cf21ddc4730776149c8c5854b1b26152420c840b07e211e423e43bba4fe0eea23ece291ab639b4139941e87e314fc6a58e191c5e3944210941d22510eee0958473135a106420590d907e24f5c20b83bb0256436467b8d091a4a347c686853f08a709cc06b876a87e3102c38e870b07e233dc20b85fb1a3e09cc66743f18256436420583bb80960f7426b839f028214fc65e933911721d743b2875f0cea1d1c43887a927520eec2ba82330cb61ca416482dd05ae04bc3418745113a20d423e84530f4a0fc48be8e28997b14fc0a0813904661ea43a593a10aed26b667f8d93135a11dc6888e2f0a7e00bc1ee804b197a01dc0bb94351bd532f63ae87650e8e21c49d49329084239442068e18935b364c68b8e350a7e0f7465e876510e24ca44d64cbda86a32f26c9cd931cc211e47244d9388f611dc72a4cff8a161424286916127ae11b48c580210a62102467f847b1a4a37747148e450a7e00bc168842119da08ca67fce611a2e38d470e8dd108424b64676d3a90ffe1eba65ecded1a2e00b499649ad840e07dc68b8e491cba106c2068d4f1c3a38d408489ac936b105c2fd447388e634a44da93db1b4126d62398d9308aa4c7c283850b0a12143420d840f083234f44da91b51b2e501c6d249b599da33fc017853f0a1238344da8df91bfa12dc2f68cbc9b27115498f8d2927b63684286850b0a7e364c8da83a319da33fc01781410836103c4da8e0d1bf212dc6fe858127c24e8c22992689b27364c6c7c3e5282926f62a5942a88e733b467f802f0a7e142c2868d8f08e6368423c84771b6226d41f2854b26aa0f3a4dace050832102c20b931f1bf238341399365012216044de447388e6142c284916127ae11b48c589b51b62007429682d308f64e548b38e0505ea364c20c8253082e4c7c13b827d1c1a21a46d94d8f88e633b467f802f0a7e4efc11987ad10fa34ac6c794351b6239a49d0863688e7044408784731b42186c4da53bf85ba0b5c6d894351b1d49be29f82d71a56002c99b52179b5208ca239c50b0a12042c08884731b4145fe37585c2a27b07349374ceda80633b2734c50b0a12180c3028da122c226d2704c035277d372e1eb83aa9b170f5c0414d2188f218da682c7c90f4a0ab42be8d2099db33946c949b58a1614344da41418282154c2aa854d1a0a33b46c782d702820b242a9855508aa34a498f82cb227a372a676cced0a9a34140a082c90aa615546c58db10d2a152c328861105a2372a6c5c2dd028133b60a082c90aa6155422a8d29285e4c7a0a0c5530aaa1534283850b1a0a364c6728cff0282115498f841b005e12b4a0a93fb0cea50fa672c3eb095300eca0541418aa615547048db10a9a34146c984a919ca15442a785150a3a142c27f8509005a08cc3d387af0f5a1f24413877f10fa33b40a08da11b1611b20a0c11108f211740a0845f0c6e18e40ad867b0d42485a704d4350951362e00e825099db0bd41808dcb021e0aaa672c50b0a1a33b48da8ce497ab2f541194d3d8e3a1c2c2fd4bc790ee16aa4dacdcb236a362a254c5550aa6363c283850b1a7a4ff42548cff278e2f1c6d08111095634ac1f289b49b43142c2868da1236a38025e3cbc71a5112a61f5870b0e324b6c34c84a89a7b15542a994411b26080c38c83130a9a45fc2aa85531b1e2f1c7048cff02ee51043858719231e1a644f489b58aa64f5c700855519fe1c74103870b03ee11dc7348419082e37f469e810927f617ec4da54418a9a3416285850d07ca0f3267fc50b0a1a34148da8cfe978f154c09585070a164f1c8c784ab0cea4b149fd943f005e0f945e38d04a87f0f5c2a9851504661ea43a5857b0bda0f946fe543d8d3212b26f1c3950671363e285850d1bc646d46c7543b807a0734043531f8a16143498f5439a1be1d72171c2e327ed50de04e8266a663151c99854358d2a463aa17c1cd029d4f2e3b28800a58b34a49ed854708aa106c20b8d4b1a9e01042068d470756350425b913f08420f9469e513f8a0e14242868ca09aff01249624d6180b600dc89f4d2988aa34a46b0841b1afd358622a8d291ac2103c6b54d61a796036429f84551a5235c46b08e091b0a50bc1d0885d10ee17b42d586c7083235daa19c54b2865027e284850d013e10226b0c5810b0635ac9ff8d60a8670f5ca18c03f07554f2e9e5859f08aa) (ReplayFast.packedGroup 6 0x1d649d854ed82b6196c19594eca6774cec34355218e46083409986272a19547e0998af4aa3b118c27784d0a8db056432e946caa37007c1e8551984220e42a7ac211110a4e0ca7a551783161d5aa8ac52d0a621792a89c1312a1f0834a878390aa2304cc10a84df110a543e3f687f10f0e1e5ca454bd7836a47f45eb550d82b21974a62550b86260c440b29156aa130aeca848316a9a3137ca68550983f20d6aa83c18b299e4a0aa82c58b0b85540e113822b062154062ca9436a917522c0be52cda59a1a8c452c8a50d9953fe28191a50d42211c43254fd89be53ee95e818924e553e6017914327c137e62ef8df8a9ef04cc23f54f58e46189c34154eb82d253ac95254f389ee470aa78c71f0e3a43ec0a654138642504aa77c32729cd44268848e3aa9cf0854a7354ed827218b4a6254eb8c360c5aa74d4e32549539e0989412a68f00f40a64b89a68e2e22a72c5650f49538e115861b0a6d27de15983128deb15bc56c40bd817a27dc4fe813b139d1a2630786508d0b1a2437a8684a9c30bbc8be54df832e11c2a6ec4ef09a5536e316862916b953660508266a9af13540fc849ea9ab04e453454d38d42062ca68c6cd299f47f40da520f82b6483aa66c62f15fd532695a81892991532e314862715e953263f0879ca98f04cc0c144f389e647baa62d33b0d05530e1a48264a9831ddc3f254bf87ba3daaa5ec44f093d52ee010801d01dd52e61579116a96f05a418b54b58446494278dc15f091d2fde37792ba95672fdc5598a8497ef04c40998bf6956704e45594a779e520b4c78d40bda96a02f453b54b5826204cc5c054b38e121c5c19b8698a9630cd434c54af80964bb49e5d3cb00e952b67b5867f1edd471602e8436a26b0d841b582c490871ffc448481588a2123a3c6d1350301076e0ac83af0cbe124441f8843102a1e348e281db030152ae0ac82fc8ebf01d43a4c75f0e9152a626984cd033611baa53d1ad1c75529632d8490a94713ac26952c383ce10b2039d2c300e552862a98d94a89b012ca26935a86ab0d54104475b8eb605f2a4fc1230411527621e8baaa93706840cc8470a93300bc9f083dd0096450aa4bc18122121a0aa4ac16906294db69b687a6a92700bc0198e84a9233c0c86583dd2141523e04e8eb69123155c448548d824651ba312c6250f49201e0199119262d0ece0199119000507660c592752505075e1d98e9f05a23b420ddc80707f106e61a482f2830706e40eb81ba82ff060c0ec817ea917077c0da548986920dd2a43c1d306f152160318250a75f0ba49d74a5194a20ebc521520f842a483a8a3c09b228d520e02c849ea90313bc378547f83420d6aa3ec06722ad51ee34a8340a8f315549d887b38f6615d2a3bc21528eb0e449c186869837056c0ac8c1aa8e706840cb8376a8e3019424d83d2a8df0d2c162546d8f0e1f5c44c82fd02fa0b54341546b8eba01d2a34c7110e1213d43785467895611c424f546584ce518e00a801b0105293e0098a4ea8c30c9c565545f86562b1aa2ec3491b65451e0e080ca8fff1edc3ff9146a8b70c8c4fc5457959e515c5665459869e09a2a2bc3af15a551561928ac8a8a70ebc248545182360b0aa27cac915b60c944ec544da30a01d253dc021019502f609c8a7a81731a542594003817a000c05c544b8926068426a544991322202144c2890bc91f563ea93faa88f047c1615445a87201d2a21c2772761510602e83d0a87f181408782aca83f050ca0ec00f0175501e08790f8a7f7225434153e58036099a734c02f1cd14c9e2a19326a2d74f5c8b553678a7a4d9a894c54322514f4e01993d28c63150431853a38a764e8a9cac2d327294f0601593c0a61b14ec986533785ae4cda953c725254d49261099248a35708748d5481989be2062946c10325194d9601993649b2700d46c9517f8a8e45fa69ec4771a794ca629d9328a24f14ec89351c5887a47128d2c4db23494f8601793c888cf19a4233525d89e249729dfc21123e1479627791e49127087c449515181c645429d6c5530aaa3fd29d0c37306f206541ad53718032469a9aac05d07d2460a172c61105ca194217ec65d05f926be2769266934b26bc4d2532d832e134298fc7170e2218748d35315a62a0f7c1ec8ee6a62b42941ed8f08938f1acc4e352e580ca0f3a96cc1f903e207524e3c19708c613c426849af935e10fc2218ca8935f26bc21e89c68b27164c20452c58ab20f4293dc061041146f610c80df041121a675b8e7d10d23c0a8c5c10f155d459e2aa823e9f933f2416882dd20c93f269d68fc69f2f3e5c16982d11f6d3e5e7cb82dd20ad39a66c880729ca318541624e418a1a038c1044e3b842a05f270ac84f105533462818cd09c1b114426d8fc89bfb3f0416e90c89bf3176c29b4de989d20ff493d851303de07cc26987110f71379606984410b9610b26dcc6110c9536ce04e82689b63086406491629b5b08448e34a5986460c8452c4d4787d626b269ec11126e134ce17282c2999f16042d54aaf806a4b9223ec2d7158d11ce239871d0e16141c55783dd08fa0eec667859f0bf636e493794351bd1333e23e8aaf077611cc1ee92db27ae333c720926f1bd21a543759390999f0eec0958473040e07dc0ff8d33021234f42108d47081607542068d57199e39726a3cd9d1a8134f6283850d191d34ce284850d0832)) (q (ReplayFast.packedGroup 6 0x2f2e02e92c4965b00e4a784b2b849e1904589c549235128260c091ad071927562ac842f288122f602d95a08c830fac12745a7835e050c00780b484f7136c5b4424fa42609ec12795a884f7484c1b7836b28b60c642d385d90bee4fbc1b28a6f165e135c277827a849f0dbc2d38641049e0a5c8d792130bee22f450484d706ca559c44d89d494131c4438486f1120e562a45ec71713ee0c541d290fc849f169c14b85f70bb20c649f784d706ca093c19f84a7094a0dbca2d8a6f09de09ec5818b5713c62c4c59588bd165909ee1c687ed0fe21fa43c387970fbe28245e581332915093e32085a7225e17642fb952b06ca4fbc26b8319052e1c7c38e91af0bae1714199958f046e093cad080df237a0bb4084820b04424784227827b09de53dc62a8b9714522f24612813304ae3e441398f18a9ef0e343f687e910661f7c50494f7179509ee13d8a9294ff47e4819427b871a2a9c53f87e901b609eaac7c7172b1d2756537945b16ae2cbc1c68b7313de27543f855878442458aac2c55b049930660ac815b183151165928b43065a27928f0c33f20234a9425642898ab60a222d3c64106d656c42d34f2d84de405a322c5810b0640422d3cad706d60a6c2f18645167e5654ac2864123f2169c1b595851e59169e8f083370c8256c48f08337288a190435f82c901e2561c14d958515ae2dc42f185a72b2a47e613791f8a88b0daca2255998a7e0f740259142a88b1914320829b0bc60384084822104321714a22550f8266543aabdcacb13b20cb456d46458c8a0dac32080f12b0e0a6cac280e1021208841eb82c915ae55ec739464586d61914ac2c281053519161b5829b01c21914320810904422b5a322c6451e5b1904796958720321c5c320836b2ace566280ccf5504da4062abdc2732b0939ce1398e728c8b1904ac387170c8a129cad146458c82561c79680f123c20cdc14d828107ae1afc1648ad716e2169c32283d705921d9c1f2957b2b4e450aad1d1af06d6568aad9c14d05e55116a228b3eab63088414d95af81c20422accd1af2b31222644491d2ab5b2ddc598832d13e156a6ab384b29e5b17141b7836b24260a6c2f18f2d0b3e5112ad2c3d91d795116aca94449e5b3cb4abed213167d55b638b9589095d487610a921c91132224ab64d9f812e367aa22ca6f16e248145974f2d8dd60dac38b86412b0e46bcabe831501e20a6c0708281021208847964fdd80925112796c2c92ace0f5c44d8ad71e5a39dc1368eb09e5b569cac18f2d04da3f72abec64123c20cdc25386752b0e1afc16482ed0a920a6c14083d701e20f94ad285fd2afa4364ad48ad6ab5711ec5ab55a9ab4e08cc3d6887d0c663a1c1368ec0aafb2b5cabe95a78a7e15147bf826d208555f68a195832afa012c1368fdeab4b241c50951e1a3c21904ac391af0e2e0a44ad1c33f2b1f0b8418b46418c82568cac784192b164b1c48355a38bee1902ac8c53f21ad190620d95910e221c2490984190de20dac320890714260a6aad0c55b22ad567e2ad828522ad56762aa8d94ab230e94ac84bd597aa565aacdc6050c71566618a889aab2f180c31c4e69809239a2acacb712b2710f45a65591818e106cac786490755563e388870908321bc2ac6c5e323c1562e324958aa1fb1c7c388871d0e2e43f2ac5c641234d562619f82e1296d561e14291e186d60a6a739c26f1ce5169e2d385a323c209bc7399585ab0209bc7954e8584da41023b3c7671d09560e0249142aa571654a955581809255fe2a19143805e450c119555d84565572abec04b00923cbaabdc04b00923fe2abcc27323bd556e30d955aa60f023c1369306aaef150c1194fe384de3f8aab1c26f1d6154ee02580491fe9516eab1953aa7df1c4438493eea3931cb48e491d497131cac0c4924c940b2e24a2d8a04aaeb09cc849550d864a54324eac13313a91f8e3f187c3246d55ce090846c984315bc2fa4a5994b230841968a1c93a3085410889d0aae314fc403556f821e4e52ab6c72d0be555ae08d814c84f71f0413d55698e5a17c2ab3c7090e2e4a6e322869894430ff421b4a099412280c529929b14412f2e5d78c2d19764a6c5e555658182031c50f480784da201a4eac72b13aa0cb4a8751af83e2080408449d58f2e28848d789d4891b196c2465563842a08444ea54cf8d460624a67554f8e220664aa7835aa99f533c3674c2194b23082ab0d10d2549557e0298240a3af137c8eb44ed89da47baaa9c72b2aa54e0e9c192a2aabb553c01354e98bb60efca74555b824e11c2aacc03700fd555e0f785129b23364403b49c18c0a2702a6bc7110e2e535aaaad233045d554e3918c64aaa328d421e8a40a8df1c7c38e8717062e0824a37954f8e3e1c7408f949eaa9b1cb41c8554b8ab20f52aa4c6110585551e0718436aa8b1caca3a554381be01a2aa0c02f272954fe2a19336a8ef1caca3b553d8ab20f32608c15b02b23042a9dca29041a2a4aa73c15b29cd54e604d8099041154de01f80caa23f1c7c38e952729b2447aa9ac12306960afa961c65b075e4b0c24855338b2a099aa98c0a5041154be012853508e154b64ea813b141d0af601282bd234d54ae1b28264aa5300840a65521864a5482a8bc32d2a211e0ea8b8782a8d316fca34544980360f425ebc6a109ba062c5eb4685a8921a12a93c59504c9549642087f0aa47) (q (ReplayFast.packedGroup 6 0x207443984e5088e44140d280f104de021c6df50e783a239ae173814e9ccf439c317912a9cbf160c8ef4e5385ba51f2713c49308d53856316857a9beb00e49bc4ca98a0a14046544d8d9a92349c9718d3a9b0709dc14e44838a02120a6b2c5010a06180c22c4d5985ba55da657c5010a06180c23a8caf1c2a1162691d0fd029932be28086c708ea1382636c01d08dd268e16482dd25be3592241c6c709c1116e73389a31a460fac4d18d23007632bc6fa845b0906360c28295bb1cd617b429d8445104a1ec46c949a39cce116c2828c6d195e37d42418d8302ee116c40d88250fee1d9403c8e53134532be2418d830a0a14046c68d23195e206c41287f70ede394c6ac80f71cbe32a47134e5f8816103472f8e6b04e622ca729c41b1cd6383c2078e269c1f1414280858107e531b622284470bda03dc6364dc780ea1d944124d8d9cce116c657881b0e8e57bc01d8cb11c1e33ce1f38082996314142818d8c995f116c2828445088e179c07887a098eb124c63a4ca981220fd222dc45b2bd6348a22dc3d70906360c01d95bb1cd632a46ac83ab0a46399c1ec85ed1c1e017499184931ca6116c416844a88b7116c23b84191cbd32a62418d8307ae00ecadd8e6b0a0a140428183ab1cce148c1ec85ed04e6383c02e93230926394c088844b105a116c23084770a3e397c986840b10e6506c713444b8a0a208422580f10101328e0d784e288b71404281811108b532461fa8a438fee2132241c4831ccd268e07b8d588907120c7138c91103614146518e6b0bda268c52184449947120c7138c911036141428085030a92106c5218d59088e024407b83f51a46202499587f91b1a383a648c5050a021fdc1f983f50b020244636ce6b08363562521c0411b95268e2418e270a0a14042a48e6b0b020fcc40487f7103a21cc2259127225203c41378d592876371a241c40b081a120c1fe89a31cd614142818e670bda290c1eb83eb07ca11146918e0f10362aa63a392ec948714147358e670bda32a42598c6d0e6e57ac1ec85fb1a462f2c70749a39cd6397c0208e670bda4aec09587010a0a07740f486f71346499c8ee8c4d14861ce4657832d2989268e9bc814d023213440aa87050e2217ec5548c9109be32c2241c483081e103473580410a0a14042818e670bda268c64b8ca30942493ca9495be934710347358e670bda120c20785010a0610044d195f31991268e2068e6b1cce17b46ac804119e613fc25083ab134614a469194bd08620f2c013807f020e43eaa5ec5011c1e576c1ec8c80890710347358e5f008204ac67985050a0213fc0ee86f70a06331c650894f197610040b38e670bda33542eb85fb0e0e1cc439f8cd918be137c1c98abb0fda06f40e288330412120c21894bc93471404af580f718fe320496389a2abe71cf489955f1903e21aaaf7c5050a06010c02e83b71c1d57b63048460abd70f7c73355e98c120aaaaf3c58107f157960158074abc711045f855e18c7a190c6fc55df870e199c39054cd80ce5332aeec6650d31576e39e85d70a2607cc21d50dba1b6094aaecc97300e22772a66c56107a14a1e1a89286a5ab185416052738a8a4b52913c18924e6489a30bc6272999184e30b86130e4119a633487210c2e127aaebc2dd155d5756306860b0e414e0e10b872b27060e42ae9c20f016206daae8c6b106b51b2635084d90d91461e06d918697df142c284850d17da2fbc2288beaab9f198c3308536a493085c190925f249157362c88db28be7172c22085f2ab97196c34355c982b6196c39583910fda1e1c41e88991c764acc23c8682a94b056ca524c2181da178c61090eaa513084c94455c7a35a5532ae2c72f0de1570e1df929c8beb1bfc2fa407b8e6217ea03cc07b000201e2a7bd4f7167157062ae8720ab7f56f420495b98a4a0eaaa6dd4db2b7156f620e95bb8a920eaaadccaff16b618bc5bd55b78ade2bf2adac227051d30865ee828e8d0b15bc3428c20ab6348a418b55a98a460eaaad3c061079d568e10b8392a587493c14e4c218e523082868c62f09b2114486848818b961ca42b785f51102221c41e92c2ab2b00d4119958fa21e04f2961c81725854dd62a393750b855636307846aaa3714bca8d556d8a4614ac2e151bb888246eaab3d2bb054554ae02e8080a9ef2d6c2b78b58a9d7083c05881d8a95716342e152398e221c142fd4473a46e48e440b87c4828b11cc06c413f828a001409f54a396d22dd426e8a6ea6d300b49b442898b2a0a22a4ac6af294527de33589f6a9170c94a5554838ce253aaa3ec02f22914d962a1936489e71abc27953ef8ce252529cfc56128f9119e0b18466a4bb1adc92e44898a0a1222983c479273d1e6e282879a81eb00ac07a52458712491294bc05d2905093e909824e8c8305a4255424f8c82093cad451f98dd60bca8f0c033260d2cae7a8826d2025093e8f0824f0c8243f4a31833323f20d941b793ef0e3e1c74595822109d6128c08081a322da4a5a87ec017003a020a595c24f0c823094a3191f927de2cac2ea85d728821c5c255803b0106059c00e90fca8cf09bc81151e196561764320824f117a47828fcc5f71657563459551e186d655b2595c24f0c822f2c320824f00762cac9f787170106007402c90fda352484c277852728cd29fe8fc8a7f04da3db2742ce851ef9309600c801f0105) (ReplayFast.packedGroup 6 0x32a46a6847b18d5202693f85031c36341c23d92ed1ad237dc020942a8ff3000c40e927f08b620a423d884f10121fe463589a319f201041d583d707ca32c46814c6ba4fe140c67a8d2725da0104a158d3a909f49fc28285011a9234fc67a8d2707ea0ea41ef8041011234c41d583e51a7632c494793cd100209dca918d2c905335344d18d14903b000c22d927f18d63594414882b103a202c4278c751a93268c6548d0698eb141467a83df1aa931ae93f85050a0631ac6a48cf507be31d469d8cb10ffa1fec428881f1016355622285e71ae531ae93f850318d632a470b8d0707be268c40d874725da31d46fb4c6ba4fe20344048851103a268c6878d1524fe140427181a5035e33e40209378934714144d1444798d635546be800308b61414281927f1a3a0f7c07b844710361d1c41392ed1aca382c7278c7587ca31d24d1c3df134531ae0018503007e31ac40487f924fe0eac68e83e525da382a635c419081e00fc0018dcb1c460ea46e185050a020fcc2be85050a02140c6d9943723b643ac64b8c6b094232826bec0030a0a1404281927f1a3a0f7c6be8d55007e103c1d58e2307ca382c65887fb10160fcc1d4857d1b861fd46d5943704ee210a6bec00324fe34741ef845b0a0a03dc223881b0e8e1fdc6588ca91c16388c1f2840b0756396c020847b1af935ce28285011a9a34fc27083f30d7e15f42e14d198b1e14da4eac81f0ff5268e07b8446905f17dc390444b905e223a1decd491b1a34ec67a852d076f0fa499243a98a0a140404b858907f5001628285010a06331c1df8ca08007116c2a48003000a398c1ec83df1c16347402e803b1b15001600285490a4e149429c85050a060ea41db840f0816354472b8273006632bc3638e4b08961e9c3d787ab0e8e1db44298877090616c42d7847b0a36110c6bc80b725c600241de8e0688971dac8958d7905924b721dbce1f1c1e204440687f70f6220b442888730896392c1db8e57083a1b1c241910508f609bc6bc8dbf2322476c6d943b7883235441db930c889714042818603195e35942308e5708f2042c08a8d791ba607441738152800b0f5c29c83d907be17b422589a3195e00146838e1b1bee106469f930726aa35a2002c6030a02140c7078a43102220343d8882d1aca118431780052aed268e2f685250a72148c4d18d191c1e290c3fb86c710e6275489484191a764c9467a4d199a0e4c946fb4a438b02383c87285aa93ab345470189d52645268e2f68e171bfe16047078d190fee43ac4399129224e16ac6a4826f0d8e1064a1b8dba9043383c521848288970f7c1ec83d7081e208429185270752102c2f689a31a320ff42254d19879a51042498d0e934734ec6818e031bfe09cc36389a31b89112e2258e271a1d112e99189d50d8e01742f685010926352413985af089621ec42887b109ca212489581a5285235ca4eac4931c8d20862f683df07b20f5c29485230a02140c30183a9195e102c68a8e0300ba51042258401105a375c01340038a72116c00189d51a3220849e048258bda14142228825103a208c3d8887510de51f42bd85750c52146c2d5552b888a385640e8808904317b42828419081e111440d88251042208c3fb87b110a221bc7078e1b28fa385424153c180064f0422d55298e6e17ea9e0cd190bda27542918505074a1064207844510361d1c3fb8cb11c1e341c6fb8e1b264632bc2498e169baf042c2304d87903e1112679c05d19e534662a489d50a4e361c68c84191cb606949e04d878a92141428083a51b0e35f420c8e5b08f631e463b8de918cd361e01f84191cb654a468e850326f20534727811b08ea361c6eb55298206556469ac01d0299346668c81cd1af9346616e947d1a3a040c640c3eb010927562a485270a72275464085ed1a32506c6aa81a51cb634d49e0c5010f4e1ebc3a388531962138c705847b08ea35f49718e4e9a6b00cc9e082c905ba0b4c6be8dd702360b141a48dc304da08c268ccc810bda15246aa85051a32382c65887fb103e111c07b83eb1a3934662a48c810bda355401989d5034a0f9c68e80f70a0a111c41287650ede579400480b4990327540d285490a72141428083a5088a506c41288210f6221446408d551cb61394271862f2781320628092df1a9a1b1c27249d58a92148c68c83a91aaa17b428285011a6a54a4222881b104a1d1c3fb87b11962383ca3e8d3b1a7e33d4a2089d507fa31fc640873d0bf554a61f58cf5005e55dc3d3874719620f9469d4d3585ba349c16482d302a6046c69a4d198a9214e496f85051a321e9c3d78747104632c42238e0b01e203dc68e94bd807650ee1f3952a9a3314e496f854927820b2416e82d31afa34646eb53c18066452296fc5050bda09cc2228825103a208c3d8887510de44ac2d685af0a3618a42b8400388b64b7c001530da2561dac1648a2b1af1346602090e0876f1dac0e88d788007354401985491cc609cc29c85050a02140c1d283a9261a0694a0d8e570d8e139442688550e8e1dbc05d93c10006002468c80f1076e54ac703541b8a0213c427b8c7ea61b35440198e6304e64c342058e1f01ae44ac3b582c9029e35e2986cd511cc614142808e57083a32bc725930d152e0ff454d530d835e4de46bc52df8a92398c29c845b0a0a140401f8419081e395c70f86c71c1e203440487f710a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c223c201093d0a8641284f3088e0a841f28435086e1c440fd84d4854313cc4128463086a20942798463111e13bc150446387ca111a150c44709e60f8c0d988250006116c281846319a6189c3178cd117f60f942eb90eb2a8e52cc150446388c612946fc89590c4e256a223c4f303662094001850312661fe44cd89a319a6256c22349a387c60ef4001845b09de268a4cdc5030f7210d40fd849323ca334a3fcc93309e606cc412800313361fe43dc8d0303f6256c35784d48ff313cc41281b3126620243fc84ef19111fe6412871109aa13cc0d98933133633241e58809000626e422184ef1396256c3fc49b9904a13cc2eb81b3126620242778cde9337202428184ef19a524ce0d984ab104a000c2798933165a340a499c82509e6283466484990f0a0f8c0d9800303ba1c449db899b12662a746148df90c3a28d4152813329f9266e00181b307c613cc41289b909ae28343c28cc909321c449db8ab709aa0f2c221899b0ff22cb600c83aa8ff3066c0cf81ef0ff2009a55bc5d70e2207744ab8c37157e37e455b8a5693371c440ee88d112da266c6fc8965156f18740998d26941b000c41281b309e612ac2498463086a551c2eb8df91266234422189569373202444784930955223e21a84370e2249aa404c4cd099e1c4493b44f387c606cc1de800308b614142818c9909e632b43138cab094a329428281b30a06326422d83e309e632b43138cab148212941de8003075601042788aa7026635e206bc0d722551e160d0920a89e706cc22d8003077a20941f184ef0a0a13cc55385030a0a32645208133194a1294655862d190a2fc4196836b18950f8e0d98501197606cc2828c8f000620940d983e30f0a251468147858bae1c4438b8003104a06cc1f18785128a31e46608df90886118c4d994d709aa187407183cb03de067caae87f9818e46a48b147858a0a1404647894519760efc68194d7088f118c6fc43e38366140c65b41b38a0a140c0d983e3088e37a46454447888e129c1de800308b61e1428889a28f0b111c39c851309d20f8e0d9882508b6141428081e503ba1bdc2818c97196a29348758bcd07c613dc26b84f5156e3334099862f17f21e1462c91d70f22472a3c2c50103ba140c1ae8c31176e095c913444783660ef422d85010a06111c6658809149a189c3168ccd17f213e455b8133190a0cb41b58c58888f06cc412845b087237a42828503111d10e63998d2c83670ef4001845b094226e44d18b2d08b6000c1de88250942128c4dc8d310a02135c27484f70ff2111c21c8d3b0a0207940ee81e914aa2af44e1813300e205ec3c28791141a06ca596c45b00060ef425084a3137234c4280870923ba268c28884e90ff2111c2eb8d3b19b6295455e84430266270c6bc80e329e22cb401e81089a77116c280862716dd111e2828501088d34c627a89a29a5b13acaab94949a4f0a94a7d4d03886a1ee424983c903f633d663e84d49993535c21a49b9937214042748b5498fb1acc35b85369373128c1de8505257631d44dc8de9192526e61de84a3257631d4380850503ba37a462289b9147931ae2eb87b893730cb4aa2482588160ef4001845b0a0a140c4dc83fd104a32646358c9d094e268c6454c6b88160ef472b89b907fa140c412850519324aec623845b1916140c282847b147e0cb46424825904a26e41fe840b077a000c22d850518d632942528caa98d7141425084a31346324a412c9b907fa102c1de800308b6141472b8c7d09424aec4d18c45147a319c635882498fb31f4652c5051346323a63ece570a0a323c313862d08ea11ec6568c7d17e1321638081dd03d21bdc99d4c758e0214040ee86f7197e2924629832d28e926e620583e318ea4aec25089b9077a000c22d85011cae268c65f8c6b149231dc62988259c960cb4249882507b6381a63ac40b077a395c28089b919ae116c63a8c7f1976189c316847508f633645fe8c7d9c9635e41d3836f26f131d64dc848298d70ef422d8caf081a398a521c0e3087526e620583e3077a000c22d8501094a128c65d89a39cae11ec401cd790f1301041d543e3877a116c282850103ba07a42818c97198e4aec62c89a319924b1c93395db13722adc1d68a4d1486332c2538c7d196a01c4099817b0f12200c1f14a43948620224d1c5030a02331c95d8c59077a116c4d18ccb196a290e2808503198e1c040f486f70c4e333427c8a4d156e04cc19691090d0d268e2808503198e129c8888c7d088626e2447cc8b193a189c64f484f86d60a62414c7b126c9209638081dd03d21bdc885481d8e2e10bc24f47f998ee32143138c8289070f5c2594453803200940a64447994a189c653444584fa4e7a1dec3bd088a111c22d853d00060f9499584190756102c014804109061fe41ef8d0708a633e23fcc53d25bd120e29e848319e90ef61de8445088e116c29e80032656120c68a43bd888e116c29e83bd09070f7c41243bd888a0f94001845b077a11ec99583ab008233e21dec45b0a7a111c2f686c7148632bc22283ad0006120c428885310f2223c2d785ab0a3e18e493f8d07081e0b7413983bc888b111c2f6881d08b614f4001850524fe111440d87470ff22094681481d80060f641ef927f1a052026280850319691fe61ec8cb0888f111c20d8417081a000c22d881d0ff2206c3a387f71012) (ReplayFast.packedGroup 6 0x187c380850503ba07a437b850309d24aec0d984a1094e322c6238c9d147e0cb42798683154a227c4d787f32a9a326a0d9c44709d24aec09b80030c3e1c0428281dd03d21bdc41884a3036628946278c4503ca2a2c279831906560c945ef85671809079622384e91062128c0f280028367111c41884a309d2000c0d981e589f210bc1d441b3888e20c425184e9257604dc001861f0e021bf428281e503ba07a437b81f504b610e46498aab0366291221cc44709d204dc001861f0e0214140ee81e90dee10e42b689d28873111c25192bb026e000c30f87010a0a07740f486f7087215b451e44398c9e187c38086fd0a0a07940ee81e90dee06cc52394f50d6e0c642b38a18836706cc3a7425b98ce31cc3748a9683eb111c41884a300061abc92881ef2a3a4904223883109fe1ccc92881ef0d9a12540fa80030c921abca8e84390806484c27492bb0756096c9b885e1053d20c622384e9257604dc001861f0dfa14140f281dd03d21bdc281893918d2322c62384af0e7244448ee8a3f13562a9422194ef0366326c5f68c9f2b16495a412c2f1029d1d3e64a8cb318a20cb427946e998e2545c51646cd89d6055222dc19f08b513ce09994c4888f04dc2828b4c87c70f8c365443ba4ea1b321deca3514ae110c4b241378876111c09b87090e0a000c34883fd086a0ef424984ac887704dc39987390875111e2808b69026e1ccc2798675087710ec223800289e704dc2798137000614043488cd689e7140439c8b6c888f13cc325443b826e140441284470e722db422380030c3e04dc30888250e721d04374850108760c6488b874f065a0c8c50d474f944e0c94603443b826e111c39c80030c3e20943a086e90e9e1c1c384860f08760efc380850103ba07a437b8683113a1e2c4188a27187a5314a4b9289026601ac4ce8db115211ba6380850103ba1bdc2818c5919961ba49be48978d9a486c9bd48318c3e1c040ee86f726f9111e4128501026e1c1c38480030c1e140c663844708752096001860f026e1c2438283fd0779111e1df869109650ef621a83bd0f7110ee223843a826f04dc4128b56905704c45fa4825826e140440ecde916a91d3e28084a3197e128463b8a490006187c38081dd03d21bdc629874f18e9202634191c1112d1d3e19683df292d1ba6280850318b20cb452642a18dda4aea09bc2a11bd204da35bc32329e904de09b85010a062d7a217c60d0c1e4cb21f1c8b10fe60e4a150c1370a062d820fac6af09d61c840fa8512826f000c28084ff026e07cc10280e307c60a8421784a10946144c64189c30886336c2eb95d50dd217ea217c0030a0213fc4a789bf19ae19942528c7f088633542eb95d50e4217ec2a3858d0a6e0f24206843485430f8c21782a08867151c2fd442f8cea04dc0f980030a2610bc2a5840b09ea4c24231442f826e07cc2898675040a000c27f84330932575439086d707510f8e1f1813703f6479410284ff000657541d483e307fa10d41e483bf026e081427f80032baa199439086b704b50f8e09b820100061c5c2ef85db0866127c30783e3094a096a1f1c717026e0804219849f0006183c0fd91e50753152c3254137826e0ea41df8a20875304dc1f1874f096604dc388874f1442124c21784d50336067c40493b70bc6175c2ed83cb0472000c30f86fd03ca077437b84ef103a20ac01392db04b601041d4863f104a0f7c52b8ab319f120ae4ad88df036623aa40ecc89146a06cc54e48038a9637e23e8c5290a6a192a3a7cde9026d15b6196949707be51da2b3c2e9222d06ce26f927123ad04de11c8003026e06cc3dc84370bb60efc12dc54b0756006429b41b38a02200c09b82390366000a11cc5df079210ea09bc0030e02140427f81dd03d21bdc3088567100615b409b863f0d2a128c5fe911714a6307418e8ceb1bde57541ec842f1bc104de28080030c1e18442fe84ff0a0620ac4aa8a55103a57541c48387070a2df497e8cef19d2339c3e88bd1183e30d411c811508c204dc12d874e903b140466b80030c1e2072415c0030c1e13fc41584b30fa2575440ec81d03e2102c28947d18c1e18442fe85010a060e0c1c38b7d19de33a4671811508c24be44188ceb0fa22854a0c482b8dee07a40ee85010e02000c2b68611096620ac28089ec90571404099813910560c641968325222e301c5ec8369150d20ae001861f0e0214040ee81e90dee1a0c44e878b03024a2403591dd12d6470c2099586900712845b4456d8c22187c2b645678006184430f87010a0207740f486f721d61ee421b85d7077e159c2b6cc7f094628cc641856d298a04cc8ee8a9a8adb0c6419291171825159e00183a90a02209466a89530946336c1ef856d0ace200c2fe92db1a0e16049178e0e9007000c40183a98006183c30885fd07512096001860f0c2217f41d485ed10070f7c401860f0a4e4b6c1d584171a1e010468a847719f1200e96d8d1c875314042818e1f1ba6392c08a84611056202c70783a91952398c6df92911aa106ce2a583ab003206ca3fcc5471a3113ce2a5800288b7066c01343e387fa1ee21dec1fb08621352150c50116d106ce1ff8536800714142808503104a06cc1508cc7194243ac0018493086a551c2eb829c800720940d985050a020a846508503198e0f8c1de800308b6118c0028e4b08f2200a231c435086e)) (q (ReplayFast.packedGroup 6 0x32ce1bf865f0e4a53fa5fcc1331c19204e3928bf88de7068465946d38bba0a3a368c6d30de61b42216c3af102620e421686ff28a533a689780c503210aa6120851d0551339e24991e899c71664a1b4cdb8e6e46ca246c37b0e56196c978848c99a309f414d4ccd8d161a443904ccb8aaa14fc2bb4cc98cc6158a040c03b010132fe39393dd071d32de861860920c932d626d84df19b132ce11582290d760d6a655c2152b8e38ea652c8271a79327eab18ede98f3197c63c4c9dabba12aa64dc72f25351d9e7398766992f199c18a47578eae1e3c0d8485b81a24804ae941b38a0206ca194c62d06524e0a0d9c13303651a7e34f869d10b5324e228848f03be45c2341c65d06461a0a645c4e90999322626681ef0e0a144a2e8c5050ba11d263a48076990b0854aa64c838e560cb4a874c7988a23c6a63ad0f5274931ce2d4921e8b670f7424842fda54616cc17e45d18ba23622638d31b2b4531a680d826d1ead3146108818b0369313e0ff8720986f0bc41bc4c358cce0c423e5c2f70f061f2c8718c0698630444aca409381265012614c033012248b260fc5430b024ac411a4c13805e150c9ae8230980f155caaf4c0589564ed424f4bf98b524b2a5f7c32d2b912fb62eb843497bf0abc3744bd9a52645525ead3ed221a048c0aa4bd1866a199c1c383130622080c0b2959f0e41229635091a50e46189c42288a4898f1c842638a44979b51cc1a991789797029c2044bb7883e0fda581c5d717952ace193831d1605162e2c5858d0e412846307865286ab0c241aa49d79566275c09d8a108c9b1494326478d8cbe056c3c6920689df13bc0aa4ab78c1e11c2203c0e7080d2aae31e86430a6d2a963d4851b261d0cf6332867106792a4630282ac880f101c3dc4a8b8bae552a543c0e318d510ae32d815b0882172c069842b2686123a1d8c605059e0ec252acacd12e201c44ec4a4d8ce252da524c6b906b5166e054859b04cd29163098470947f152c3294a3da68a1eba51ac2c929b5076626e81d8945b558488b4a278a4a14c43294a25a3be08c250dc10b08e128663f888170882172c069921501a611043f887ef0eee220c07d85f3015a167c20e4a0d8a1648ea502c615058d274e141915693870d2c16349b984fa4f143fa45f58e521fb43f78899110617d434349af8e4e062c26e924c9357034c8dd49a38cd60c5418b82b30681267626b92ba91bf098c132802111bd266e1df954692b7148c296865292b30934125852b27c9255613180a12a61254e107921081af150c06b49338e8253ca46fc52b0a620b14a8548b1a9962c0244fd55b254922760e892ba9063445c25747e1842a497a3c1c1152bd11da608a93932bd11d4e29f822e8e9f04549ca474d842a5722223c44715951c062d491ea81af00cc13980d68dfb08a4ada46f7870e0584a4f86e98cce0c4a158c2b1061d1ade17b8aec8c93150c9ae936489e715542ba44478716281221cc215042e25921ddc5830b610ec62aa82f70aee219c86f87c90482002c155404f9c6a036427983b11c0a500c68b93e10f5621dc027840f1c3a449c20d8e5c8763013c2078e1d09e6141c2868e3508422eaa0a2c421166d02de2208baa809f02dc68b8d4f280638140278e1d081a39749b287a90e9603649948e34809f013c29f80d8809f353c04880b71a2e500c702839f006613cc11887af08aa10e43a98053076205140278e6087630eec06c404f888e13cc01982310f5a21f43d7877f0f4e209c3dd8091073e33c428384ff0a1a10e416e875325ce050c31c927300a60144027820d034e1e740f687e10fb64aa49ca8dd1257a4ff41238e491b7a11741a483b1185505163d794031c0a0e7c22a84390ea6014c0a240b79a9e02dc73085450d6e38749ff8dbd0c92201a35bc0b71cc215146a7809107421adc01984f304621e9c3a2843908a902de05b86b78a161434024804b1be102de6a786b71c3a4ffc6de808f0a964f5c72483a3016e042c21c81150dd235da35bcd4f0742024405b84390d6d1ba66e880411a361844175815306ce194a05bc03309e61d343b480b68d6f11546a740b7816e192607b8e3489e7192427980d91c6a0f7c96d8d168c9338d4279854b0c9239741398d4f007e1adca158e048d6f13cc3248e5d04e6353c96d840f1c3a150c21086b719fe35da35bcd1700964f5c724854b266e37b4177869517de0b941688dd08c9313cc9eb8e490746106c6a7803304da36f49ff859122fe38742f380d9028a1154048853f028215d421c88670dd21d12279c4f31b7a09bc1368e5d0836353a279ce6127fe387427986491a9e09cc0488e5d0b220b7401a8439088e15146cd93ff1c3a0e843e487450d6e22846d286e980a601249f146b786860d241568dd08c93398427982dd08724ffc70e83a1088e151404e86b71ba21ba43248d048dd30b7401a85451b351ade04e82dd006a4ffc70e83a1088e15141a482690afa19243d28d9a8c93050406c456d8a8a2f52279ce6101b235dc9ff8e1d0742111c2a2814108aa353c04e81cd083639742c087a5251a219c68b93a31c6910e6088810f0871111e3028603087337449fe8e48885f044423c825b8c06117a0fac53f27c248cc9d241e9a6da08c20f2cab313e1077626d926c83671e0c0be41378712178439040038a0a000c09b85011695000e22381370006) (q (ReplayFast.packedGroup 6 0x5082472c2732821238e6e681cd05a235aa470cd571a9609bc25b942c91bb0b7472a48db91b636141698d6291b70b741688ddc89d713ac8e1456785de159a455c8af0fce22ac41e8c9291b3197c78d482f8bf220ba46bcf8104da411246ac5b70b7a14da469c5b90b82573a323c441198118fe323863f0a6d234614b889a91870724043484f82360bac0a8481998ea4bb2379c44117fd0cc613c86fb243100661988019121d0cc619888f30e0209dc427401991b21c0419888f304ee00644718369053100664618213120623bc38080d1066223cc1c080230032069405880cb1a8a1bcc1ae94c911ed1bce0d286bf11f20dd44d786f312090cc619883190456089c46c832b063a243461a88f486632344198870119fe0e541af88ef19f22062468c0230032032c198870104ee08ac46188ef11c60a640588395119f3d5c1698f44919b0b747ca48c98d5e5202463c22b04520b2c80648c5a7c21e9c3d490df0e964e9c17a8d169183056ca1348bf9cbe4d9240cc22b04524024169901a8c53062c682452f8e724772198cd070a5e0b2419885350e6e4cc4899452f859214d42948650866323fc45f88c3066223044628907249e2cb4297820f0426235a297d24f0e7a0b2429a80250a5200640a5852f2576144c473892703de129c250865111b611bc40c8155125d14be927802500320b240a585350456007c29480230a6614bc27a84e90ca610242538629118e23242108f97119712841ea48c991d2250c49d8937128204ec5eb46299192252c3148948919318bc3168960918f08ac7de82d120b52316164893f126a24b44ab92bb09ee13d427484a7128e23b44af895112ba275c1078bd691830cc446188bf11fe085c460893f126a255c4a388e1094236fc4a648c19182493c48348c187160cc416488c30456008c114801906f20dc406595d103de230492888ea918308a4115838b05920de41b895d103de008c29986f30812009400c92510b7e1074376815312222514058813b14ed0cc667f88c3117e23fc46088fd118623fc21f89070a0e088c011870104ee007c077838306ba00941b492bb09d2068c10488fb004a007c25384a11b360cc40b548c1923e245421f891d12264aeca5a924f094e128426b84e91242239448b8aff1232229448d48bf91fe234446e88c9087a231c46088d509ea494425388bf2576128410588d3119623145f788cc9183232c46084a711a5230646088c5117e085419684a12b922332460d2bb09ae13dc27484a70942232c46088cf11a6229446648dd888611044988dff12861c944918925257613dc27484a7126e23a449d894111ba04cc313820f1a91248e10b95a30fda226446e8dff1286248c2538940924724dc196822b044e572431389390d0629344914dff89ea494425388dd257612841058941126e24945f789389a2f4bbc2bb457982b2056c2bc47e384ae1f8c95a48ff920e23fc68b87011186034413b88e311fa23bc10780b101f61dc43e0923704ae23dc1b082989a2f230c47f8cff1a2e0d74380890f11c623bc47b820f016248aca6092b49a2f23cc29a85290ca608ac68b8fc891ff1c0413b92c291a323fc4684dfb8e8247726f6c4f1032e37b26fbc06524f537c626e94ea9bdf498c0ea4ded843245ba6f0c0eb004d375e12195b09ba74e7c87594cc9ba311044c14dcfa6920ee26e5c11108bd371651694cd27dd370e38b87090d3136fe09c832702b6529c1c647ff818204222bdc04125b915e63ff8c068a2b15ec28a85788ab31564ae0426ba1be459c3a2827704d536f6012801902a136ee1fe8d18912713a4449482384de09cc79547cf8f9e208c2244d8d8e0209dc11582270a5e08a46c64db79fca09b479a4dab849e24a26d2c4dd23d5282610a8a089b370da41b585350456009429480190c9656ca6c6c30f2a1607e4387835a989f07f46274bd18e762f426acc0351ab1362e29f934a9a7b1cac69e4d89850234c25efc33317bd360e17891be9387048c4e14d7d8d5e53726bcc53f1b250ac60b082b08bb7027494344078bb6101a6b7c0031add342e0018d0a9aef000c71c4d73800638ca6a2c0031a8935a60018e3e9aab000c7094d51800638b26a7c0031c8535360018dfa81cb09dc38080e48b4f00c42d34d4989ba534a69fc31f28d934f619694e69a7708348eb4d318b2a447a2efc5df29d134b619395129a4f0f74a574d1d8c1e45aa68cc0e30f71240e115822702b2056c47a8a4d1205345e012801902a534560018db69a1f000c6e74d079b061c02682c4dd2509340e4058d9e99ff1c0413b829899f3095c47b4cf189d24aea5fcca4d095924f607882a28e031c04483492ba18e09bc81749298e62495a47fc441127923c612783708e0323c467888ff0522484c07086fd0e12470c8ee84d709d2238c48588f911de243c48282110e01236e2298535004a11bc473892711b624a45fc892a99d708ac11481ef03e633ac1ad48ff91fe23c43a08cfe99d71c4437e48ff91e233c447f84f52acd23fe4788b2d094e4774229822b044e08a43e88ceb2576144c0f881f32b620cfc17988e311fe243c40c88f299d723c46758cf1082e106467c4cff99e20a8a67cc8c3045223bc48588fd088229fa49fc43f088624fa596c529165933c611382290bb20a3c0f9873d136a144a677c7390a2533ae07685e30df9) (ReplayFast.packedGroup 6 0x4afc0844955843223924a8c37f02b226a24a6c18b0e4a137494191e722e1252e1f28ce6929300e43a482ed0eee009c0d280890169251e31384df0da12516072828e928709f42cd44ff859e13fa4a0c06300be082249fc53d181924ee083820892734fbc8ce4937a48e183c25286508eef00e43bb49358bae1ee487594d892630294104492f8cce52c2496c5472712289c305860d105e170a493c543045d013e0278df68ab3013c2ac4925809e37ba417c04f105d248e0278ccc9243013c96a458b809e162a263c04f098d247e0278a4486ab013c1aa491b809e499248cc04f12a9245e0278a04826f013c09b46f7809e1bda48ac04f2ae519a602786689227013c7284911809e54e2309c04f0c25243e02795d4920b013c86d4903809e577a47fc04f237923b602793b88c2b013c30a48e7809e4a62472c04f253d0486027812091c7013c92248dd809e45b2146c04f05191ab602786ac91b7013c5df4825809e45a2407c04f22a51dde02791068e93013c87d4721809e3d9238ec04f0e410826027820888770624351843a8e331bac61b470b87b61c2a389d0eb19b91c2e210804b1b8e1122379c04f1bee0f420d3c04f044e1b5436f85b9232d043608681a70285191e28d83f68aaf147c28e83f700120ee20a0c611275d013ea06804e825b4bec6bd40d980664bea04fc5570f49013e027802f025a03640a0918f0de65052027c647025a027c0278cf7081634243858d1f01ae3432385c09f082e013a379c3d70cea3652323c09f0832013a286c7a90e964d6a156c6090559142e1ca833e8a0f00bc6ca4455805e35fa103c67521dd07de2968650825b0b2404f804f237e04b416e8d28825b141c28584ab0c8e027c027840b1c5210646ad871308aa081c0fb850d07d61c2c379810902591c4e6c786471ace0b74708470b8c8e349416e8cfa8de735c432382dd1c89191e04f804f271e191a354c02f009201da323d3c70c8e1bcc6e482c9013e013c37686a88de70b44694809f009e0744a1446478c8e0b5c69446a98c2228fa323c3190e321c2c9ec809f1baa013a0aec7f7104e0572284c26f077513fe17b878289770c74604448d86da0a8a22ac5090a16236c8b088dd1ae90fbeaf3800f04b50d162a282d32b350ca62be8db2831f0f64637409f813e3682097c647191d027e097818f08ee027c4128d28831f04bc9eb809f031e20946ba418f825e152c04f818f27ae4b6c6888e2f0652352c207803f1c320eac21083448653081c28381f7015a06bc07b810912d904be19484d70e261c2c378840d025d0ca604f8da10a0e142465a832909b22b0a194c5090a0e080e65a8aba825f027c28385091b4204bc0ff8203196a16fc66a42038a0e142455d41ff89b2136c56185bf157d063e10184db227d04be6d0818f0a0e142428681ff09b6328421e8c7f025e1084194847507ca3842097c41b025d07fe6d0818f013e141c2858509040610f455c8abb153a114419484211c5238649ed81fe86530ca40ff93db068b0f9470043299caa502470842038a0e1434553418f831e38bc9ed8e4503ff11ec694418f88ea3912097cd41035e115204fc507101e027c4728bf5025e027c0c78e2905ba23b20c7c4d703fe07dc101840f03a9027e09788ed09ae07fc0fb820303aa4f5c04f8477081e386204fc4d703fe07dc10181d5025e203c283809f082a1bac9c4861111c62fd204fc09f11da203c26b81ff03ee080c0ea80c90a0e142465d8cc506ce30b4354818f0689027e26b81ff03ee080c0ea812f101e239c28386bf144e027c712826f17ea36d4a2e88e2825f141c2848da111ee23b46d0880f09ae07fc0fb820303aa03240568507025e2dd4283836d165d04be283812f13061c7428382170652034c4d58c8701f61cac3ba87ef071a0b5c600874917fd0ca628385090a1a0ca2097c5070a12143447f8217025e0ca66508cad17e20d9c16b82d118562f641c6412f8e3a141c2858509135604bc6638cd917fa335419485bf2a52335a097c43f08461084069847707421c74283850b09fe12e425d83ef025e30045fd86f3091a1d262df952915fd04be10b837b006a0b5c0978139071a1fc43bb81ed01f2011c3a448ff8a0e260a1a2c9b317ea331416b82d106ce0db46168c55068a085c949838c91fb034c2e585a90ef123b61018d28901f080c16485070a1603646948141231e19d440788e9806a3652472c4d703fe07dc10181d50a161424694847b08ee39542359409135a103c20d8d470bfa38441eb8e291c8a39b4692839f009603642c084210a7605046e748e1802a00840a842038a0e080c2848cbb039a239c9ed88e1025623b425b8455081a3502101d3db039a04ac47385070a12080c472836708aa352c23a8d5b0dd650d44708d3911d22ff2472d3db039a04ac47e88e511d923f6283850911ef13645b448e9825611546ad82cb1a3634da101d3db0256080c283850b0e3214241b7836905da0b9c18988e909b2331c62f8a53183a1c9c10a815b282523a628388e518ca296c61183211bd5239e47388e91b82136426b871d0a0e07dc0ff850d03aa02b4064898f17562f141b68b97135624a45e048e7825607349ed88e711db11546a548c1842a2302474c507175d239e283850b0a122ee45de8451175d2396283850b0a12334c66c84511989238647088e527fe)))) (q (q (ReplayFast.packedGroup 6 0xbb417784491fae1f3486b47cf85923c0c77c8ecf05da0bbc2108e9d0f9e3c5a3e6c7cd280d455675591612196401e85d89d5200d3aae7558f02800f37cc47d8295052e1cc439b91090bce03c400391549e8f0bb41a04007a35e4424003870d01e209cc73c8e35005e3d1c19f82f5068234bc1648f5f2afe3d3e0059394800f442419f870d000d1f3e3e79406800f09cc17a80f106820b24003804b2afd001e1a0859b235e39f47418e7b1a5e38d417680071d0e39d4ab78e6e9be723ec14a82970e0e1c3439887372212179c0788f4f1be645ae74289d722d345843b34df381e245a48d78df2a2d341d476f909322c314fca49944c9e9f23ec14a82970e0e1c3439887372212179c0788f4f22ab275c893c76704e6313c893515382360b9c0a84e1985ce3862893c26f005e449a7a7d1af01e2166c7a78df39be638d61a48e3512313d3e79c8f1b04e63d3c7a68f53189e001ca26510787d6441a89fc8dd010523ee14a870d2212041c080803b227a34341f587370e0e0a5c47d8f452013502c804419d833a0dd289ec03b00b25002894c53b28993d8e291852d0c953cce79989d51ec5449ea268f40a213442453f89d707b23a14137827321f544268849119223f524488f90ab07be3bb288fc3d907b63c4a88cc2732232447c74183d91cf1447e1ef83db1eb544667b994bf1cf9442e8848a7f1d0a0f644eb510987ae441ea3182670a4a46a287dca7f13ae0f647a050f5ab120d02878ceb508423aca70ac421089238546cf4eab9d563bb44ea8ef8a1cb112470a83f2a1c702fc1ba50db943e0cfa822c0c7004d27564dd842113a940962c49024a06f0de41ba82e11529409604b842126ae26ea80cc413150d4026a318a1f1bed3e660818ebe9f2f09bc8094f9584de3ada7bec26f1d653dce1398f589ecb0e1c29b8d4b0c2a542a7a2c2971e77234419f8e629e7339dc1398ede9e373d4475ec273210d39b6131816b1231321e7b9826d206d013e0278c870411398e80c827304de3ce272ecc0b1cba0e142ac8e5d069e1bca730c1690ce20abc18b4e5f8486009a72ec26504c614aca244e5b9822282272bc2d705b23f1a72ad3e9227939462c787b89c9f352c1894e4b82b24c4c9544e49808256ea2c6c58d0d79391e05294589c8b261c0388b429c870d2416085311b6538fe6a583169c73167429b4e1d86f238741ba4e3584320dd2719c0a504d1335e10c81c1018a23fc66b4e2f921e194235cc35b0d6a1ae2716c5a923fd38a68cd8cc29c4f0abc1ba4e2591e25404aa7494d8b5225326dac3850e3a203e4078db49c471ad41ad4d0d9a1a246270ec2e106b531763758547189b162c2e14c0b8b32387254ac6bb28fd1e366058c5d152a31341d7820d0f19387e04e835f04c514ce2e085b91a950ad606080c9004e0dd40cc82b48a5314cc29485c282d7006c0b543d5809e0f5270ec35104c9386e309846e9c330d6c1ba4e1788021ee224ec49d08620822542c0b11509384e6f686bc925f1cec4974e118e7646da706c04f07a5382e4a0824a8dcf08640ea46dd8dba1b9a704d4a908d5381e29f95949c0b16ec36d8e039a961c72700c70f069a0c4a6ffc05f04a123c647883749bef0c5418b8def85c20d02694cd291f51326e3338333193537ae39789029bbb176413b870107121cdcae7871c9bab0c845884dcf841e260a6e6c71d11b6352c1284dc9860e1c726e3c225067e0c1410444bb97c212ec51442b5856a0d6a6e0c58d1b6b1ad429b4da7941a19b429b4da18e4637c26c7cc9d096536161e285629aff50e403b4d05981234146314d7b9556370a6bac53d0cfe206235cc6b90a6d35c6867867f219535ae3098d67824211ba373c6e70e39358e1a781c106e9356e2ac83d09aaf3b5c84283dd20d9352e337866b0a6d351e1378ebc9a8331f469cc45b09a534de0e288dc9a530b4482746938d1a1a4c38e416b804205aa692c13902fd347e1698f489a374aec25646738e3a0d6c30a86729a2f239c0e281bd198134461a780a51a0134361a782089a131b6c372871c9a0f1a3c34b871c9a0b0c945144cff849e541224ec0650939050e8dc814290d72f1c4354cfbab9e1a6267cd4ad1ea10ec633f853d076133de04d80ca99bb08dc5be86150616162c29b4cd784a2064450f820890371c3c38286988aaf112440d87470fee155c3d24ccd8bce4d6a4eac9d5089133060b5820899270444aeb47cd903e1f32647d5cf1049321e24d83ce98ff01242aa90f098eb041407f820898df015c8e24a118a962842627c53f0a863df261bc1fb040204a2616c6ab0de130ae2e591c8983b0de4a4482f2981b2fbc3d74bfb88b613425f8cc7d09991486290930a97df00c43bf876d283d2f662679178845b369c11647158e2a134a5ebc73d09612efe2a28e08977b1b1c2b64bab8a3e15f422f84b5081129de01991191499294e2c894c2949b00cc9de41bb8b0206ea522c615058528fe21e8aa6940b2f9c5f8843d17fd275e4eb8f5d04da40924ebc26f04e63cea2cbc5970811132e2658c4e935b31f426949a98d5e068a3bdc111035e00c40ae877b028521768868521a3b645821f7c5410b020e8425b860310ba1484405882d07dd101622d8405015525864b082d705963e624b0cfa105a241224afc405099d06760ce8199004d25764c1843f1699127624e925a92af) (ReplayFast.packedGroup 6 0x22f61ef8c7e8f9f1c1c9ea4557800e155c38f85d50bae1f3c40f8e731df20f9453f83df225e001c3798221167d207e14a85570bae001ca99801b07ca4b123e7c557000e1f361f38b028aaf001c2fd873d0aae1d861f28b3e8e170dd41bc82af06b50ad600383e70569155e1eb85fb0e7a1c3438288ec889b0a5c468833f1e710d5601d8082856b001c14a859b150e51042959464800f0a542f380070bf60d5408182b5223e155c8558eed214203c4017853f18fe3fe4ad0804300ea1d8440f844c8aaf0d5408182b5223e001c2fd82952a02179c078840f0aae1c2c6f98e1521951c2e71a8f028aaf03c47cc8df320810ad600385fb052a0d54a80810502061c7c38882970bce1f342ab8f7d28ce1c2cad0801300862504113853b01e209bc0178075056a1d8435f840f10ee333c80e470b800e17ec14a83552a02155ca3381031efa1f342f380f10a7609bc0178c7f1fbd155e1aa8103000e17ec14a95010f9a041407f85d50e3e454414b85e701e21f3cac295a102ca006c4a0870b0a76154c6f982270e3e03c47ca8cd711e206842c985568e17179c14a80070bf60d54081950101e2351c767826f005e103c38590288f9f54043e680f10f9e14ec2a9840f1be603c47ca855784de155a3e7d5010f9a03c47678fe3081e09bc4ea90288ae31064963435586aa15c488f80070bf60a542f380f10f9e42ac7ae8eed13ae00ac29f953318fe006cad08ff88f9f0d542b8911f000e17ec14a85e701e21f3cad0801b2a661d9c8b08e848f9f447c3e79169223e1f3c2cd91611d551f3e8658e850b36401a2b8c355000e17ec14a85e701e244642b889d72a66006cad087cf0a7609cc7978a151cf11f3e1398f5a8ae3179c14a8297000e17ec1aa9119225e46bc38f871101e215c4ac295a10026006c47f95330ece3be4478835b055e438486c91288ae3179c14a8355223203c42b8859b224d15c61398c4f1d7e15c43e789d51d4239ea3e7cea11cf915c67508e7086ab001c2fd85d30e3e0a542f380f1020e040445e8355221615c48558f5d1ff2275c2aa853f006608a4a998575003621bc43894c30eda1ec482a914905a20b2c7da894920e915c614a80070bf60d5488588bd0e2e454414b85e711ea29fc74285530ae219d445d88fb0f9e0b2417688e91e4d23ee38b88bb0076041c38f80f11ab21f3c12783eb28c6020c2c988dd032e40da3e7c101020e23ea2b8c35511ea3a1414a80070bf6442c45e85e70ae2313c3e74571852a001c2fd88bd06aa442c47a8e850bce14fc13685711fc935661368fe513aa40aa47ac295220d1f3e79a8571a6b6219c86f8c0705ea3d121aac0070bf60d5447a89d686ab0a5400385fb117a174c38b82970bce1f3c33a88bb06aa23d453f8ef904e615c417782ed1ab123d614a88f49e2f0faca314ebf9e663daa3e7c295000e17ec45e8717052e3afc53f87cf06820bb41778ef904e635661378f191e864ca49198d589df309bc1398f408f9f00ec3e74ebf8202041c38f9533014a44f410448fb87d61c5c45d803b01060ce493f80590a4e51ba2b8c26f0a8609cc7a08f2b0aa615c443390df180e0bd419c48f5807654cc00d940091774b6c34c47cf9cc6226c1f588ba86ab0f5c137827328ca43ea003c297052a179c38387050e1a1cc439b800702061f3c47d83551dda42ac88f810501fe03c4017853f18fe3fe4113890d18ea00fc68682b486ab23ec83a88f51dda42ac88f810501fe03c4017853f18fe3fe401f8355056a31d47058309143e0d6c8714355a86e4bcc295835491f7447c07888fb1d7e37cc07890cb2082103c70ace1521753afe47d911f01e23c0c75f840f1c6b385477c48fba23e041407f80f1045202742cd943725e615f429888fb1c6a00fc86d8c75083237cc86590bb21aa108487284b72936434a71ad4370a564bcc04e911f01e200fc71a889b212637ce29f8ea091f74bcca1b852b013a08a408280ff007e37cc76f8e3511351f3e00381030e6e1cc438687050e0e0a5c14a85e71e2e23ec3e78f7d007e03c41378543005e408c63f8fdf044e3d3c15ac0f103820de415a82c90086450a7a7c227020a31d4ab28e0a9e2f179c14a82970e0e1c3439b8007020623ec3e780f1081e3c5c13785431d4200bc814870b20613c5e7ca8d470aa614ec137840f0aaf0e7c75a90f10b02155a767c26f20612436182833e91f31d249a348f591f22434a81832311e93aa60e0834b06e93a76164864e91f71f3c08280ff1d3a23ea750c02f28993a7604e8229020a03fc01f8df3a1b6343247dd4370a564bcc04e80f106aa00fc71a889b11f63fac8398ed30a8628560178c7e86ab09341aa950a91f750dc29592f3013a03c42a1803f1c6a093447d935b10ce1d1c44d8a15005e44a250ac59b142a3b544dd8ea0942b226c76b48fb8b3623ec0258a151be538d6114950b06aa483250ac02f009655fc50a870b20f937ce11490851a1a55fc50f8a1491f7166c1148ef71e0234344ea8a1f290a3aa23e7c3d7007e1f34adc94368f9b1f341378eb320460f7c80f47cd84de1f341ed83dd20611f36ad28f94800f1cdc3988297052a179c078910911f637cc003916b235e1c3407887cd21563bb429f94931c6a0cfc82a82f5068234bc16490af1e9e450a3e6c59b01e2455419f830105ea0d0416487cf2b32432c85d90670842)) (q (ReplayFast.packedGroup 6 0x2a1c1f588fb0632001c477829706820cfc69782ed05c20e9448882bd09422e5c5478a7d978a280c5e18baf2a2e29f2547cc6306c6135c54742bd800e23bc14b84ad04421cf492785fb06ea4c7c6c482bc951f2f145e18baf171a189c3518cbe950f105c96383eb0836456c2db854911f60c6400388ef052e179c1a0833f172e0bb46a58c63105e0dd4a2d869b0d762ad45e24a5b972e280c5dc8b83175e275610a8dbe9293129c56b42bd952a0af423648fb894e1f6e0038ad6856f0adc15d83388fb3088408443c7878a0f1c6a0477b88b6133a38ac1fd0e291d8623b877a8e3307e40558a1e898b325c256435986b2048c16343178b7616d42fc95cf19f61b5441741ff8a8e22f20eec4c50d79001e14b8007103e241c00381dd0b7e16dc18b8761181e1cdc2de85e72b9e33ec30f87d906f20dd438c82e9070a2a54417869b11f62a2c27e945b0fb6315451481ff152604cc7d248fb92222f7a3edc4fd0b3e1f6c0ff8cbf1f4a2b0c0998cc48fb31cdc00385bd0b6e33ecae785bf0192456c2fb882f17ae243c178836312910c5e003881f120e07743b08737052a1f6434780070bee16f42df84ab11f60de41b98339229e36d448189110a5a275418b939f093e464452d48fb83ba1d8439b868f000e17dc2df859f150e0dd48a788fb16ad1f6e9fa87da950f0bb452dc41718c51f660ee8761094e0c6439b8295000e16f42db85bf0bee241cae787d906f20dcc19c92f51b62453c6da890312222c0c29689d5062e12942358237082e318c0958a5b18aa319462d8c5f21a22f8252dc9ef042a0e343f687e90f0e1f040be815b1932461c5e747dba43e296a3ecc00703ba129c48385f7052a1f649818c0b1a0d1f660ee84a506660bb400385f7094e0c643b08737052a16f42db85bf0bce573c20b8c6306ea40dca2d83851b6a341c34d840d07ca2a1c6648237194e31546048bc906fe28a40ac87d9188e316454780db03651f6695b87db0fb221043e18c79230e3122653c59f03fe0e343f6883d243e33646118cd318f23312631c0c90dcf44bc3734bd38a7e2f4a607c295000e16f42db82292606302cae7882e97af241c4968cfa97a74cbc8a44a2f945e30e46078b8982b22822581c2ef12592af6136903a951727bc597832116150f56897915b22c60f5250ac7490299080e46e8cc083ff28540ff8202942b33145458cba91f729bc5b48b2f16ea084465a91ea8f9b09b4817466d965e2dcc58e8b8914dd0776003881f0ec219b447d829706820bb418c80070b7a16dc2df83870b3e179c20d840d082e17dc8d7912f150e1b9c14a85f928b60dd48ed89071a961f3438e8df70d3608dc2b084ad254a113c50a8ab518c6554c0ee8a8b18bd077636788af0fce317c62a81dd15252ad62cf838d243e1c9c3f5888d0d962a2c55a862716ad2ad67148abc951713740ff8ab0942b516c632838d0fe21fa43f387c1142a2a2c653918717a52a2e0ff92ab1569285666c926d15852526709837491f7001c2de85b70b7e0e1c14b89491a96244447d8e4f105e27561a6917906ea0dcc1738dec9293089c1158d8d061e0dd406491ae91f714dc48888fb1c9d2446ab291ae91f727dc15d837291eb2dec4fa8b3516ba2d9c476c32d0e9919b6003866d103f105c963466d800e16fc2fb85f90ec2106c8ad84b3225e46bc14b829507ca12b4334890711aa1c7c336824b11b6127c00e88ff103e11c245ec90f0c95207e35d83748f9b352c7b28db506820dd417686e68f6700ec6794761800e16f493f471f8cda158a2abc5370cda3612234c46902a90ad60ad8a0883430e1c2fc85f70b6a38120cccf6f04da40d200fc3850411001e15a8295003e1cdc2fd85d522660bfc08280ff015a001c14b81990f661c7c0e08e2511e210640d092c70aae4d1c5378b57026632d47e941998332001c15a8419258e1d823d9c03f0e2210644de95c48e3f04141f286f28aaf27344fa89e3135e27b20ccc2b5052a007c39b85fb2a021754388913305fe04140818007052e0f5c2b88d5b0de600fc00e81c107564d1c47884190a4e152ca4d819916ad01ce0178072889b2f5c8994391839a38641bc42ff8e1a1c7c2fd4199833209bc17f83df1f1640d423d902e85ff3e3c821847b207506668bd826f1d1501962aa87b3274d007e00383e5000e066403287cf052a4e7c14b801f1bee0cfa00fc199003e006c009881f056a040c3e78295000e4e7c2f380f1241a234464f82ff1fe2421c226909285ff0ad4081881f0332007c14a8007273e004c3e7801b241a234464f82970bce03c4796853b1f2e0f7c5a189e5164a2c1410a872b0722056432e87ed0f0e1f5c0be82ff005a31fa0ccc2b50332103c543444d8a7e00bc45e4199856a040c003810501fe0a5ca8d92c5079e17ec38687310936013c4888ce906ea066482243e9807e059a15ac007056a1cdc2fd87cd056a1cdc2fd91330cea155c14a8007273e179c07883e914fe3a143b383df0a2a21bc3b1844d009236da226c02f00e90fa6a99801b2a96129496242b58f9e0a54003939f052e0ad419f844d11da01741f448eda35e37da226c297056a0d043e78295000e4e7cac442b58f9e0a54003939f056a4fbc18a91af00ca0fa654585fb0e7a0fa425842b58aae0a54003939f052e179c0788f3b11a23fc47aa8f1b212614fc01982b5089a) (q (ReplayFast.packedGroup 6 0x502c04280070536040461290091c8e48a209ac3eb010a041ca318c2521fa00ec01388dd00b246a42a585270a4a502c003829b0f664a74add8101020604d439788c91796107427d81a306ca523472395b1067104d61f5808528c6309487e803b004e016408081350666052209ac3eb010a041ca318c2521fa00ec01388dd00b246a429387b302061a3c0e5849f026a11c20e5c69707d60214a3190fd007646a4293940b000e0a6c3d9929d2b760404081831900d612ac2378cf323ba072c14081db13ae29fc4ff83d9190e3a1415a8a51087a16a452342b58f1a0ad41d78a2f18891e36504878d087a311a504ca091712306c21e8c14945f0ad41d78451189127fe51789ff13a20e343f6883d1cb6285c5188c79146527fe61f8c3b151230f4621894d88a225320edc085000e01ac4ff81db13b1072e0e58d069c2b13242384e138d6237aa653c531194d333e1689060947f333c0988a3e9c1b176400380190b6e18646a582450ac538160d78bee9c07189c3204df38a7e155490b407d807601f266fc5bf054532b666f89cb088232b26eacf6b04e6432a6e8c8e91f8936fe2a290d69b570d441b94da7853247441514d8d800e0a6a181c303069608226c2c11500664e520e5d287051d070e0e581c30411356e39c84190a25356622d84d4838307240e082089a8f2bfc576832513b9350644f84ac9183047c4604d3f8baa158a18dc9df0636278a699cfa705a24132698c5470b161b542e14d258a7e48d41184d238db2194a1c7c4cb071d048eaa48611003f048c08f801f0581341657f95b715e12c3e18e8b0e99ff2b6ca2f89d899f71cbc34c4cf389d24442674c65319b354544874cd78b2e164c4814ccfaaa2295a664cbff2bc6265a660d46113b132fe6f583389733240c19c46fb8df6487a5cac72f19f50e1e1c38e02903f207c59a4b918cce2e325c3ce2705e52e168ed837483b72e1c5048b8517322e440ed8b948c3b1c5c388861d1bf132d629f83b2947f2a7451f8abe994f149c2e14c7195a22b744ec8adb1592548452e4c6596e237445a64c63841a04cc26f94ce8a1f13a42878c5fa2f2236a62cc3110cd6192a614c24f1a11069e2e081a6915713644554093873e024a60fc3dd1be5303e1958d2492bf001c67f410d80620432284c5430a111a0e39586828fff03743ff4881887a220246ac6111a65067e0cf895e89d71ccc275461997b623521acc61906b12f6e003801897af149c23848db846e236a42dc20f10b52f3e00382989793083c63841b3841a06ca5e2c3a1185117461c085d097730854a1348a589b62292324c2730c912e36a8192ac960743ac9cf48e98aaa23a2561d1a70ac52ad688b824529c515c600380190ae12a4e72b92c89387270c17941298c2204a2547cafb064e27ba543d38b22ba1e0a53ec1330c4e534253cc3132a06287a52cce4f044e0c3a50ec52b0036455a4e7cb5b16520cb44f44955965e2dcc19689ee912f1c8c44b48efaa064832468ca591a0912ee25d88d1141e0c6c50e48d186420c9c5ed48c18246082240fcdd513e91f6e545874d96ea27bc5ab8b2f2a2229ba320c72727d62212315c61317e115c68d38e38871f048448f42ff9b4e1c72094c60f02510b1e2ec9584857b0bcc1b282c6852f25048ab414986f225541b94147828e0524013429587b23bba0d0c219019204220abc72b071d04d626484c32b79037e17486410dd1001e00380df158e0a5c56582bd0bce03c44ec8215064e0e343f687e90f8206840ab8adb0e5634fc09a819c82af001c14b8acb01be2b1c4ec8327042a0e343f487c103420af414a815702b2325c5644295958e0c9c10a838d0fda1e1c17f817c8343001c14a81a1158904d63958327042a0e343f68899107a487446092a3294a572c90781350c56513217fc13915a1068611b939f230e4544567419d95a64fbc56440df903e0af40038297052a037c0d0819d15962b6c56682ff15a648744ec42ffa7de4e7c17f419d903e001c56b84a103390bfe88b94b9254a0b9c1ba8ded2ab5068600388ef0e6206820cec00715b60a5c0ce8aca825b00cc096419d93b20cb40ce40df903e0af43a68dab05fe0a5c14a84b3258e088439e924f0ae213a44e7841706ea456c8d7912f021212bc91c87cf0bf6037c6ad849f1a62556c1ad42ff820e4b6c01d83eb010612cc963924f082e29e41d582ff05e6149c4e188dc8e9b207c4688297000e1f6c250819d95962b6c4ec8ad30e9a2b420c8c191033929e601c8d2294b72b2c4ec83211591207e39b82bd000e23bc31f85fb103e1f6a31fc5d30baa18fc6e14a01846e093446dcb7d11b50af6003829714020d0415e8a0789462b5a15ec2bd052e001c500921314b528066d582bc8343093c0d085fa939f4b1c80c9586936b156470642bd857a273c3ed92c70e7a088414b8295136a1c442b8912f235e34c470e49ff974e27ec5c78a7913fb54445cf49f994fa2e5a4e7d24f0fb5268e1d08c1e857b0af400388ef052e518c4e78341067e0b8401d940b21b6402495c89a311aa1f3a4e7c2bd28c6040c083806b06320a5c14a80070e6e00ec0418a870bf60bfc2e2953311ba2a3c1bc9037066623ec20e84fd09462b2c4e78b871411273e1bd89fd13fe281c4fc8a01139e197c39394fe951f065c0e188fb08392a1e15e8b1291f717ec8998592857b) (ReplayFast.packedGroup 6 0x342414285e483ef148c0fb4dc9850a37228b5d007093d45a613b8e84a2c309dc380515f899a1b6ca394f438486550a77cd1e9051e38e4a9e406980d20642698c70f0e0a34c2767cc610ece0f744eb4e85872a076a2fac56f0be936fe08480e103b51bd656d86f51599318677c8e84933f08ccabb8dbe88733b3c86541e78872079c109899e945309bc7a141e7887228a207cc1e701f10efe1df829a9483267c5208c60a0cf3dbc16e8f1e948b419c5224c4d853231327f5c2990b163faa0a5c1bd029545761ca8134a2b719bc09b5155995a189c0974d5994f21c3c6ac51518b1617927f2cfe516e944f655595cf026d44e646d8252a2530f9421b51118cce1c624b5c4d912d533d67b1930919e9158e38e856318f9442e0a892dd221530de1478c3712893cee888812e9803044423b8aae97fb1d8c00580768aef14fcaaa857697234fa479d814c92172fd460084d917f923f684e8eff03ea43122cac72511f911a61998b90878703ac1e1419b833611a2145c595051519ce00c80071215037e19980de870b0e143394cdd841e45d245fc543117d216e1c0885a87df11d41f74b898456337247ec44111f92ad655a93ee8e370c845c4449d8e3612722e4c5c70b921e92097c12f1365409691183611cc906ce1bf81b29897312c29391889fdf41ec8389015204a3fba05bcbc1016e263a893c3e50869298653089cca08307e41009040a233352c38c511192da137c6564f719e463dec23c8f70845b00cc11648439ffe210c84e510d97961c72885c117093d442688b84ac8e331c64189510796e62c2c19289ee85170a2ca6c493f8cfe24fa335c52d0cd6542a87dc111021e4172803c707200d43c6019856ca1cb230415f50e39cfa015477e4ce1886a10dc3848ce0a1a7457c8da828ea1a30f7484e471581ee272a0c9c193015518ae29687150c5533f667e910ca0fb41f45f350aba15611ec23a8fbe8103016c0405045a1d64e7c82250bb806a00cc78f50afa15642f423c8fc0a1573f1c86184772191312e9e8819718950e3e24b8495071d41f65ff8443132d419e1c282be9c2f009c6f08e16a0ab4c44117504f8e66470a826c0f7100d33860f9851299873704a8440618142018407749cb9366272c26c89be9583330c56084df19c106fe0df8d34a08b10dc21a80eb2b41312e8c493d10a5a26b252bc493233929062208c4a92cb2594520844114ad17962f2871c9bc3039c6f049179182245a821c65d26fd071e2e685cb15c106fe0e381bf0411179646d85e4a08302ac0b341e98aaa07a2815c5f5190940a6393924898bf317c8ab5023894e128c1e7501d98f62a6426e8c76a033184c8c45009aa4a5292797cb05168a299479789e499572c2c4f78b71165e05646554cd3832e133a5fccbf9067d308e160951512412afe61188d919a525b655f896d08822a9a803c70f0e2e1c6c17f401f803e0b0a7fcd29d0caa38e27f5c5590a6d26a612688db0d6208dc5be824d0496382c46d801b003a26a2458ca3511622bfa7f2c4df14dd3cd679a8acc9fc749744e385369fbf012ca9f4a9586ea0b9c54a4931814224c27ccc27f0b353e5e1378f8a98af16bc629d137124d2f1e5e387aa94f7005c53d4a8d8236244a3c2ca950b361e124dbc34b061d26c65468c5309ba315a4b4c969136213744db44c7892a131a7bec8a515a53d965858afb063a27ba18bc299062d1af639b8007003218f432191b28c7f18fc2fd43c187820f2425543e38e4e0f8a1abc3570d793d7600380190c7e54a27adc07113c521e6982887892bb257459f471984021c62530ca73064a29826dac0f712e122562b18db48d0322543404f4f8a864d7411a4f459dc20b747474f418c2611aa6a3c2d905963b424efc9df1a8d2bbe2a1913886370c6c5774f3b81de1d22713c01d1c4d3cd64bc80b114c91af62cc86bc9e672d042d48b449e5f54845a14f2d91b60a5a795d5751ea53c6e11095ae9cb7533472d41ff853207fa776c1db1d7f1cf48e84a47948e4122755cb0b16e60c7c57d4ea18486076a739c5830c9139c61cc8c0b0e391e6e2e5879a871f0e3c1044e5ba7de0f34972855d062939561b18db29c9f51f49cb93b0943712d450d4e398bc638e271ace3513c938e6076828e9c6b2c141928b42943b19fc283426584fa076c1ae8265143a098a714d55b05e5256613e89589c4f006c0d189409c4b094469ac0131a6938661ae829125e537c60ed82a301c20a3a6c6d29d053933f68ed955a99830d3435e493992724c2a643c1cd18f30a646224c4983a24fa231ac1cd007a021c14c8634946f28dc2d48a3a850f0e641cb8c0b19fa549c143871d061a3432623c1cd188b00f472a814d01fe04143a4463ba6f2053408c84d48c6b041407f88f88a3318ec28c863496072c0c8da4c438b521c946f84b0f85264e7a390c0ff0e41277e58789f3063e277a587c32b161d30fe84b82dd05a63ea4a28904e984b06841bc4c1b8b522d72559cca727110c6e559831a982b02745e5c2812a652946809826f210d291e169908894132824578429987060a623c6c73b0f1928be76d86c71dbd28264f2831d160927fe4ec831d15911e3639b82a2875f230416242b599822b1a14dcdf9086904d609a82998712076e6c6829883972f74875413587d6021408390fd28c6309401d91a9004e149446e8135067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ea4976842b267101fe03f829c825b0f7c29f806b00520a740789583059601fc7428c6880ff1644a6c8109043e076a014c12d1fd24194834853f02be00a4768802f07be012403f8f4b01ee5794a7c8c7f0eba09b413985e721be403483593b10a9209dc224d025053d01fe03f8c451f3501fe0968fe900523b44024906520d20f7c29f933720a201fc1648555072a23140af84490aea51e4433827721be0a7c94582f506761cdc20d906b0bf609bca80900c8893419483485ed10b101fe1ef80490a7e4cdc2aa947d08aa141c3d387a921be1d2c9458575291619742f787d48053057c834906500520f64a5e9056805301fc0198f4b10b201fc0198f4b0052057c0968fe920d2155429f90650bda15d443387472876415c4dd840f20b501fe834812d1fd215540af853f089215d443887b1007645248ae8d3707d601fa224d06920ca17b483582fd8a9249fa0afc12d1fd241a4832844920ae0f6417e815f22921e9c3d487470e9626ec994905b081a41aa0afc47d02bd0bf60af82fd08fb00cc0818f4a85fb0b240af906920ca112482b83d9025a3fa402980f10a7e376c0808103020e3d2c8ae905105ae1d647cd89bb00721ddc3a4814b20b60744403900d118e02a4492415fa0d24194224905707b204b47f4805301e2155429f8ed1005e01d4ac18c7f1a4e1d743b285ef21be21c494593a502be0c7c17e4449a0d24194224803b00823b441ef847c88934194834844907be1ecc768447d9f3600d4078812d1fd241a42aa853f1da2012403a93370eba414486f9169047d112607890690a7e41940968fe908923b440178c7f07ca17b4add906a889304b47f490690aaa14fc832805d26560f9c291854907a241ac20f85ed0aea57c4224412da0d204b413e900d199a3d2c23e826f10b3106c835447d999a11f4768802f0a7e04b413e900d04ee4f843d387af0f521eec3a387630e9621646b090570a1a526462393a926be084c8cc4d6188fa3b446b083e51599333623e8ed10a7e04b413e900d04da36443d7876d21fd11f602d812d04fa40348ae940120a200dc01c8f4b1f360bcc136847c891f21040f693bb091d143629f93e107ba1432623c53f07ba012c4d3412d825a333476892cf03b6311c4978cff22ba4142666d069273e415c62393e129321ea40788ccc988f076c6238f4b1bb609b4923900d069e0d441cb83991e5904b60968e8505e504b61648c471e96472483492071da2468c0ed80f106ba491c0965207859241a492480f1240d4926164906928fa1ea4666c74b1999481eacc9206a1ff00cc87f9316a48f09cc136906b24464032666d0690a7e4e7c82b829d07ba3332922d10b095935861ef9064988f3a1482890691ac23b4429f8ddb273e415c1ee804b266e311c7cd5207a73e415a622c1cd1bb63112374c3330dd14726048808f20b6250c806510f81ee481a87fc0f720c904fe887813e9a6f4144164801d0026376c16b8f9b21fe052c69b493b820224ea400d3650c921ea428d93408eb3155440087470eb21ec4433824104660c7c66542ff85fe472291fc71d1246494c8a54a2da7de4e7c51651d99bc24762823cf9f05a2411a91dc3650681403e807826f20e948d624c89b4985b14ac29292531859391e6d98e4703a948be509829ea45b28c4104522b90361bc2914ce5b254944c601991311b21489e943828b0e3948762a282d9262208ca172c69505c90eee97f923f0775211e39b8846a4370e6c104501786ba068a719c26d202d06560fd81951c6548668a692c12501485e1ef9478a3434a1cae2517183164682896c2130b2940ae003808482871814087814290c3085432d832d26fd211e34c85fb0cc2198c30c483b88863c02404c72310111dc6196902a885b034c896842d0ee1078e32d86a108a24acc41d883d108e21840f19170839f073c622426784ce1c7290ac55507dd4436943910c9e4f166c7314f199e3209bc79350558a8a4152874c7ad10fa18dc96b860320b91b3e39386ce9fcb0e547d54cab951632aa6e5cfe516ad36460198230934f00bc6c844bd934e02c454f43fb8b0e12f46e590e907f50b5616a943ea4230e1c19f520f9e0e01547405185860e09327c0c075230a4e925d9c0c918891a162e6868484cf16641334bb1976215bc5d94f37a1b23cdc1398fda947f001c51f4f37989e3e047bf8f37240e3a1a465c8cb07a1435637286db0b720bfa856d56d0a9214a473286b89b13302c6c4871c852b42b41ef8294a15b42b41ed8f14a15f3c1486683dd214542a685490d4a15742ac857520da19e09cc7b7520ba18e09cc7b452078bda31fa6b3c3dd1eb130466be956d135928c624b8d6686af18541ab871c8ebf0e7c025875e942f3044518815f142d48062aa82408b2f23242cb86f0a3cf09cc80151e586da076a8efc34921c938ce719828ea3af29940c48b14a397150cabc9364a39315641e9506f9f3a41dc23c906ea38b0f3c1e680132b5147068ce82f2a37b245c1794ba9973e2ec421e8ba88397072c7fc489f913e445a435c53b0bda21ac99451bba18a3bfcacc909ca37311d485f43b187623a8a8d9cff903b5466e80a826f211d42a6137903a9e1f3c3c854959921a9465e8508f032b32432a8c7c26f206944a62079128a2ff152c3c451758dca2df28b7c4d50e22158a5bec23716fa162c8b6c6e50db6) (ReplayFast.packedGroup 6 0x60c3c987950f0e1dd407c817a9b4336841fc4ed18c0611e4088939a9d3f29c40588ad8946f0fac8d749b783f226da41bc555146d1e663cc883684cf0a6414582669ce3086c19c4e4b93d238ee4e6813b13b924963d6887d124938be3c4852725c51f863f08e3a8dc30b745fe413d821e04f236bc6d70dc2236a163c227234e176433582c69c1b124c9a74deb8e5a54626f0c3eb281d376e33f93a49b6b1cdc8e847bd9bc210da123c589048e1ef43be4db1800e27c26d0c4b508e121e629e85eb0cf621e42d747818f021dbc09e801100da02d26cbc21126f527161ee804b1f01027e1cf809e92df25a44b784db1389360658085a9158d359e7cb8fc48fc72d1458a8b370fc629921c1d5270705308e00382bf2a6a308c08f8e408773012c1dc48d5860223525fec035177e4b9c5fe87ae880b008c2024d0d87464cfa03fc54300fd08161028d0c829707ec0a541cf8532073a6adc4db22e1338e1108d5a93a7017c4e947ff87d61ffa66ac59123190e2600383889987149c6614c3f859230fa38cd5030e31131e2638e1a952b2a541bc4c818a9638ba1c1c3831ce131fe2de8e0c880b006c20248bf84de22fa637c3251c95143e27a850e97d331dc80e91ea97cb36c43d98a4296ff2aacae24a818a6e100c2b84a2b808228aa4c9cbe913262a045bf8da117c9017602e8b7e852b0a548574c6998d241cc1ed8edc98d30f641ef8ed298bb3dc462e803708ee3dd262ec47508f63c82622c4751d2d28feae68bdd147e34021c4caa90b82484c62e8c45050216441148389200e12b21c4c3891a1131765548d970b2208a462e85c1172931765548c4505020e243478d08988b2aa4911836103b5304e80395cf09612aa62a48e64947f0054ade49cb8e5e44f45ca49bb8e4a31124acd49d178121be003873b18ba1a623e6c369202d1aa61f58b3f08c3564c634442b947e2812052c299231a09f49e6895903b60294182921a87cf39f41368eb6876f1f347b44355a31e433a120c02f006a3a520ddc5ed1825063e8758e84825b11e4215408384de406a02ec99301622a0202dc12f195a13644e58ca10882335201bc12d006e3a7c01d8fd900b63ca420d8fdb1f8e17b40dd80831f7a3f1c1aa805d18de063c7db41bb80b6103c794412d806e0fac74f405b806e3a7c7e3812d1f7a3f6402d83d90f663eda096c40d1fb604b42058fd4825b3f647e385ed006e3a7c139803b26ca4f4c32487a70f563edc28f8583104e21dc02e83e71f2616bc11480a9004e042c8d4852326460edc2438fcf08c2136422e407f81224d940dd858104e644c426e91ca806f3f644dd86a91fb600dc2068fbc806f3f6403f93e10f5e1db409686a91fb6090479483ed006e3f1a03fcfd9025a1aa47ed82411e5201ac1aa826d1f2609f403f43b9812200ac07b83b928d51aa61208f291fb209cc9f087a90e963f1c245c3df0eb109061208fd90d523f1a120cfd910de04b4245824093770f7c7e3486f95b20d561aa8fdb134e3a7c003886f1e5209cc6da8fc690df0d547ed840f1f7a16044d38e9f0bce304c245886e86ab0d5420d8f2886ab3f644d38e9f0bce04b47e380f7183e0d547db49a7800e32020fac04b005e269c11888b703ea143410987a70e524cf4554486f825a3f62245cd8104de122c7c943559fb2019c43783d707be0d5474f486f90de09b42228f9290df14fc6c887af0eda103401bcfbd006e293407b8e9e8eb314fc2f691030c91051629f875880b70fb41f5803b0106017463781451f6d00de7de83eb00b641140418dd3002a00dc7db93cd1e5210847c9826d17391d66029875913751aa62f6824188363f6a096c02f1f8e0f7c7c385550a7e012403582411e5203dc63f957129f201d42f38f931e6e1d742c890df047e09dca61812c84833f1c1ef8f870aaa14fc0248d8108363f6c2f693a3242e219c437887104ee437c3b187b104821aa4a3e93e105ea0b2418e826f1f563e4c7f2833b2a02338c6834d61859600a26aece7d1ace3daa323c1fb03e607522c5cf51035e3e821e8c54700ce15841e9849907a2357411386910b1614dc3068a0d0bc64e7a1dcc7f70e8e012c2108647077134de8f48e392b4e3be2693c16722d52b0e2de8ac30c31317e39f829318bd2e6e0b2830e962327d4588832516f520c6383870f0e2e48fa386c2a303b61764147446988d220c20b1cc8107d6086493f852300724ba40de870d276a12cc255816305da2e6c89f4163837a086401c92552216058ca208e4122ba2e6a386c1d123861c3410c8039037a44fa51bd0f3274d27ee0038a3713f53436050922683fb10d41458436829707e40fe8d0c823304640a54d219dc20b4c7614a87896e2a1a3a7c2f70e9d33364f0825713b5237e39d83831b8624bc8de43518cce237c1a8834917a131a60038b70988f311ca6a8a5e988f04c4a8f4c458b9a16a40f54a2785d24fb2159c2b30cd524c6004804304ba09dc8ab416b82d624c24dcc70f0e0e236c8c249258c063482425c15b041a136c8b881331095122e13e89b903b6017c03183971a1902ee89587af0eda1e9c3fb80330b0202441fc91e3017612d424548c784fa1fd4132895919c654045138deb24a52316010801504c2251242cc54b286111f66bc817708f91f5601982d9243a147c8f1447da28201e2215c02d05ba15b20afd3a526b6)) (q (ReplayFast.packedGroup 6 0x1f468540039a8a000c6b4841d23f644ac5ee87af26a63452175c1a51a8a35bc1758d730ed64b6c6858463109a21543fb87b1149635a45588d7688c71dac28084e509c61afc23b880c85d71daca0d840b09e213ec1f28a1109ee141428085031942118c66341539a8a1dac0a983e522fd054e6a6876b0a02140c6bb8cb10ffa1fec41688511016292c6548d691aaa14ec2058d7305e2054c0d284e50d7e193c96d86751032342a0a9c0410ed614042818a2b05d6054c6a88d0f021657b2406ca111aa11fbe4058e0e8ed71fbc3b584191a891fbe6b987ef105635a46a7876b1a8a103c4108d548fdf353c3b58d4508f6321c6b7476b9a9e20ac6b48caf1ae609cc3f78d6f08f606bc3b582dd18191fbe4068d510fde3534648c3e51c5d1fbe4068d510d8e14143f78d771922342a657cd4f105635a42058d550a0a4eac40887b10ede20346a8803304e61dac895931d19da35ba406c80d1aaa32bc2058d72901b14149d5880d105a328c6b24ced859206945154ca3a75620443d8854104e6399a3eac67f0fa91fbe08e85011bea49540d282c909ca1fbc8954c9199da2ac2512c0910a0a14046488a24956309cc9f0482b90560f5c20d83e51a8a35dc6a68cb10ff6202c525c40d19523552512c501194520ae206841b1a9e15246a28d551056105c6b9482b8a0232a440688510f1235bc23d8ca28fdf1ec442a42a985ee0b2c154475d8e7253ca399c2191b7d1bfe44d836913bd1b3691c913a8d0f19fc9978d8a898300d4ac7823488bf292c4158ab082fb2d5c51289e9042a001c5ac8ae315a205f459c86870fe21f9c9098b5d098229a4a79873929ee117a260c5a90d4a2d1c87583ed09822072352c5cb087a4812343d1f123aa2d7427c8a6888bf27a410a800716b21cb41c58b5b139e55343f687ef1132220c34392130dfe117a0beca2513d208540038b590e5a0dec1c584a716b6273caa687ed0fd21e1c41e889902fa572c47d445f983655a20bec4a7139e2d6c1eb89e9000e2d6448080f10aca15a42508b530d9a140c0ad94a52566196c30191f302fa012c088802d00ea1ccc3ae85cb104e1e9442f86a508bd3be610c83eb019236fa647c02708ca2fea5bfcd7b191d2896594829115c523ee2508b528e674ea402593ca8de32f7420e46cd96a627a44308b2889eb150c51241559df21bc4909801909f213d43998fa30b7e144c0f786cd074e129c89989292b161a24806815527e2405a366cfa31df21ccc27a9221002a16fc42c841d0a2607bc3789213003224a491c88fb0baa174cac586cd16fe1a2280ccad109b62b52806cef909f252d4806918106e1405e1d380870839403677c86f12442129c3284fe99f3a3e841dc8f9e9fcb422483f83b920ed3f5e1398f18933f45244cf41438a8a050a792cfd704e63c927edc01b250e03a277ccef91f452336466803705a200a2466c2d311993e8ea5a85e5a4260a8a15dc3870bca156c1448a1305761ae2123cf891f4a3e8c78e82471f3d31168bd8037188a3a62680cc5d04da09cc68046f18b8213d42a587330de252d49099239054528f6a3e802f147934067c8903d08ee40e23abc17102ee1d5a11dccf91fb608ec33f8b2b04e60d24680908684774834136823b20693f6e6ea826d047640c20ffc6eb03fd308ea5a864e85330a646114831853220c250ac299142905ae14c816a90df0a6443742ff85320bfa7ecc299246924ee14c893a850f0a641434bb385322eca7eac29922193f3e14c90d48e430a643904d8985323622181c299060523e614c88f89f8f0a648a84fbd853245ba7dbc29922d93eae14c91de94630a64518435785320d5a6e4c2991b913e6e14c90e4852f0a6414b4e6d853239b25c8c2991721158e14c8562871f0a641c74f97853240620dfc299037d179614c85e4922f0a6448b44c78532131a546c29915193d0614c8f4099030a646404e1b8532386a1d7c299075d389e14c8e2691830a6446041c38532070a698c2991a61070614c81c099b30a6466c4d0985323422614c299185122f614c88bc84070a6410149b5853226d2027c299009d1b7614c86dc9b8f0a646e34d178532345a349c2990d25341e14c8d069c170a647054c8f8532323a4a0c299128131d614c8c74925b0a64496477785321dda379c2990de5069e14c81a68ab30a642ac482f853220ba491c2991245248614c8920923f0a6448f491b8532246a48cc2991231283614c8a0c922b0a6448a4669853219a2489c2991225184e14c8612921f0a64487490585322412720c2991c8123fe14c88fe9a3b0a6468e461585321852473c29911cd048614c812091470a6445148dd85322372356c2990d59209614c88248e930a643a4471d85321c72104c299041135ae14c8d6a9b9b0a646e649a193422e7c0588a989aaf31fc19f4c6998d2355a7c9c29924592c9e4bb8b25087e2c9a175c2eb21c13e1e9bb826888132b4c56c8acf11022b6a0cdc02124a619440cd84089f030b6401b4bb197622e7a07ec21301f93dd659f898308862dc27b8c28503b53d2e84190c911fa19fc86240ef85324cd4077891a901f1c3c40741e98a7e07a2607d2a1235a303a674c29919d13cde14c84931a3907f694e859b03f9122e245923326c93cb6137936a9e5309cca4c4f21853209f460581db072e0e640a58f2c9df351a449440f9841e) (q (ReplayFast.packedGroup 6 0x1fee65f83408feb305c95b8c988d730b646b045578bee17e400c85bd074e16dc5e786b90aae3764726837505c2231461b92870f3b0e1c6ee833e8d73103420b8b848aaf3d04309855686031dbc9278417257600642a483010a5a48940f785f90bee185435c4301882e1dbc2fb83e50b6e17e495d84a70a92006429b879d0e1e2b0c19f8bcf060245da3cec4a725760064908479192d225bc26f896a8edf105cab347699f1a09bc7e946b98d720dd203ec6b900f915062a085190c6e1b1c30190bc8ea300bc781470b94f6021c4a241dd869a07721a3c18903da1f941a346ed86fe0dec1be8c028b2724bc149854b0b26336a370c8231b6d1b5e2a18273226106ee7d086ed1e3a106c7d38fa90a7617b43768f1d0e1614942a58037081e10643708f9f1f4a160436385ab10ea1d2c36b87f51f1206ec747810301011b5e7d38fa90a7617b436b8f828e173e9c3768f1d081e1b84a1846d78dae13ca376cfa70dda3a3c17e8fa90f664f4c7ce46ed8dda3e9a224d0eb08911bb6376848b1f511bb6376840d1f3d1bb629f83df01ee0fb48268fe91f120e241f289788dc33ea47cf86e107ca3e72370c5ed0b020f5c2108d870ff6215c004952b07ed1b5e7d38fa107be0f6474787b31f390b1636f871c82c30d246d9809d1c8614c443182c5291a0ebc00b816118ea230a369d0ed0842340c3fd41bb8b1209bc0dd468d8592193c51a814f006d190e346876f0c7a190c509424d849a382c5e68a008c4b0b0c7a245b392b22e8a2cecc1d0e15164e308866a865b27d41968b34893b056c40a401b8026006c75088ee8663062412b83308643056c1098071064110b692c879c869f15543434321887e10b20c0c15b042a0c8432f8c850fda1e1c41e85b3030102a68758d3701523f545ee834f0939145e81f826d1ef50c1629e86e0851b11d46af42318b020e8411884f50c4a1e9a0a4c3410672199c1828d090291094eae1829c837f1b5c4ad40598a5a1834146825280af015c02c81be89cb311c72544dd8a862efc3638bc68997001c00c8e16898f0b2c3e544bb8f5a147c3a84385800e0064407838486cf00d41b3442f9e0a1b1c78143b9898e386c48f89ad092a132a1b3cbbf0f5e1dfc3d3882705ba15b421784dd22290c261ed83b885870b5c7c042b985961da449342b5812244c498e851726b1091e3ab89130042218c46041418f221e72093c6ed0dc60ad48e181410966184415a86e30dda470c0a0831b0456091c36c84ab0ce21dbc5098df902d2001c1748695192e48a46e288db024e0d9c2384141856a091c30882e9291a1b8c36c822b057231d407f8309023e44d40a081db22b61b4c555924085731bb4123861105d208ac16182c517aa008415c924087ff0a441b842b98dda1bac15c42c3856a0d841f591af0dc6091c36c82c312061a547b88c9686cf45648ed431b8c8612ca15ac6eb0569091e12382c385d21844920424785d24c041b092f70c220b0c1ff86eb06920c6c731802106ce0d0c3769219229a437436c8923017a164c123431b85d24c041b0831a87ff18441749447291a1bac63a887e858318441748650856b21fc17486ed0c2208ac2a582b5058a0b045ea80210ca20ae6401841c856b152c30882e904560ad48d3854b2a52194215ac61105d21bb427282b902360d841a4854b10fe1b6442f822b111e1dbc328914b0d1a05542ce83ff0976297405b82b50b17162c841488f8c220d842a5822b245d1396308854b10fe1bb4371822b083a223c8d384e4911f18441b0854b045648bc376861105d20b0c2a586e30db208ac4818c2d070d21fe43f83610dc6369a43fc61105d2217c53d82c490cb236c8ab48038dc61b6448195e119ad164e308822b1006164a431c27f04c5217e308836f10a2490242dcdf109f6076a42ac0070032469a25dc4bb1cc5214636c863d0c86248c8f2884d84ee1c0450947578502549a074c0e903b5000e001875683c7000c0f1448f8006123a416c00312a120ae00191649053000c43f48218006216a3adc0030eb5206600190f6901b000c966480b8006490a3cec0030f391e7e001879e83db000c0f6470380061c0a3fec00310c91fbe00188628f03000c42f476f8dc61b6438e476b931e2e8c2218bc08897112c6a946bd92820942282c5bf1349140e84882d320951406841908f0bda423227dcdc9067d139620685fa88c7106c35e43c78c1a20ba03ec1c106e9000e03e80031a990efe16b8177022211dc973400380061dac175c03f1379054e13793e080fb01f43b5854b2862000a03ec00307ae35dc658841b081e1fec6b487ef1aa900162a386df0b72156429b40039a8a1dac00183d722fe152c6b78d7725d20eac685801707ba35347068d5100fa00146b9407d88ee06bc2808a2509c6355442a840d0f624d946b44043aa0a00c6491937480231bac559400382a635146b78003000a35cc0d7876b0a961414280850300220e9c0188aa711d62aec55c83fd078e223a018cd730ed6152c28184a702aa4c246a8847709422ab2008c5050a022a5c54e8de91535001620584171aaa35a465488291021000e001876b0a96141428085032836102c27884f7074e253c6508cc7000a476423383be80070bac16481a51a8a35bc018876b05d20d8c687810f0006292c20688111aaa1dbc1d08091002202d43c0804301e2) (ReplayFast.packedGroup 6 0x33dc1ad46cd90a21b32540c3eb14e708846df4a458c4e2dd251ac0071b622cc4538951716f1165e39a859691ff23fc0a34a318e0e144a50ccf571fca3b82509c5530aaa3fda378ca3f0de127de3fb95e693e7284c13782731e7d275686790b90dae3dba3fec88d0ff91a767f98ee1212e425434e90888c7f001c00c8737083618fa00dc01b171914ae297814e89970b3c29541a78dbe069a1bfc00706fd0d9e23a836684cf175c26540a18142099a4e3c5431e5926a629e8dda814b164405248478e1e211a143c27d050d18ae08191448a6b14d43154405802a10124a2c0151289218e05088628d13152c344414b83de052a40bc201102d22560038894930f336429b48df866e237a49ecbdb15010d4619a8350919f34d45c843bb8a5a330a0f1c4d903c509c613883ba911300ec907485fa2be133a3e8c7d119e9211e3838fd88c0f1cbc91543fb8c0e0fea410c5c11f9d0e3e1c78d6a8c57149c315481783e228c23fcc37906ea0d34179430b948a0c2c42f47999b86211a37dc2f315f628d416646a583760b7484a42cd806e00a416688cc80af015c8c143c78c160f1a2f2cda91af113b648787f889a70e5473144d18d72233a1c9c9a904990abe4fa898916a20c845b3421196e608443a082af23ba29ca157cb73034a0e4c1578b7687272dcc10894b516f61c9456d85a925762d6c26b84e916da062c94188af0f2e34ec4f9421196e60e4c26882a324263be4108439389a2134c5998b770e5a2dcc5ad85e516f608440d2821d13e608541c9893d0fe2261c40b84f70192470c3828709095e1a9426c8b6d032e36ec276932d138e2d3c1f68f93019a47b2352cf69218a1a942d48cb48d4b1bec44445e589a217945b944d389a22ddc5b984d31686110c21e8987169e484c10894f30e122f92269c4d10d4a08442698a728d4b2ccc2688b770e5a2dcc27c89f316f62d6c10a83930fd62234352836315b62c8440984d916da3be450c89868d4b2dcc5ad89f316662bfc4ea86a48b3b3f342f68fca89a72dcc4f98b5b02662ccc2688b770e5a484c4c38441169e37a45b6818b09b62f22268cb730867493c157ca7316b60abc26f8ab0855f2d6c53989f302661cf43cc81850312062c5908b6d0d7613a426984d1244a4aec20181f1166605545bd868d2a222bfc18c889b29720abc4fb8a59062646242ce871708651e665ad8a7313e620845b684e925762ccc5538ab0890306dc3cc848090432084558c15516f520865ad8a7313e604cc003898715722ccc1498ae915b602c441080f902b63914352c4a116c908465bd8b3314e62ddc5b98211168627cc35289f315622d3c6f48aba956310f4615421196e62dec539821116e62dec5998a73277e1fc43cb89f307d608845bd8a7316b6137c558421193e62ddc59982110e4e261c9df8a1915772ae45b64a1989d237a450c8b4e9573062c5538b5a9563531c0568dbe8d4b29cc5b98b3316f62ddc5a18ab1169e2b6c2d486a495632ccc6f48b6d03162a9ca7b4aad93e226140388b40955757645784aa7a77e492c69d4a9d91ba500215bc2b71c452a5e0208a14951b1d9c731817711d5292e1ca9036902b20547d74a47813a54da515c9e513ce10fc4b14945804202744a24a258a8a150c8674a1f8a960b92509cf7904da40f21e9c52d07a526b63878e0106260b9c54649a58e82088c8df851292df3f245fa496b8d72291a4b4c6631a7d256e9968d3517f5256639788d30e3925460198f68929f152c308885486631f043ef83308a071ae4281492598f630e454c89af18ed247e34586911899244ead085fa914f199c47748958bb2175ca5d46578cae1e92400c29306be28b214cc29901c23e6a3e1c9ef00e22cfa3ded2410c9e183c0aa90108c3b10d43de811b0c391dde2a188008d5325b409989648aa31b1c8e54533924a2efa295c7c921be0bdc87c800b240113161748611024e194a1cec5530aa2379440b87ee87370b6433f94a084f31e7c3e1827886ff0e5410f8bf706d60db4375837f02021aa43bb8a9315f50dfe1ca836b06c20db45fb821f0736106c08491af019a0e745378afb161627bc58e8f6506fe0564098820d03121d6a1ced3ef09890e6e39a822707360a4410f836d16fa14cc4d4439b873616e414e8285044e1cd42e085370d56373439a829d050a184c1b686ef06c20e5c713840d279d069e48781a68737157c2958fb6858b1b54162430187ca229c48988950bee0c04927839d0e1e0e6a180c301029d22562a4950529561dbc1cecd0709590e6e45383e500821524206801905da053c470839d0bee17e45f68395038a246c1b980ef05062252180c041081a2fb41cd81db0aae09941418301044a28521cdcd3505260e6c5c8439d989a0e7415148f791ee2dd2489c8a707ca01042a48019122616dc80382ed2215244e2a4876f094a1d0c626867105da4d82453c3951df2393205ec0bd029e06ea30bc64f0c2e00da34ec02b0a760f7c88746578cae1a7431087230f024fea1a3c1ad114e15fc1a34903837a071410448eb9fae3c641368f90915322a45df40d981b24d92447cc89099d02fe05f8a1f03810ebe18183ae90eb3bfc86890c4824b0494a6f485f8e3a0d3448948419df610847774743873a1d0a411cb51162e26ec570481587ba0f6c7e1480f90821fba3acd36524661d62401c0d31015)))) (q (q (ReplayFast.packedGroup 6 0x425a15fc3b71e9507962dd85b52b9e34220bfc0f903ca05fc1b6892d0f3107960f280f90ce60afc56b839505260b7c0e680f90e6e19d42fd92390f9e17546e1894f081e00fc2a588592a1615c44de83d70bfa2bec7b28d331a52411c80785150a8619141d083278aa649a216fc2bf072a2b5c26985931ec90afe1af821b05260e0c1a886651cd90a96428892c83cb03e4050817f866a378a0acc2bf124103e65b8815901f22cc20acc43b13e22d640bf8b0d02b210cc57e81390e4e2ee20bfc43b16b210cc57e862f13e204e40f289850426114c598872725420c9c3f687d305be0a940bf8211068253b488b8b6282ff07945ac89f1087610cc57e845316624a843f68787064e2dc409c84a7155a05fa229cb7101f31d0407c91dd14e110ce219836908a5119e26f80b1298d10ee2198b790876114e53880f916e110ee0f2848c886f14f4acb886d26b510ce0f282a281f32d6407c8211034a07944c28e9f041e52d45bc872309be189c21d8b1f13e203e41ae843281f352d45ac8b7915b207944c284df094e2d0407c89f088672bf409881a50d19079656c845308662cc4233835d03ca2bf421b8a711b6212043c9878f107a21145b8889316b21a345b584a315762d8a240c45308662cc41ae8afd1b6229c421b8b790c522dac4498b7088cf10cc598829115ce10dc5bc845314e236c458f8189256a1f943cb8d3b16b1114e2198b31073253cc5b84437a4262dc2219cb591b620e2c5b88433042256b421b84f916f2114c57e83410272303c0dd806b039a29ca229c43708a60d8c58f445388a62c345b88433042210dc27c8b790c4e36c41c595ad0442085433986a326fe225c32d84d916c62dac0b48ded032e228c47f445396e210cc108843709f22de43138db1071656b410a9042886f2dc421982110716484c51a443396b2088439c8db10a26477492884e914e22de45b5818b154d0f0e10a900926f50eee3ba879e86ff2b6421e8ace857f0afc44a8f9a86734d3c8e0403980724cca15ec27314510a6639d95dc852f1f2c014424fa7de441a055c5432b2100962a48007004a170c2c783eb049e02ac9ba8529082e106c1f28433052e4aec540429787d612b444f83d705320a5ca5183691df10a6645889df14310a5e5ab821116ea2da458591070c4e1a8432e88088157009400380ab0a8e247a055c3eb049e129c00380250a5255b41eb83890a92105c206841b074e0f9421985c3225e0a5c77c8dbf03e602ac3a68b2f15162a3c333801a852f44bc10f873b125e0a5c15e835f06d20a645ab8afb11ee140a15ed12f29462b5c14883b71fde0af41ae8a4921c20b0c57d42bd800e0aee5b88b1d16ea26ec5724137998a47ac65d4025804a1bbc827890705761cbc2dc85c1049e001c4698b9516fe34c409b81da8577093c252886f06fe1c5c33186670672290a012c4510dde0fac012821f06fe458c68d84151335009612786ef209e12b415d86db0dca1bac1dd8821141a009411583c3057a0b3457d43bb8db61bbc82784ad07d60e2438b88f107ca103420d91db146e44bc24f835b2a5e0eea15dc6db0dca16e42e0824f000e19c488b93ef2a0630a468485df06e20d2c15d43bb87d610ccaad4297843e0a4414b433987d60e2419c8d19082a458c10f91b286730e24869837f03b5093e1ca8437067230a412786db0776341c19f43bb886e093c1c48007060e37c219cc453086e1bbc82786db0dca0e241a0833906e21fec33385c103b6241c6e483bb1099114e21b845186da3be221bc437072a3be221bc41b000e0fac1c4912f072a1524a558e1c8867001c2a4841b081a105c8978c10879f311c71d43cd879a0f3c2968c6c885b0dac4ef43c388a60dbc6de42cd919a0b6416640e78032152420690eb086e10d414d80e70e2e1c241d38417284a00641e1802708ce3384a1e43938042005410f83eb12ad06761118741015302a494e40a1934e493c050416f8a7e1792050c2230526001c3a094b52576135c20c84e901422c3c7908adb06ba0e4c0a7889f02de212c0ce89cd13d2258c4f689dd13d638ec10780b1031618bc2288480833b105c546416f94ba2b1c4ec8ad115ba2b54569862924064692050c433033a4aec20b84e905261d0411180070832135ca5a816f085a259c53289cd00e23ce43b387cf01420e0c7ea8a9706ba005452f9221058510b6003842d13da260459e80f9826603e2216c007031610b44b189db0162034466e9133145510b60c5820d026606d43c9878f107a20cc42284851576171407c897f085a262207cc0b100e203e22e2cb45167610b631384a3042105be4f48a69167225f45718b55041a01c4058838101a2062c79c80f902de10b2219c19d2576105c27484d7296a0a4c00387410942129c2fd84330b8a212c40689e914d225f45718b53105a2d52425c9f5131229d45758b6716de20b6106815b01620e04068818b08592036391880d14d629b40f189cc901b189c391880d13d62d7c10681331a91203631387230cb6229440689ed16360834a76835d15f1067695d84e9296a29740ce84a1094e2b4456e8ad51efa10ca0ceca5d257613a4a5a800714aa27644b88ad115ba2b541068ab90266062c350882d1096067256dce2718bd1f8e3f18ade958b499c1514ac38656084255dcd5b0df2127255cc0d105262b12558c03f148e) (ReplayFast.packedGroup 6 0x105c78880411b3e0fdc1fa8ec10afa12dc9e688a11e1600842bd836302990b66019854505b208cc3d387ad0fee21f41ec8eeb1dd23b8c33f80911b2a146c28e83f926ce136431943d980660b642a282330f4e1fdc3a3839b1dee3c34780809108420fdc1fa851b096a12dc1da8f09090e4f421abc40d0836152402a8e7d1d0e39dc73d854506ae1e2474183d707ca19fc73c84210eaa0e6a1abc055083639dc74390d906ae56ec1eb83e507b90d5e20d8e8700aa39dc86c84171d020d5c737847b1cfa005c1ec8e8287e712d41f943d98a8a0b6411987ad10fa19fc9b3851d0bfa365423783d9092639e21eece83073639e21c3c3871f85052629f85070a3a18da04dc3dd147901f60a7814880d307e40fd80688047008c04e809b013201f221bcf0304e609bca478e7c8777421c5288273013a3d421bbd5e1104904e6a96813302722a0a190d16b09590c7698484ad26ee349a11ad53b00ed04c66dc8c5881fb44dc11a40d196ae034439d91dc81a325f4a5a80d101fa129c63d40fd81a229a4098835d01fa02c418e84a7184d0c7607c8a6913d2083407e85a90e4a26748ff40fd894e2e7a068c9e914d20834a5a80f901a203f456880b10b2a2d1a07ec9e9192a0c842518cb881a303e422183d713d229a4098835d296a03445da8c2f12a62b8c251819c81a3110c1eb820d063a2e2c1be818909462eb40ce815b15c603441dd80fc863b310c40e413194d227a418e813115e90c76a5a8b5d14d227a4106831d1702265407c8c4301622fcc2ca8de917d50c764f48395029e06eca5a831d13d2083439d80f912fa2c243338ad106ee0a7462180b116aa16548a785e3168d10962948b57094e01b62128b5d0bce2ca44f4897d00da14a4240821312022d6c4e7937b0fda1fcc41e889911f61c9c1bd95cb294a218432d853d26b6154c31088670e961d1c3d2869f10ae173c38144258bce2ca4294848113d21afc27c8a69094e2d6c4e7872b1b2e1fb441e889909422d4cae594a510c24acc69e843688470b746f9438d957a3dda1c3d0cd217e0d9c86243579cde39fc1b38e86867b39d41368eae866f2abc649810f1d950b168a582c4860340148668e4f1e0908fe24983cc842f347c7b741e58d2e1d0a0eac09107ee0fd428d84b7047e3a920c7cf1f1f8655c47c5405580aa164a0a4c8b109ca00da02ac41700a904de5c78ba723d62e82052c0a514c904d64d08924814b2cf45928b451e6a26ba02ac137244a07cc0f892bb0b7a16dc2df873d03aa052400c85f700aa1c3451f81351a96453c052413580aa17dc09b92bb03b6075491281f302921c3451f88c50b7a16dc19f92871bb902966a583571c7d01562fb81370b7a16fc39e80550d2a22f202ac1370e7a17dc0c780a52576076c09a924f0b7a16fc2f381d50292106c20687890756374c5f6801703ca0cfc2518e1b111e085c29490e3111240743c889b1262a10fc02a8aa3192a26bc6464217a156311462e8a5501ee1e442e241e58b7e31fc35a837483ab04dc0a48019094e15242c9873d02aa16dc20b924f25760cfc2ab85f703b60e1c1228dc106e904de09b8592831f1c7468389b9052613ea09bc2fd031e0b2409b84170bce052400c85b70b7a075477f90c528fa14fc3d387a921be1d2c20d81e51826295441783b71e42302ca218ffe83cb0f5c1f2935b213907561ca81d50b7e105c2fb85f903b60cfc0f2830107ca106c2568dcb25b219a463f41e5896607560c78333066e16fc0a4898316ea075459f89ef165e40a458541d58b7e063c19b8b750292079c2fb8d070d360ccc18c859f094a2d5c4f78b2f18321904393847b0fc1063e10b841b026e07540c7882f029202142fb8019072a07946d58ad713061f0c1f342178966075609b85f90bee15240ea83e5082e085c19e86130c2a42ac4b7433d9d0a31fc6f142178b7e0c020eac90f270d063e347833d096104de74285930b7e063c20b8301081a106c2fc915d0bb2179c1ca81490b3e07542ab837506f202948ed82ef2946085c5818f41026e185c5d74217883610341d381490032410410b41d58b2616fc0c784170602106c2fc839525b2075410bc5d907ca12943348d5683ab2d5c0a4818f0a920e542c985f90b6e085c1f281d518fe1ad435985de83ab063c1f2859f029215241ca85930bf2103420d84170b7e16dc18082170d361c3c87585d900320c640ea85df0ac6334c0f38237089e1bb42118425071a1fb441e8b6111b22c2a212cc090cbe316a211c423181232f462d4423871a1fb43f487eb107a1f5c4468abf0fea1b3c39383e30f0211ec21184251f59177e2c985f90bb23d042ef4617988a317407b898e83ab0d8c1a98e7103a9177e0c785930b7e105c180841b22ba0e540a4837305de311462e80f71305085e2ec80190f3904de2e28c551366085c09b45c5988a317413680f72076307c81045bb89b602c44df418f881a063c0a4895c8b270e541518149883616ec1ca81350712001c8978dbf1be207cc10c814905c2171437286db0b25171685683748b770e5409a8389083616ec47881db225e0adc2a4884c8b770e5420d81350e65164e0ed82770e02256442d45718d7e185a296c395014110be2178efe8a532ce4240c97d00e227a2229cb3712f211045a0443ba1d6076a219cbcb0bf50cd6174917c85bf10841fa40838106)) (q (ReplayFast.packedGroup 6 0x18142a282330f5a21f43d7876d0f4e19fc2659367243a366479890030d8e09cc36286c10eee3ffc2f4840b1ff6268c651839d1499027e2a282330f5e1d8c3d387c907ae0fac19e83e52a7608d403a8213013e0f4c80084ff217d0f4e9d68a1c813f18142a282330f4e1f2486f87471fda41b47a89081210a567404f8e59112215e44e093bb0cee19ec35385d08763010464883d31e020ec476b43d38592151430f953b228603c49bc81d106d20dbc0e282a30f3248942128a4504210f362a290e904650cf676b8ea31d921d3c77e433785060a1413e805514fe0e5401f87a1228e48e46da807b1c3a24340e042df83b60b5639f8432856b166449193768513055c3f688990d050756178892c835b0bb4a1741a98cf219f433f881882bb1814265936e829325dc7ad8b24828b09cc78140f597ae0eaa079c6eb125902d6079811301e600ac2a282330f521d2c3d7876d0ec61e9c3fb80910b3e19fc07a80f707be02d403c85070a2a05e428d851d0bde0fe490e84db2a0d03d62a282330f521d2c4d484170a9203d43c495bb21563ebc009801709260f4c23740f58cfe151411987a90e9626a43d387f707ae0f94283909d0a3614741fc84d9243903ce015854504661ea43a587a70e8e1ebc04884170a9201540dd878907ae0f9407a906d210a4bb49d2865b0cf603ca07ac76d0ec60244015830901ee41c46ef80b500ea01e40d681a9008e01143ad40f3805608cc3d787a90e961d8c3d3874700aa167c83690831bce012cacc93a925da4d449ad80f501e617cc0ad848f110d044e04880510056151411987a90e961eb443e87a70fee15242cf811326ce19fc28f851d0bfe18040a485730a320fdc1eb83df0e4a172c3c48d6d1051044e028802b0a8a08cc3d7876d022604747e18051005608cc3d7876d023a0c248268fb31f1e05140d5411d812200ac20b840d0a9201043c4811d004a00640ae80f7223602d20aed379034a312c898849704da40c466a890282270144015854504661eb443e87a7104e1fdc04884170a9207543c483d707ca0a2471b90c5217e427c25b815d0efa0a34301804b07ea116408985870cfa03d424442898f5e1d8c3d3802b061203dc85290a700ea002c0ae41d59f96014401585450ada1afc7e1809100a200ac11987af0eda0c2407b904d016a06940ea83e51f65075602a8fb31f1e05146888cd5183a0e5c02740518a9249fc028410d80aa4784ab882c30d49014620b840d083601541ab82d90c4a4364028810d0a8a08cc3d781d5056a3ad41368288856b43642a282330f5e1db43d387f707ca0ad416a826d1d7606bc23d876123163ae452b8eae85ab44c452681af1dfe3aec6cf843f15990ad674c8e8b1b3e162420f877d03563a5a144cef51d2611ec70241d588360b6486c80550c4a0d5c028810d0a8a08cc3d4874b0f5a21f43d7876d0efe0f9420b840d028a53340d58c4507ba075477e8e971db23c1c75285a71e1219fc2aa893f088615ca0eac0550c0607543b083d90375075676d93671e1906ae1f2823e828b16441c4840d0a9224d4224410d87ca105c2068f11006e3bec0d78761012208b4785826d09263b04add83cd19aa0054389405188360b6486c80550c4a0d5c20b840d0a9201447708f111dde3c1401b88411df606bc3b082b51e1609b476082290b2207f46888f15052a14fc2a985e5028a179c75685c30512304437288211e81014620d82d921b20d5c20b840d00a2043477a847b1d25043662280550c4a151411987a70fee1f24048810d08f63ba477f84e30842367c1fb83f51d7615f425a88a12ab60d0c16a8ecc821b024462280550c4a151411987a70fee3a5474884211b3e0fd474584b503fa556c1798af280a3106c16c90d900aa18942a282330f4e1fdc1ab8417081a0cf41ee809100a23a6474b8e951d2212dc16f405181220e842a282330f5e1dfc3d387f721be015408681d51db6344c7748eff1e0e108408891150a660fec1fb8745012606ac33c867d0b0a014441541d58a8a06bc3b08aaf17de0cdc77e8ee7001609b42108eb914a609dc13e81d487bb3bd474983671de50cf620d82d921b20154312854504661ebc1ab8417081a0cf477a8e93035e462c5f78ec704da556c75a91db0b22228449c433da1b20154312854504661e9c3fb90df01220f7425f84e3067a06ec74a8e89084222446038d9f04ee0bdc7458a531d19138e3fb90df1db63bfc7538421180e0fd417b84b52ab63b3225fcee91d2206bc116918b04da3b147598457869224e21eec0910a8a015431283dd1dd23a440d7822d231609b476284571d650f76048844f21b218942a282330f5a21f43d7877f0f4e1fdc1ee8edb1a263a6477f810d08420fdc1fa851f0b0a161c25f86370fce19e433e87ee87bb4364312854504661e9c3fb833d1d2a10846cf8f211d150f669b38e9a867b024486c86250a8a08cc3d78853035e08b48c5833d2ab612d4271433d8c4a0bcc764833d084207f45f543b587ca2ce216cc5490f120f941eb8357082e103402a803305b23b4c76e8edb1daa3b5c2a9809108420f648a487a70e8e1fdc1da83f5090e12d425b93d11db10f6616493f71a410b661ab80330a921e241f283d7082e103416c8f151dde3c1477d814501223ab41ec88110f62452416493f71a8d0f662068efb0a921e241f28f051082) (q (ReplayFast.packedGroup 6 0x8cc25a87a70fee4c8485a9099073641e20a6c545005e08cc3d7876d029a33e47ac94a11ed50536136901925fd02ee8188f3d016a409a03fc00100b20f941f583d7008202ec16482e7190e01fc78290892146433405590cf00523dbc9068117005e51f4acc85530aee0c943d387af0f520ae43a387630e96430c0af9379034a1b5a03fc0590176321c17382c907ca0fac1eb8041025601fc0a68dd514fe09f40a581fd0b36302c20e81d127d24de413184d506ca13f428888cf01e2465c0de827319f2141a0dec1451cf905365128237045e1e9c3d787a90e8e1f243b1874b029a15dc67c867f0066421c76b904920da4d44a4c8605042631bc4d1878302bd05368658f01213e4184017839f0c0a1e944d18583216a250c818407f944a0b9c164854d0a3a01fc0de822f1e961e9c0e887c9029a042c11a8553045a418211ac14d0216414c116c2ab05ea38920decdd50aa63dcc850407f837a375453f855304fa166c850909900fe3d620dec51b144a0b2411787a90e9606f4007810b029a069411a822d1ed639f44d48f58837b153428d82e7059208d412e82f51c4a06f40e28369128224142238283094a345a12ec25d1e065504831425d8a861b1c62985b0846b421c84485511ea1045e78290a30136433205dc05907ca02ec08b41198abe274a08bc04127ee15ec0a7929511c24cd48df81c5022e239c08c84ad257613e4289870714f2282c458908882334a9424f87070e1e0a0c89c40bba7ee01641f283eb094e053c94a88e7039a01048df857b044e206c4ad95c5083a02ec4b5890b057d016611380410a960bc42628831046a1a440a79295023223849a681c510a2045c53c80590ca508d6178854b044e20c41f2804126e60554922420f83f6039470541638a7a4b4c3a9408fa41a0d540e68721010d0136360881880030104000804d011e40047f690050a964b6c8bf82f1137a213c75183d7275a3f9c16588f30a0e20c433a81538622277a047c04d02a645fc8668c8722fe1e2429c90891c92433c292812b1ede48349b287a721be1f24047903502ba0d0c1a4896b00520bdc154800b054d05763788c4904d1023e9b287ab10ee1ebc3b687a70f7600cc2c18807011e097c12e92ff0a12271c07886a304ee083c0c485e70bd60a7ca6880d11761054e1f2804d0082054c8669085213e152c1788937109e42fc263906082a70f941f583d7009a14fc0a98f0521460124017815d05920c048a1911d1be50576844857b27ee430c4b5829682a70f941f5804d0082152c1788937109e054c77e8ed71d92131c77241538a96010442782f10aaa01341f283d7025600bc0a9815d02c63494108868b0d22053c470942f1faa0a9453f416385e214fc0958675063e4dcc328906d0dd61b8c30581f514a20eec7ea415d805e0bc42aa853f07ca0f5c41b928b0cea1edc86f93730ec61e9c37586e3046a4f24640832b14a20eec5e54153805e01242aa853f11e6141c22a91431be620c4394821306225434576404d85da01540a79295034a07344738151009a3e644ea404d85c60bb42bd805522ba05447829005219e013481a4151872a0bb4020938d0d2a26f43de404d8b0643348618cb70a8615540a983a32561000600082ed00820b8ca0b814f02a2013447340bba7e210c40fe404d80820544085814f039a15ec02a804d2182431c8318f6d08ea0b4c01983cd272a19d417a833b25762fd2026c5450082054408581a50af601347fe90bf1c5641747b390bd0c0a0b4c019936504e61b1c11693950f4e0ecc57791cb04e221e400482fb21be17a42bf870322ce1f1c8b9404d8082054408588e1083a01347f38f311ffe0b4c019809f88ea2ef2026c603074615140d2804d218a3da482f8951241615549b282d30f4e08b43e487a51b460024548857d205e0d0c135404d8c3e11d4363804d042e15b401781631cf9013636384750c0600cc9b28273239615b43d387ad15de0b4c3a3882710fa41845d58631083e10c42b78e5920a5000600082e727ed00060208001039a4de4a1782c908361064207804d013e42148009061217e42d417b8475150d027e05d809f1fce4174831921520b102ee7f69081210e485483c409f8a7a19fc04f8ffd1ff611d4225828c813f19fc29e84cb02ba222c363828d218101367ff9083218a417c2a290bd218e42cc2aa8605074613fc2c093808003187c000857b12d601348308fe720923d2482e853d0cfe155401983a30c06567490e868704660f5c3d38e490f4a1684831404d8c3e25ac2bd86050176379c7f68f51210a42042aa854500660e8c08a8233013e4e543d387ab0f12392417c87c90f4a21dc29290871522160c2c082730686404c83c826b081600240269083068e08b205dc57b059e0e7433f8aff186a02ec7988033013e0cf21ced0011ed642fc17b8d8481770b3c35b4001859202ec00080331ea23cc47a48f6b05ee44043da92008177151416482330f521d2c1ce90611fce41247a48555127e19fc1eb87891c92149c83182730faa1b1c82f840b20b202ec11884e923220f321cec2c9073a0f5c04f83eb07610e7630282c90a8a08cc3d588771c920cf47f68f51210a421c2aa8273134641e4205908315de1b1c9b19055202615bc5ee8365174d0cf6724854504661e9c3e490df067a400417b84ff180e42fc648909e867b) (ReplayFast.packedGroup 6 0x39aca82851701e656ec0739127025d03ce1d38f7481cf106c20b8ca70a9252aca82840d2b76449c8aa89c9094a0fac1f28e090d5231147d88c5d06123eea02ec5491cca02ec1f2806d00ba02ec07980e718c903ce00e841700ba106c03680f3081a0154020879917da084456b81170cfe0e34a518a95072e0a4c46741179b96145a079c055082e02ec036840d01e60f9417e8dcb20e2405483d908d0da63b6a086cdcb1fdd03ce2a4801d00ba02ec0368055003239943cc83e50b22152402093e926f2349c256406d80ba106c02a80bb07ae105c2a484a1094e4aec17e83e5081a05543b785b7244a07c452c889b00a223d450c82110c4e01b2008c01d082e152400892bb029e0554933825c8023004457d40bb9c92007202ec01d004a392200ec0a500aa0174377904f003a0bcc00885490b7202ec57f891d172902ee0528055017616fc00e82f3002219d468280a5081a015402e86ef209e02ec2df841b003a0bcc008854901e601547a98cf902a62812079c0a5081a015402e86ef209e0e2407880bb0b7e007417980110a9203cc5028b8302a638ca079c10d2061017605280bb0b7e106c35f8055003a0bcc0088549003203cc20b81550b7241f45ca90bb15fe33e402e81170ade431486690611f8611ec0d78142822f26645428ad881e702942df848c817703cc206802500320f5c0528055003a0bcc008854907d60f9420b841b02aa16e40738cc900a2045c14e8277026a121c803882122ea0a0442180bb08f62bd209ac0a5004a007402a8155003215242dc8b95095903ce2df80a581be0fac05280df00aa0074179801101e5045e01b8a1902ee045a079c007081a0f945f680550f320f5c20d805512e62c040288af511622bcc2b88a1917c605dc07b811681bf02940038055003a0bcc0088aab00a102962a48e652956015400e82f300224e8420b92bb15f5010e95d93a0803b152400e804280b31a8c6194039a75a365200ec039004a00642a485f707ca01642068091074e129425385f70bf2243c30c896912461a6c20b85b7125a106c00c861f0a9201542cf8f21223202949a7801d04960a4c0f38b7507c62cba052c59f014a0a4c1b483971b96260c56b8e0b030a2dd436888af14de1e5cae940a58032076c7ed877b22f20d8c3ed405980aa47e42da82c480731bac02c8007082e106c30f854900aa17dc2fc890f081a03cc96d92210026005400b81ff0c321a2c4918fd50d36096c1e8843501be493c05092250072128c1ba820b03e2380402a80a50292207c0dd8c69026a2a840998a3a8293167c1f18b26814b01542cf80a518d20abc52d83e302920f9a06fc0590bee17e40ff84170dd603cc96d92210026243c30c80150d163f5412d83d104be0a4c06f824a84bf01545e78c7f167e2a2c634425b881a001c20d805512d2096c811895d04c21c3456b864704bd09861b48ad704bf372c1db425b887602841e040598a92010e3758d31008500e6447930909464d3a008c05500b20b3416480390021016601c82c900220b242bd84170072152402a85030f120f94206841b004a016407384d110be096c95d815504bb3994a5593a084b702dc097805b091a16ec4b64039800e006416480550bee17e401c890f04b60c5c9c440398d7201541668417059215ec003840d10be16fc281825d249e0154166841b09a2105c164857b081a217c281896b00721c54690425d85920de405094a284b717e42fb82c91901054e02a954721d634649cf871712be370c0a942459f82432485e85450a6508de6678fc2846b06240f6422d8a7a180c1d182dd1ca604b429987a70b425392103c53d08f2044430182dd1ca604b418285330f4e1ea4391816d0cee209c3a5825b08ba15d435084910a9e203a0fac03b1539074607c8ac715ea2be457b8b01129a297a0e2c40b216d05ae7e290c106ce431a0afd0a1273e400a09cc14f037604e422f415d84c23f520a8c67f042105365ba85a915ad049624b8209024a14c40ca411da7d2068a08ac16b1fa9044e633923702f903be1b083650ff502d62b782108157195412285d9003212ac2598dd30f1a36d427695dc813f1e6425940918a92192c1e39374811f0454156407f8002016464384a90f12148c03f804113a6023c0d08090811f55ac69a814f27d2023a048c7890a4a01040e2891b00820744add836306d2057453f8ac515ad023e234825080ff0bb40a78789252a148c4e988e680b3000402c815105da4a54085814f039a23841f2941705c615ec6f0805506320f5c020812b00fe3c1485190cd0156023c0fa407f80aa01fc10b82d320be418c36391cb117e15f49d9900a80ff0f9402a83d700fe3bf42178eff1cfa11d4878407f80aa289411b802f133e1ebc3d6876310fa0244025807f2672450c83090c5217e084c9ca8c6f05190246850909d013e426a03fc02f040e528202cc00100fe1034012854900b20f941138041012215ec0a7929511c218740e288e7050603ba048c40d083601641f582d9082e0f941eb822700820b241738091081a106c20b812b0a8a00bc11987af0eda02d48428f6b218a42d4089811d237102d62a2802f04661ea43a5814d016a42644d49078829b33e49d28f588123428c86680291ede42e40258553005e51f404887a71a1a1d1c86192eb26f2121c62540bb883602ec2a2802f029a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d646ae804b266e3d441728f4905a2043c06740179e3e01b496d8e7d1ed6152c4de83e5002e38347b3811100ba3d441728f4905a2033c05c804908ee3cc47b4840b1ba5017678f806d137a005c7068f6702220f9402e8f6d1ed614fc96d8e7d05ae35e41df80cf0f4e3da400480490fee102c7988f61299a16045db405d80da152c02e406d9ed601b406a82c927ee419a036cf6f013e085c03640d59ede3dac04f806d80da01fc78f409f87ae01fc78f8bbf0f4e209c16e85450f5a21f47688f67013e037c2498d5d01aa0bf47b640df977e1eb443e82dd0a8a46747a4939925ad035604f83d700fe3c7c5df87a7104e0b742a287ad10fa3b447b38f591aba0e7c2a980d51ec2102c7b486c71152146428f856f09b9035693f8527102e167c3fb854507da160420e87a50c0a45747a4955b096a130c990893b1e7a020422b409f87ae01fc78f8bbf0f4e209c16e85450f5a21f47688f6708f63da420584171ec23db41d08581013e252c2498f31233a15549188f48813f0f5c03f8f1f08f63da420b8f6d177e1e9c413809f05ba15143d6887d1da23d9c2058f610b020e847ac8d5d0aa645743d282310c0a29fc7a483491e4224e2036cf6f00da11e423d8f671ed2035420b8f6c80db3dbc04f91490f521d2c3d387470a7e0ed47ac806d29424d6c02a8f6d22ba39f4116853f17fa566497693a902e64acc0699209107d035604f91490f4e14fc23d8f6908163d841d0858101be3d644a58f310aaa035447440dfa2921e9c29f85532942035631187a4819f027c8a487af0ec61e9c29f806b0a9602e406f8f5105ca3d240738077228605cc0b680d50f92350c0478d0d031a033c40540e78d2a0f5c6ae9221002e38347b3847729c23da206fc0b9013e45243d3853f00d605dc99b8e0700e60f5c6ae9221002e38347b383a308ee1d14067818719b902e6079809f0a963dac29f91491a564b9c3d38f51104e0b947a480b9096a4e2c06ac0df1ecd02e62a58f6b1a563d441728f4900aa3db434a809f22921e9c413853f25ce05b4557820d0f6202e47b083a10b02035400b8ab71ece4b8430484870f4612bc2a983e51eb103561d08f6b1a8626f47ac804b2b32024c889880a8173039c04f8f6b07da03ac8a487a70e8e035405c40e78222043c7b3955b1e9102e67b592db1cfa4bb46958f591ea20f9434a80b902aa4e4206ac48701ce0354079d2db1cf903ae29f8f6a81cf042c088934f1ecd035601a82330f521d2c243854b0f921d1c6a18aaf25ce08340ad81771ea21a54172958d1ed612bc7a48f6707ae0f9404783a31eb206249d4935b01aa1e6a06fc1771ea20bbc34a86888157076c14082ef01561b643fd40ab85de076c1408dab0d264e4204fc12b217501661c0827880a301642de805500a2028404f878900bb131400e40518b7a1e2400e84c50bf217dc00e86150c32014402e85bf081a2fb420b800700aa25748ee922503e61fe460e88db0e19014602e8051081a2fb2028c2fd00a101b67a88f591ed60e6c7b7405180a201b2052c07f102a3a52028c3d700ba179c02a85f90bee15242df841b082e1e2405290d90c2a18642a6887518d2357405582950a8a1a1c0288fc302ee0b5c0d7847b027e2efa055c549098901b602c8055000e16fc4bc806d1e6a493c59f4091913e12ba036cb3701a601b40508b3e80db2d1491e8b2480bb0f942fc85f700aa01742db85490f12105c20681ab1cb616fc06f86150c3215641ac84cf198101761f285d700aa17e402e856123d21954a388499105e26b48f4856100aa17e432a91170c2a126441780070032374c27685bf0b1e077458787f900ce15848ab800724ce02aa02ec5d707ca17e42df8007003201542a484170f12103405285b718d618540fd81f3040214dc02e8847062a0f241a6852117b101662df840d00aa02dc3cc806d0b7e024420b83eb00b248940f981ef00aa02842df926706f20dd4250873d00fe16f40038b870ff206e42fb882f0e1a157c1c2405981ce16fc0488417081a001c02c807f014a556c5ab80e980b201fc85540e78bee105c2df840d0bf214d430c809123b60e9c20d85b70b7a001c00c805507ca03ac07391ef032e334c38788170ac612b423280f303263e4c013821b01d103ce0f98647135a083a075c8a104d21c7c010846f033d039e1f2805500b2372c15f406d804a0166036805b016e01541f5805901ce0d5c5ab80a10849039e02c806d016e3674028405980da016c05b80550f320844036805b016e0f945f683eb08360f5c2f380e700b20d5c5a886271ebe3dfc2a993a90a7e4b42073c06d00b602dc02a879907ca106c02c8be30c4e2dd405084a111e9016603683a700aa02dc1f283eb08360f5c02880f71312189c50c8059006e05dc4b1405980b2260a05bc549098a075400e406d8b7e016e02d801102aa141420691cc80bb14dc14d855d1fd5016e02d83e51b19016e008815518c900c61428fc6802300c43b78e49014a15243b584c5002101668a9806c80631524a82840d224e105cab385492956541405b8031002310342a494ab082e01748f7841b1cca170ca82801900b21ee420380eb0c8e051c02093f3002101662cf812f195a016c28b862f19920da41b181e71482487c8f5805880bb105c2a494ab2a0a103402e94a324f23cea02ec549081a399420b841b00ba) (ReplayFast.packedGroup 6 0x1e9c86f83e51e023b9401c8891180e19d413b82f503b610b45884129806a03cc76b82d7159a276456383e51e023b94a50839b0cea5154782957b0a960ba4148836b0cd6192a08bc0250712106c1f38acc81e70e54079811180fe3a52079c1db04ee1c0407080f31e0a34bc1778643184903ce02a8f03018a0b745df87ad10fa03cc2d481bd08323bfc23d8519068a19d46f78ec881e72efc3d387c905ba2b2c4ec8ac705c23b24087871b21f1039e56680c51412039c8d840eb802e3af41c48b2a81cf0a441ae836b15be2c540f08b4481cb3f749d340df9f2a3c0a062c00701f102fe06280be80b7014402d40cb801e022489180ca81ab1cfc1af8158819f0b34491864c81731c2401640818e6e00b2035c0511eb9019602887ce80c30d24123404f80a254a201ec0511dd900ae02891328047008c01e804f0056014486581ad1f8610e460a952900f6150c00385e70832103c52390c5216a06942c084dd219a03cc2a59309180242fa027c0cf007b00ac01180511baa00f4015802300a21f3c21c9085182a0274a9482d5113600fc477403d8056008c0288f21087100b600380511b4d00ae015802d01422b5a016c2931d0900ae0ed80510055008e0118051005a00ae75f8ad6804700f4028802d0bb201ec6da80b9005614fc137840f009e09f46b380610832152c01180df261224ac0d28c012059013e0038051005a02e42ec8945007e1c2c75f8db50032013c1d280650382059c2564065805a02e401f8051000e451c207802b04de00f42ec807b1b6a080413f80e500c204a4325404f805a02e401f800700a2176438581c9228e2514207802b04de3afc6da804f041209fc42c8060809f00640b384b0807b014401685d900f602e41499239039a00f4003919519ee0e42016c07f009e005c028853f005a29fc6c887a90e961eac43b87af0eda00cc06a802b0bce19243bb80eb224216bc035851b0cea3adc35f8575081640bc0d788b30d8e01c481a8e9d01cd013e027802d0056014429f80070032103c20c854b00ca09bc495807f204e3e2c01181a50102037c600902d0c1e336c98440df80a201fc015826f1f160b2416b938514a1020601585810a961064028853f000e00642f386bf0d9a01ecac585ab10aa1a2406f402380a2008c20c892b0056001c207826f204e160403f8f8b247200fc037854b0a7e179c53d80810d7e01ec2d58855156e037e43985fd194a40b2040c0510832528c49540238a96106402880070e7a4aec93392250bf654dc0f885d5129e0554011406f803234e48f78a4e80d744944e3902680cb10640ed92bb15ad013e016802b0bce103c030826f0b064c9c164942f009d018601585e700fe10647c59035205e409c2c084dc809f3a14549402d80a200b404e82de805b00ac29f85e7002e09cc6c887ab0f5221dc3a5802d0aea146c2d6402d8b360f5c2f380510a7e00ac00b82731b221eac43b912501aa48e4778850d2132052c1398051000e179c20e86490b5e15f435f8935238a06ac030849b09aa013c0e1851109f900ae028813500a200b4781802b0a7e04c40329002805b00ac0288117210e001c1f592db010201fc6b88a931ba2400a015c051022e421c29f80070bce0f5c03f8fc5006a00ac78192db0102433c1a790028057014408b90870a7e01fc06f87af0eda3f1416b806b02ee447c0168017005601ba016c05100fe00b47e2406f806a039c0d790c7081642dc53b806f027e0444087812e822f14fc02885e722ba3c0c017813d223e045c05c802b273e4f2480187a70f52155486f874b251615cc17a86750a15050e16882dd20c6287c867413f81ce06bc8638bc50389045e028813d00fe3f148ae8f03005b14fc08b802d200504f6028915d1e0614fc09e900300ca04d209ec05122ba3c0c098813580fe3f12098c0510a7e04c486780070bce04d4850850d00964cdc84383371d0904d602883e5299a2164af9802b174504c60288e3d0bce2efc3d4874b26b64284103894b2181045e03583d7223e339c860841910b2431c1b390ce805b0144035802d0bce155403283d7223e106442c90c7219e0b741b38bd3218219d40d58493089901962aa8051005a179c2f28df300ca108c84382c905ea0fc4867402b80a2005c139802b019e421a015c0511baa014406a81bd00fe005c1398fc502ee0b5c015853f1af2026c3d790a10efe045c0588c31027a04be8608a5720c5045e00b827300a201fc7e282d701aa06f40bb809b1af21ebc3b180b926d2057a079c051046e43344a7854b2a520b02075c0510bce3f148908f8a81cf507426040d5819e035206fcd931f89035606a83d72055035602880b9002e035406f8dd51d7a3c848f3855500fe01442f3853f04e617947e240df80a2179c06f90cb0c9216042cd90b481bf14fc01993c90f561ea443b874b09e615d428d854d0b5a47d480140d5817201442f3801714fe00cc06a9033206214fc9e48aa50c91035606a8e732195035629f8d910f561ea443b874b22424d6c279815e819f3a1405cc0510526027c75f85d900f602e400b80cf15ae08446ea867f241a29fc13e854b02622342067cebd15ad02e62ec805100f63afc04f8ad700a208445ba8b572722189c906409f80a236d2036c64f24420d8c00a8f8680bb014475f401780fe3c7c036854b25b63dac73e853f002e)) (q (ReplayFast.packedGroup 6 0x23601c801f1e02016401d8055018a02d404680df182a176c683408d8076003403a80c5003e3c0405a8333052227645648acb0302281c56940759d0a00ea006c059001a03fc113803b072a3a146f180bf21de0a141bc8e1306e1003602c942f007603fc082800d00ea3f241ca8de304560c0c05f837080eb022c0628d8124262bea006c00d2002007c780804900b250bc30f82410116150c01d8319018a03c407f810500ea08ccac087a721be0e5434a92f715fe0bd4342823c80eb036411b400d80b20034a198038801b016400f803b0116041407f80c5285e09042a180f100ea3e1404680a51fea039411991430f4e1ec400687c90d2a3cdc57f8ffd0aca03ac7f38609011e368c3d1834306523f82075c03b024e4e12072c2d11fce036630883af0245029602c942f1f0a022c07894992b3209bc1688fe102c23f9a03ac0592866012402c801f285e090401d80f101ca01d417a876510e2332c1ca92ee811b50cc02c408b80b200ec02a801f01160b24a178fc505ba433c0529003011a0bac88f40a5807601540458059059250bc7e282dd219e0b448318611291a235408f8c74811b00ec02a808b00b20b24a178fc505a2418c16e90cf2196007c781802f01e2039407f82f5020a048a045c03b00aa007c781802f219614fc11987a721be03c48cb80590076015400f8f0307ca103c1ca8dd303b6510c80140598076015400f8017006601640a28a7f1baa09cc790853f23ce01fc7e2808b04661e9c86f91692761022e02a814280b3007c01d8e851e362b5a01dc01f00fe090401d80c501d6005c0818059011602340bb89e513b209cc136911f071240c480f856f0ad622e2046c08b002e007c7808d790f4e437c01c80c50ad6007c77280f12ae23adc1c48f2103fa05147518acf14ee11cc448408b802e031400f80f1075a022c0bb81751e0200e41f0856b2ae2201475b87f30712474c0a28acb14ee0a442cd8ef08117007c897800713b2022c4f1821f05220e648b186f3108e3974291855914fe1b6c626408b803e0e2c53989ee80b3005c00f8241018a03c474a8fc30a7e02940c79571071211147e28f850bd209cc06c80491cd2023404581e902f205c402c40a59f8614fc00f8e9501e202947d789e5138a0cacacc4103802e03c41eb802507ca00e40818fc51f863ca47d74103807203c40bb89d908fa3752075c01f00fe00ec078841b01fe10640d080eb03b609dc08183d707ca00e40be810702ee0f3c4e682c9237627bc26f815513e9041e0788fc31f5e5264acc8d6705924fe44b04103803e103c0ed90eb0832106c01f807f007603c49108e5702063a547e28fc31f8200dcacc867f0d8e3ebc1088e5b0c0e207a081c03f003e488413b8701081e43ac06080ff03421064082807f286205f429383cf215604840d58f930672125c0138f43138503ae20c803f07324aec07592211b1d03ae00f8419257603fc0d0807f048200ec07883d707ca00e40758fc31f5e3f041cd95991b9600dc093896081d74aec01d817713dd00ee00f8ed701e200ec1eb8025210e421429d810301d629447908fed2b0601fc164816112c1040e01d8025210e421429d83d7003e3b5c0789423020500ee01d810701e2421429f841b082e01fc00b858b0765041e01d841b01d500ee842803b14a2421c1dd8bcb01d603142d4801f1dae03c403f88590376103c8448a93025a3464acc9081047e41b201dc01f018a2b348428c69016a00ec7f68a0723d100ee00f8acd1dae00bc84293c90f4e437c634807f018a02d49d393b105ea09dc0ed821f0e76041c3458859002e0424102803a820f076c39d881b0d32577454989b50cc2270c56341039fda041c0818675003e3b5c0789499005e4f2429f88b720da34943d385610a361eec0038cd11262404a081c01f1dae03c408141079fda007c76b80f101ea040e148939f293241b2080c5a10cad03d60038ad904222b2c4ec8771000e1bd40ed827704222b5c4ec84a115a623b40be40f383b6007c20c8f1a803f457400f40579152147c26e403b81e2421c84290130a76201a00fc01f07d643f43d9810703ea015c0fc803b020656ec8d48527083a3854602405783f200ec60284c301e9007e07983eb000e088439c8cef0946015c080921325b646a445d85270eba33cc0888667003e0b340e84111820203cc1108cef07d6015c87e8f1719e61d742518739022e044433388ba8223080c08881a2822f1ce438b88ba82230d2c179835312450246a228e351126396c04840f381e6484c110812f07d612a40ed811702020444094828e825f04bc1f5821f01e63c5c87e84a903ea12bc09a93ef13bd04d695d84e90f9904be081812e82633d4c71983891e5504be07981070076500446e83eb21fa3c5c09781db257624cc20b814b1cc6224c3e680bc825f045c909810702020fac2548007052204446f8812980764b6c50a8c1c822f041c01d940107d643f438b87090a2612bc27480f5252d0446083803b280223741f584a902221c248ee4111ab720652079c3eb0965039e793841c807300e41f5915d0206041c01d8f1721fa12a4a008acd03ea03ac07388a7173626dc1088a27047500e6088811701e63b5c16b8129086e06f406f803f1e4200e40738af1114e3864a224039822e04a406f8f211d46031478185a9006a03cc76b82d72aee) (q (ReplayFast.packedGroup 6 0x1c07180e101ba011456b80c9167e36fc012845106d22bec01d83a527ee0d7c13184d30d720e64674403b8036038c0228b3f08a2007c10c80c91b7e0384373835f007501ce00f81a080d31b640938bd0808b11840064039a36a53341e288ca803700e4110801f00361f6478d91af225e36fc02f89d31c164aec3a088651c02143a00dc01b10b203fc11080c90182011447c8068808b0324909801b008a00e411083790e820a442578893049a4e7c44f401b81fe08843ff8bb3003601a40649213008a01f2034c0c7242600e4113822105e6230401389411d52224c3e6401b9766031c11087ff2426128401280ff008a00e468e88c70c9e0b2403484192576144c0ed870704ee006c0be889b037601cc048908d08ee422a048c00d003e001c07885ed15b2403cacc8c9e80e7007c07890931dbe566483a40698caa019c5818b8d082628c2022c039008a274c00f8ce30fb1011600f804519c63c6a022c22119de1ce401c91b7037e076c1ae850e807300e400f8073235e0c5438391c3061e08ac0348025094e011405f8221066a439c04882b1074e255a048c211003e33fc030808d151a18b44ee404580724fbc05f8221003e03c403484a7004a01cc8d7830f062a4674383866f23860f5410890e7066a06ec022906f08f218b484595991db101ce0348039044200fc3ff8419146223ba034c039003e2cb448893ef192e12ba01cc073003e01a478d87d9007202fc110800701f208446df92bb0e82024406c8131004a1bbca7980b51e5d036600f8dbf01ba46bc00680f11cc63ce47958229231a098c6c485ed0ad202d4292853106ba20c47f88c3f2b05024690984f718e101ce00f80690fb2037478d9587007202fc006800713be03e4108944f11364aec3a0836b06ba366c26b8b1104c6208c313843d01220094046854b26ee3d8c4c34069807202fc0568069000e03e4108944f1136277c95d829106d20dac1ae84d714c22c4431385a9254e22bc45687970f7e01cc666827480d303640128039017e088400f8007007e12841f292130192103c20c80f901fe4aec289850103b623d4382870909b21bf426f8069255d036606c80df01cb106495d40df800e37c43848419238503665d9841910b2484c06492bb18390316006801f13ae0f6c3b340398946129c05f8221001a007c00380f919c6561c3ec8f1b1b7e03340e38dfb1126484c062843d159a27945828039142e2cf40d98a64818b2c1c5a48a6716a232cc5a540bf817e088400f80c50836105c95d8dbe818b036406f8221003e03146df81db19c65114207889b223e43ac72d40c5800e03e4006801f25762ce420c843d0189037e00380f9094e08440be89e915a2273c394832b0b9a4aec57a84d706d60d745ae81eb1631036600380f901b2129c10889e915a2273c19585a915ea0dac5ae40d9800e03e4006801f01b2561c9098c1b1751036600380f919c61064909821125760cb42d4957a818b561c5a340bf817e2b444f4812b02fa09dc00380f9001a076c95d889d134a135c0e78a6906d60d74098820d16ba2c642f685ef299d02fe0dd80c515a205f413b800701f2003400f81db017e4aec150958709ae2d745a389bb087a2c6459c835d094e308a062c1bb02fa09dc00380f9001a007c56881db017e4aecac387d9168e10f459c84a7004a484c27b8e6300fa06e443140bf815a2b444f4817d04ee001c07c81db25761d048d584d714d2311c106836b06ba2d7458c87251c5902f67e8848b1e4502962a5930926ee0c82042c01f0109014e17b80532401023e70f829e8117014491c407b8526022c093839500f60dac1b08a2d0db22f4405084ac80f701443e7839506da1cc4149808b0db20d841b58075000e006402886ad0e3a0e0c2ea8d7b00f5023615e88d681170dac1498e8501420db4028836100ea1cc43e783830d3212b4516807b93be398c05e407588321cc402891d100a2001c00c923923ca44ec045887f00ea1f3c03d81db0baa562ca1792bb2a162bec5ab8a6f02763aac0dd408b8e6201448e88e8480f30b4462b407580a2118c91c95c480e7137ca63405987ca4a72023ca0302662eba022c69d1ead00ee26b800705762b5a01cc01f043e458c1488a0906d20dac1ae87e2805f0034003842a801b00ec18c80c501e20164056808b0a860034164804507ae00e48a1802f009608cc3d7876310a601e402385a904de01cc108807502ae08541e180a516ce12840a6407580ea022c0238291018a16a459a8155165d01ce02280750522129c5978045094e003401d8059015a0f5c01c82c90116150c0178233008e09bc06285a901e21ebc3b1807910a60c6410a8c85014a0532023c04500ea0a444a480f4808b01d41488059008a03d46718ad6808b01d4148808b018a16a40228b3524262cba022c03b00ea023400682c90116150c06285a905220c64078837b27be1fc4047807313ea0114023836506de484c4f089cd28b608d2047c08b00760c6406293df00b202b4046802f001a0b242a1823304de16a43d78853011e0854052814d0bea338c10840a58fd21f7c3f8879706ca0dbc05291f7017e29b42758a6e817f06248e381b102661382052d2131639023e046807505220034164808b0a8600ec18c80c5000e03c45928acd13ca450c1bd8215190a3ccc02280470fe20dbc0f6836523ad) (ReplayFast.packedGroup 6 0x2592084c0031ee9041e0018a7a820b00647f141038006257207fc00319bd03f60018a4e81eb000c65640f3800625b2078c01907d103be0018dce81d7000c6e340e780063192071c01917e103860018cf681bf000c46140dd8032336a06dc00314a9036600c8c7c819b000c8a340c980061e82063c0190d55021e0018086818b00640b340c180060a8a05fc003053902f6001829e8167000c11240af8006265a013c019004d02ae001898c8123000c4c84069800625d2023c0190a6d0116001897a8077000c4c5402f800625f2012c0031305007e00189628037000c4c4401980060062006d0db22c2076a001c01f00060684070803a800f09bc07e85088007000c1ca800d000e03e4056802500060c6400d89ef14de076c13b870116ae04cc5978deb0fe21e5c0c184d7005e190c697402f804a27bc537801b16ae04cc0068bb315ae000c0608055233e00bc39791a1119209ec3b4402f801a006c0128a6f16ae076c13b87010182031c056800306820cfc86d83651bee31d4336824308b609ea00dc02516ea009435f8dcb00060e54012945b0036095400380f9001a02b400183190d7e2cbc56b814d239e221200dc01b052200ea00dc6bf001a02b401280030632516c5978a6f110a1fc43cb8dad036e2c740c2818b16d21aec70e400d80060e5400682ef005e0de2006c01f235e000c02282e100d21ba41768395005e44bc0128055001a001c742837504ee0794347815d1c3a40dc7fc87111be2195400d84a5294605f427e8f4113e602ac6228a5d008e02f2034c0691e420242055c0030592015400f80f11e1d02460018395005e009402a903715ae01cea5184fd13e501a60018045072a0b840128bf8808b000c8c9802f805e0114001839517ba01a426b802500e629ba034c00300aa1072022c0031d0a00bc1ff82ef05da038413b839511e20a3c022833f060e1b740be800300aa01a44f988eb08f60232034c02515ad01160018e8501c200bc1ca88f1051e0ffc17782ed04ee009402a872f0666072c32a801b094a1a3c68386dd0d5e05f47a08d0115ad006e0018055001a001c00d80c50b6500be00f912f00060154358804506c2076c6df923b19d6571407783650bc60a042f085dd056e14dc012800300aa00340039417074a00bc47585b2808b1ac400f912f0006049c1ad8361015500ee7428002804b484c00183950049006e003801a804b0884012803a8037006c07c403b803e36fa012c22101e633bc001837905c20cfc74282770e0203fc00f80c7122231d40c88d631bad006e59f8025003655f45a2402580060e5400f852f09ee03240d08f470c8d006e59f802509d200ec00d804500060e5402a8a231872137c0998bbb1fa5011659f80030076006c0128de919e655f418c89d12a9a1fa43f587c1111a011408982551495011600183192a22251c51c403b967e00946798003072a0c645448a9914ba2a7c4e885a90c4e380c37c937e804b000c1ca802515122a6c54c8a5d13a21a8426c8c72804b000c1ca957d0e4a2cfc18c801b0076083401284a3008a30f461c8c410d42062c53e4045841a54445f4403b944628cc4e88da4804b08340128be91871009610684df2a2204dc61d894d1879006eabe8003072a0c642d489fb13fa2e3a001c01f003600ec00191af225e2b5c4838045004a024410f8291072639041d383a512ae02bc26b8dcb083a039c2cb836b033601a47b240af801a006c00380f90006007c8d78045004a024410f8291017e44bc7208b4d15ca2b5c05780b30f1e17bc3e0926118c102fe56b85ed029a31841b089188167006c4f7803b14de011400f809116ae04cc00191af225e087c7208b4d000e03e414881c70412033457283d712122b5c05787930f1e1e543cb88330f820cc444188af090a11fc91b9187163a17c429e860304b215541b08daf128e2dd2057c01b120e007c0018091043e01148d7912f1c820e9c4ab810b13de00ec5378b5702662d341f2829115ca00941eb820d15ae03c4a6381b5016602bc0ef818b03122da458e80bf0f8a48dc12a89d70ebe1d9a05fc78b106a05ec23f875f089e3ed48a987848123007c00181db008a009401d801b14de27bc483912f000e024426b841d074a2d5c6e5813309b632ac5b484ef0d5e100c55a919d13964422048c03b003629bc56b800701f22cbc8ea87eb111a1cb400f800313de46bc6968afb00e62dd44098b1d0fb61d345ef895480e7001c07c8b2f0e5a27bc6968afb16ae04cc6418cab19360842022c03b003629bc4f7801f0006001c07c8b3f008a458c10f8b2f03b6475445a87f116d21e5c0398c5102662d5a039c01b167e011400f800322c6087c0ed88b516d200ec53784db16ad000e00d89ef00e6006c0018b3f008a038c483800701f200ec537820d015a08e4048866516ae02fc0a68b750e4a318c0ec8b1d16d21aec1fe944b144102fe67d831b06ed024600d8003096501ce001801b0955000e00180e32251000e00d8b57003627bc0128073043e001c56b80ff01f200ec5378291018202b447c809102662d3457280db000605346e584191fa5000e00d801f05222b941c0820d06c2098c58e82570312000c74540738182031c01d801b01fe04140398a6f16ae27bc048c13311f206ea039c1db04ee1c0400d8a8b12aa1bdc72f88a6807701cc10c801f0036)))) (q (q (ReplayFast.packedGroup 6 0x4c439b873d01d5020e1ca805c80eb020419f405d80ba18fc39b80ed182a17546e1807500ca027c04180230bce00fc20c8859129e152c4de8a11081e0f5ca8582c701c62bec05780d782fe00b2057c051029e528c2728fef0ed227fa041c0a10102017602e80830079017602e80af03a6073425983e500ba01d401f840f074a030c25680650116054c062849f23de38a2057c4b307ca01d40418373290e076c02e840f23b6030c2568065011603c424f81c12ab609fc9d0408380ba01d4028829301420da41af821b039a4bcc05784ad1002035432782cd158e2bfc58080830c4e2fd2057c36901421bfc40084ac80bb051c057807500ba00f44fc405d80ea31e402e80af007a014406b87f9025e106493e94a32335035e03a80af06ea0de4174808b02d902be02e810701fa01d4028873f052602840118913007e051c207841904ce040c1eb83e50219017608380fd18f201d402885e700ba1cfc14980a10046244c01f81470832099c08183d707ca2b5c6e587692152284c0b7405d83b601744aa4079921e0ea2036cbc314ba2e5c5d78c831405016e1398e82809f189c86b403b800a014420b813480672b641bf8b9d088200ea00ec3eb0109001e76b805b1dbe02bc76d80071dba17b401981bb009e005401f8bcb1cee3ce400e81af0eb21ddc56c8a5d07ae19d4494806c8067001c02d8edf1dba17b40578edb0c6a39dc79c80330eb22bbc1eb917f1dc1013e003805b1dbe3b742f680af037601e435f8a2f1dc2013c3248e770bb6051c60a8923056a3954327404f80b602bc03c8a2f1dc200d476f8edd0b4a4f0c0274079800e016c76f8edd0bda035c2c08ed5273a103c7618f3900f1035e02d8edf1dba17b429d85ab10f61ec45df886b1dc2013e4de8ed2803b016c0578ee1145e3b6c76f81bb0c4a11ec00e400781ae39dc0038c870375001e02d8c9f1dbe3ac42c18035000e152c76e85ed1e9e0b4456c8ec3129e013c1604007806a04ac02d8edf0a863ac40578ee10c4a28bc00340d780b63b7c75885831dba17b432440af81fe02bc2a584c51d86049c0dd84191cee016c76f82d101ad049e6c180af883204a4020812705924fcc05741279cee016c0938ede8253106473b805b1dbe1894093c0d701ff102c76a40a58e46196c24e80a511561b2441c85e90d0103760608be1249e05541bc40d180a20342063c479018d019e02880dc8073019c01c40d981b254a2076c0510bf50046028801081d30144ab640d9894e0012068c0d91279031e2a28c92817b0b7445440bb85c20eba057cd471a41029639181e28063028405f401d8a8644ac25d91e2800b001402880bb02b2007405d80a5000a02dc018848700aa105c1f283eb015e528c8628eff210602f486440af80a215242e194ab2a0a105c206956d099a02bc2328399027d02ee56b8031014a00140288055016e106c0088549082e0eac73285c3017600541db823b29462b0414c80ae817b35d484e403180a200c41b480c0814b03fc1b58031800a00c407f8005006216e42e08001017a0f2406383cb014a014439a80ed025902f6000929d03010296000805102b100c6000805102b200c2002c0bd000a029205ec00500a2329c0bd8005017a014423584ab095a0da406884fd016e103407440ed8bc602fa002c0ed095a17042dc8055000a04a2076c00100a20dac06040bd80a202fc06080bd116a0dac00040bd882e0144653840d0a9252aca5440af8b1e49745c240a58062000402883e5028501c61c792a4806301445598051000206040188aa91c7100c60288055006200040c0929d23d20a640604031806200042a4841b082e1e24323817c806300c402a807115264fdc4b54071814a2bfc1bc8071082e4aea038c031162601445ff856f1e0202bc0388a0e814b00042cf80a5017a04dc6f48be6817b029405e8dfb17cd02f6028956d000202f494e80ed06e651c45f3821d11c9029601880512ada000402a80a5024e02f494e80ed28e2240c54941279bf612ca052c0310002015405290eb0802105400b812712d608ec56640a5882e014405e92bb167d00c6000805102f600c495d8411014904de09b8afe80630144084400180b6000200ec05101cd000601880010dde007457d4135a5760302000c0011c42015403f8a92806315240008e2100aa00c49fb8a92806300049fb841700a200040bd8399189a170c2c78031092a2172018c0011c4205ec95d90ab17e9007695d817a8003000402880c1134a0072000c001006201544b58afa806301446988547016e04d436f8031034d0006000801c83070144653418180a202fa0bec0510b865414728400580a218f436a80050285049e0938ba482f70144060417986460a220bac60d1a4505ce49c955b081e476a0b8c59d1f7d029687580be811f08041418df68033006405240038006023a0b6c0031561016e001805a8197000c06540e9800603a20b3c003077901be001806e8023000c008416180062aaa068c00301a1057e001848082b3000c12941578006114a0a9c01906390536001848c829300644c341478006291a0a1c0031b1904fe00c83b8827b006464740058032001209dc019028d04de0018992826b0064418413180061c32097c0032a6d04b600c82fe825300645ca4127800612f208fc0191f79045e00c8d588227006488841118006) (ReplayFast.packedGroup 6 0x2584004800f0016042c014853f2292450c3d387af0f521d1c3fb87630e9601dc109803329424ea4976935b0852109c2438729269e1de487d81712bce12dc7e040339f5e043c8294009883600cc850909d213e3ebc83685432aee49bc0bb93372b2a1e9c26d800913ed00ce1d0841b015a012c014853f2292566404d94a10f4e084c3a3874501264bb4044809501f6056c09787731016069441e8d6d1c6230049594029a1963f0ca9f90848007020c03f8033006e00d401980830046422401480370836106420790b9007e02b45128d930f4e1fdc026808704fa000a026d0cf0b0243241aa903509ea025c99084d9014100a601180830066103c85c80370832106c8678035007e2a4cabb87a70f5e437c3fb877f0052022404b80cb025e40d485581c9182a000c13f85db02420494037846c805300cc0419089200a106c867840f2172160420c90c907f20fdc25b841f218606ac0b990a30052014c8664033810601fc041840f083200fc20d804d006624ac7e08087013a000c13f81a5018e176c06f81c1217a01bc062891480670134041840f083200fc20d80331ace3ee47e28087013a000c13e827f1f0a176c06f81c100de031448a8fbf07de15541c34033809a020c2078419007e106c23d8a2505ba2efc3d387ad0fee21f402b806d013242dc865809f019a00cc0d280c303922abc8c5810b20c6009c67e894105c205ca019c0830836432c20790b7007e02b431580871e0600cc81990a1232e367c896809a813311ec036803505ba2efc3d7877f0196214c3d387f704de1b1c05e85a30bfa02640d28087020e36848134099955e286c273405788f600d416e8bbf0f5e1dfc06587ad10fa1e9c3fb836701324304715858107f209bc36380bd00ae15041fb84b9205a0d142fe85cb0352021c06f800304fe417484080bb05c23eaa026c083081e106401f841b144a013405180a71bfa38c48598fc1218a08bc1d08581006a1e9c99384f50bd200740198875213a23f42a9839b020100ce01981aa814f1b1c0538fb90b02441427a887b04821ec48ae8a93124d029e3638035017a147c27a40a3944a02b47e28e3d216e431c865847b006a0b74424806d0f4e1ebc3d687f70efe21f404f87250d86032c050851f0b8e058c33b8828814302ac03683f713562b5c95d8b92813f01b471e85190c720d1439486770a3e180483188292ab6172c1f9404d8106106420d816b0832020c20d8a25081e019402686c70132160427a801d048102667dc8367216101366fe8245217a38c48598fc1045e1ca41d186030b0200d43d385c90f4a13d42b28659009901160368075088610f402240838032020c20c92bb0206103c019408387ca020a016c36b25760da40168b5681071064041802b01174a740104083a576006201ecb450b5201b2016c02d09be00f2040c0b500d900ce8758020801b00340194003801a000a03dc00d02cd01d6006815680db003407c406b801a0532033c00d029101960068ad880bb00342044051801a0442023c00d021100f600680f4805b0034079402b801a039a011c00d0191008600680be80330304006c00d0e6201ec016400d80320e5401580190e7e03b42e985d50526022c05083a507ca011c00682c71402253c30d92a50f3212b2006c02b00321cfc07685d50ba60a4c4d383a5008e0f941d3802301420194010800d00a22b5c3b3828b0b36549c1cb814b06920d7450a841d15f613f40eb860f023d008e00c80a100561cfc07685d30baa0f5c00680510bce0e941f280470bfa008c6278ad7007a3d547a98f4d16ea16941cf832726b500f6015801905261cfc07685d50ba60e9402380a1007a01ac1599106807b00ac00c80a10526003456b8b570e7e01940108051029e13945ba857111d612941a883970229008e01180f7003202840124019807a00ac1d280810042017427e840b00ce1f440fc83e50031019e010805d00ce01b427e80751e42292a03ac08117f101b6010802b00ba019c1bc84fd08160e9c045863b05e5019e01583a722a6008403382e1183a020402e84d7001a01444aa8e6300d9019e010837880bb02042568075001a00ac028841d074a0e9c032802107ca02cc04c834100ba2fe469f8e61290635045ee80d080bb00ac1d3807507ca00840598099254a0034028841d0116017479080832946019a04cd2a502d20034028841d0116019418a889f24fa020e2648941027901d601087da80cf27cc4fc4021a49e019c03a80210bb20a4c4948b5704222c2c5978b750c4e05e2010c07500ce00ac0328021074e493c04181db07ca12b403d83690436442c06a86fa810701d40ed807b06d2193a03ac0210bce1cdc03580d680cf008401583a500ea027c06c879900ce253c33540758116008401583a5074e493c1f284ad27de4a9444f84f1020a49f42328249004d00861ca802105de51ea010c08b00ea02e4010407581020cfc9278051001a12b40b4806505da43d40ed82831e42070c03a88eb011a56ac4f94075a49e2b5a015c02b00ea12ca015c73700ea00ac041408fa2fe3272041c103004501d6296803c80bb028c05380ea80430d0439b8b990681003604c808300ba003401f80c300ca009c03a802d03b6090c0b287371bed00361ca8081004200fc19f800d0382019404781da813300fc043805d025e038404c8083005a)) (q (ReplayFast.packedGroup 6 0x2425384a102aa0064678806515a6084456e8ad500062762004c0010015000e31380a480030064036800f00060084000802516c203bc00480b116ea27bc0ad836100222c740158b4d06fa06244014009804200940588c430b2a2da445a8b4c8007008400180090026083400a806d0b5200a400b80b11886165400d8b47116a2d5200dc94723fa119a00bc723005e318c1ae8068802b004c10681550002000c0148b5d16ce04cc0ad8155003602c4010835d00222c8c5a8837d031206c406981408027055495d84e913ea01b400f8c4313d9003e007800d0002000c1088a6914d6000c0aa8a750042196c391862700da00a42d4835d14c600441be86a314ce1b2c2e587fc801f000c53740018006128453784a113de12845ab84a102660004001803b072a06ec09c8033072e0d747318863152d000625084a500020c64127400380060016005802080070da41af80030eae0e6410d8247002e0e5403580050b32033c001836906be218c4739294800b0d7c1b480030732086c1ca826911c2091c00b8001059a391c8be84a50d1630d408a4003801e0da400b8395000600ec2698005011a0b6c9fb88ea801f00841af8395000600ec13b800b00220f5c1f58c61001e00b40158a7e801f00ec00086e10ece4364546800e80230004610400b80320e5404280130016008c013803b00663cac00a802d02aa0044036800b004e19d401d8001095e057c9f78b110b52013a009c013002a05541cc800b0046009c33a803b00063184140807880270e5c1cc800b0046009c01d8001003a00d4161801706ba0214036800318c2004c008827f05022f740bb891727de43ac4f5888113cd00d600a800b0046009c01d80e51e55008e59f80350046002c33a8277007600040aa803d010a432c78187512006421c00781771ae201141788fc4806b00640008075008e38e4875929d0e82088c5ee80a909320572013c6750101005698c800b80160062009c03b1e49002e005839504221cec006808e80170e5c1ca82110e76002c009801d00c20d2443188de8027002c108873b0d16488400a8fd48017084400680470015004601d805b1e25002e01d800314fd00260068210800b1ae473140018032001400882230016187c0aa802701d2060c0048021050643ac0008369006a094435e8013142a270a01ac0050022009c0048155004243ac000836906ba002c30f803905060a14111874101d2060c03880350e920b9c8c480370e1e0c341048c8b023900de0aa83130e3a07e42c684e9099d00d600e85491711009e7908003006e002c0028019001a009a005c00b0023000c18c8055004209f401b400b800a000c005803b1e420042016c2f102aa00343274011811a0bc40aa852b0c9d002e001800b005a0044046861105d2523400280190042088c142828311c6048a008c00b005a00140aa8003016e00440cc402d800a05541328349050e4f9a005c01d000a055400c8021001a1d0401f4005805a19d47908005000600dc005801906d60e64630867f011a00d401fc28500f100d62a584b31ec64ddc1f2808b00cd00b60018f21000a318401688eb006e002c00c838b059200d419787dd0f5a35e201ac019072a00b4790800500063394546400b80320e5400b802d1e420014001800a805b00641cb8399072a00b47908003001200fc01a804122a6044c128852311b605d48db4035805a00641cb800300120e5479080350082454c38c8119123500fe009805f123500d600c8397005a00d46ff82510026246a01ac019005a3c84002855b03ee00fa016c01905ce0bb47908005000600241cc836b06d200b488b8021050a0a0c1218f9700e610140208116805b0da417682f1005a3844712402d80063c8400282f1011a00dc013c15118c1007617982cd002d0026004840f128629fc01380370632007454680190042102c95d805100b201ea013c02d080200d4013890300c6010a013c02d080200641cb80350e920ff40a7835d1c4e0104013404391ce04ec94a402d928600b420680430206006420592ba8087103c53f40098012006201fc033073200dc00b803f02361ae2016c043128610341d3840b081e27cc01b8a7f22a61ae400b802d0031010e4a1840d074e102c207854b109e29fc178802b02ea055402140459586005a01fc037002e0c2c35c403789a6006201ac283004100cea17836918f100a600681550051005e0198afb002e37ec06e403395f6055400b80dd001a00a6327807c802f0e2c00c400d894e128c006807f00420674022400d872a088c3a084a32576106420b80210152471400b802104ee021434592210a9600542628fd50052036c006896110d1005e1ca82230e82128c95d8021015247140428419082e00cc549801701b6515c7724017802e021453f814504fe05841ae88de8067088c3a084a3004202a40224029951a3b3c4f2400fa76201246bf400b9cc60b5c4754009800a104495d40038106000c96d800900fe0902004cc87000621641eb803f137a4b6c041840f0836008c00490b71f723bc483c8fdf2131002664380830006152c262803f019a008c4b0885907ae26f496d840f08360e840048f031e023b9476485430b0255dc2a994a10f621e8c33a85fd0c1249043258efd1afa0dbc08384708013000c2a584c50106321c42c83d7007e26f420c841b015a) (q (ReplayFast.packedGroup 2 0x214003808100ca20ec0484007804e0f5c04280071e2a120c0aa80050016189c56e400b87ae001456840078906002c003800f07ae00144ec400f86320f5c0028019006251542b3819d00b9001e00583d7010a0bbc003400b80120f5c042800b21de001a005c3d7000a33fa004c3d7000a036a001c00915a2) (ReplayFast.packedGroup 1 0xc0008ad6800700140018020800b001c0028ad6800f00640068007000a2b32000c0010009001e00483d7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35264 : (runProg 6 (evenMask 217) (s35264,get4 s35264 0) p35264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [27, 34] [30] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R (R Z7380 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R Z4947 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),(R Z5583 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2917 49),Z6580,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3828,(R Z7667 u104 104),(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),Z5105,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2159 u44 44),Z5780,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),Z6727,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4227 u20 20) u84 84) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1369,(R (R Z5234 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5984,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4779 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5333 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),Z6166,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,Z7036,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,Z7457,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R (R Z4998 u48 48) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,(R Z5648 u48 48),Z1978,Z1978⟩,⟨Z2966,(R Z6620 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z7780 u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5156,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2273 108),(R Z5828 u48 48),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3127 63),Z6767,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4418,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5256 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6025,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3263 127),Z6895,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4861 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5377 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,Z6272,Z2755,Z2755⟩,⟨Z3464,(R Z7111 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3722,(R Z7486 u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5032 u48 48) u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2040,Z5715,Z2040,Z2040⟩,⟨Z2998,(R Z6648 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u102 Z277 102),Z3978,(R Z7821 u104 104),(R u102 Z277 102)⟩,⟨Z1283,(R Z5188 u48 48),Z1283,Z1283⟩,⟨Z2319,(R (R Z5847 u48 48) u106 106),Z2319,Z2319⟩,⟨Z3182,Z6792,Z3182,Z3182⟩⟩,⟨⟨Z483,Z4642,Z483,Z483⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5274 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),Z6072,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R Z6943 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4895,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1797,(R (R Z5412 u48 48) u86 86),Z1797,Z1797⟩,⟨(R u102 Z2796 102),(R Z6340 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3536,(R Z7154 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R (R Z7615 u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z5060 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2109,(R Z5747 u48 48),Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z6700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4110 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1315 94),(R (R Z5214 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5871 u48 48),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3215,Z6828,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4730,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1530 94),(R (R (R Z5299 u20 20) u48 48) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2636 113),Z6112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3353,(R Z7009 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5538 u48 48),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u127 Z2850 127),Z6459,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3591,(R Z7300 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,Z7411,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R Z4962 u48 48) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1923 u97 97),(R Z5604 u48 48),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2932 49),(R Z6592 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z3832,(R Z7672 u104 104),Z194⟩,⟨Z1168,Z5138,Z1168,Z1168⟩,⟨Z2203,(R Z5785 u48 48),Z2203,Z2203⟩,⟨(R Z3097 u44 44),Z6732,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4239 u20 20) u48 48) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1381,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6000,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6871 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4783 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),Z6242,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,Z7070,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3699,(R Z7465 u116 116),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5008 u48 48) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,(R Z5668 u48 48),Z1990,Z1990⟩,⟨Z2978,Z6628,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7792,(R u65 Z239 65)⟩,⟨(R Z1257 u17 17),Z5169,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5832 u48 48),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6776 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4530,Z455,Z455⟩,⟨Z1407,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2529 113),Z6032,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6900,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z680,(R Z4876 u106 106),Z680,Z680⟩,⟨(R u102 (R u98 Z1757 98) 102),(R (R Z5390 u86 86) u106 106),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2768,Z6286,Z2768,Z2768⟩,⟨Z3489,Z7116,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7571 u104 104),(R u1 Z91 1)⟩,⟨Z963,(R (R Z5037 u76 76) u106 106),Z963,Z963⟩,⟨(R Z2053 u38 38),Z5727,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩,⟨⟨(R u102 Z288 102),Z4018,(R Z7829 u104 104),(R u102 Z288 102)⟩,⟨Z1288,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1288,Z1288⟩,⟨Z2339,Z5854,Z2339,Z2339⟩,⟨Z3198,(R Z6811 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z502,(R Z4666 u106 106),Z502,Z502⟩,⟨(R u94 Z1478 94),(R (R Z5286 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6079,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3319,(R Z6964 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z711 94),(R Z4899 u48 48),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1808,(R Z5460 u48 48),Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6404,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3553,Z7159,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7631 u116 116),Z139⟩,⟨(R Z1074 u86 86),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2128,Z5762,Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z6708 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4158,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1321 94),(R (R Z5220 u20 20) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u102 Z2376 102),Z5903,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3220,Z6852,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),(R Z4761 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1538 94),(R (R (R Z5303 u20 20) u48 48) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2658,Z6139,Z2658,Z2658⟩,⟨Z3375,(R Z7018 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 Z1853 108),Z5550,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2860,(R Z6468 u104 104),Z2860,Z2860⟩,⟨Z3614,Z7331,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3670,Z7426,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z761 15),(R Z4976 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1958 102),Z5611,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),Z6600,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,Z7684,(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),Z5143,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2214 u44 44),(R Z5820 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),Z6739,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4298 u48 48) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R (R Z5246 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2493 108),Z6008,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3254 127),Z6880,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4797 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),(R Z5365 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2733 113),Z6258,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,Z7080,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R (R Z7471 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5015 u76 76),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z2016,Z5693,Z2016,Z2016⟩,⟨Z2986,(R Z6637 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z261,Z3879,(R Z7797 u104 104),Z261⟩,⟨Z1264,(R (R Z5174 u48 48) u106 106),Z1264,Z1264⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5836,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u127 Z3154 127),Z6781,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,Z4558,Z471,Z471⟩,⟨Z1421,(R (R Z5265 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u113 Z2534 113),Z6043,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z6925 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4884 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1783,(R (R Z5400 u86 86) u106 106),Z1783,Z1783⟩,⟨(R Z2778 u38 38),Z6292,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3496,Z7141,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,Z7577,(R u1 Z103 1)⟩,⟨(R Z967 u84 84),(R Z5044 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2084,Z5731,Z2084,Z2084⟩,⟨(R Z3015 u106 106),Z6668,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4034 u48 48),Z7839,(R u15 Z308 15)⟩,⟨(R u18 Z1296 18),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2344,(R Z5858 u48 48),Z2344,Z2344⟩,⟨(R Z3202 u30 30),Z6817,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4698,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1482 94),(R (R Z5291 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2596 49),(R Z6091 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,(R Z6975 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z716 94),(R Z4911 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1814 u97 97),Z5501,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2826 63),Z6436,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R Z7167 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3800,Z7656,Z159⟩,⟨Z1086,(R (R Z5070 u20 20) u84 84),Z1086,Z1086⟩,⟨(R (R Z2134 u97 97) u106 106),Z5766,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),Z6715,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,(R (R Z4194 u20 20) u84 84),Z353,Z353⟩,⟨(R u94 Z1333 94),(R (R Z5225 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u102 Z2383 102),Z5938,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3224,(R Z6856 u104 104),Z3224,Z3224⟩⟩,⟨⟨Z573,(R (R (R Z4768 u20 20) u84 84) u86 86),Z573,Z573⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R (R Z5307 u20 20) u48 48) u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2668,(R Z6144 u104 104),Z2668,Z2668⟩,⟨Z3392,Z7023,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1887,(R Z5562 u48 48),Z1887,Z1887⟩,⟨(R Z2881 u24 24),(R Z6484 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3618,Z7341,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,Z7432,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4983 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z5639 u48 48),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u113 Z2956 113),Z6608,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R Z7769 u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5150 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 Z2223 108),(R Z5824 u48 48),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3119 u116 116),Z6744,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4398,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z6019 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z6886,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4823,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5370 u86 86),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2744 113),(R Z6265 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,(R Z7100 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7477,(R u65 Z63 65)⟩,⟨Z934,(R Z5019 u76 76),Z934,Z934⟩,⟨(R Z2027 u104 104),(R Z5710 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2990,(R (R Z6643 u104 104) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R Z271 u38 38),Z3883,(R Z7802 u104 104),(R Z271 u38 38)⟩,⟨Z1273,(R Z5179 u48 48),Z1273,Z1273⟩,⟨Z2303,(R Z5842 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6787,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z475,Z4626,Z475,Z475⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2541,Z6056,Z2541,Z2541⟩,⟨(R u127 Z3296 127),Z6934,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4889,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1788,(R (R Z5404 u48 48) u86 86),Z1788,Z1788⟩,⟨(R u102 Z2787 102),(R Z6324 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3506,(R Z7145 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7605 u104 104),(R u65 Z116 65)⟩,⟨Z1027,(R (R Z5052 u48 48) u76 76),Z1027,Z1027⟩,⟨Z2104,Z5738,Z2104,Z2104⟩,⟨(R u63 Z3023 63),(R Z6692 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1303 18),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2354,(R Z5865 u48 48),Z2354,Z2354⟩,⟨(R u94 Z3210 94),Z6823,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4714 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2632 113),Z6099,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,(R Z7002 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨(R u127 Z2841 127),Z6444,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3577,(R Z7171 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3814,(R Z7660 u104 104),(R Z166 u20 20)⟩,⟨(R Z1153 u24 24),(R Z5078 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,(R (R Z5770 u48 48) u106 106),Z2146,Z2146⟩,⟨Z3075,Z6722,Z3075,Z3075⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4210 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,(R (R Z5230 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2390,Z5959,Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z6861,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z582,(R (R Z4774 u20 20) u84 84),Z582,Z582⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5311 u20 20) u84 84),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2672 u20 20),(R Z6159 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3399,Z7032,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4939 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z5572,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2900 88),Z6572,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3644,Z7368,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z7381 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4948 u48 48) u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1905 102),Z5587,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3829,(R Z7669 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R Z5111 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2160 u34 34) u44 44),Z5781,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R Z3094 u44 44),(R Z6728 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4230 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,(R (R Z5236 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5995,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6867 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4780 u20 20) u48 48) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5336 u48 48) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z6167,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,Z7056,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R Z7458 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z794 79),(R Z5002 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1980,(R Z5649 u48 48),Z1980,Z1980⟩,⟨Z2968,Z6623,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R Z7781 u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5165 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 Z2274 108),Z5829,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3128 63),(R Z6772 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4438,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R (R Z5257 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6027,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6897,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4863,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5378 u48 48) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2757,Z6278,Z2757,Z2757⟩,⟨Z3465,Z7112,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7487 u116 116),Z88⟩,⟨Z960,(R Z5033 u76 76),Z960,Z960⟩,⟨Z2049,Z5716,Z2049,Z2049⟩,⟨Z3002,(R Z6651 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z3982 u20 20) u84 84),(R Z7822 u104 104),(R u102 Z282 102)⟩,⟨Z1285,(R Z5189 u48 48),Z1285,Z1285⟩,⟨Z2328,(R (R Z5848 u48 48) u106 106),Z2328,Z2328⟩,⟨Z3183,Z6806,Z3183,Z3183⟩⟩,⟨⟨Z484,Z4646,Z484,Z484⟩,⟨Z1447,(R (R Z5275 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6073 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3316,Z6945,Z3316,Z3316⟩⟩,⟨⟨(R u94 Z707 94),Z4896,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1798,(R (R Z5413 u48 48) u86 86),Z1798,Z1798⟩,⟨(R Z2801 u86 86),Z6343,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3540,(R (R Z7155 u104 104) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7616 u104 104),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R (R Z5061 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,(R Z5748 u48 48),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z6703 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4122 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1317,Z1317⟩,⟨(R (R Z2370 u38 38) u48 48),Z5883,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u94 Z3216 94),Z6848,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1532 94),(R (R Z5300 u20 20) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2645 u116 116),Z6120,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3357,(R Z7013 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1842 u34 34) u44 44),Z5540,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u127 Z2852 127),Z6460,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3594,(R Z7304 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R Z7416 u104 104),(R u1 Z9 1)⟩,⟨Z758,(R Z4966 u76 76),Z758,Z758⟩,⟨(R u102 (R u98 Z1955 98) 102),Z5605,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u113 Z2940 113),Z6595,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R Z7675 u116 116),(R u1 Z195 1)⟩,⟨Z1171,Z5140,Z1171,Z1171⟩,⟨Z2204,(R Z5817 u106 106),Z2204,Z2204⟩,⟨(R u108 Z3100 108),Z6733,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z406,(R (R Z4242 u20 20) u84 84),Z406,Z406⟩,⟨Z1382,(R (R (R Z5243 u20 20) u48 48) u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z6873,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4789 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R (R Z5356 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,(R Z7075 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,Z7466,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5010 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z5683 u48 48),Z2001,Z2001⟩,⟨Z2980,(R Z6629 u104 104),Z2980,Z2980⟩⟩,⟨⟨Z244,Z3876,(R Z7794 u116 116),Z244⟩,⟨(R Z1259 u17 17),Z5170,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),(R Z5833 u48 48),(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R u127 Z3151 127),Z6777,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4534,Z459,Z459⟩,⟨Z1410,(R (R Z5262 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u113 Z2530 113),Z6038,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z6917,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,Z4877,Z682,Z682⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5393 u48 48) u86 86),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R Z2774 u38 38),Z6287,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3491,Z7117,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7574,(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5038 u48 48) u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5728 u48 48),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R Z3012 u106 106),(R Z6663 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4022 u106 106),(R (R Z7830 u104 104) u116 116),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2340,Z5855,Z2340,Z2340⟩,⟨(R Z3199 u30 30),Z6812,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4670 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1479 94),(R (R Z5287 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6080,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3320,Z6970,Z3320,Z3320⟩⟩,⟨⟨(R u94 Z713 94),(R Z4900 u48 48),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1809,(R (R Z5490 u48 48) u106 106),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6416,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3555,(R Z7160 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z7632,Z141⟩,⟨Z1075,(R (R Z5067 u20 20) u84 84),Z1075,Z1075⟩,⟨(R (R Z2130 u97 97) u106 106),Z5763,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),Z6711,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4174 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1324,(R (R Z5221 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2377,Z5907,Z2377,Z2377⟩,⟨(R u94 Z3221 94),(R Z6853 u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z562 u76 76),Z4763,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1539 94),(R (R Z5304 u20 20) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2659,Z6140,Z2659,Z2659⟩,⟨Z3376,(R (R Z7019 u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z5559 u106 106),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2870,Z6472,Z2870,Z2870⟩,⟨Z3615,Z7334,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7427 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4977 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1959 102),Z5612,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),(R Z6603 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3854,(R Z7685 u116 116),(R u1 Z207 1)⟩,⟨(R u88 Z1217 88),(R Z5144 u48 48),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 Z2217 108),(R Z5821 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3110,Z6740,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z424 1),Z4382,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R (R Z5247 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2504 u104 104),Z6013,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),(R Z6881 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4816,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5366 u86 86) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),Z6260,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3454,Z7081,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3710,(R Z7472 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5016 u76 76),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2022,(R Z5698 u48 48),Z2022,Z2022⟩,⟨Z2987,(R Z6639 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z264,Z3880,(R Z7799 u104 104),Z264⟩,⟨Z1265,(R Z5175 u106 106),Z1265,Z1265⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5837,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u127 Z3162 127),Z6784,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4574 u48 48),Z472,Z472⟩,⟨Z1424,(R (R Z5266 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u113 Z2536 113),Z6044,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R Z6929 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z693,(R (R Z4885 u48 48) u106 106),Z693,Z693⟩,⟨Z1785,(R (R Z5401 u86 86) u106 106),Z1785,Z1785⟩,⟨(R Z2779 u38 38),Z6316,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3498,(R Z7142 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,(R Z7598 u104 104),(R u1 Z104 1)⟩,⟨Z969,(R (R Z5047 u48 48) u76 76),Z969,Z969⟩,⟨Z2086,(R Z5733 u106 106),Z2086,Z2086⟩,⟨(R Z3016 u106 106),Z6671,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4042,(R Z7840 u116 116),(R u15 Z309 15)⟩,⟨(R u18 Z1297 18),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2345,(R Z5859 u48 48),Z2345,Z2345⟩,⟨(R Z3203 u30 30),Z6820,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z510 u106 106),Z4699,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1483 94),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2597 49),(R Z6092 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z6979 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z717 94),(R Z4913 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1815 u97 97),Z5502,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2834 127),(R Z6439 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3566,Z7168,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3810,(R Z7657 u116 116),(R Z162 u20 20)⟩,⟨(R u18 Z1095 18),(R (R Z5071 u20 20) u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2135 u97 97),Z5767,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3068,Z6716,Z3068,Z3068⟩⟩,⟨⟨Z354,(R (R Z4198 u20 20) u84 84),Z354,Z354⟩,⟨(R Z1338 u82 82),(R (R Z5227 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2384,Z5951,Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z6857,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,(R (R Z4770 u20 20) u84 84),Z576,Z576⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R (R Z5308 u20 20) u48 48) u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2669 u20 20),Z6147,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3394,(R Z7024 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z5567 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2883 u24 24),Z6488,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3619,Z7342,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,Z7433,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R Z4986 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z5640,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u113 Z2958 113),Z6615,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7776 u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 Z2224 108),Z5825,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,(R Z6745 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4402,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5253 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u49 Z2514 49),(R Z6020 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z6888,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4845 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),(R Z5371 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2745 113),(R Z6266 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,Z7106,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3718,(R Z7483 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z936,(R Z5020 u76 76),Z936,Z936⟩,⟨(R Z2028 u104 104),Z5711,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2991,(R (R Z6644 u104 104) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z272 u38 38),Z3885,(R Z7815 u116 116),(R Z272 u38 38)⟩,⟨Z1274,(R Z5183 u48 48),Z1274,Z1274⟩,⟨Z2304,(R (R Z5843 u48 48) u106 106),Z2304,Z2304⟩,⟨(R u127 Z3166 127),Z6789,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,Z4630,Z478,Z478⟩,⟨(R Z1443 u76 76),(R (R Z5271 u20 20) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2542 49),Z6067,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z6937,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4890 u48 48),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1789,(R Z5406 u86 86),Z1789,Z1789⟩,⟨Z2790,Z6335,Z2790,Z2790⟩,⟨Z3517,Z7148,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7611,(R u65 Z117 65)⟩,⟨Z1037,(R (R Z5053 u48 48) u76 76),Z1037,Z1037⟩,⟨Z2105,(R Z5739 u48 48),Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z6695,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1304,Z1304⟩,⟨Z2355,Z5866,Z2355,Z2355⟩,⟨(R u94 Z3212 94),Z6825,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4718 u48 48),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z6100,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3345,(R Z7006 u116 116),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1825,(R Z5517 u48 48),Z1825,Z1825⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3578,Z7172,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3817,Z7663,(R Z167 u20 20)⟩,⟨(R Z1154 u24 24),(R (R Z5081 u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R Z5773 u106 106),Z2155,Z2155⟩,⟨Z3082,Z6723,Z3082,Z3082⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4214 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,(R (R (R Z5231 u20 20) u48 48) u84 84),Z1356,Z1356⟩,⟨(R u102 Z2394 102),Z5960,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),Z6862,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4776 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5312 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u20 20),(R Z6160 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3412,Z7033,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4942 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5573 u48 48),Z1897,Z1897⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6575 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3645,(R Z7370 u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3660,(R Z7382 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R Z4950 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1906 102),Z5600,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),Z6588,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3830,(R (R Z7670 u104 104) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),Z5112,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2162 u34 34) u44 44),Z5782,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z3095 u44 44),Z6729,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4234 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1375,(R (R Z5237 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6868 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R Z4781 u20 20) u84 84),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2712 49),Z6168,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3433,(R Z7061 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z7459,(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z5004 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1983,(R Z5659 u48 48),Z1983,Z1983⟩,⟨Z2971,Z6624,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R Z7784 u116 116),(R u65 Z237 65)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨(R u108 Z2276 108),Z5830,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3138 63),Z6773,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5258 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z6028,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6898 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R Z4864 u48 48),Z671,Z671⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z5380 u86 86),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨Z2762,Z6280,Z2762,Z2762⟩,⟨Z3467,Z7114,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7488,(R u1 Z89 1)⟩,⟨Z961,(R Z5034 u76 76),Z961,Z961⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z5725 u106 106),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z3004,(R Z6652 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z284,Z4006,(R (R Z7827 u104 104) u116 116),Z284⟩,⟨Z1286,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1286,Z1286⟩,⟨Z2329,(R (R Z5849 u48 48) u106 106),Z2329,Z2329⟩,⟨Z3188,Z6809,Z3188,Z3188⟩⟩,⟨⟨Z485,(R (R Z4658 u48 48) u106 106),Z485,Z485⟩,⟨(R Z1470 u30 30),(R (R Z5276 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6075 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3317,Z6959,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z709 94),Z4897,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1799,(R (R Z5414 u48 48) u86 86),Z1799,Z1799⟩,⟨Z2806,Z6344,Z2806,Z2806⟩,⟨Z3542,(R Z7156 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7617 u104 104),(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R (R Z5063 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,(R Z5749 u48 48),Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R Z6704 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4134,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,(R (R (R Z5218 u20 20) u48 48) u84 84),Z1318,Z1318⟩,⟨(R (R Z2372 u38 38) u48 48),Z5890,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u94 Z3218 94),(R Z6849 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4747 u48 48) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1533 94),(R (R Z5301 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2652,Z6135,Z2652,Z2652⟩,⟨Z3359,Z7015,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5546,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2855,Z6464,Z2855,Z2855⟩,⟨Z3595,Z7305,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,Z7422,(R u1 Z11 1)⟩,⟨(R u15 Z759 15),(R Z4968 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z5606,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u113 Z2943 113),Z6596,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3847,(R Z7682 u116 116),(R u1 Z199 1)⟩,⟨Z1174,(R Z5141 u106 106),Z1174,Z1174⟩,⟨(R Z2210 u44 44),(R Z5818 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3101,Z6735,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4246 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1387,(R (R Z5244 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6878 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4792 u86 86) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5359 u48 48) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3439,Z7078,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R Z7468 u104 104),(R u1 Z37 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z5013 u76 76),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z2002,(R (R Z5689 u48 48) u106 106),Z2002,Z2002⟩,⟨Z2981,(R Z6631 u104 104),Z2981,Z2981⟩⟩,⟨⟨Z247,Z3877,(R Z7795 u116 116),Z247⟩,⟨(R Z1260 u17 17),(R Z5172 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z5834 u48 48),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u127 Z3152 127),Z6778,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z463,Z4542,Z463,Z463⟩,⟨Z1413,(R (R Z5263 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z6039,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z6920,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z686,Z4878,Z686,Z686⟩,⟨Z1765,(R (R Z5397 u86 86) u106 106),Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z6288,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3493,Z7137,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R Z7575 u116 116),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z5042 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5729,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z3013,(R Z6664 u116 116),Z3013,Z3013⟩⟩,⟨⟨Z300,Z4026,(R (R Z7831 u104 104) u116 116),Z300⟩,⟨Z1291,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1291,Z1291⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨(R Z3200 u30 30),Z6814,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4682,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1480 94),(R (R (R Z5288 u20 20) u48 48) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨Z3321,Z6973,Z3321,Z3321⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1812 u97 97),Z5494,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2815 63),Z6420,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3557,Z7161,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z146,Z3797,(R Z7653 u104 104),Z146⟩,⟨(R u18 Z1082 18),(R (R Z5068 u20 20) u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5764 u48 48),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3061 127),Z6712,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4178,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1326 94),(R (R Z5222 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2378,Z5918,Z2378,Z2378⟩,⟨(R u94 Z3222 94),Z6854,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z567,(R Z4764 u48 48),Z567,Z567⟩,⟨(R u94 Z1542 94),(R (R Z5305 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2661,(R Z6141 u104 104),Z2661,Z2661⟩,⟨Z3378,(R Z7020 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨Z2871,Z6480,Z2871,Z2871⟩,⟨Z3616,(R Z7336 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7430,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4980 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1960 102),Z5626,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),(R Z6604 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3858,(R Z7686 u116 116),(R u1 Z212 1)⟩,⟨(R u88 Z1218 88),Z5145,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2218 108),(R Z5822 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),(R Z6741 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4390,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5248 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6015,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6882 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4819 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5367 u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2739 113),Z6262,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,Z7095,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3713,(R Z7473 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5017 u48 48) u76 76),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z2024 u104 104),Z5700,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2988,(R Z6640 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R (R Z7800 u104 104) u116 116),(R Z269 u38 38)⟩,⟨Z1267,(R Z5177 u106 106),Z1267,Z1267⟩,⟨Z2295,(R Z5838 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6785,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z473,Z4578,Z473,Z473⟩,⟨Z1427,(R (R Z5267 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u113 Z2538 113),Z6051,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),Z6930,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4886 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1786,(R (R Z5402 u86 86) u106 106),Z1786,Z1786⟩,⟨Z2781,Z6320,Z2781,Z2781⟩,⟨Z3500,Z7143,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z113,Z3749,Z7603,Z113⟩,⟨Z1023,(R Z5049 u76 76),Z1023,Z1023⟩,⟨Z2095,(R (R Z5734 u48 48) u106 106),Z2095,Z2095⟩,⟨(R Z3017 u106 106),Z6672,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4046,(R Z7849 u116 116),(R u15 Z315 15)⟩,⟨Z1298,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1298,Z1298⟩,⟨Z2347,(R Z5863 u48 48),Z2347,Z2347⟩,⟨Z3208,Z6821,Z3208,Z3208⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4703,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2598 49),Z6095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩,⟨⟨Z719,(R (R Z4917 u48 48) u76 76),Z719,Z719⟩,⟨(R Z1817 u97 97),Z5509,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2837 127),(R Z6440 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,Z7658,(R Z164 u20 20)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5072 u20 20) u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2142,(R Z5768 u106 106),Z2142,Z2142⟩,⟨Z3071,Z6718,Z3071,Z3071⟩⟩,⟨⟨Z364,(R (R Z4202 u20 20) u84 84),Z364,Z364⟩,⟨Z1341,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1341,Z1341⟩,⟨(R u102 Z2388 102),Z5955,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3233 63),Z6859,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z577,(R (R Z4772 u20 20) u84 84),Z577,Z577⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5309 u20 20) u48 48) u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2670 u20 20),Z6148,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3395,Z7026,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),(R (R Z5568 u48 48) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2884 u24 24),Z6491,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3620,(R Z7363 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7453,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z4987 u48 48) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5643 u48 48),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2961,Z6616,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7778 u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5153 u48 48),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,Z5826,Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z6746,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4406 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,(R (R (R Z5254 u20 20) u48 48) u84 84),Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z6023,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z6889,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4854,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),(R Z5374 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2750,(R Z6268 u104 104),Z2750,Z2750⟩,⟨Z3462,Z7109,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7484,(R u65 Z66 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5029 u76 76) u106 106),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2036,Z5712,Z2036,Z2036⟩,⟨Z2992,(R Z6645 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z273 u38 38),Z3886,(R Z7819 u104 104),(R Z273 u38 38)⟩,⟨Z1280,Z5185,Z1280,Z1280⟩,⟨Z2312,(R Z5844 u106 106),Z2312,Z2312⟩,⟨Z3175,(R Z6790 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z480,(R Z4634 u48 48),Z480,Z480⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5272 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2543 49),Z6068,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z6939 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4891,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1791,(R (R Z5408 u48 48) u86 86),Z1791,Z1791⟩,⟨(R u102 Z2791 102),Z6336,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3524,Z7151,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7612 u104 104),(R u65 Z118 65)⟩,⟨(R Z1046 u17 17),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2107,Z5740,Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z6696,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4090 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1308 18),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2358,(R Z5869 u48 48),Z2358,Z2358⟩,⟨(R u94 Z3213 94),(R Z6826 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z530 15),Z4722,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1527 94),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2634 113),Z6106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,Z7007,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u127 Z2847 127),Z6448,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3585,Z7295,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3823,(R Z7664 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z5084 u48 48) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2157 u34 34) u44 44),Z5774,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3084,(R Z6724 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4222 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1364,(R (R Z5232 u20 20) u84 84),Z1364,Z1364⟩,⟨(R Z2397 u106 106),Z5966,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6863 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6163,Z2700,Z2700⟩,⟨Z3417,(R Z7034 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),(R Z5577 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,(R Z6576 u104 104),Z2912,Z2912⟩,⟨Z3647,(R Z7377 u104 104),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z7395 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R (R Z4951 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1913,Z5603,Z1913,Z1913⟩,⟨(R u49 Z2929 49),(R Z6591 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3831,(R Z7671 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,Z5122,Z1167,Z1167⟩,⟨Z2189,(R Z5783 u48 48),Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z6730,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4238 u20 20) u48 48) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1376,(R (R Z5239 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5999,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z6870,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4782 u20 20) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2717 49),Z6234,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,Z7067,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3697,(R Z7461 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5007 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z5665 u106 106),Z1989,Z1989⟩,⟨Z2977,Z6627,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R Z7791 u116 116),(R u65 Z238 65)⟩,⟨(R Z1256 u17 17),(R Z5168 u48 48),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u108 Z2285 108),Z5831,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3139 63),Z6775,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4526 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z5260 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6899,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,Z4866,Z676,Z676⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z5381 u86 86),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2766,(R Z6282 u116 116),Z2766,Z2766⟩,⟨Z3488,(R Z7115 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7570,(R u1 Z90 1)⟩,⟨Z962,(R Z5035 u76 76),Z962,Z962⟩,⟨(R (R Z2052 u38 38) u48 48),Z5726,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3006,Z6659,Z3006,Z3006⟩⟩,⟨⟨(R u102 Z286 102),Z4010,(R Z7828 u104 104),(R u102 Z286 102)⟩,⟨Z1287,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1287,Z1287⟩,⟨Z2338,(R Z5853 u48 48),Z2338,Z2338⟩,⟨Z3194,Z6810,Z3194,Z3194⟩⟩,⟨⟨Z491,(R Z4662 u106 106),Z491,Z491⟩,⟨(R Z1471 u30 30),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2572 113),(R Z6076 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z6962,Z3318,Z3318⟩⟩,⟨⟨Z710,(R Z4898 u48 48),Z710,Z710⟩,⟨Z1800,Z5418,Z1800,Z1800⟩,⟨(R u63 Z2808 63),Z6347,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3543,(R Z7157 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7630 u116 116),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R (R Z5065 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,(R Z5761 u106 106),Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R Z6707 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4146,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1320 94),(R (R Z5219 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2373 u38 38),Z5895,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3219 94),Z6850,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4751 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1536 94),(R (R Z5302 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2655,Z6136,Z2655,Z2655⟩,⟨Z3372,(R Z7016 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u98 Z1848 98),(R Z5547 u48 48),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2859,(R Z6465 u104 104),Z2859,Z2859⟩,⟨Z3613,(R Z7325 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,Z7425,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z4975 u48 48) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z5610 u106 106),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u113 Z2946 113),Z6599,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,Z7683,(R u1 Z200 1)⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R Z2212 u44 44),(R (R Z5819 u48 48) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),Z6736,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4250 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5245 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u108 Z2492 108),Z6007,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3253 127),Z6879,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4795 u48 48) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5363 u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z7079 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3704,(R Z7470 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z5014 u76 76) u106 106),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z2015,(R Z5692 u106 106),Z2015,Z2015⟩,⟨Z2984,(R Z6632 u104 104),Z2984,Z2984⟩⟩,⟨⟨Z255,Z3878,Z7796,Z255⟩,⟨Z1262,(R Z5173 u106 106),Z1262,Z1262⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z5835,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R u127 Z3153 127),Z6780,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z469,Z4550,Z469,Z469⟩,⟨(R Z1420 u20 20),(R (R (R Z5264 u20 20) u48 48) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2533 113),Z6040,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),Z6923,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R Z4879 u48 48),Z689,Z689⟩,⟨Z1770,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1770,Z1770⟩,⟨(R Z2777 u38 38),Z6290,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3495,(R Z7138 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,Z7576,(R u1 Z101 1)⟩,⟨(R Z966 u84 84),(R (R Z5043 u48 48) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z5730,Z2083,Z2083⟩,⟨(R Z3014 u106 106),Z6667,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4030,(R Z7832 u104 104),(R u15 Z302 15)⟩,⟨Z1292,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1292,Z1292⟩,⟨Z2343,(R Z5857 u48 48),Z2343,Z2343⟩,⟨(R Z3201 u30 30),Z6816,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4694 u48 48),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1481 94),(R (R Z5290 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2595 49),Z6088,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,Z6974,Z3323,Z3323⟩⟩,⟨⟨Z715,(R (R Z4905 u76 76) u86 86),Z715,Z715⟩,⟨(R Z1813 u97 97),(R Z5495 u48 48),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2820 63),(R Z6423 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3560,Z7162,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z148,Z3799,Z7654,Z148⟩,⟨(R u18 Z1083 18),(R (R (R Z5069 u20 20) u48 48) u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5765,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),Z6713,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R (R (R Z4190 u20 20) u84 84) u86 86),Z349,Z349⟩,⟨(R u94 Z1327 94),(R (R Z5224 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u102 Z2382 102),Z5931,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3223 94),Z6855,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z568,Z4767,Z568,Z568⟩,⟨(R u94 Z1545 94),(R (R Z5306 u20 20) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2664,(R Z6143 u104 104),Z2664,Z2664⟩,⟨Z3380,(R Z7021 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5561,Z1886,Z1886⟩,⟨Z2876,(R Z6483 u116 116),Z2876,Z2876⟩,⟨Z3617,Z7339,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R Z7431 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4981 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u98 Z1967 98) 102),(R Z5628 u48 48),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u113 Z2955 113),Z6607,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,Z7687,(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),Z5149,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2219 108),Z5823,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3116 108),Z6742,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4394 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5250 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6016,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z6883,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4822 u48 48),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5369 u48 48) u86 86),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2743 113),Z6264,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,Z7098,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R Z7476 u116 116),(R u65 Z62 65)⟩,⟨Z917,(R Z5018 u76 76),Z917,Z917⟩,⟨(R Z2025 u104 104),(R Z5702 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2989,(R (R Z6641 u104 104) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R Z270 u38 38),Z3882,(R Z7801 u104 104),(R Z270 u38 38)⟩,⟨Z1268,Z5178,Z1268,Z1268⟩,⟨Z2300,(R (R Z5839 u48 48) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6786 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z474,(R Z4622 u106 106),Z474,Z474⟩,⟨Z1433,(R (R Z5269 u20 20) u84 84),Z1433,Z1433⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6052,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3295 127),Z6931,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4888 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1787,(R Z5403 u86 86),Z1787,Z1787⟩,⟨(R u102 Z2782 102),(R Z6323 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3505,Z7144,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7604,(R u65 Z115 65)⟩,⟨Z1025,(R (R Z5051 u48 48) u76 76),Z1025,Z1025⟩,⟨Z2102,(R Z5737 u106 106),Z2102,Z2102⟩,⟨(R u63 Z3019 63),(R Z6691 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4050 u76 76),(R Z7852 u116 116),(R u15 Z317 15)⟩,⟨(R u18 Z1302 18),(R (R (R (R Z5204 u20 20) u48 48) u84 84) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2348,(R Z5864 u48 48),Z2348,Z2348⟩,⟨Z3209,(R Z6822 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z512,(R Z4710 u48 48),Z512,Z512⟩,⟨Z1491,(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z6096,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z6981,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R Z4918 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u127 Z2840 127),Z6443,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3575,(R Z7170 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3813,Z7659,(R Z165 u20 20)⟩,⟨Z1129,(R Z5074 u86 86),Z1129,Z1129⟩,⟨Z2143,(R Z5769 u106 106),Z2143,Z2143⟩,⟨Z3073,Z6719,Z3073,Z3073⟩⟩,⟨⟨Z366,(R (R Z4206 u20 20) u84 84),Z366,Z366⟩,⟨Z1343,(R (R Z5229 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u102 Z2389 102),Z5956,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),(R Z6860 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R (R Z4773 u20 20) u84 84),Z579,Z579⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5310 u20 20) u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2671 u20 20),Z6156,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3397,(R Z7031 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4938 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z5569 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2889 88),Z6571,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3642,Z7366,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7454 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),(R Z4989 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5645,Z1977,Z1977⟩,⟨Z2965,(R Z6619 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R (R Z7779 u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5155,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨(R u63 Z3126 63),Z6747,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4410,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5255 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z6024,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6894 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4855 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5375 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z6270,Z2753,Z2753⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3721,Z7485,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5030 u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2037,Z5714,Z2037,Z2037⟩,⟨Z2995,(R Z6647 u104 104),Z2995,Z2995⟩⟩,⟨⟨Z275,(R Z3974 u76 76),(R (R Z7820 u104 104) u116 116),Z275⟩,⟨Z1282,(R Z5187 u48 48),Z1282,Z1282⟩,⟨Z2318,(R Z5845 u106 106),Z2318,Z2318⟩,⟨Z3177,Z6791,Z3177,Z3177⟩⟩,⟨⟨Z482,Z4638,Z482,Z482⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5273 u20 20) u48 48) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6071,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3299 127),Z6942,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z704,(R Z4894 u48 48),Z704,Z704⟩,⟨Z1796,(R Z5410 u86 86),Z1796,Z1796⟩,⟨(R u102 Z2793 102),(R Z6339 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3531,(R Z7152 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z7614 u104 104),(R u65 Z126 65)⟩,⟨(R Z1048 u17 17),(R (R Z5059 u20 20) u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2108,(R Z5743 u48 48),Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6699,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4106 u48 48) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1311 u30 30),(R (R Z5212 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2367,(R Z5870 u48 48),Z2367,Z2367⟩,⟨Z3214,Z6827,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),Z4726,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1529 94),(R (R Z5298 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2635 113),Z6108,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,Z7008,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1837,Z5534,Z1837,Z1837⟩,⟨(R u127 Z2849 127),Z6457,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3589,Z7298,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3826,Z7666,(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),(R Z5098 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5779 u48 48),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3086,Z6725,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R (R Z5233 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6865 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4778 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5330 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2705 49),Z6164,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3418,(R Z7035 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4946 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R Z5581 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2914 49),Z6579,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3649,(R Z7379 u104 104),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35264 ok35264)
