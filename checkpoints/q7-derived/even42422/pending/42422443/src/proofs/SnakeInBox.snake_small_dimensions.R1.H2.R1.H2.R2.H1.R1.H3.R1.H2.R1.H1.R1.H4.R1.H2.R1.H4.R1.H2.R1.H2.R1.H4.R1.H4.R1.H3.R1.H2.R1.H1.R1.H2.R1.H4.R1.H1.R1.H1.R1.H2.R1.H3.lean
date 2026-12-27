import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8707773038774536716358) (lf 57349)) (node (lf 10551816850932691550222) (lf 6198808649475800924176) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11953940565910645915652) (lf 9298276022413756923988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 8560027917512914272268) (lf 16175145189) (lf 16175145189))) (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322785372643846045710) (lf 1004418175557320724) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577380161132188991568) (lf 7231871355800711905300) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1187857) (lf 819744752848519196) (lf 1187857) (lf 1187857)) (node (lf 855780147877691534) (lf 9150539909450900865052) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1564788) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 6789167522324991524902) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 927841589735833654) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 1080981565829988396) (lf 12953526455) (lf 12953526455)) (node (lf 761937) (lf 1062970471157170268) (lf 761937) (lf 761937)) (node (lf 3211529) (lf 13154287684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 7600923328666862616592) (lf 2214830105) (lf 2214830105)) (node (lf 15637995717) (lf 1004400582565707784) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 111060070252556) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342585993) (lf 89619861700624) (lf 11342585993) (lf 11342585993)) (node (lf 57728185999369) (lf 9298023787849274884120) (lf 57728185999369) (lf 57728185999369)) (node (lf 925777) (lf 1004411579561197604) (lf 925777) (lf 925777)) (node (lf 16846315731) (lf 8117513229723985657876) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662154376) (lf 92369915838504) (lf 87970662154376) (lf 87970662154376)) (node (lf 8929061901273685835922) (lf 9150368779262130241576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885273) (lf 891817741928415288) (lf 8120885273) (lf 8120885273)) (node (lf 1056891) (lf 828753598686363686) (lf 1056891) (lf 1056891))) (node (node (lf 88520954912905) (lf 927847087293972544) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184553) (lf 8855392014166615818286) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 14093811794) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 864779649611399312) (lf 6715317487938654404632) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1053962173398212802) (lf 1004384090159480844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389500973) (lf 8560117989505461846028) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 9150666008041444212760) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056162730178) (lf 1004411579695415334) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 95668450738220) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 8855364989270316662824) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 107764958265412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 11409457194) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 981897979403911246) (lf 12550643867) (lf 12550643867)) (node (lf 16980123835) (lf 9150539923744552026166) (lf 16980123835) (lf 16980123835)) (node (lf 7852564517) (lf 7453250292487068925960) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 945853786067976242) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 819738698689380376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315529797) (lf 122604942688268) (lf 7315529797) (lf 7315529797)) (node (lf 16175194287) (lf 8117477196528920117260) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 927831143637172248) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 864776894657429532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433477) (lf 14966882372) (lf 7852433477) (lf 7852433477)) (node (lf 141303956185273) (lf 7453376408669798318116) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321931657349) (lf 819750800632234030) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 1116988373152940076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 990902981514461258) (lf 761885) (lf 761885)) (node (lf 17249050865) (lf 11946328114) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 1135024766928781398) (lf 14832345243) (lf 14832345243)) (node (lf 1564847) (lf 9150566950839874437184) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 828737103596027912) (lf 15638257831) (lf 15638257831)) (node (lf 3211577) (lf 1062950674914705464) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 1062960569982255178) (lf 155659)) (node (lf 1564833) (lf 7822176171160722800656) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 9150666044325327929434) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081641) (lf 7231871351402665394188) (lf 16712081641) (lf 16712081641))) (node (node (lf 9740061028098951421956) (lf 89619861889040) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8486322021408760414342) (lf 9150404799263056248856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 122605479559188) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 107762072190996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82209907356971112272592904) (lf 878307490923020316) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 819747494782402600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 891817741525762098) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 108862791794726) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 981884785264377910) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 1135026961187029036) (lf 106115288719529) (lf 106115288719529)) (node (lf 827427) (lf 127556167565416) (lf 827427) (lf 827427)) (node (lf 3375377) (lf 13288505414) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3293523) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 7896134284241535614992) (lf 2214797329) (lf 2214797329)) (node (lf 15570878660) (lf 891817738707189768) (lf 15570878660) (lf 15570878660)) (node (lf 16846250155) (lf 127552744914956) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 837759150552727568) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402149) (lf 9150512885654113337368) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728595) (lf 1004418176631062564) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 8707610890496253411364) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 864783498371137576) (lf 3422724115) (lf 3422724115)) (node (lf 1466533) (lf 8855256902879259574312) (lf 1466533) (lf 1466533)) (node (lf 1549304248285167640) (lf 122607895183416) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 974959) (lf 891803991053746214) (lf 974959) (lf 974959))) (node (node (lf 720660063086346376) (lf 963875884313002048) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 81372987424776) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 8043483061248158040088) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 12818939916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 7453367388276404027404) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957888517) (lf 1134996725959720976) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827026571307) (lf 6715371533333206204444) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056095482002) (lf 1062972118746890278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 7748434241857140441124) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 107215269134380) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 8855392010868080934952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 122608834707526) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 828755797709619242) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 1135020366734786638) (lf 12550627467) (lf 12550627467)) (node (lf 1581213) (lf 8855392020763685584954) (lf 1581213) (lf 1581213)) (node (lf 15638241445) (lf 97865662087176) (lf 15638241445) (lf 15638241445)) (node (lf 3408175) (lf 8707746009480191049784) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 1026913085091496068) (lf 963853888912719896) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315529741) (lf 1004396185324437524) (lf 7315529741) (lf 7315529741)) (node (lf 16040911023) (lf 1062926485121794060) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 963877532842246168) (lf 5301723143) (lf 5301723143)) (node (lf 59926403915789) (lf 981870486713892892) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 14966931530) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708339384) (lf 8117477209723059650596) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108257235077) (lf 927837191689322542) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 1116992771199516716) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733455517) (lf 122609103437898) (lf 121510733455517) (lf 121510733455517)) (node (lf 1157563659344281792) (lf 12348686392) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14832378013) (lf 1117024662070427760) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320480) (lf 7896161339924160348238) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 8117477194329896861704) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 909834882237677636) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 120954064437328) (lf 1138821)) (node (lf 1564827) (lf 9297915697060171284496) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 1004384089891045384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063144) (lf 93467883945996) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268778631) (lf 105564055560256) (lf 10268778631) (lf 10268778631)) (node (lf 22542605918217) (lf 8855274908481676066840) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 14966620196) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663525096) (lf 120956211920916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10035389081661512712200) (lf 963877533110681628) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11289920813158002606098) (lf 954855485616783400) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999917328870719638) (lf 945860937054306354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619436) (lf 120957419880486) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1253401) (lf 864793393975787578) (lf 1253401) (lf 1253401)) (node (lf 136901614297257) (lf 7822239238048180518958) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 6051162634893771505672) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 129755928952906) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 270353) (lf 8855391997673941401616) (lf 270353) (lf 270353)) (node (lf 15570878600) (lf 1004418174752014344) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930667) (lf 7305712370893166362636) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 927831143100301328) (lf 11476770955) (lf 11476770955)) (node (lf 101716168319113) (lf 9150539907251877609496) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953392339) (lf 1062972118612672548) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 97867541135396) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570453523) (lf 963862690173468712) (lf 5570453523) (lf 5570453523)) (node (lf 1515669) (lf 9150422822457658785832) (lf 1515669) (lf 1515669)) (node (lf 51133398212635) (lf 1044940129259290680) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 101166478721066) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635262088) (lf 1080969474624847936) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11585104751532957909018) (lf 7600923349557583544374) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 7305739413381651562546) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 7084306412609045069848) (lf 1400995) (lf 1400995)) (node (lf 5436432397) (lf 891817738975625228) (lf 5436432397) (lf 5436432397)) (node (lf 138554573168868) (lf 8560172032700990390284) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 89620398571544) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 7895963154052764991516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7852433491) (lf 909832139498405930) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 8707691955289546227748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046450943836164) (lf 117658683621420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 9150548923247225389096) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 1004423676470984774) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 107764085456946) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 1080980471888609364) (lf 1286173) (lf 1286173)) (node (lf 138551351525532) (lf 7822347334334842257472) (lf 138551351525532) (lf 138551351525532)) (node (lf 1062977070777794724) (lf 111059801817096) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522863) (lf 8117477220718175928376) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 30239321546759) (lf 1134990677302935576) (lf 30239321546759) (lf 30239321546759)) (node (lf 7315628045) (lf 860288693830090772) (lf 7315628045) (lf 7315628045)) (node (lf 62129856946281) (lf 8707854071681992327180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 1116999920173121560) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 14094426194) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 1062939679261327396) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408773) (lf 981880387217866798) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 1116998268757737516) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510666338460) (lf 990907379560972370) (lf 121510666338460) (lf 121510666338460)) (node (lf 3219847) (lf 129754720993336) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 6198790635077291409424) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 8855401038958056620110) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 6789068428839538032652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 1062957271447371844) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1062977063193772136) (lf 1138823)) (node (lf 1564815) (lf 1080943082922672144) (lf 1564815) (lf 1564815)) (node (lf 13893165191) (lf 860280996443275272) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 765688910251900940) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778629) (lf 878285499884830736) (lf 10268778629) (lf 10268778629)) (node (lf 57727112241161) (lf 7896071238244798824472) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 1004403882979688484) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 828743700665794580) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 1116982328255512604) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308953267) (lf 1116985074618040360) (lf 16308953267) (lf 16308953267)) (node (lf 712789) (lf 1062954527366152242) (lf 712789) (lf 712789)) (node (lf 17249050861) (lf 801732000922091558) (lf 17249050861) (lf 17249050861))) (node (node (lf 3825410057) (lf 963877535123947578) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 9150449847353957941294) (lf 16711688377) (lf 16711688377)) (node (lf 1876131) (lf 7231754255613330292744) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 15570108496) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 12953329821) (lf 9150666003643397701648) (lf 12953329821) (lf 12953329821)) (node (lf 7181295691) (lf 1062954524547579912) (lf 7181295691) (lf 7181295691)) (node (lf 8389533805) (lf 7231952416195958210572) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 11476885643) (lf 11476885643)) (node (lf 828755251310133384) (lf 9150548914451132366872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410819158163) (lf 14966636582) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 111061680865316) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1080956277062393896) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1004411581708681284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 11409162282) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 1135012670153392192) (lf 3959644171) (lf 3959644171)) (node (lf 16845856939) (lf 9150449851752004452406) (lf 16845856939) (lf 16845856939)) (node (lf 7852630117) (lf 747672310303211528) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 7305793456577180106802) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 8855193843688383250456) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315628107) (lf 1004418175020449804) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 8560181039900245147660) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 878301993096364056) (lf 85771370446980) (lf 85771370446980)) (node (lf 837765199679471754) (lf 9297915703657241051164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158293) (lf 14966734898) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 8117450188125295378468) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108257235091) (lf 136350381572140) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 9150666016837537234984) (lf 135801968418983) (lf 135801968418983)) (node (lf 761941) (lf 108864469893190) (lf 761941) (lf 761941)) (node (lf 1056881) (lf 115460666966066) (lf 1056881) (lf 1056881))) (node (node (lf 10478164982626875818004) (lf 1080981569252753494) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 8855392024062220468288) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1062950674377605176) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196615) (lf 7895990173451506008088) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 6789140490831622602772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 878294296783290396) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990909030104334484) (lf 15570821224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599019) (lf 1044925281288912932) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 963886874261880876) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297895580) (lf 1062972121699680338) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326211) (lf 13153992772) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 7600743184681767469072) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 9150548947436481200212) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 7231862344203410636812) (lf 16175145191) (lf 16175145191)) (node (lf 3440961) (lf 990899677946413124) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 945866977925791818) (lf 155653)) (node (lf 1319067) (lf 702640709660016656) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 9150566962934502342742) (lf 15369674949) (lf 15369674949)) (node (lf 16712016101) (lf 8707601870102859120652) (lf 16712016101) (lf 16712016101))) (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 7600878297068635340824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920481182758551566) (lf 1004423673115541524) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192107241) (lf 93468420816916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9346855575561) (lf 878301993364799516) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151175) (lf 1826932) (lf 5839151175) (lf 5839151175)) (node (lf 16846250203) (lf 97867675353126) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 954863187500105782) (lf 14429659287) (lf 14429659287)) (node (lf 12416639145) (lf 1117010363385823276) (lf 12416639145) (lf 12416639145)) (node (lf 1585337443753263136) (lf 1062972122370768988) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3260681) (lf 13288210502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3162451) (lf 1335435) (lf 1335435)) (node (lf 2214830097) (lf 8855301925681393827856) (lf 2214830097) (lf 2214830097)) (node (lf 13356277897) (lf 860288693024784392) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 9395896332) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342651529) (lf 107212047745040) (lf 11342651529) (lf 11342651529)) (node (lf 10920940896786378440712) (lf 7822347312344609701912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 663569) (lf 909832139095752740) (lf 663569) (lf 663569)) (node (lf 16846315699) (lf 91270471270436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 783718705078321192) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 7084369471799921393704) (lf 1515699) (lf 1515699)) (node (lf 991317) (lf 1004411580903374904) (lf 991317) (lf 991317)) (node (lf 1056879) (lf 7453367402570055188518) (lf 1056879) (lf 1056879))) (node (node (lf 101715094446217) (lf 927848738507571264) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 9150539919346505515054) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 127558113624156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 6862891440528599253016) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 860277698176778252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091627) (lf 8707691942095406694412) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962452104) (lf 9298275989428408090648) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8043744303020015894674) (lf 1004413778718703654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 129753378816036) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 100066497314860) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 9150512894450206359592) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 122608700784708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 6789203553321033809962) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 1532061) (lf 9150666024534118629430) (lf 1532061) (lf 1532061)) (node (lf 6778560549) (lf 765686708812726280) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 7453367412465659838520) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 864774695634173976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436383245) (lf 860277698713649172) (lf 5436383245) (lf 5436383245)) (node (lf 16040943823) (lf 8707773006888699510796) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239499) (lf 927848735823216664) (lf 3154239499) (lf 3154239499)) (node (lf 24741897609229) (lf 927827290380140572) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704818709) (lf 13289119814) (lf 5704818709) (lf 5704818709)) (node (lf 140754200477928) (lf 891802891542118436) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537345173) (lf 837765199141748782) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 864791188308672556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 1004423676739420234) (lf 8389369885) (lf 8389369885)) (node (lf 17249018097) (lf 107764488110136) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 1080983768276009050) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 8117396129536604045320) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 7453376426261984362564) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 8707809069770579001418) (lf 286739)) (node (lf 1826977) (lf 7895963147455695224848) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 9298276025712291807322) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 747674509326467084) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 84122371432583) (lf 89620667195420) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 9297978751853001097240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 1004393987374891044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124990184) (lf 108861583835156) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035389073414974177288) (lf 927831143905607708) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 837761893560320040) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1004411580500721714) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019293) (lf 111061815083046) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642887) (lf 1080963977066709046) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719513) (lf 1117024657037197356) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 129755190820972) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 13556645962) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 8855364976076177129488) (lf 4362346521) (lf 4362346521)) (node (lf 13289160840) (lf 1004411577682149384) (lf 13289160840) (lf 13289160840)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 878304191582781456) (lf 5033517067) (lf 5033517067)) (node (lf 101716168335497) (lf 7896161310237346398232) (lf 101716168335497) (lf 101716168335497)) (node (lf 63227757764691) (lf 1004423674189283364) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 93469494558756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 878307491728326696) (lf 5570207763) (lf 5570207763)) (node (lf 1466517) (lf 9150404808059149271080) (lf 1466517) (lf 1466517)) (node (lf 1794139) (lf 945860937456959544) (lf 1794139) (lf 1794139)) (node (lf 14093889000144529899582) (lf 1062940778772955174) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 828750302635278484) (lf 963877535526600768) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 32439015923739) (lf 7084387493895012302902) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 8707529810309797806088) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 15570206824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 9150287705672744402968) (lf 417827) (lf 417827)) (node (lf 5436432453) (lf 14966423564) (lf 5436432453) (lf 5436432453)) (node (lf 131957302051044) (lf 882782498147827724) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3020136461) (lf 878287699444989976) (lf 3020136461) (lf 3020136461)) (node (lf 32438613270539) (lf 7084306414808068325404) (lf 32438613270539) (lf 32438613270539)) (node (lf 1744981) (lf 122606687518758) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 801730901410463780) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 113260637044780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 9150539916047970631720) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869909) (lf 945864786217418822) (lf 6241869909) (lf 6241869909)) (node (lf 8658067577) (lf 8117477213021594533930) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 963886881576763476) (lf 14698111115) (lf 14698111115)) (node (lf 2072769) (lf 8855419042361449857082) (lf 2072769) (lf 2072769)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 891813886658396216) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 981868287690637336) (lf 1368103) (lf 1368103)) (node (lf 7315628101) (lf 12819005460) (lf 7315628101) (lf 7315628101)) (node (lf 16040714415) (lf 8560235083095773691916) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 981891931351760920) (lf 5301985295) (lf 5301985295)) (node (lf 1351104630041640972) (lf 1080949679992438812) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 64327672045589) (lf 655423) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315186360) (lf 909817292467552292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295441557) (lf 954858789453594670) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558553) (lf 927847081589604396) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 122609640030288) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 115461069619256) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 1135039058432458864) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231119008) (lf 8855392031758801862734) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 990866690986868744) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 7748542345840383574084) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 129750157590608) (lf 1204357)) (node (lf 1237135) (lf 819734300642869264) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 860277697908342792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 6567806579146423091212) (lf 1925227) (lf 1925227))) (node (node (lf 11342520455) (lf 119857706909763) (lf 11342520455) (lf 11342520455)) (node (lf 57727112241189) (lf 9150422813661565763608) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 860285396368900132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 127553281785876) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 981874339434151964) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357025861650) (lf 963862685005742120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951382) (lf 1004418177570586674) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227553884) (lf 127554489745446) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31337759285257) (lf 878307492936286266) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297241) (lf 7822257252446690033710) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 6272523563778688778248) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 13556940874) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 532513) (lf 9150539902853831098384) (lf 532513) (lf 532513)) (node (lf 15570862216) (lf 990896930509520904) (lf 15570862216) (lf 15570862216)) (node (lf 7584194667) (lf 7748434228663000907788) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624254603) (lf 927848735286345744) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 9298113859841822457880) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605092925651) (lf 105014367256612) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 101166076067876) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10134659219) (lf 963877533915988008) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 7600923341861002149928) (lf 12416491669) (lf 12416491669)) (node (lf 12765561280206010400794) (lf 1062954527768805432) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105567) (lf 107763548586026) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 1080971125838446656) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 7822284278442500816950) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 738665111048454152) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 7453313365971596410930) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 7600815246673852039192) (lf 1466531) (lf 1466531)) (node (lf 6241738821) (lf 1004411577950584844) (lf 6241738821) (lf 6241738821)) (node (lf 1957999) (lf 8707745985290935238668) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 107212584615960) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816082649227) (lf 8043537106642709839900) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704933397) (lf 1062972119015325738) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 828752499174735908) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187332) (lf 117660831105068) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 9298122875837170237480) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 1044943978019749958) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 108863597101106) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 1117009268907638868) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 8855365002464456196160) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 9127460872) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 8707773031077955321912) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540153895) (lf 7084333434206809341976) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285802479684) (lf 1004403881905946644) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 62129722695761) (lf 8707908114877520871436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892722831) (lf 1134996726496591896) (lf 13892722831) (lf 13892722831)) (node (lf 25841409253391) (lf 7084369465202851627036) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 14966997074) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 90167738761252) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822122132367603810436) (lf 1080959579020197934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 954876376337989676) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763703452) (lf 1004423677276291154) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260675) (lf 12348981304) (lf 3260675) (lf 3260675))) (node (node (lf 8117288054694580748428) (lf 684626311150501904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 9150548944137946316878) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 8559955859918876213260) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 8117513256112264724548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 1826959) (lf 1116971880478507024) (lf 1826959) (lf 1826959)) (node (lf 15503909063) (lf 12818907144) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 101164465455116) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 734172510832263184) (lf 11342520453) (lf 11342520453)) (node (lf 31338833158153) (lf 8043645190834743672856) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 882810541331480612) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 8707691946493453205524) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724123619464) (lf 1116999920441557020) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308986035) (lf 1134999473395957800) (lf 16308986035) (lf 16308986035)) (node (lf 5839167513) (lf 105015306780722) (lf 5839167513) (lf 5839167513)) (node (lf 17249050845) (lf 828753596270444582) (lf 17249050845) (lf 17249050845))) (node (node (lf 84626873552489231146975240) (lf 1080966176089964602) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416524441) (lf 7822347324439237607470) (lf 12416524441) (lf 12416524441)) (node (lf 1925351) (lf 7453115184498247565320) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 15838576720) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 10805780625) (lf 6198808653873847435288) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 105012488208392) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 7453313345080875483148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 963877532305375248) (lf 13624369291) (lf 13624369291)) (node (lf 1044936279962468516) (lf 9298122867041077215256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133604958691475) (lf 1004400584578973734) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 11006509092) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1116985077504344104) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 9150449844055423057960) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 120957688315946) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 1135014321366990912) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9298023804341949300790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 7748515314347014651954) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 10773096719422698307588) (lf 9150341748868272947224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241738765) (lf 1044940126306500620) (lf 6241738765) (lf 6241738765)) (node (lf 16175194347) (lf 8707754992490189996044) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 837759151089598488) (lf 85771571798148) (lf 85771571798148)) (node (lf 1053944579064422562) (lf 783712100156801052) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820741) (lf 12819300408) (lf 6241820741) (lf 6241820741)) (node (lf 8121131065) (lf 8560172045895129923620) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537312403) (lf 136352529055788) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 9298239969427482083368) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369941) (lf 122608835002438) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 120958225186866) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875817996) (lf 1080981571400237142) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581247) (lf 9150539929242110165056) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 9127755784) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 8117513249515194957880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (node (lf 100616656707719) (lf 8855220865286147522584) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 909832138022010900) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 7453223277486374420500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706439) (lf 89620667007004) (lf 13892706439) (lf 13892706439)) (node (lf 96218744414351) (lf 7896161312436369653788) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960574963860) (lf 15571083368) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980599003) (lf 1062939679798427684) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 1080980466318344236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 115461539659858) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 120959433146436) (lf 3482023) (lf 3482023))) (node (node (lf 221199) (lf 7822104113566684741648) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 9298122900026426048596) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 7453223273088327909388) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 8707908145663846449220) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 990902974870585418) (lf 286725)) (node (lf 1319063) (lf 756683905188560912) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 9150666042126304673878) (lf 14295801989) (lf 14295801989)) (node (lf 136904835899561) (lf 6272640659568023879692) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740061028098481635332) (lf 3506559) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 7822239225953552613400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920481182758518798) (lf 1062954525352886292) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419347177) (lf 97866467393556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361882121) (lf 837759151358033948) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 9298140883638609985564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 1004403883919212594) (lf 7986667591) (lf 7986667591)) (node (lf 16846250171) (lf 101166210285606) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 954870335600754742) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 1080983764853276716) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 120959097798748) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3195219) (lf 1597579) (lf 1597579)) (node (lf 4362346525) (lf 9150449830861283524624) (lf 4362346525) (lf 4362346525)) (node (lf 15637995657) (lf 1004403881100640264) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787))) (node (node (lf 6198790635083801870468) (lf 783715955024183312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 7896134288639582126104) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965201) (lf 122606553006116) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 7453232293481722200100) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 819747502097350696) (lf 1543675923) (lf 1543675923)) (node (lf 12416606373) (lf 7600878305864728363048) (lf 12416606373) (lf 12416606373)) (node (lf 696345) (lf 909832140437930040) (lf 696345) (lf 696345)) (node (lf 1007735) (lf 882796791798988838) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349897) (lf 954868685058244672) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614182553) (lf 9298113871936450363438) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925315) (lf 6051198663690790535176) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 129757136912476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7084252369413516525592) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 1004393985764278284) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 828739305035202572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946296333) (lf 1116982327450206224) (lf 1946296333) (lf 1946296333)) (node (lf 1400875) (lf 756690502258327580) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 1004418176765280294) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 11006804004) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 102265520603180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 9298086847040151207976) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 909835989198389318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 801734197529428010) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 1117005968225271886) (lf 12550627475) (lf 12550627475)) (node (lf 2072763) (lf 9150449853951027707962) (lf 2072763) (lf 2072763)) (node (lf 15906709733) (lf 8117333079141820743688) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 882806687403638840) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (node (lf 11342749829) (lf 927825091356885016) (lf 11342749829) (lf 11342749829)) (node (lf 7315628113) (lf 1004392886789505044) (lf 7315628113) (lf 7315628113)) (node (lf 16040943791) (lf 945832893065330700) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 954870333587488792) (lf 5301723147) (lf 5301723147)) (node (lf 59926403964965) (lf 954848888547016732) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852433429) (lf 14966898758) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315186360) (lf 909817290051633188) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525703317) (lf 864786796906020910) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 954863182198259756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1062960575552520266) (lf 8389369885) (lf 8389369885)) (node (lf 17249018049) (lf 108863999754296) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813389) (lf 1117012567442522202) (lf 10805813389) (lf 10805813389)) (node (lf 1441187619047669792) (lf 9298239982621621616704) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 8707755023276515573828) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8707854105766852788298) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 8855193839290336739344) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 122606552866852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145129) (lf 8560036924712169029644) (lf 16175145129) (lf 16175145129))) (node (node (lf 92918464454791) (lf 92369916026920) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 7084387477402337886232) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 860280998322323492) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 111060607123476) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389081661512728588) (lf 927848736091652124) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 32439284424723) (lf 864783491727196200) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164759) (lf 909832140035276850) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 11140726822) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 1135039055815114796) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 129757338304620) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 120959835799626) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1089541) (lf 1089541)) (node (lf 270361) (lf 9150512881256066826256) (lf 270361) (lf 270361)) (node (lf 127556637982856) (lf 909832137216704520) (lf 127556637982856) (lf 127556637982856)) (node (lf 9224444023324234301610) (lf 9396191244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 8043735262827291246616) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 1044940127917113380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 765702101975515172) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570224147) (lf 954855490918711336) (lf 5570224147) (lf 5570224147)) (node (lf 12013838485) (lf 9297978760649094119464) (lf 12013838485) (lf 12013838485)) (node (lf 51133398278219) (lf 1004418177973239864) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 990883185271996454) (lf 2105595) (lf 2105595))) (node (node (lf 828746454143238280) (lf 981890282822516800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67623924949035) (lf 7822257256844736544822) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 6272631650169745866760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 15838642284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 756688303235072024) (lf 1351843) (lf 1351843)) (node (lf 6241787979) (lf 860285394758287372) (lf 6241787979) (lf 6241787979)) (node (lf 138554573168874) (lf 7748515293456293724172) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720907) (lf 756694357796782104) (lf 86321394720907) (lf 86321394720907)) (node (lf 58827831877675) (lf 7600815248872875294748) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241820755) (lf 12819185706) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 828752496758816804) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187346) (lf 113262784528428) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101717107957927) (lf 9298113868637915480104) (lf 101717107957927) (lf 101717107957927)) (node (lf 761947) (lf 1004418178912763974) (lf 761947) (lf 761947)) (node (lf 8658067569) (lf 8707908131370195288106) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 981901280086278228) (lf 14698373275) (lf 14698373275)) (node (lf 16980123805) (lf 9150566947541339553850) (lf 16980123805) (lf 16980123805)) (node (lf 15906676901) (lf 107761266884616) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 8117459206319666413624) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 1080947480969183256) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241689613) (lf 14966489108) (lf 6241689613) (lf 6241689613)) (node (lf 8855513644349823500462) (lf 8707809035685718540300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 1080953530968047640) (lf 9731956875) (lf 9731956875)) (node (lf 1351139264859291660) (lf 1116978477548273692) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 64327135043605) (lf 1564752) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200363192) (lf 945846087204864036) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 117108525670533) (lf 954870335063883822) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023607) (lf 954868679756480556) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 129757338239056) (lf 139103053717661) (lf 139103053717661)) (node (lf 3187075) (lf 120958627840056) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 1135043456478969976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9150539936938691559502) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1062924286098538504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473723) (lf 8117477227315245695044) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 990907374527807570) (lf 1335429)) (node (lf 1564823) (lf 864770297587662864) (lf 1564823) (lf 1564823)) (node (lf 14430101703) (lf 1004392885984198664) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 6789167508031340363788) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432581) (lf 138549404860483) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 7600923333064909127704) (lf 31338833174537) (lf 31338833174537)) (node (lf 663631) (lf 1004400584444756004) (lf 663631) (lf 663631)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395))) (node (node (lf 88520417976457) (lf 1080953531236483100) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550856883) (lf 981877083783659560) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553853078) (lf 1004423675128807474) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599021) (lf 129753513033766) (lf 16980599021) (lf 16980599021))) (node (node (lf 1677893641) (lf 927843788759089210) (lf 1677893641) (lf 1677893641)) (node (lf 12953526441) (lf 7600923345159537033262) (lf 12953526441) (lf 12953526441)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 14093533264) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 8855401004873196158992) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 1004423672310235144) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 8560090967907697573900) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476787339) (lf 954852740864573456) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 8043744270026546003992) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211795902611) (lf 122606553301028) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250566740) (lf 107763145932836) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10403094675) (lf 981877088682983464) (lf 10403094675) (lf 10403094675)) (node (lf 1351829) (lf 7822284270745919422504) (lf 1351829) (lf 1351829)) (node (lf 12765696388745191374874) (lf 105015709433912) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105535) (lf 108863060230186) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 6107144219) (lf 6107144219)) (node (lf 12550824107) (lf 7896071254737473241142) (lf 12550824107) (lf 12550824107)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 828760193340211250) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 7822176175558769311768) (lf 1351717) (lf 1351717)) (node (lf 7315480645) (lf 909832137485139980) (lf 7315480645) (lf 7315480645)) (node (lf 7584211023) (lf 7453376395475658784780) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 783715955561054232) (lf 79174300680324) (lf 79174300680324)) (node (lf 129205167055019) (lf 8855193845887406506012) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 105014769909802) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658034805) (lf 7453367401470543560740) (lf 8658034805) (lf 8658034805))) (node (node (lf 86321931657363) (lf 119857706909740) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 8855419032465845207080) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 1062958376529264710) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 111062620389426) (lf 1056889) (lf 1056889))) (node (node (lf 10477894764999764770828) (lf 1135023667417153620) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 9150512907644345892928) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 120955406614536) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 945857082321141816) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 7600842268271616311320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249052440094292082700) (lf 1004410478975811604) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 70926084153425) (lf 1044912087149379596) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 9150404801462079504412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510330671253) (lf 14765514844) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 990882085760368676) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1080977167783411756) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944732) (lf 1044950575089516626) (lf 138553297944732) (lf 138553297944732)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 6715299469142098378768) (lf 270363) (lf 270363)) (node (lf 680003) (lf 9150666037728258162766) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 6272631652368769122316) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 8707809066472044118084) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 8191210140627507527822) (lf 7084369458605781860368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 14966390792) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001391241) (lf 878287698908119056) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 8855301930079440338968) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465169) (lf 1004410480049553444) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7748515297854340235284) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 1134996726765027356) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308920467) (lf 7822203205952626606120) (lf 16308920467) (lf 16308920467)) (node (lf 991319) (lf 122607492825138) (lf 991319) (lf 991319)) (node (lf 16980484317) (lf 8117396146029278461990) (lf 16980484317) (lf 16980484317))) (node (node (lf 84122774184073) (lf 1116999922454822970) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 9150512897748741242926) (lf 16711622825) (lf 16711622825)) (node (lf 1990887) (lf 630578719991365640) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 950352) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 12953329817) (lf 702645107706527768) (lf 12953329817) (lf 12953329817)) (node (lf 129206509461643) (lf 122604674252808) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194605) (lf 828739302619283468) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624500363) (lf 981874338628845584) (lf 13624500363) (lf 13624500363)) (node (lf 1044928033423917192) (lf 8855419023669752184856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133605361377491) (lf 1004403883113906214) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 115459727441956) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1116999921246863400) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 9298023796645367906344) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439131) (lf 1004423676336767044) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 127554758180906) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 954876383787122766) (lf 10537361555) (lf 10537361555)) (node (lf 1581243) (lf 9150512902146787754038) (lf 1581243) (lf 1581243)) (node (lf 7315693605) (lf 93467615510536) (lf 7315693605) (lf 7315693605)) (node (lf 3424553) (lf 882803391284674610) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 10773348923201055662114) (lf 9297915701458217795608) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7315480589) (lf 1062972117002059788) (lf 7315480589) (lf 7315480589)) (node (lf 16175194343) (lf 909804095912099852) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1171471) (lf 1171471)) (node (lf 1053937981793255562) (lf 819740897712635932) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852499029) (lf 14966784056) (lf 7852499029) (lf 7852499029)) (node (lf 8121032761) (lf 8707745998485074772004) (lf 8121032761) (lf 8121032761))) (node (node (lf 117108525670547) (lf 138549404860460) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9298275998224501112872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 122609103142986) (lf 6241820701) (lf 6241820701)) (node (lf 1056833) (lf 127555295051826) (lf 1056833) (lf 1056833))) (node (node (lf 86322065875085) (lf 1117010366271782998) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 9298113881832055013440) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 7305712368694143107080) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 8707854095871248138296) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875314855) (lf 9150368770466037219352) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 1004413777510744084) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242064) (lf 738671708118220820) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892968591) (lf 107212853051420) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971431) (lf 8043735265026314502172) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112082825364) (lf 15839256684) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980598971) (lf 93469628776486) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 864791194952532022) (lf 10268893331) (lf 10268893331)) (node (lf 11511308765289750265880) (lf 1117009263874179116) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827031) (lf 122609640308818) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 188431) (lf 7895891089861657165840) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 738667310071709708) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 1044942873474957380) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 1044946171204337738) (lf 155655)) (node (lf 1319055) (lf 7600815242275805528080) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 9298276023513268551766) (lf 15369543813) (lf 15369543813)) (node (lf 15638241449) (lf 91268860657676) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740061028098951421958) (lf 3539327) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486285992611741450374) (lf 8855256894083166552088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 1062972117538930708) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 101165002326036) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035172900632860393480) (lf 864780749122306076) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1071961176664227982) (lf 783718697226567720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839052823) (lf 1004410480989077554) (lf 5839052823) (lf 5839052823)) (node (lf 16846119099) (lf 107763280150566) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 1117012562409111596) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 122610311397468) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 270365) (lf 7822347307946563190800) (lf 270365) (lf 270365)) (node (lf 15637979273) (lf 1004410478170505224) (lf 15637979273) (lf 15637979273)) (node (lf 16846250187) (lf 120955675049996) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 819744752043212816) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 8855364980474223640600) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 945860936114782244) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163082014898) (lf 747687703466000420) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1812111379) (lf 837761900606865448) (lf 1812111379) (lf 1812111379)) (node (lf 12416606357) (lf 7822239234749645635624) (lf 12416606357) (lf 12416606357)) (node (lf 991257) (lf 105015709139000) (lf 991257) (lf 991257)) (node (lf 1007727) (lf 8707745999584586399782) (lf 1007727) (lf 1007727))) (node (node (lf 6789122479188201341064) (lf 954870336271843392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9150449853405433495704) (lf 9150548926545760272430) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925283) (lf 6272559592575707807752) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 14764900444) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 7822122132363240767512) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 860280996711710732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 7305793435686459179020) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3020038157) (lf 1116999919636250640) (lf 3020038157) (lf 3020038157)) (node (lf 32438747504683) (lf 6420223628153316507676) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 1004423674323501094) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 7305712384087305895972) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 105564055535660) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7896161319033439420456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1004413780866187334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 8707691958588081111082) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 1117005970372755534) (lf 14698111123) (lf 14698111123)) (node (lf 16980074653) (lf 7896161328929044070458) (lf 16980074653) (lf 16980074653)) (node (lf 15638241477) (lf 8707628889501600137224) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 8117450199120411656248) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 15369314469) (lf 954846689523761176) (lf 15369314469) (lf 15369314469)) (node (lf 6241787917) (lf 1004393986301149204) (lf 6241787917) (lf 6241787917)) (node (lf 16040911055) (lf 1044912086343876620) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239495) (lf 963859940656201752) (lf 3154239495) (lf 3154239495)) (node (lf 59926403964941) (lf 963856087935975452) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 13557555274) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477880) (lf 7748542328248197529636) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10268876933) (lf 878307492130979886) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 1080963973643681836) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 111063493148746) (lf 139103053766869) (lf 139103053766869)) (node (lf 17248952513) (lf 111063023042616) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682637) (lf 1135026963804553306) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 9298276011418640646208) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 7453367386077380771848) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 891820486144081988) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1044956066809086032) (lf 1106053)) (node (lf 1269903) (lf 9150341744470226436112) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 860264503768612872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016041) (lf 8707610877302113878028) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731907719) (lf 102265520676922) (lf 9731907719) (lf 9731907719)) (node (lf 31338833174565) (lf 7822257240352062128152) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 12819136548) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 9932767252) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389081661512728584) (lf 954870333855924252) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 63225878470707) (lf 927833887449907240) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 1004413779524010034) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419804) (lf 115459861659686) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7896026202252887867526) (lf 1135007172595253302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 1135043453861691436) (lf 101717107875993) (lf 101717107875993)) (node (lf 106994141370981130044981282) (lf 5460866824533992112136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 127556905664586) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 7896161305839299887120) (lf 4362346513) (lf 4362346513)) (node (lf 127556637982856) (lf 945860934235734024) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 6789203536828359393292) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 878307490117713936) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 8855392002071987912728) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 1062954526426628132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681428) (lf 8560054952304818077732) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570256915) (lf 954870334661230632) (lf 5570256915) (lf 5570256915)) (node (lf 1515685) (lf 8855274917277769089064) (lf 1515685) (lf 1515685)) (node (lf 67626206978123) (lf 990896933730746424) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 97867943788586) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278472) (lf 981891934036115520) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11584834533905444192282) (lf 9150422830154240180278) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 7231952437086679138354) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 6715371531134182948888) (lf 1368227) (lf 1368227)) (node (lf 7315529803) (lf 1004403881369075724) (lf 7315529803) (lf 7315529803)) (node (lf 138554371817700) (lf 8117450174931155845132) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720901) (lf 878294296514854936) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 7822176177757792567324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933445) (lf 860285396771553322) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 8117396144929766834212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 116561319460908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 8855401018067335692328) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 990900782491205702) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 101167015591986) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 1080980469741125716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072733) (lf 9150666026733141884986) (lf 2072733) (lf 2072733)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 909828285167910968) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (node (lf 56628003282983) (lf 1116976278525018136) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315431437) (lf 1004400583371014164) (lf 7315431437) (lf 7315431437)) (node (lf 1974385) (lf 8560280119092047478796) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 1116982327987077144) (lf 9731956871) (lf 9731956871)) (node (lf 1351139264859242508) (lf 1134992876326191132) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510330785989) (lf 1826896) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 990882084149657636) (lf 2056315) (lf 2056315))) (node (node (lf 14295474325) (lf 963877534318641198) (lf 14295474325) (lf 14295474325)) (node (lf 31339772715033) (lf 1080969471201902636) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944788) (lf 14966227024) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195139) (lf 127555697705016) (lf 3195139) (lf 3195139))) (node (node (lf 14832345237) (lf 1135043458626453624) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 9298113889528636407886) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 8707773037675025088580) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1044956067614490716) (lf 1597573)) (node (lf 1826967) (lf 927820693310373904) (lf 1826967) (lf 1826967)) (node (lf 15503843527) (lf 1004393985495842824) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 8560054939110678544396) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907717) (lf 734170311808974864) (lf 9731907717) (lf 9731907717)) (node (lf 57728185999399) (lf 7822284261949826400280) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 860288694903832612) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 9933062164) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 1080971123422527516) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282388627) (lf 1080956277062205480) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1044940128856637490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 11141021734) (lf 16980599005) (lf 16980599005))) (node (node (lf 3825410069) (lf 954870335869190202) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 7822284274044454305838) (lf 12953526425) (lf 12953526425)) (node (lf 1876163) (lf 6789032397843495747592) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 14764703824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 9150548910053085855760) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 1044940126038065160) (lf 6107553867) (lf 6107553867)) (node (lf 7315742765) (lf 8707664920497642422284) (lf 7315742765) (lf 7315742765))) (node (node (lf 13624270987) (lf 954870333050617872) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160329) (lf 8855401009271242670104) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361361107) (lf 12819152934) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 108862657576996) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1080956280485314600) (lf 12013707411) (lf 12013707411)) (node (lf 101167016476820) (lf 7896071247040891846696) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765696388745191309338) (lf 122607895478328) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056439) (lf 111062083518506) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1116999922857476160) (lf 3959644179) (lf 3959644179)) (node (lf 12550758555) (lf 8855301946572114755638) (lf 12550758555) (lf 12550758555)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 7748461271151486107698) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741763391493) (lf 7895963151853741735960) (lf 24741763391493) (lf 24741763391493)) (node (lf 5033730061) (lf 122604942393356) (lf 5033730061) (lf 5033730061)) (node (lf 7584210991) (lf 891789697402585100) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 878297595049787416) (lf 85771571798154) (lf 85771571798154)) (node (lf 129204361715851) (lf 9150341751067296202780) (lf 129204361715851) (lf 129204361715851)) (node (lf 46734814781461) (lf 12819251250) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131113) (lf 882795692287361060) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268876947) (lf 131952334995500) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 9298140890235679752232) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1062972120894373958) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 11946033202) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 7896161332227578953792) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 127552476479496) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 990893079265935416) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059377319) (lf 7822203197156533583896) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285802479628) (lf 891817739512496148) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279995991999184976) (lf 90169885884436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706443) (lf 756694358065217564) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 7896071240443822080028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960574963908) (lf 14967079004) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980599027) (lf 8707908128071660404772) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 1116999921649516590) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 1117005965339246636) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135028616763703452) (lf 1062964973599031378) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293443) (lf 111063828348996) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 7084234350616960499728) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 8855401042256591503444) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004648) (lf 90169349013516) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408193) (lf 8707854102468317904964) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 9150404794865009737744) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 860285394489851912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 108861046964236) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268844169) (lf 756694357259911184) (lf 10268844169) (lf 10268844169)) (node (lf 57727112224777) (lf 9150449835259330035736) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 891817740586237988) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 8117450179329202356244) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 1135014318951071772) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213631667) (lf 8855220874082240544808) (lf 133603213631667) (lf 133603213631667)) (node (lf 712729) (lf 1004410481391730744) (lf 712729) (lf 712729)) (node (lf 1153060609606910172) (lf 8707691956389057855526) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 101715094462601) (lf 1135009371618508858) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 7896161322331974303790) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 8117197971152999383048) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 129756465823826) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 12953329809) (lf 6420169582758764707864) (lf 12953329809) (lf 12953329809)) (node (lf 129207314768011) (lf 860268902083624972) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315693613) (lf 8117396131735627300876) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 981891930814890000) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 9150566928849641881624) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 133605361344659) (lf 1004410480183771174) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 120957285662756) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1134999476013858856) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 7822347321140702724136) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 1044942878508122180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 129753781469226) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 10537361547) (lf 10537361547)) (node (lf 12953542813) (lf 7896161326730020814902) (lf 12953542813) (lf 12953542813)) (node (lf 7852564549) (lf 7231889363602151653384) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 891810590539431986) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 783709901133545496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241787973) (lf 105012756643852) (lf 6241787973) (lf 6241787973)) (node (lf 16175194319) (lf 7748542315054057996300) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 878307490654584856) (lf 3154255887) (lf 3154255887)) (node (lf 1053944578863022218) (lf 837755296490553372) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820693) (lf 13154902084) (lf 6241820693) (lf 6241820693)) (node (lf 136905775456441) (lf 882795694703280164) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408787) (lf 138551552344108) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 954858784151683116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024093) (lf 1004418179181199434) (lf 1024093) (lf 1024093)) (node (lf 17249050873) (lf 129754318340146) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361549) (lf 1117010368419266646) (lf 10537361549) (lf 10537361549)) (node (lf 1564855) (lf 9150548936441364922432) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 7748434226463977652232) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 8707908139066776682552) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 6863008534118911098904) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920481182758551622) (lf 122605479264276) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577380161132323209296) (lf 91269397528596) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7600842263877932630150) (lf 783715955829489692) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 8855392004271011168284) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574849172) (lf 15839518828) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846315739) (lf 6567806593440074252326) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 878307492667850806) (lf 10268893319) (lf 10268893319)) (node (lf 11511308769138242289688) (lf 1135023662652096556) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827023) (lf 1044956072647655516) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 516111) (lf 9150269686876188377104) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 8117306059743079727116) (lf 15638257833) (lf 15638257833)) (node (lf 3522881) (lf 1062957271984472132) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p34817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10228aac6430c8a16b28a9c1cb20c145460328071085d0bfe3a382ff0439453e03885eb083d453607c80f5005510061f78400a2970f7c362818106c13a7626884e509c23a72740c4e509c23a028a4c3e101e2418a8a3c183226145161268047224a450e2c880daa28309342f090cf001e0a2289fc225227b06cc0ec47a5844e210c0ec88010f492c8e11d81a69503197432d85ac949f0f7c0c0835c925724ac5408a5106da293a540c37906e62c8a495c37b06e20ddc54048cfa27a233c1bc892aa27b0dec1bb88dea2771784308513980ca011405251378b5a184485b9098a1eb173c87a51358e5e1cdc38f512d87de00fc0a790f708012cae595912ca2670ff41fb84fca26315f4365841b0a293e867c08e9709ae3e8249ec93d136e0dd44784bb987f618ac2d64b2b97720dd41b58b2a97732cec1b78bb8a25f0154204512d9512296c1b48a9ea257005c00f80a4a253448c892512780360292892c065051113062bd857d0981448e2f485e50e8d0c461258310898b0ff409c84c4a1331d8484c512187fa131288fc5cd01b544762ea805d0bee021488dc8550f0b20dc3c251199f123e4c23d8f9ca22f093c2f08284a22b037c17c51138c5602f416f430787c20c1a888c5b50bed4436181910b8cd219942d64e718a0614a26f8c199032a37c2727d10b221a393c22a8e70a21b442c88684531ca5443e2da8400854b093415283610515443622c910b9cc639842358e48a213372c0828e1aa20f3a1c0ca8dcaa20b1cdc39686eaa207060c2894ff788b6115c7fb5101840608340d44809906e202287fc203041a06ba87ec12b007a136483890fba0d6053a3ccc8370f3143e61bd86b0a1ef202c3cdc7f30f3543d602a80da9cd317ac73450f38b8a178485b50f18cae0f6406f82f68aa71d3437886390aa61c4c33e90ef90f221ec42e50ed81e204721f4c74f07a608cc1f450eb8cae18ec33e50e98ea20f9a873c759094e160a167c5bd0c2e09240549079059e43963df87aea1c71a642728129029e0c44870c1210f25437e85b875f0e8d43761fc857f0afa107a86dc6df0dc21d1a86cc19509ca053a86bc0ab059d1f4e34c84e502521acc82d8312824321cc3e9411b8242081c08d50d5832a3a227ffd0d50b8216f47ff50d59dba16e476f41b19d6a0a4478341ad835a08140d850d3828613221a3c3d7068d43463c08804a19f172406d501b87a6406a866c3f900d603f420f4f458492092c7a250cb869a39a2864c5190a3e2aca863c5c9218b013406d50c38166110a856c57d0ca200ac0de821ca1430f4c3ac90a1215a1fd43e3c8810f8d43060ca90bf9cee0a4473f41d78b06075c85ec83b0f3f21ec3cf50bb847a42e60c181aea16f1be437b85aca06f08fc078811e9fe33aec78682911ba509a6311866c81b7093413440d781ae004406d4287849e0a1a7f4c0b3088939a612790369cbb3e6c22a8f8a87d70f6c3b2838d07d5392e72e8ff11c963fa272ece5d08ae11547344e5da01211bc72e50b58c4e111422080230dfe16b2859c3db07d542c60fd810ca15f06d429b4e4b88ba115472550ad8cae09b417c448f8afe03f424750ab8166111a854c6ff096e150a853c5c50c3e192a852c2332036428e2c187fd107f210441f50a187ae0da480d509f809604d4015509d830208f41c581aea1370f7438290998cb61d1a84bc0f1047e045a0a8c4ed02520542130c5b704c142562ec805f0825424e11d81aea123097c847c083211b1ec43c0c8750f01422e330868ca11309143d782608ddb12a427b46e98dda1cbc37450878ec21c7a842c24504c1420e38e864ca1031c3427586b2a0f3091401c9078a0ff08d40d5507d81a207740f1821ca0f7079408a80d08eeb1dd443586b2a0f30ba413150778d9e06341b0419d8342067410e50758d0a1a0c3a3507389b204ac0a850718b82098a837c6cf031a144a836c15120d71ecc3cbc8590f2d41a632f868ca0cf081c10283070e7a0d8a832c6210b5a009416f50638cc20c1a830c6fb0a85417e05880d0a0bb0fec82e46918bc20ab41a8806d05111a2e34587310d21417631580bd088941560cc86db13fd0016002800320a904d609a81330439416e3e9887310cd123e335848ea0b30f8418250578afe19ac24950558d320c42409c57f091d1eee3dd880d906e204a3b6c76d1019414e4068873109d206643088188f7f21cc3df505188b23dea827c1830439209e3ba8826a09b175420848518bee1dc63b88850901f1dc4407504b8dae38b2180c3e1060139467288df90b8e38023dcc8730f7139462e485cf1ca141260889047907a1e36430878c8ca3061c0c5802a8c9b19442c9864ca08b06240c2802aa08715ec07980ef005612e42a185410c4e1112820c17f02fa00aa81fc6fb0386150a81ec0df021d40ee32080c708ed40e634685c50d1d40de038828883ff07fc0fd86f307661c4c81ac7e7110221da3bec3d307d11dee32b84a10eb2037c1188583107220f43be877b105e1e3442f8537021a117433e50338186041a818ce1105d23cfa817cdf71d860b9c755502d849e0bec16c502b85d238b2814c5250a46146455c4a2f946614745175027a04e3f1c22b8fd0a04f116c2368fc2a04b08d40c081ae84bf091412f50239ebe19cc7ae502180d201b410e501f809e102280ec4cf09b63a8280dc23307cd) (ReplayFast.packedGroup 6 0x45a90cc4a72145485e0c08360a3a719548e9521581be4842909c04b01a548463be91e10219483e077811ea1fb183487e520d81e6047a905c1bb0dea0eca904c291020d481e1038213035148160c08362a407027c8b1520180ca0a1a8ffc1eb035147f61728efca3f703cc248868f084a047a8fcc74f0abe19048fbd1a10b0542c685881daa3eb178414351f3838615128f8c1fb0caa120a8f7c20f0231476611391d8a3db08c407086550cfa218c3c7881f021e121403a840b085546d637990650cae0b1c42d87c70fce46d417b41ff8de61c4c0ff88770f8e0bda8f5c1cd0e0e15128f4c41509191a0620a84910e7a145233dc6810e4619ea8f3c2270b05479611291e38eb61df28f0c78f0ff9477e0789058a3bb1df417787c50ff5476e3ae877ca3b3439c85e81daa3af03c48d550a38eba428c3be51d5830206aa8e9c0e10905474642f867ea39f06cc0ed51cd8eba46ca8e5cf7b08c6389a8e4c043238f02cc06c51c588c238728e1c1db217a160a8e0c6fb0a8946fe390877ca37b1ffc432479d8f3e1e728ddc4e11ec546e61ba83e4a36f376c3868dd8a36b07ec1d951b386ea406a8d8c583235f20fc43151ad90361e228d5c66120b13e86335905885f3196417c4e9d9d3a3e828d4cdcd09c2376a8d3c10f2313462433f47a18f1a1e828d2c8590ee514d63788534a1df43bc38951a3842606ba8d0c71310d620ea8cfc2991d81467640487aaa3371de441c5199847242ca824c2310946031c8248582a32f0184031821ca32b1ddc3d551938bbe46462e28610a31f08f4859518d8402212a8c5c10d0cfa46263c88864a30f197c2485185803202928c1c5bf22c145b642c858ea2b3171489d51298cbe1a1a88ac4150a29443e244841ea21b038408750fd8cbe1a3a879ceb50b7e3b12875cd951bb20b9c6de50e9807e4582871c85f0cf9436633083028fe31fc442150d78fce0ec285acdd90b763732844c5bf2111410e076904285ff0f8417f507d809641f2152c2a5050d1dee2a6877a860b093c18250a5849e45b284cc3e12219420612791288fa7092c3e9507b8496438a0ebc22703ad41c61279158a0cf00c486c50658e9a43aa826c25120c940ce2dc90809fef0f4c8524b2b844640ca49ec45d1fed233e01a910e910f1be484c4885919e24f2441c3d9222922064958b2a90ff093c879487b87a643a243cc24521f90b3e17482ce90eb186486b48738ece1a32430c20920cd21061f8904c906f00f48384261848a098241ac04320f520061fd90b482a300fc0a8425b848a096a17bc3d905ed0b4612482d0881b0fc4206441387e2104a1a4c3d7069109d6123827485f30f6417c42f587b20bd21a5c3d706950976122825c84c70914131431384960c4a1f3c3d307cd0f961e983e4895b0fd4256440f87e2103a208c3f108211e9e40087a68fff20043ff47f190021fc23e8c8010fa11e4640087908403210410047a390821e8a40fc841103d1fce42088348f1f21043c7400d8fe600323dbc7f30f6d1e1e3f987868faf1fcc3eb4777906e1dda414c8371051217e430885e903b218440e47cd90c21f323e2c8610f8921ae43d8878906321ec418481790f6205a3f4c87b0fd11f0e43d87c290932204424477991021de2417c881105d206e440881a8fcf22043f347d991021f6242cc85910d51f8e42c87e2905b21d441647e190ea1f82422c87310891dae439876a904721cc411472b91061caa426c8870e55212e442872a909321fc395458f9092163a423c8470b1d2116422858e8f5b21342c747ab9096163a100c7ab04011e9e3d682008ef31e9c100400d8ef200323bbc77700191dce3b9800c8edf1dbc006476b8ed600328c0c05309ea10221d7c3d5075d0ec61ea83b087670f541d944af87ea12ba80ec4e32039455e1fb9156a2a715ec8a95145854e45128a0c2a9228141862bd9060a24b093c892501f87ee407a897c3f7225d440e2be9102977309445dc50cb8bd6432a873c23121cd45fe3ae901aa2fb08fc87650c387f6430a869c6a521a542ae1fd90aaa0f316f483c4fe987f63fa284ac3f1212942a62bd90a8a0c70f84831503f8ad640fa181c3e106050c261f08308892715fc24942d984a20b6216ec25105b90b6e12882daa2f70fec80f453f8af614fa204c3f7081111261fd844888870fec221444187f61102246c57f0919122e2bf848a892315fc248435f87be0d7a1b1c3df06c50d961ef836487770f741dd4289849e0a22142c24f05090a2e127828a85bf094416f502d816a40b2264c3fd0991130e1fe84c28507093c14145178afa145a28ac57d0a29144e2be851286bb0f7c1ae436187be0d82190c25306410b8612882e0883f0fe420f444587f61112223c3fb088d131e1fe84c68a1f15f428745118afa14422a3c57b0a8d150e2bd85428a8315ec2a045458af615128a7c3f9229d452e1c9914aa2f3173486244c187fa1302889c251222541be2be906ea0ef0f7c83b4691849e1a428bbc6610d1d45d608f917380d20a1a8b8c8670d6145be1638eaa860b0a0c14485e5060945b673482890bc210ba8b5c30101f203c405247a98f5208028b4c03f080121c687b84008f7b21c43de47db90e21f6a8b3d05b062145963308688a2c708ec08f51618d62457e200880910d94576094912ca2b71e64436515980d2453414351578b96)) (q (ReplayFast.packedGroup 6 0x34c669886d71a6934be9b482150e761cd41088741230213cc2a18513229e4db42c08d711a9e3584281847b09422fc46978bf31aff18243714d2f9b0a0f7c1f086d71a5e35fc15691169a5f361436d8d2ea6db0f7c1f0844108864dae2cd801905154da63a2821907be0f84248841708320a2a855c61f21554d9e00c80d2a6cb066404253638b8e46029b0d22f04c54d7e29c90aaa6bb1ed43cc9358a6b71c740f883d0a6b3065c0a753578dae1394358535589da10029a4c19326914d4e29084aca6a30f741ef934f82861a94190534d8c3e191a9a5c5c7203d2ede5f18373176d4d261ee83e107b62a3453982c714c54d1e1ee83e126694d160c9911ca6872dc41b58b68a6830f741f09240a67f1a64094933f06221f54090879910ce053c1bc86b0a67f0db41b5933aa67b456c0a750f98d3204a499e83110faa04843cc886721f2053a99ec36f06e24cee0a7915b0d614ce631582e0a66f028c219533581620b62999c05d08254cc601e814f20d64212997c7350e821baa996c5d522214cae34d813109594ca639a87410dcd4c9e13193258d624c8e42c87b2a6430124204531f8d321ac298ec7350e821b8a98dc16b03554c661ef83e1262f019414153158cae19f2989c3d50de62122988c75b242308bc90846a384a2093c181469f8d461a7a987c6f30e25096e01e825aa61b081c40952878bde4a1c217530b8c42191a92cc0eb24b14c260c181a8a60f1cbc39e86888fe720fc3f9858303ea14da982c03305361704981c0852603423484252ff839a1c1c2a152fd8ebe1b9a04ac0ed01de00aa045c095011600aa97dcb2b23c347841f352f983661bcc1d852f78e9e153c2c150058a9a10dc24a9004a4d308c424e9268a5db08fc1d092eca5b30b1c9215037847e0f6c078917d206e4164180873121660f241ca92d88fd71f6c3f552f5877a0b7a979c29b1d814bc62e18400a5df0e64976c76521654a160d99284a5d33b0c14e8fa8a5cb372c7b7829f1d6540de1e4823f01e245f405892e905fa0944972838101f242cc39783bd05be16949758043206d301e293851f180d4bae822802b062e0d82974c3bd24614b9e3288514a5cb4b948be80b101e20ef491882df0b360a2400780d8a5cb028481b509f8162094484f52e381620362958c22725614b8671482e91d813f8670d82e91d653f7e7f08fdf0db640627f0c6d70dba3f82815c0cb1c552e268158b890aa22bba815c54f0ac62ba228bc18d0a2d403637891f69fdb3b148158fac8283393c49e8fed08de403209ec141027a0872582c55f0ac2153458252df8962143a96ec32b03552c0e2af85610ab22c0a5e5c6f30de22f2a96dc3950e6242ca96cc381060a4b5e007801901b128b62518495145907061ee81c1043949be07d865f24dd4b5639687010e0a40e42d652d397da127451951db82ca06a25fac2330fea476a51cd2d3147212745fa52d3894e126c51652d18cd603f424852cf85c6323a966c42308420af2945c17b2515482e163920aa597108c21082c2a5930b1c37a81bb23b60ecc963c7e90fed4b1605892c0a58703cc050811ea583188416e52bf8cae0b1c17687c10f8a1f1c3fd82f703ee478a95ec23323b54aee16382ed0f821f143e387fb05ee1c8c3be52b98c1a1a2a95bc49517e94ad625184a114714ace0618df6a56306cc37a855107664a1694281daa55f159431c874d044e128492290e3a1c647da933c2230e9a031493350b184461e3c3d190b0a55b0384111849d25574914954d0470219462e3ac8231231503e607c827f060d05660ac816900554a9e2588512a54b016c13a528d8cd64a32951c30104260d92950c62905bd07e60fc83b2a53f1bc4389529da50a076294dc81d10794a660bc8200a52f063428a41ff858e07fa8fbc74f23ed4a568a68306a5270ff41fd8540a523084c82c528f8a3e300a946c0fd060d4a2e35e8346a513123c8898fa08f4f1e9c410528780ea043a93fc38921661cbc398927ea50b1e8c3f751a18c76129c3a790e72342438e41e872721c5417e025905ea507060c88a52818ee2211a93fc277060e084c1b1527d896241ba7d0c0fd1f4149ee3938712a4f31dc44025277809e455a93ad197014949ce107811ea4e3106424650a38466428a72ece5d1ef146b68d68482a4df1064248526d906220ea935c77d03b61e8c3fe526981c20432917d22f0801462e32a80e12315499e31c924aa15b033c85641bd837a06fc015526584d60b02931c1830a2949863a89238a4bf389c70e84531c4149763638746a4b710dc92cc65909051a7e34f8746a4af196417b52558bee494e3b887b0a4a34944236845b1eed49467bd84571f19493e11a81aea49b12c42a187370a25492e06f8657231549263a8877ca35b46b4086521d84464874922524781be0432922c5630e9e160a921c1b30de60eca920c62105b5413e2be904ea47f1d4491d523d8ece1a3a91dc77d0e2621ac3fb5239845e031c908523782c205540155235858e0eca8d0c7592342439a919c60d225148b6061922ca4630c04183866505bd48be3db880aa45b037c163810d21e248ae3e38788a453084c0d352278dea10dc29b52258142046a911c0eb090948863838546a3b3089c25380c321ce476441e81fb0f1a043290fc5470a8a12c42bc521d8366158c113883b0f3e03140ed521b8476) (q (ReplayFast.packedGroup 6 0x19c62068c8f00820b8484287b10ee20f7c1f08d190ce2019414585910b3630ec2fa46719a5630a436b86a885c301041f7824507ba0f7c1f0828d053e0a0c14293190ce2346400780190b22166c60f82e10d32306460787af0eda211430c8840981f0f741f082e11832098c171864f181e0f3c06c4c5f8152337a61dc66f0c95215e337864c8a3732dc0548c8f1876146c42b87b7210a01046a04c3b851a0a7c98c8c3a8a37146c0548d408a3732dc6958d590baa17d465b80a9081a323c2ea8041210a1ed440484010f0a1ebc3b6851b0cde0f7c1f08c3b00ca0a2c62dc5910b36192a28dc05d0c66146c2094c3f86d22f0261cc61f1fd130de1cf86ea985b13b48ae46a9808230b4842463380ba021221cc03d03260a6c981440d99be10343548c5b19f218cc6578041087230e498c82ab051a34cc84286d9185b1ec43b8932c887301042ea869904960fbc02e829f192630fc3b688450802104427384d508f210e46c08d771aca14e49b6463399f2323c34c83dd07be0f84319828d053e0a0c1429319185a00642cd861705c23062354c40d0d5232b468b804126a219c46ba828d186d1aa61f78d2b0d52327c6848d55048a01049a886711a960a3434b84d5210a1ebc3da87b31012216446786b31a3218d442246a999ae4d44338828d0d5232bc6bb8041186f1354617d22f21091aa6338828d26a217541f783dd07be0f843198ca70d2e1354354828b0b3616741908021026e0b846318c8d007e092430b919d08011aa61f783dd07be0f8402c8019003601941908c130b46233c1708803191a09249bc467187ba0f7c1f08283050a006c9b94633808209142ea83ef210a42243da87b110121dc4200932d0bea1aa43198844881b34ac1ee83df07c230bc6c48cd7081a006c03283210b3a0a146a08d59187632cc6c5828d006a19c4842440d99ae103466f44ab80ba064c042440d87ba0f7c1f0828b0b3a0c8409b8283051a4d446958c37081a327c6a584ab18ed30de6578d77190a12ae020826109ae48ba206c3dd07be0f84145859d064200842e9859b05060a3464783ef048a010413087af0f6a1ec4338876d10121dc422a84010bea339c3198445199e211423c84ab081930be6178cf89867003c06a4c2f986e323c66f8d2b008230bc61c8d5526320aac1468d3304c21ec43b886dd265930be22a8ce718be30bc30b8ccc985f11546738c2d0d261a6c1ef83e1199e0a341418285263200642cd8c2f088e14e42358c32999f317c02083df07c2346c60c8c2f05ca097c3da8809080211ac23784cb1866333c6074d1b87be0f84032828b0b3633c4235846f19ea4d7c6244c2d88aa01041f78d190496211c3d6880f0f6e21041468260908334ac1ef83e105060a1498c80590032166c6148c2d088a11e44204d199a560f7c1f085d30baa0a2c0328c28986f30dc14f8cb2986f34ac61b4cd5882614840424ccf8a7202cc26384470036166c1454671806a118423784550ce130fe0198c3e8ce3175402e87af0f6a1ec43b687850ee2210404280830bea08a407086712359324e01987af04c1317e1ee83e1188f18ac05e82e0986f0f741f08d411ab232cc6c58041186e3354237845518be359c0599338987f4dd44054c378baa0174172825f0f5e1ed43d8876d0f0a1dc420980850a4217da054ccb71a560f741ef83e1015216442d785930b2a173c2e385cb050a0a2c14680590032006c03282e1064230dc2018c3f1ab2362468d8cb31b1633541f885d5049600cc30b82e504be1ebc3b6884508261a6c28091211af530fe1ee83df06420f841708c471a12324c68b8ccf1a320fc42ea82450066185c172825f0f5e1db442284130d2e30fa623c3dd07be0c8410a874104961a6428a9121188e354c99184d11a95354e36b83dd07c20b842ea93770bee32349bc884e988f1a646a98cad1aea00cc28184d10262421462384aca6f317541f8876d108a210430c861708f211146b24c37987630e46148c371826306460f861707e2175436b82450d324a042fb53778baa17dc42b87b71a894c8e6a98c9f1a12356401986990dae1ac499182609ae316dc14e8d70a6eb1edc13053738b3a0c829b8c129189a456c8334c4d8b6631329b7c41326d312b492ac827102136162db8d71a4aa09826b0c54d157d1dee0dd86f50ef5351601982609a6b05ac0d44d2f8b824212688c01901a934363ae854d1fed334651b851f13fd02a665b80a919d9328e846825e98f716cc36b911c98e303ac1004c5b9a56338a62ac9f506da27da628c1950109313634c9356988f20a43da4c438efe021261fc50122423442054cd2b07ba1d1410c83df07c21244638912f0812003c0088013005a014c024804f05060a2c146859b0b3a17fc1708445064230fc2288c7b1a8a33446168ca31a1a0fc412482e3015201740948d2f04b530fe62d8c3f18a2313462a8c0f1886311c1f8824b0252017405582611a5f1ddc3da4c719a560f741ef83e126d234bc6388d35222e0aa42f082ad0516006400d84450b460c8419b4c7198e233d42268ce69a570f7c1f08d258bd601c41454c719a5e4da410a821904120f7c3a083e109de144c8a78d35222e109c156860f0352047c5168d010db634ac6118d251a4231c4281819508f62a9269ac73526d21d043718431263202841558a2d1a6334c436e86db1b11) (ReplayFast.packedGroup 6 0x17ca344c0c119f6334c39f87330dc61d0c344821b041615fc08e8a3919dd334e1998d149963321c6648335196133260178cfb1b0644bc6648cd326fa35e2664c57d0afe175c2ea8cc899a7334c2db82450af615fc8b886130881334e2248cd30f5e4e3a8b8c3f5108a1a5c6c6512f98da00bc2bd857f0882164c238846f19ee46046704d8789ea4dda669c2e905c6334a6c1d32d005d33fe589851f149900be0178c6d1aae360c674845d19fd360e6c1857b2671360e67d84cb270200e46708d031a8e33cc2db86d70d2e45826b9c5cf225d358e23d93869aaf31b419a8c90900b4e344024cc99aae453c6644d518c420b7a6a3c4f126a934f62eb85d51a73322c8a78ca0805f00bc641845b18f9331e2be857f0bae1754633914f18f100be017845b198d345636b86dd1a6d332e399873f0dc5331e2338d5c997f15f42bf85d70baa330c8a78d468f4f1e9c2414c358afa15fc2eb85d5197e453c69c4531908a45c2297c5310a5e463242ad14f085d1bb62be857f1996453c6ad402f99f615f42bd8d631b0e16cc6c184cb005e215469e86ed1ae60ff48698d150d321b5c8b046ed9ac6360c67d8d87005e1bb442accfb1b0e16cc399873f26fe35cc37186d7272215f42bf93950a0635448a78423198e30d402d82990bee21543c2851f01094e562be857b0afe4dbe601843717e500be26593910002000c01d802f1a7a30d49bf84231ae6354434b850326dd360e6b18d832726115c69e539380a6455a6c1c45d1b054e462be857f0bae1754663914f1aa14e3e2db803904c54e363b885f2a71715ec2bf90c2a713149c2be851f17f14e1e02f85d9082143762938bf28ee7209c3b944c18986130400d859d21b94dce0e89372a70b15ec0f885708eeb1dd440348cf8b22233a9c1c5bf22594e062e59180a6ff13cc9aa537d8afa15ec2bf8443088200849bdc5a309914de627a8570889315ec2bf80bd0c5611229b9c7090ae927e6082847b13f14d762bd9373086e4d729b9c57f26e54dde2bd857f08861104008859308112a9e2508aa6a6eb1c8c2c153738a3a2aa29b6c57d0af64d4a9aec51d157d456e0a7915b0d654d6e1b08363063209f42d6525781d6495a51ac57d0afe4d745f8935b093a28d29afd35f0b054dae0f680d6945315f42bf84a3092a28a29adc21b04164d6a8e8d1d107cd4d863ac84a721ce4d7e8d7867ea6bb086c2be820b0afe126c2538a2926b7027c08c51d1a3a21fea62cc4cb099e4d5462c5359827213229aac57d0af604e4261535387fa434a99cc71d03de15ca629c33906213116629914f18894cb62bd857f2647187c220525f8b7e219c436812110120014200523b8ea21bc491d5251a4a2497a940c23d074642ca929c24f049a0aea917c7630dd547be1c78362a1c304a434c814f21c20c4a2fad2790be946b636e82970bed467610191ee99a3149c6684d1b8b664d5a414c7991052346a6e3c2e31b8d450e41487d4a1a31bec29f50898c42193a83cc6210c95362e38e864e9b13187c2224d818d5a18e42f94d7b85ba166c1434d778c56111a6bac5b1195e494c12f4d678ade15e46b2c1c30a8d351614f8d449ab301742084c8d8baa32326a7c34d051135062ea85f699ab43ec83c4879832a21e228bc6cf0a2d329e20f806708652eb601080d897271ed44048b9180824bc2166c5c319a909c66248c8f19be09c416684ff07ba0f6c9ad42cd899633f49a385c3008248bc653826284e309c466f42cb8b821a64842831102421eba138cc8f18be31246a7827084e7089493542719a82335c6358d010252170c02083ef0152091c1ee83e10d3248bc41b9085172209c4139826d17260b2c166919497230f741ef83e1175a2e441638b649aab170c02093609aa731c44254d4f89c631aa6a5c61f0c9d35069a38ccc9a7f0c4c699c7d70f5934c68af86b29a43162c1884c5f98be0ca46474d1ba6a6053a62fcc5f0b8617046a04d1989a64d6266ac04119aa421268bc02100260352684c0130042034a66accd50151317e1958c6b015234241478cdf008242143da880926aa138c62f80a900820a3c9ae90849a130c8c66d4ce380b6064c03f4cd5851e336a667c4e1099e35ea65bc6d90d6132ce9178260991b01746464caf8baa32b633985f4994f0b946664c9f8106326e88d85f499271b742fb4c8d88f61042642c5d50be9146e095814e85c3066498240a9996e0f7c1f080a905c2445c15482af0a36337c6428041006a304a642c3df07c2445c1548c8f0b860f7c1f085e10516016488b828d055e42143da878526ca306a63bc1eb01b1317e0958c5e98c706643194c5fa6a235ea617c035080243440414c29808230ba28dc3df07c2445c1568cda85c302a465b851b05c11eae40687aa8a37146c695842e983f1a649404c1986e60de45b14c0f87be0f84141800f07be0f848a18284919f166c3274841801e036a354c3dd07be0f84338c2db26d60b6228dc2a726310b8605482e10a3616dc2da8c9a8a3734fc2e18cac85c30b8467c440d8b36191a170ccb70152323c206851b18be0fbc02082e1210a1ebc3da87b10eda1e1440487710ce2233c26584ed09ce1aa44209111181e017466a4c0f996e34ac1988c76908334ac2ea8ce28d5334ac1ef83e10d52174c2ea828b1a4231dc6a7800f00b2006c982819103de05ca354cd312221)))) (q (q (ReplayFast.packedGroup 6 0x149c58c50cda29e43341804c059582147c6025423876a0cda594cb3906da2ca2a10ca0d0936281aa0fc495168150761bd8a9ca83701b4144541994b22ce41b58b28a82f4d5c0589415878603629fac0af27e9504e05980d4a82329645ac8521169d4f3e52c852516913b7602193ee9c074f3c76e84631c05503e25a802aa81b500c560852517f92f4e24a8bd2a8172a7c2928bdaa81307341dd540780e20a1a9f9c06d27e5501602780d885ff1ce43a187310e7a1a4417f53e981ea4fa2515c4951455500e2938523155d50062e485cf08654ffe398873d0dd54ff60c09092a6cf003c9b353fb8a3a29a29fcca6f0a3e2e0a9fbc1eb01ad4fd60ef80d0a7e70d4414453f188ba120a9f7c0af03be03629f6c36d14c14fae1b9837b16114fa60588300a7cf07c427f4239a16608e406b41178426045a9f2d11b01054f8e11f90b2a7c307c406b53df827a13229eec7310e7a1b8a8f7c27723dd4f6e24e8b74a7b318e458d4b6b89362daa9ebc0f106014f562938b8a8cef20f442f8676a7a703c49e8c237023d4f3e23084691bf14f3605880d4a797010c06a53c9962e19045ad53c78d32460a9e2c12106254f0e335914ea78308dc08b53bf82524442821c20f208514c61fa853099ab00e466a52fb845e4bea96ac73925a932de2d98cb69aeb00e46ba4cb38b6a32ca671c29519c532b62d88caca01b153c80653bda5c23ea28c5c49f2315499e2529266a42b08bc90a5081a63242029ddc4e127514e5e2ed9396a55308c495451718aa245c29dcc03d210932be2d88cae98e30f64638525b81d6496a913c1bb244d4ede1179246a43308c490c51b9845246e29dac76721654e560c49394a3df06048f75249844a4922922c227248920de1228836a71b011c9c653b381e6461a81fc57b207d4ec61ca83d0a75f080c107811ca75b17542eb8f28a757013c8e353a98b7e10029d3c539088d4e9691882d8a52f1b3c94b53a38bb617743a3539d8ad24e729d0c0b1015a41629cfc583253612129cec4b12737070c2a151db846a476a9ccc73d0e721a9c54053978c3617142d6406b80d608729cac27b06c54bce15092f28903038424e8480a72308dc077821ca71f0e1c1ce82849b0704a46c1538d856a433a9c4c0a90522306a474c57f01e60872473c8e711d216b24eec51f13b94dfe33185aca553037c25392a921cd49ae113875d24d53fde3ae8ff6a6f318ec3a6867ca6bb038424f865509094d5e05882dea6ab1cc439c871ea68b1d7c37152818eca4a0299cc54d21cd4c0e32a936098c331042728c60a2e306d48b051678462127497b5161844e076a897c5b30db243e49a251118d320c42874c82309594396281932aa1a749e4888506d871606aa6c3c51d168d360e01e906d210935d61748d749a9f2cfc24d8b489a9b2fac24e8a309a7f04a434c9167189921d6122883721ca21d269ec4e309ca350a69cc2a721e912ae01884aa898315f42bd84c09a3315f42bf8d38998f16dc2718cb2998b33942bf857d229e32e2629c1eb242531161e780d6986b04ac68c4abf89b21ac2296d059051500be2ea85d70a5a1bb40178c351a7e353451c8cc6805f314c2ea85d70dda1b5c39f85ef0e661b8c296802f188a28e46368cc7157e0e6c0b581a316960a7c60b4abf956213d455f4c4598a617542eb86ed0dae1cfc2f787330dc614b401785d3028e31146628abf09de2ac255fc57b157e15349c84cc5842e082c0d4839b070a108c8928cc0988b314c2ea85d70dda1b5c29685850b161ac44368799005e331409590671a46053c60b8cc7006e173c15890c51889314e39f85ef0e661b8c296802f0baa175c2e993891a7a360c0a3819518a613f460b842319820aac0328d4e9b0700bc1988c6c9a9b1b5c2c2858b1a9934f62ea85d70dda1b5c29685850b1615f42bd83fd21a6314c51c8c6d198e4dfc6a68c3498a717542eb86ed0dae14b42c2858b0d62219c090802f0ba6065460b8d3f186a108c6608d0b1a7a04a46294d3f8dae16142c590e89a4700f40a74cbf83da15c2296c5d50bae1bb42ea85d709a213742728cc52722351c636402f8baa175c6c18cc5005e1344376402f8bae17546c18cc5197a17bc69f8a39198e0a74636802f188a16142c5857b196630d49c58cbf0dda348c433886f10461edc8428003095e14b49c881ed26f132ce0208cb29b0734fc51c8cc718da175c2ea8cbd0dba16142c5937f26aa1bb461a84cb1a9b01048b04d3f8bae175465e86dd0e7e17bc39986eb042e15f4105857b0afe051c0cb81ab11e234fc0958129198a434c685914f197534fe10b820b028e06ac2ea85d7197a065c39f85ef0e661bac36e857d157214642bd85850b1615fc9ae8cbf218631143768037267a4d5a662c57d0afe33148a78d4c9a4716142c58cb6982f15f42bf8c2b229e305a65ec57d0afe348c8a78cbc988b15f42bf8c449a7b0aac8924cd385260a7c60b4cc98b4616543274cc78afa15fc69e4cb181620b72655c05b2605320e640935318dd31a64278c0b8eda425251cc33518d91a260b780d68c631534605453182621a6c69f402f805e4cb43188cb1005e33ec2988471190514c664486d7089231a430b8249198e16c451c84cb0d1213bc64083f50d2e14c251cd3770d1311bc63a46319962332401786890c6211c465546319b0e11bc64e45f38c62) (ReplayFast.packedGroup 6 0x2f3c9648ba8a817502c293955a94830de45205569802a008c06c5531858e495aa16c7450e8650b2a36d46d2a61559e39c873d0d4d54ce2e2864aa9d31d6c1f3546daa660de4a7453ada75a186c330864b0b961714a3655659f163de42298f96aabf1d6c33e555d8e3a0cc427f53ad879e557c32286830c361cf4050955d29a2046c13294af01b2292400c950f22db0cbc160461989de10ca1f9cf9d07e613747cb43f39e723e747cc8f8b049218642d986b3275a0fcc8b65563a35e19eaaafc3cf2abd55864da852711b9557e30d864b04ce1714050955d857a0b0c08d838325ae543aaadc523152d55663d181d48cf31d6c33c4bf997f2147c55854e18eb619e49add1bd23c52aae2938523155529261c194bf26b5290e0d3951b29c128fe5248a43147a482c51f5557aa360362aaac3f907ee10baaa9c3f907ee10aa57acaf506d6292aa1ad435064155465e681da8fe349143f89242aa9f4a9c2ba4baf95260dac5d75091838e4242aa6c5832a97128495b5531aa6223c2aa4c4b70af1551e22b8fcea873178ca1c51c3814610c2727c55f0b0524f611891c28283393c0a0893d08e211b47f751c3818a15848e1554580be09d2aa1c639261d53cea799242aa830b0c1a882bc94eb0de453a48998a4e2262511c4a114454a6e94d8582821304242c14c55a08206ba512c415252d287e0a184c6943b287c62a837906e6287250fca2513fe0dac50f553f8e9e4e7a651cca3010954f626484fca6ff1cf49bf8666aa7713f4a9cc4ff096215d25d3c51f174d33460c88cd0aa6f0c64353553589e61a9a520ca4506da290253fca8d06da29faa99d4e906da2362a98c9b706d62632a1ac7450e8604eca1a46318abe18c2a97c13902e5301660285270a3a2adaa96c5e3083d54ae31c900ca12342442a3552981e61232848c545097215e2039c0ef00e50b2e01982ca978700cc8484a87950e0db454e4bb797862edaa93c233044e08b45225395a72a4baa08bc205022d54862c89520aa4b0e0ca875523854a0b02973d34325cd534610294d097a712845e955218b2619b25e6c1b503662f32a8fc7390e7a12ee2d486a7097600aaa87c7450e721d0c398950eaa3b188c222551b8e8a1d0ca8cc0af015a0872503c4a3092a281aa8bc05309e61022a8ac62505b9544e24a8b42aa2302e410e550fa2460a2aa6fd04129be00aaa86c16702c60362a85c1dd01b1027604e839b2a13458c1099092955714745555507a03e046a939c20324e554161fe83f709ed540ea4e84fca81f0ff4a075501892a268aa7fc65b29fb0f1416d54fb80960364a7cc02102e553de10783baa9eb094412989ad28122642a67c205299d53ce81a930ea9e303b406c54ef8c4a0b6a804c497086e4022430c2fd10c153b62b081d6a9d70c8c19482c2a9d3237c1b9897ea54709441278253254519a633286690e7a0ff4a4e910b049e0d92a73cca70851539618c94d2a9c71cc439e8d7ea99b028ca6654a5847651d404f9163042603b48ed94a5035153860b380d8a9bf055c0d3548d870a5232a6ec4bd0d4d536e2ce85a30cd953662b390a8a9af125492d54d5a18a036c023811aa9a70d841af8189050d5346109811ea99f084c08e54978966144aa1fd497287e29baa66c39b294d532e10690608a63092c29854c9882a143aa63c083298b1e143ea54c38c361922a60c0a1058152fe127825306bd52f63128cb0a977176c30854b9a5f206cc94e54b78c36192a1c4c38927c552d61c093e2a6ff1054a3d46678cce4dfaa59c51d170152c630786e2a95f005c01280d8a95b1d143a1813502e5528e1c18277294552ae39c873d09661a9aa54c04b02e5526e1d2949aa94f05ac0d654a582d20362a51c31906bd528694d847ea6870ff41fc850e983330649a1549f831a0d94837949d84a60ff435285aca4ff0e2493f827710c1526e398873d0c1e1baaa4cc3952165525e291943f14cd234e46888d30b59256e4ac895b0b5952561c29216a9270c641b05491a0de0e9aa47c39f0dcd523618c9216a917147c5c05485a8f612cc21294850a2552261c386e4a90f0e1c3735485840a047aa41cb110a4a2932a40c251049e4f5aa3fc4bd0ae151f61cc86e6a8f712cc28754798b5a12cc8375477838607ca07fc0ff043951d604f811aa8b31454a2c850ea8e702d416e54718a4e2d72958c2c701964ac23d4d2d903661fa43d4546f801e006411b80d8a53f10dc378929f0fe621f2a36c0a1086545d6300868a8f3b48048ba456b8ad647ca0cdc79d033551ae1da82daa8d30c5483b5467831a0d92a1dc09f287551961cb918ea17b42f4a275231a7d248c2a31c07505791e963d28582a8c3129c24d8a1696031494580545f8a3e2d42a2ec3cb0c99516e033848c97870de41b58bc2a8b3061c263545784ee0e0c15d54558a4e2962a29c0cb0ac2513a3b7c0830f021dbaa28cb3b0a4e2942a27c227239d51363ed8348a897149c53154498b8a511e2e58432a6030e549f1407fa60201fa5fbc51f17ed511602e93e51909510e09d8336a88304d40c7543f8a4a149c5be543d88061742a1dc0f322c550e620a866ca86f0e0c1455435827e0872a19c18d06c5411e02090848213411c0845431846a035aa17c52727f121ee112887a906320c43fb542d827a131aa15d3d514d950a69408aeca84f148c5c55425949a)) (q (ReplayFast.packedGroup 6 0x274aa64a438cea54dc3458609013a45d486294d10796040439e95751602556c1b18881249e290aabcc37706e22d8aabbc29b1b6d2c06aba86752a6e02748ba90c50cbe196c0808fe906622c02abac09d0cea534493986612a9b5534abe55378cea198432e809d02021cf48bc8683079649cca68954d2aea55f41fb92771812538ca529536aaeb1a0c2195537aa6e0e9c4408f6f0b6e3acaaa6c7450e864e4496b5537874e22046e58f05179a3aca604c36504a60c648aa4a738256135c89648798066020484682628ceb30241e793ab009e0fdcabc8675013a431438481010e721cc439e871f203e4b5cab480d92302132c27780a7016246a453986d3268a1b9c210832310f250e2a43c44f1d7121e612288791bb6373c6db8da91b92170435a83f100be00f409491a490f321e45e6908f1e1f17047d648799e2e3c5473f8efd1e1e0b9443c4a738cea30241fb83cf0e621ce4abc871f25ae55a480f84ef009e2eb404a856701b215241e583c5290e458c5395487813a4fa48d4c7390e7a1794144957d2a6e442a740c8812ab5302633a94870e620274862873d0866176c30886d30dce0c8c198810121e63a0460491a89d0355d46d74c09a1e655340198bcd1e2e39fc7409576960343cc580957309c23022a3fc7390e7a19ac885952d0d4e52aca3f54878bca02741e795850bca0274398873d0866521c3085585a5ae0a22ac1c2951d45560600d8288aaff03c43ce557d8bca0a1aabdcfad09da3a52abcc675296d46a66e691a91bb6372402093c6aa9b3ad45e68f06aa7b175ca7ec2931b094fb601a9182a1e743cc2e085c31f01448634b91829e370e9c9f64bcd852253f233acbcd0b8e10c4a2483cf179a2eb420185950e72013c9f793ab0e621c7c2b8854722421cf42e393450b32165c04a8d730b260f149ab85490796027420a8f1b22c6087ca1a944b17a64af43fe883f2a7a19d4a0686731bb154f67618d4f8ce6503233ac29f1a9e503429186752a9950e676194039d72113c75d4bcd979a17242194bcd979a10aa86ac5672a7930267d68f351f392f36a2485d10c06164c1e585af0b220274080873d29a23c6c11d8c092a42501ca1c848720522c04198955b06c62202580cb011b5e39dc75a80352aed2c065808dd91e6a374a580d0d5006606c414895771cfd28fe60287390a8e13f451f940b0a4e2c043ad8bcd04e53026a2485d11e3608ec10f94d10c06164c1e293570e621ce438f83cf0b221cf4178866b219a3fa4289956f181237646d78ddb1ba236f4a018da8981316bc0808c092aeb39dc75a8ec500621394abb4c098b263fa41e293570b5e04040198c09099655d4200880b0f6e098cabb8e9505ca3a0aabbc40110161e1c0ca8081000e44b2abacf7f1eee3e0479994031d1130262c983c526ae50d439887390e3e15241e58c08aae73e042728e88a1ab00cc84287b50f0a02240ca90d4aadf012c278952ea1ab3a54747846121a9467e8cf8dd72ade36ba8cfd573233e3a8aab9c29f05223c4aab8cdd7053a36ba5d6c013175955be14f82931b6d55b634b86b2aad737646d782e51b79290e11d8a42aab73dc47828dcb1d66423e148908eaaa336dc6d7828f1b9554567cd82e51e71541e14f8f289e3753449398745023e23a4078952096532ca45ac4d939e36541c6c98db2aa0f0a5414d8ea69e373c6c76682911bc136e61d3832328cd364e1478db8947f502ca9392bd0ffa1fd43d187e7147d36466c982e51b213d361b68a829b8f0b8c7a64da39b46371c6da54fd80b63ca2312c62529f9423e02d908e955b0bf4a8a4a3f947e55448b8852315594eb6398873d0dcd423e2de8f298066423c8424f09807e13b48c14a1f80ba016c78446a58d4a287a548c5bd210921d62dd8ffe897b017402d8f28813b02749d692b8813b027425e46199d760ba471144bd81421cc439e94b1079e2a44a40866b0cca0bc439893ad0e721cf430c8607097a1c7c1e285670882541c1fb84ef09ea442c08d94d10a26559c9ab8329180a12847cd8f391f3a3aec7c58e8f0c7a21d2a83ca91097a186430380f1290219ac39e811b2aa610ac96b910b290a54b225ec6190c0e541c3988739275a1c7c2b886190c0e2a44a40866b0cca1ce408d92732aa610ac96b8fe90a8e442c25e952c8c332a44a4093ad0e721cf4aaa935529d6556cab582670c3155aeaaa87390e7a50f430cd10b0c321a9aaadd3ad26aa152439893012a4e2a443358665023610cc6b9804f282e50d4604cbd3257a1ff441f8c08a8974ac4a1f54359f363ce475d82e5287d500e1728874a7db50d419b52b19d823cf41728fa89e6b113c2308f7698333ccc1728eb497c33adc1728f3495230284398873d29620f3c548466d8c4a19b2548c73126024eb439c8be10e3e0f142a48a730ace502ca9392bd0ffa20fc3ae8a91214530263ae8a91952255325f0d3ad0e721cc438f92c3043e1cf4a6891150e620f1498086530a9229cc2b3940b287e30142508af494f730645314a7394f629ca5e7c7c724ad2ea60d9827297330934132802a95eb1d6c31e935b0cf92af61b98bb0953730649f68a6e9483290457a4a73879e0f145398a8da8962dc2539ca730a4e2e645f08af925622f12539ca7315362a349588a4495231284a014a7baa4e428c2508ba90a4e29b45488a7b25922af25d4cc091716) (q (ReplayFast.packedGroup 6 0x44dc33094e49813063419c93ad0e1216bc300952122d60d5c6044ca78e7a52fc21485d10bc6329c33594e50ccd46a62f185ac9e370f141e78f1b09e252b2840c26913ba40c67b88f691eb711847b14e4b9c96394e729846108d2113c7244e439c863d6c23084691c713d6e71e846f1f89390e7ec8fc908c6390a77bc44f1f85277604e867513ba198487686450d06197c32e8269275a0fcc30d808f013e0f2c77b88811ee63dbc7598f051ed21b5c149951293bb09a49d6809d13ba176c8c84ef78e7a52fca4f835f2a5a0c6421483f70b59277633a871d13ba02741f9862f296e172c77b8675013e09a41e5809d0e7a3d6c44094cf06c53d6e7b98f631ede3acc7b68f0509ba567277bc269079619d404f808f013a1ce43a187310e7a4204abe866b1dee0caca6783609def13fca068a692b4a54da51fc46d08be38f24eec675022a044c04e8097013e09a41e58739296e16542e5842913ba0f3c8e380d9175a546c057871d147d36e636d86dd1f5528fe27b85450a1613224eed4b70b96165406083f30c361d1439c8743078a1c741e793ef282e471caa6821d0a8a0cdc78d8357285a06348b59565205e28fa1f9c047223d09a61f98db904d123be77b89dd11dd3bde293851d11cd09a61348675013e027433090ed07961a2ca6786092b2136e61f9832304d219841978675013e027487683cb0cbe196c384873d1fd21a2c3048427074e36e4879833918133bdc79a8e5c87e719d404b808f04d2027c04e866121da0f2c32f865d0cb61c2439e86830c8a53fc9a283a70672527ca96842907ee102460483cf069e533c8e395692732455427784f30d263d6c1f9844d1f263a347c78d3f1ea940be22f844d1eed1896817955b20620b8c71542cf85263c520e7c53d039d09a639e867504d219ac1678427268a108ca94809d21da025c04f83cf0796471ca679590859f027433a82690cd643b404b809f2b320cc419787090e7a18941678425079e54a41e591c7299e564488a86d32b52568caad91a90a3e128453651a989422e026a7ca670a3e2de2534d57309c2138c74b44878a32149453442cf84d219acacc809d0cea43b404f93550a920cc419783670e7a0f2c1918429268a121c1d383390bca3cd4ac9945084d31cf433a8269084e4d14167809f2b320cc4197809d07960c8c6dc83a706721794602863d285e33fc532849b2b2509a68d486d306621c24ad191a90da656646a785db078a0b3c19887092b5209a4ad480f10602444c79a426984d23cd28d4c09d1a9e0f2c1e28675059e027ca5d95912a420814109959a9a9f1cf49a282cf0cea027c04e8d4f1ce70f2c1d34d4f8cea023cac7818d2b3d0b3e3988675011e027cacc935506620cbc04e87390e8642046dd834d06720e1c16784271ce6512ca1a8d4f0bc939ce1fb824f287a46a22f2ce951f523d7c69f8fac859f1c24acc8675013e1cc404e87390e8642041a68339070e39cc19790f3084a4a5c77b83cf0bde023cabe82f1070236ec135809706ce01d42f2811524be3ce471182cf1d75497e5e984e91fdf4af415187bd0ff13bde7af8f7f1f5a40a492f4e73ab320cbc04e87390cea1cc43a19081069a4d541e785d1013a19d4047957d049e10a41fc947e9cc7188c2204dc79dee371c7394e539ca611442318fee9ca7394c2258e628bcb17949f995571e5956a674a8f7f22be3eb2ad3c19f043956661e59598ab4b126c5f68527154546a627791a8ab473e747bc915f1d1d2a765ec85251539568675d8d551ef1566638e9598ab3f54b4214559d852632caaccc675013e186c04e873d2b320e9ca999344ab330cc419195990e7a0d9419c83cf0cea025ca5b85cb0b8a3d6ca6791c70b025592acdd2310239566638e809d0e7219d4398874321020e1c1a683670662027439c86750e621d0c8408339013e023cabe866b04d601d4acc4f5b9eb63e8aaccc62f296e172c27f9537079e549c2748bd307ca1fe43de82a30b023d6e7d38f5b1a7e3a42aa6c045295943b6032957ca02f553458b4f2da1da55f277ad0171dea0a4c796515f8b7e00fc276915f0d69565e01d93c6ab2b38a41498e06a83f119c2368f78a4bf1a6492f86b289d31284a0f44e789d23a5c2738e8889d313ac2748f80ab273aec7cc82931e1956461d3958f8e7a56361918364964f0db4593558b864a0d925fbc5e5050919e633c94e8956f2fdc5578519156d2fde2928bf6a3631d648d8867cab1313bc6b9545fa8be296c28e8a56a8bf149ca2f5195a32a53a233bc7590cee160aa28cff728a1561e6e58f6f05323c12ac2c05d1e5155d65868b1906da2c2278fcb0d149a0de458c4ea98b9252ea6ddc2fd0c4936d66dd8ed11d5236d26ddcf1f1d520a3c6dd4f1f9bca0a4478f4ea985360a547544f479da2390c1718f46aab740bc17290309b5b3ea46ec829f1d8533560948cd49b23364417382e91b59553624d8b0ea37b045c0d44679a37a19e28f1d19523c554de329940d2816529695e9195a37a557a8a9c5c117993c8626984df20293a8627284dd09a23a8277cd1531b1119d633a811a9d030a6c1488f209b4f172ca5b405f80be46525f8c2e31b4d2c062df8ef89487147c5f846758cea54dc93994d114862c041fb868b0c1202748ba90c50796040439c8731079e1c7c80f9569294a13bc540939906320c8c7404b018cc2) (ReplayFast.packedGroup 6 0x2acc0ff81f90792291c558874b07020ef454792430fce21dc987863b155e4c063b393e283f307e41e58ab283f307e453341ff8792159452341f983f22abc31d83c9148e1d3481b8a770cae0ef42b181ff151d07e63b3930114ce1d9c9f18367150a08fc52a92ef077a40dc5588a8f14ee1aec13681f88fd72fdc88b868e8767129cab190e683f31bcc16381f903f607f41d987eb06911f2e16c80b52a2107e616386f305ea1f2c3e487db0fd207e41a4561186ee45fab07c28f0522372aabbd5771e0948b6111922cab573e0471684631f39551e09895aa8c0b187c22345fd8bfa18142d65441a88208727e1c5a70b32193a71eca9b1c7238f42258e3a95372a6c7e284511f852a6e231954694f72a6c53d50198b7616d42df9018960316d458054598812108c2ca94589de3118c2378ef0ac1b1714b048646a83b0ddca0e4be395820dd45f1560b8c7a19045ff56098b36164c30856078b42166430856058b4e166432356038b4a165c323543d84a250f2b00d06f1cd157fe94b8c09194d0e46305876307221baaafec6c506c157ee18b835cabf3028c0d64a9b87c62a6aafbc36904da3c12afac5d706760a5c2fb884f0f72048413a8007062157ce02890ce80bf091c02f55f1816231de0258c76abdf1284a7755ed8256136434b84aeabd7081485955e98d86143aaf3ca810d1d071e0e581c6ab67010cad955e58d861d9437555e3830608d40d450fb840e4ed212dc25b007a04a487d55e18d864452990c429264210c2aefc415230d577631792b8a9471cc439794a2abb7182434755d988421232aebc33114d154861ba9520abab132cae9c0530811071e0e3802aaba30e7c0d6548f8ebe523a21fc4b121024b7c28887370d96083432885ad087e151aae7c5110a1e084c39e8490a8ff51fc2d655cd879e15c2ae5c6fb0a8d48860e69220a53b0b1c94e47038dfe1c0c2d655c98cbe204aae3c0f30921571605d8446ab8700540138172a9f30044a7c55c18bba1b1c2d655bf814e074406855bd8bde10c2addc763297556e600d8172ab6f10549d955ad809656b2adac067085156ce059802aab6302b40598812ab5f04e401555ad83d6471aad5c69b06214d7e32a855d09364d7aa77c7590b05311ea778c47102556a61ef86c50e8d569635b873d069209ac1834d77817a35daad1c6c30dc9567e00a802301a94086810828aab371b2c28a559987fa12d48a652a187724a82a9bc66120c654dc18153278b824c9a94ec1b3253a490aac8c01901ea0a24831558fa0ba553422255739f4a3e3422e8e26aadf1a8434e8746aaaf362482e954d81ea4162a9bc0f505bd450e2f08288a06b40d41d951118446030c0ed42f98d3204c48889143095903ae07582f8910719641368882aa4307643cf87f707c9544e36086bf0b5953fe3b28399233119f632a849f0cf9478611791e0a9cb0e4c90254bb8d861b8aa56c6c32947105488a82130921527e304922ea3c3478408751ef8d8a47baa4bc5fb0c0642daa49c75f0e3d523620a92d0a8ff008c22351fb8cbe1d8411b91faa8f71b0c28a40898ece197c07990390d1a352c40940878112000404346699f4e136c7c045db8bb619a414e82971d4551462f38746837f44040f9415582c205541f0914d043a06fc91b544b8d4600ac8a68065060d50f61278308a873444c1845435845e478a3bec22f0ef950ce0c081a6a85f00f4842906ba0d6052a273c4e71ef63e9c2768e90881b164420645db9ede176c759542d8c3a1922a0bc5f90c0242daa03c72d0e6e1b8a9fdc7390e5a1a329fcd25724b2207c3e753c38ec61a3a0a9c5c309ae04ac998414d82a6000c0a653bb8b8a166c30e90db0c214d7e3ac822726bd46a61fc91a897cb1d643a78be4a59313b46aa52879c520b8c79e4ce38062338a92fc2332591488e0f6956e90eb18bc43a51ed8d8e525a89bc6c92925435636494a2a1031b1ca3d4f2d8cb2488a78dc035277536ee364948c8ad71bec2b54ca78d9e50ca604c5eb280d277633992869053127c8f64675825620a2334cf13051e3b022edc2931e0917461ba826986ee2ac204ec73d04d219d49d6809d0796027c3348881297e176c2e890f5084e0fdc4ee808f299e0d8ca49957d1b76442c312943d287d19a62ed85d10cea09a49d68423084e277404f873d0cd122169fc942f27f519a6a67868b1ed23dc47b785150ce630122edc5d1013a43d433a8269275a108c21383f713ba025c047809f07961cf408981150d16176c44094bf25d64a5c05880b3287230146dc93f9094254522edc7390e621cf47b48f711ede19cca068c0528f64a5c2878f1b0e3d174633a8269275a02741e5809f21022204047873d18121744194835f06c2081479645d18e7a09a433a93ad013a0f2c04f9081110252fc44289dd011e1d143a185d10bb644dc33a8269275a02741e5809f2102220404789dd110a174421292971812025c39e94bf25d600841e287310e72165438f8e4b2226533c1b0832b21aa1894a1f45d18e7a1744653943320ee41bc0c6957d063219a2604c67504d24eb40478097013a027c1e59081110a1cf444094bf25d60454a8d818d18120ca4867835f08524f0cabe4c0984d20f2c33a809f275a420404e808f012e221439e8881297e4bac08a951b031a02cc05889dd0e8a1d0c65385db084a54a46049137a976))))) (q (q (q (ReplayFast.packedGroup 6 0x42cc3f8871d2762584a3f8c32f0c491c3e35c889d044e5a4c45985490eb2126c2c1883b0f3e228c3f888ab07fa0fec91088bf036a152438747f18a921fc240ac63b261d1fc6065944e8e1f032c8b046b9a9fe231c28e88bb2d1e2262239c109079211ca24cc63b1e8d11ce0848025002e034c239447d85be416223ac3fb07fa4342239c3f707f605042cb85a50796193a0ebc3f707f605020a4c5630ab6243a084c1090cc220a2084c8af2d26268c24c83f707f20fec1fe82310fe2152440c89af2442264c239810913761d3c379858310761e7c435814908fa075c4db83d5121215a44d386ab0e1e11547f343d5818a473a0ebc8290c1220a4b4989a30fe215244578499046204244dd874f0b0620e440c89af01c2075c4bf969907fa0fec910899307aa05ec3bc85190366269c2b4890883af1b1423a41498fe21524457969313461264118810913761d3c2c1883907fa0fec40c89af2442264c41493130d6e05244db81d713561af44bf860908eb1d8ca4441d78d6e4d0a0a4c3f907fa1aec35c897f0a2e26aa084c3fd07f620644d79221132615ec3f88549115e08c4b4989a3093220a407083e10ec240fc37d856712121d1c2a389a7018a06cc101820d08ea26dc3aa810903ae01d40a381490352237a23ac6c30a3226aa239c819135e1fc42a488af04625a4c4d1849901c2009400b83fb07fa205423984751aca1d3c7304d65915e5a4c4d184990fe215240708231102a11cc23b862f103226bc414858310761e7c6b24e61937640fc2b380d3134e133c72f4d6587fa0fec91089930a92473c48485691aca269c39691650c12148c4db4473ad26268c45780e1093208c43f88549102a20644d783f707f60ff406080c5121215ac2b48d651376269c377874f0b0620ec43584730c5e392a239c3fb07fa11cc38784d5200520663f88549115e08c4b4989a30932038421b8e610c5e2054b4e8476902b205440c881b107a4dd42414e61ad26268c21b87f10a9222bc1188499105203847308583107220ec40d882f102e120c913894920761c9c4c989bb215e0f1c4844e618e921d548b28609136d1fc64578829004a005c06a9693134612641fd87f1135e153421b8e612d3b031c4a447f187f60ff49109687252614fc4c98909041e1bec8d589bb058a1fc2b4dc511135520a64579693134626cc24f83f707f61d64414862f1cb95a66b4889aaad2719acb49569793261bc4b4ad221135d5a4e1fc83fb01fa124ab48c6c326855a3e1fc83fd2d1b060c288568b858e48aab44c65f09155a1e0e19292a45749a49159256ad0b149c28f968513a61b0c4e5567f87f20ff40bb81792cfd5a1628f9683a686272a82bc0fd20ad5a0628889caacff261428b89caacfb0e343628361040a0faaaddc6092b7559ee1c991d4acf3128431c91b0acef39a49465477846a51dab3ac37b06ee2a82a34c38728d1553eaa78578a8cb1d9ca325673862a0d92b38c761119d0e2e1c58a4e95fb15342b0855915f94c6e0c1931aacdf487c2ba4e499c9237ec01d8ed49c9300e40208e48acdb157c2ac8b4cacd7186c30e8746a8ab51545ac40ffaa3203fab34c6612c5d599e944914eaccb442c2d6862120b1598e30f952aacb3148cb2c5661862a0f42b2fc1bd046e087408e80cd2089597636292fc8dd71d7c375565b8c3618848ef565994aa149c5a554f38e9e158ca7956578a4e2be2423c48f108d4f6e9ed8a18acab11842278ed4aca34a34a8e9650aca712745a04fcf88aa3f3ab28d05d0605593e2718c28ac43061cb10443d81ee10f2b26c1570355055611a81550355592e10381aaac934a3482e564795ae149c51d5645896a13f25a8c5230a322d42704c4691c11590e29c8574ac831d8cb1fd4e30d1d58f62bc85752c7714e427e5639a12215d2b1bc5bf185951e61fc841b28f158d618b9076ac6703cc0768444ac631a64189562f8ec21a3ab16d3a101b12a5e0fc8a96ac571cbc39e868e8ceb134c33a443d887a204ab14d3a1289530a62e18c28ac4f1d9c8bb552d8cbe54b2b12cf9d09c23de2183c0f1060d588e07995c8ac431b0c289561f844e15442c1561d8c7a12842b091b0ac371d8c3049176ac33129498a56018302506aafac6992be921c6438814ca8cf1b3ca335365882a571a8d6cfad1c5a0b9c7a04fb98e0a0eea6c0c5d72359209602d8824908f58048a74825852a4d92408cd771f42110a407c5031f711ab62688fbc8be70a24209d11700d24162005c5030baa0fc436b84d10d2e20940058007082620443b6880f10b2213c42385f30d59209634b85d50b72140c36b84ad104a208c3b888671b01585e1fa805d0a06003441584acac2b14e426341698426081c04c81690351539636294e4988f0b6407b8c46a4bb15f492e561387020a228fbc55f23ed56be34f8320aac716543235543893e478aa95c4ff274e13f299dc69702564ceaa88c63d2abd07de5db8ac082230114ad7410b821607dc088526d894254aa26fc4df09ba3a5a553c495154d41461048215035109ce3a881b50aae09ca4fdc54d086e27ea547c6c906320d924fdc58324da14da392c45520a10ec639283b083f307e41e480d7151e27ec5238a670186388a547c1f9094627ea49ec4a3127907e6533903703f229dc16383bd151d490e11f92ee83ff1d34aa141f9847e07e41f58a670796) (ReplayFast.packedGroup 6 0xfe41fd85172a5222ea28bd2190d72276a23ac3f707fa11d2101c5370a661c9c281847e83b3149411696850ada27bc24a92f680530fe41fe968f2d22145c46c8527131900961488dc8803f3b4c7a482e31c89005e1fd83fd227e005c4cc922113ad005e11281b503b1000e012832b1ec200940f786ad0052007c00b85a50b3e05ac2cb85a911ce149c19583f71ea216fc46f86970d62460c433800321d1007e01286ad03de005c2a4816b06620cac0a383f707f20fec1fe85172d22007c48d88cb12060dcc7d78e2f08ae3eca00fd69107f20ff428b87d91e9e007c2cf946d07c60ef41e581090516080c36d8ecb1e320a3c61447d9ad220fe41fe851707ee3ebc7de946d0db60ef41e5820391e227bc4ce8221297100a61958331101e0fe446f85031d8e3ec47df80410db6448200bc029002e0fe41fe8173121e0cac19882032d1e272c40787d9013e22dc47c85031d9220a471948f99d8e38c4414c0c31aa91f663ec880f87ee0fe41fe880f1f751f661fc83fd0fb2140c76385771bb91f667648ddf0aef0a6c614420387f20ff47d88fb70a065a3c4e54025a266080c01283368ae74b1c97c402586ce1ab42cb80250b4a253c2b988e52cfe23e44c285770fb21fd447e810901a60b741e5882891fb08ac1f248f987f20ff428b8387139614844e94577868e4a2c35b96828ae70d9c1fc83fd072e0e7c1c280d313a626143ab86bb20361fe43ed8347251605d4b404203a2661ab447c88e511fa0c8c2d4802907f60ff42bb854907f20fec1fe85170302272c0d58203047608f411a88b701a615cc90c851d0a8e27444e98609220923f619185490b5200a41e583cf078a253c069890f0642265c0c081b3035608ec45b80c324d523e635696848aef0c8491083c30aed237e1fe8f588d5b1ab427084cf07ee0ff474e832b1f811ab61fb83fd1d3a0cac1fb83fd0d5a3eea461c5c3208d22fe82d86b0915f1b141af48ab8f72154a23ac16b09f905264e684752d0e05244ea44f982d613e23d0d28101a51dee04e91de87231b141c845658e6e1cb437345538bb255120ebc62f2ab5034e0eb80d307ab0fe41fd952881a7154c4d780d3137622ac10684750ace269c1fc83fd0a325a6a0ebc0d31376159423a89af03ae030408483d51366259c457854d255115960eb80c107aa26cc457810912ce152495441d787aa26cc457810912ce075c2a492a9115e034c4dd83fd0ef626bc81f85648ef722bc3d0852b0212259c1ea89b3115e034c4dd85710ef60f1c4c947a181a626ec2b68565818a24220ebc3d51366034c4dd83f707fa11d40eb89af0c5e1e842a584f7134d0f562b283d491570fec1fe95ca8acb22bc2b282310212259c1fd83fd1292031c923922b0f120b1c40d899324b65a5242ec1ef09f91596253849d13660f5635c89a281a7034c320894881a7034c4d983f707f20f544db84738c1210a2069c94901a615243d084730212259c3a7856521de4192069c66f01a624243849687135e153cb018fa488e70fe41fd849b08e51e8608489670cae22bc11884a7236115961fd83fd0de65a5a1eac51d0a4e26acb4788de81a71c24069960307f20fecb4483d481a70fe406983d50f424ecc4d943d5844e1d3c2b2810912ce0fec1fe89a32a02160c41c883b10361e7c435925b24b226bc9108993239e117498740d3844e1d3c2b281d10e1200941fb801707f60ff445780d3094605042c18575107648843cf83d513251e86084896707f20fec9339529115d1ae61fc83fb2d1111cea9489a28213042481b8109004a16941fd83fd0d7226bc910847313660b7c8eb46b9ad26154e4d183fb2a0210dc7c5447388e6165c2d28c3a88e711cc01283f7002e0fec06c8e4a88e75a4c0849037134600942d283fb07fa252423989bb0aa6475c16f9501244219042af874f253e26ba2a9c109206e252423989bb136618ecb4989a30b2e169432483fb07fa154c91089af086e3e422a9c949137626cc3a686551326125c9bc855310ba26bc43596870a922052239c5970b4a1ae43258109004a169423946b9821200942d286b908e711cc8eb46b9ad26042481b89a3129226cc31e83fb0ad640244d7447387860b7a087c71d0c91042608484730f421ae408748a381a2189235cc339003e167c35c83c911560a2447c90631146081c4658397276922ae33080250b4a0e5445f48a383220fdc1fc828d0a4e44ac48d8609085d1ae61e586b90a920f2448f8917234223f2087c7a1021211cc35c88a3079606441fc83fd1156145c93f83812256230c087891713b653fc29089e8821f5a4c087890d137e53fc29089c6821f253408783c911f1043e114807d021d25363a4874d2332247a087c49f01c2043c3c788630caa19fc2f7955491870e0401285a50cc222fe9da83bd040e11f2459c0e1093e19542f891a6914704243d083cb114622ae1e48902914704241c087a108e61ae42a496931146232c486891f047a4ed448b849f0caa23f49bc8863107e439a451c3c9021122761a982889053193c31247a1821211cc3d088289133183caaa48298d7220a40629693129a4ab44af48298d720744012801701a2030c2cb85a507ee0fec7108e1d0c9e1154715481983a215d23d0c3cb02111c3e3d091708d731c3c46187670d72007c01285a50b3e005c45180d1077a54dc16f91ab040e)) (q (ReplayFast.packedGroup 6 0x1bcc91f438b89421584851419b92820e2c46a854b0336248c97688a5049a093c23989730d56258412985990046169c00a83b1079653fc4bc864911fe034431d80c31c1e0cec71b43b1849a093c0cd892308e625cc97683a10b32008c2d38251002a0f2ca7f89790c92034424c419b87162354355896102ee0ec41de8963049e0dbc388880f079653fc4bc88ff102a206474081470ac6066a40ac3b1049a3b4a407c3990e230e2c2a588d48d570e04129824f06be0d7439795ea8717094c12786ab07162582355d28112ea08f41cb93b512e61d4c1d883bd12c60f2c4bc86f3128218ec38888770fce16642d3864907923dc41de8963049e23fc97c833b1e290ec61d883c911fd0ec635583cb12f10d1e1d883468d5707441de896304a600741268023049e0054355881511aa08844148147073222bc4b089410ac644f43d1887d101e25cc23993011246229406880a506de030c03e8d9690530e6440cc253049a0cda40ad2810d55203e3a688148fe705ac19b46ab84a609344ba86ab12d6152c46a816b072e0cda2a5c52712e9066e110819b227907360e6854a8fdb23fc4b1856117511f8602494588fbb1d748f047d9ac924f5a3e2c7c50fd91e9e507851d14151e962f082af22491e8601f85bf21f11dce0018737292e4d12389c2330936195427c46b983da02cc90946ad8a46361a33bc5c3160116a626f8e908b4b24dc31c893e8b3f20dc01e906a8b2f55948178f8d08963dea2a5c25304a21c1c1dd4533844a088c45645178ac61c4a27cc75b23a1124e2e2864688eb08c4253924a88e70e8430582ba88ab1d8c6bf43fd8ff60f921fdc60f05810fe606182c71c210fdeb07957680bf1764095805e87db36446d143d58fc21ec2101c5ef0dd107d636283628293409c71f410f9f4a1c947c6410983ea40d2074cf311d660b947b840d39e623acc1718e1a80531d9c8cc400d8cb2354a001c3f707fa000c014968f001a13dc087400d801a00a610180e900060fdc1fe85190a3a00a427c89d28053080c28c810901d200a423a890e8053000c1fe83f709ee05242a88029044e080c28c882907aa49b44e8402984061464074800307f20ff41f68029125e0e7c97e83cb0d8a034c4c283691fb6140c7e643ed800654120a4c2030a3203a400183f907f60ff423a839f139a0524949853f041e43fc39b8739220a027ca4f84930bde22dc4e893031379080e074800307ee0ff410184f91395080e084891100060fdc1fe855d04063fcc270901484070424488855d00060fdc26784d11ff10426074800307ee0ff4b4388df0212080c4eb89cb0a960fb480e8e9f09a63fca1f6c16301d1080e28c83cf07aa237c0019687139a20a42a783c90405042607488df021223e215fc6552a8503a6001950501d1076630582be800707640f8800283b352bc001410fad0a2392084c5190a3a274a074c5a90b2e16942cf88d913961494473402981462262001c00307ee0ff419a91331d3a5a14472968f1396165c2d28d8b0051000e00180290b2e169408783f707f210a4001851f0a3a16a42cb85a50b3e182447894750d72231c51680e9018e256a074c3f907fa39942818e5681cb1d6c33f402987ee0fe41fe80e5005203a422e81091c9903961fc83fd01ca203c22b8e6d0a06396a084c5031c8d03a61fb83f907f60ff4356402988de115401440e587ee0fe41fe8ff50a063f92014c3f907f60ff472a85031cbd005e24d86550ced0036b47969108e5000e001801703b207441fc93430e7a0fec1fe85110426124c10687370a8e00a41eb81752d1e5a442a483ed07ee15c426585170442149c4f289c7092a10dc724800d106620bc40e883924b2160c4bb875d021100360da824b215e14cc393813126561e9c41580e501d2003228bc24b07da0fdc1fd88f111d6238c3aa8227036a125421b961f1c9220e441787790a66039407481310ee64caa0ecd68f2d220764239c5250a4623c20ecc3f926861cf41fd83fd0a22084c249820d0e6e151c01483d702ea1adcb4796910a92076446588e511e223ac47187550ada125421b88f50de21fcc3ee884b0cb2235c084836d2b49076629383f926861cf41fd83fd0a22084c249820d0e6e151cb488549123627944e381d9107220bc91383c31339005e00b89cb00060c2c2a485a90b2e16942cf85250a46239c4ef914b130e1e8428b89bf2aa6027c05188bb126612741b48ff6802f16a42cb85a50b3e1e9400b89df0a4e239c239891103de44ca239c9e10e960fec1fe8819244226640d9893d0fb1005e2a485a90b2e16941fb859f07fa23f4069847309fa24440a3816b0662005c47386e90f3e1fdc8e6860f126523f63d289e10a9216a42cb85a50b3e4a04473822d07c604244b783f707fa0ef4a7f8999122213f44a9814725391e962a483f707f60ff438e856d0ace13f448889d7028e089c0da8e530f4a1d741e580d291f3272c29189de91bf059489948d98a32147c47248298a322752239c16f22650f561fb83f908e5080e069875d04662744af784a1107220f440d882f0f1a217c41483d5137a47c410143d581a608cc4e895ef107a217c3c6875d07ee0fe4b4983d512da22dc32b80df2c3227749b04829886e26f4b4983d512da22dcb0c845d276d203e1fc83fb07fa402c28190008fb322ec04f95528d5b3fac2818fe28a2f) (q (ReplayFast.packedGroup 6 0x56ca381c0030e0510fe001843e9317000cae041c78006071a4c3c0032bcd2616001944a9303000c85641bd800606f24bfc003292d25e6001951292ef000ca0b4975800631524b9c003149125c60018b9892df000c9bf496d80064e524b5c00329bd199e001866692d3000c9cc496780064e5a045c00301150256001809492cb000c9754963800648da0acc00302b12586001909e92bf000c885495380064b524a7c00320e1253600191549293000c54049418006426243fc00310fd24ce00190de925f000c85b49238006411248fc0032081246e00190428ca3000c328402b800600aa2d6c0030b590d1e3fc87f50fb61f9c1a34917a0ba2044731954c92234ebc05f48bf8006025cb14811c8d431a8429d84c8901b2034126824f0bb622fc1988910917f093412785db066239fa406c24d049e467c0cd8253122e09b448d803d052622fc7ae8fab277e17043ea880d101242542008f8508463df248dc253049a3b047588d3f1d8922fe01e82931eba3eac34c907b277e170429088be922f066c129824d049e09447518f131e063bf478b803d0d3204a462686d7121a219c16393c491df093c1288f3d05263bf22d0c5ab0b32169c2d088ee922339dc1498e92921f00f4486c699264d24261e5895c88e71d8c23949038b5616642d385a112862244469489384a6093c1c388ae9123094c1278385149d1af60cd82c712f622441e181cd077a24044c486bd12f922464bd83c5131d222e445889104e6224a35ec2250aae09cc173923a87af0e9c44080d282f705ec35e83cf0046169c7e183d7084a109c9d984451ca623fe0f8859691fb1b0c91748f98e721a3a1ebc3cf1f861a2a0bdc17b07ad23762ca88dc81cb195c07248f5a712323a478c767211523b611794e891d70614afd48e78eba2f92472c0b1254110f6331843c91c7000c178819b22992386363948491bf16aca8f48dd8b3a540a46cc3e31481235e2728f2091ab3e84866417b91aa05ec1e78fc3046e0934128862529a247fa46ac6bd0c1208dc24a920d11c2149c4e246bd82f60f3c35e48cb87ee3a8c75982951b5d1af67e186bc918f157c4dc46bd849a0944351d5151d7505ee0bd86a3257a22ea351c19b04a6093ca33894304da1fd43e380eb2b6e252a0bdc6a3033625444a1826d02f61af445d92bd06d251343fc48bb8792251a45bc4e310e122ce12682511d551f36079881282f3094c127817702f22494a33893088eb1d6423a472b8d864d121a2c7cf0f9a08041a2872a914b26440d9890682131bcc3a8930f021248fa451c6ef0de21bcca7a48998c1a0af243bc225247d206648280c311510fb6acf8fc307d9203e01185a7088a15342b0855f13c624542b589ea8d4716ac12985990b4e093c2d094670a5e0e141c388ee8a5f094c12794670b5616642d385a1149e22bc4774499830651ea1ebc24d049e467a1e9c7590caa462493443ad849a008c128801511450d0e28288b88337066c1a19481101e226424e887711810d0e40c819b0686093c12894810d464364180889f0ca61cc446082072932093412888ad0466228479c8ebb05ca478a1a1c343020220640cd824f04a243641d68929049a166401185a704a200541e483cb01a224843248624875b066c1a183ad07a6093c12682b924a6028c46e85270c1e26d21e9c39b073a55821d6c6a304a2093c180820725b50d0e11888190336126412782510eba0f5c1e992bd075a1a8c180873d0ca603749518343130112161c1835c87a7226443b893701c208c4126824f04a21a8c180873d0ca61ce410782132546262c1e9836706d60ae405188ec87a71d741e9917f1fee1ff42a4881f090a120c20584350a2a15144ec89e30d7a05ec29743d783360f5c129824f04a21a8c86c83010e7253dc4cd48998932093c12890d913850f5e3ae82310932428c95e83ad132a07344e0854f078a27221d6c7fb10be1ff440f878f0caa44349ae867f00ea102cade434387ae094c12782510eb608bc7ab8f391e1a0eac1d683410686463243bc24f04a2436240cc19b049e094486c88188d574c3c91d86aa905f1d443be481983361264a408819101e230424e89c29033066c128824f0602081c146824d2b26581c977819b0d461cf49518251049e0c0406e9481049a206446089b113161d741b48ff100ea478240cc759049a093cac985ef0336094418080dd29020a3400a8ff11d763c3403a916b051e3da440c91e1105d212e46e851f135120be0cd8499115a26843ac8231073e22cc4da482981c2478240cc19b093222c438988ac901f066c24c84a7101d205690c90a3101f126c45847ed899213ea388c49b21450fb6126825107d90afe11782be8d5722f40e688a8893303f4335943c8763169c2cc864b049a0944acf86248337066c4b283b112e60e2c25088ff2146157c1e789788763250424c88a5018e1aac1d88e2289330ec40cd89650046169c85185610abe153424c88fe8d570ec40cd8965214655a4acf80230b4e157c2a6849992f225c48fd84450ad50ec60018941033625942d585990b4e168424c95692b3e08cc24a89692c4647eca3f8979039a19042af83b112c512660018941033625942d585990b4e168424c8fc30eba128c24a88a512d2588c8fd947f11fe073406587ec8a97195424d955e8933250412682510c4911ce30491288763) (ReplayFast.packedGroup 6 0x24720dbc17912ba01dc2cc85a7036e267c0e683c3077a141c4f3891d036a257406189b90336037c1d68b2b00ea07643fe87a303710766126824f0efa0f943ab836703b227b21d6c9e7123a06d44ae80c30f161e7c0dcc55503b506de0bc895d0336037c03b82c7075a06cc0dc81b7123a0f244dc86ab0f121e343e387fb05ef0bdc391877c8d570f244dc819b058e225406f8243257a1fd43fb87c70f860bd406392bb020e0bac019805b0eed0eb60cd82c701be0ebc0cd83d904a6093c1008175075a12144c743ad849e09441d68177067a0d04479839b1e010ebe0cd82c70f9e1fbc17b872724690eb60cd83d904a6093c12883af1dfe1fbc1008177067e23cc1cd8f42845324244a3417980ee05e411488c10e12066c2cc85a704a22284324863b075a3cfc1e182c7115108a611488ad0ea24af42af82330fee21acaee86aa87634a1496c422986861d9c87e417982f2128c11441798e123f0c1a18179068b1d9c834417983360d1493384a5079205e2114c6f5128e228c320823123ed05e60bc83bd033623ec8da890482f30ec44a386b711f501e606192aa80ef05e403c8077127d05e6490819b04a60934128819102f223dc1e18163124e0b1c7418eab1e5e04a4a1785c11e8105e6448892500f224fc490889f0336094c011824f04a200540e880c301a21e441de8397124e0b1c7098e050676385203cc921113e066c0118251002a0f141e7892701a20fe447b4077913e23341148179003a005405289210336037c44683d9049a090c12887a911ee0f241e18929124e20bc16387fd0fee36f479c8eab04021f0c082807700f206e40db82ed0eef1ddc3da8a908f53227c11481791242066c06f83d901861e441de87a9124d1e460e8870912520f4413981cd12691c3e0cd889f04da229a385c4711efd1bd625187d08d6f1d6c0cd84a5018a48522a0c6c30dcd141e32483ac878f234403e8920868b0ec44ab4343868a128c1a14345916212541a1c19b0686195c1a280df0a0e0f1ca1a931108e22052283c23101be1d64410881b0f2220e442d810d0b0611c498a43c7868a0d0c1e3854123a6066c3ac850710c64c5422c845d255115060cd89c913420f341e0894b121648b44ca45078462066c06f878f021a141c4e489a1079a252c061890a8a0f08c406f878f021a1d6441f858308b6474a282c4b10a210f1e1a187590336195c1ec850711620f1c40a92bd0466478c2ad854f0e161ff43fa88b5117a212440f86b71e5a102c28292df11710f1e0cd88ad078e226c922883d10be4194450450784620d0c0cd865713390d161a28342878f066c1df89d511410d1633783b111410d0e0cd83c701be0d141a185410a0e23ec483875d2471141e118819b0a0e15ac06192470f1a20f43fd9245257a26e44c886fd29e9141e2a885072146251a377c79f222115060118343002a03441e38345049a0944118854111f624140e683c1122624740eb900c8a8308c40cd85410ad6030c923878d107a491437783cb133d1bbe0e683c113cd15ae4a281cd12a9150628383bd1289141e118819b01861c3c92343c7868a0d0c44d88a9039a22f42a883bd214622b21a2c0230686005406885070a820f1c0cd8345058e487447d43458336495c1a287ce8a0f0d0c0cd889b1162228411381b3058e4fe492b84350f9e1f2441f881f18e21fa479692350e421bbc37a8583117a15242ae85070a7e22d425888b88a83066c06f80230686005406885410ad6242c4d0894b0eba27122b5c56b11f6251c32cc1b30eba24f22b5c19b058e48ac92b80c30f8e2fd4483454183360f2c1e3891d13b225721e3c19b04a2242c1fc894a86870f241a143458e9e08c441f8e4e8687203c0cd8345116222b432c875d257a428c3fe87f50a92207c92c8f2d086a0f1c464855b0a9e22d445e81c3039a150445484b106864c4a1e3c19b078e15ac45488a124be22f21a2c3451096066c06f875d109a48e44a5484d83361d7490a92bd0ffa207c851845b24b1212e0cd89a113720f1c4c88947058e4fe492b84350f9215ac3f4920b13590d161a287d112fa093c1299467135214bc425851d072626d21a2c3450fa3157c85143458462066c4d08345132207344a389ad25ee403441c883d0f8e1e3492b82e724d10d160cd865911461d3c11880df07b2094c12782510fa226d4463892904da220c77e8f0307560d123e8c19b0cb2228c3a783d90d7621343e89531128d231e3a782310e12182c4cd88c70b05266e126824f107a1e34a31910c901f266c48a880f079226c24cdc8c11386275c4f5899b1362203e40790a29337066c1e0895713362766061968a93af4ab4061895693ab46d445446ff923e06a225fc6ff097e4e6a243c4871a9d274e555902917f101ae037806a93a3180c2fd85ac939b1d648f349cb818a42c24e3c55f2bdd27160619210938306f40f949bf817a18ac16e49bd8caa2bd24ddc0fb005526de1c291d4936708d40b181a890f70eec10e82fb22e520c625892a70ace532a29ac1b50a6a20c443d47ab8166013c06a93ab0b96187c32791fb0c9500060008007029d10463d58410935f595c52249ab815e542a4d3c2272c39268e27884c4933b157cb3c45e3806231420aac5e328a1000e00181549333000cb3249978006597a4c9c0032529044600181108bfb000c2fe498d8006)))) (q (q (ReplayFast.packedGroup 6 0x88e2a695ee83b7515c13b90d504ca099c475895f132507663a6863b0a2d075e0088019017202940d295a683ab010c93a41cd8f3a51bc14341b782d657420bcd6591696149452d417586ce4c04440415998124a5a0a5c60902130424554851d1549042628f90dc820f03dc07d815881cf0acc87a40e38256135c25640c98b86010426a8d3080ef13cc9c9401581c601dc0ba824d0046093c1288015020e042407380c9077a0f2446d890501a220641cb92b31c0e0a3c06940e78212041c03b8253049a093c1288efd1d563cbc14888ef051e09646de8f31084e0cc47998f41185a3a0a064c10702ea031c08380e703360b2408480e3019205e40db814b0399039e03b819b051a094c00e824d049e00547818eb104da009407386bc839b042408380e300ee066c1268023049e094400a81cd01a207ac1e18e7f11b609b444886bc839b37dc7038def051e0cc406941b78212038c03b8023002a06dc1e180d11c5906de0cd824f11b622444bd826d1e2d052e0948077033609340118243049e005434c83130faa1f5c3cc81b701a207c40e8814b029a095c2758ebe836f37dc703825904de1eb20bcc88f112a07341e1888a8213041c03b817501920a3400e8015032201f405283ec820f038c0ba80c912ba25142b583c3077a23ec4a380c504e5038e03b819b02ea0324146824d0046093c12880150752038c0e883d101a20fe4083807500fa0f1c481839704da0fdc751410784a2066c03b817501c6008c00a81d101a20fe406483a907a20a3400e824f020e09b46db80a5072e4a04782837112b1041e128819b00ee05d40718023002a074406883f901920ea41e8828d003a09341278903128606441c080a52aa1038e03b819b02ea0a3400e824d049e094400a817901c6041c1638efd1d5636f4136828f014a3cc4448839712f9041e45d88fa81c701dc0ba81790336037c11781090182041c3c6878f0ff60bdc071417983360934128807500fa05e4136829122de240a0bcc19b04a6093412782511dfa3c0c7519577058e0cc40bc410981920ea41f183d100ee066c1468253003a09341278251002a042477e8f031d4636dc16380a50322058c0bcc1b71205042603b819b051a00741268251002a09b40848eab1b5e0b1c05281911205042603b819b04da05d411780c9051a094c00e8251002a0a3c1f287fd0fea1f9c08480a51b7a372416383ab02f104261d483e307a2066c1268251032222440b18903131e0b1c0eb920b021226242a49476836f3c5c73f830d0b3d05d60ba80c91192066c126802304a2005445082c7115207341e183bd117a226c06888ad0de2155c0eb887682eb01dc146801d049a093c1288015036d03260648077051a066c00e824d049e094400a83c5079e23ec48282c71dfa3aac136829102ea2402073c8910149032603b824d0046093c00a81d107960f140688533019206cc45288a9128a206407392b31c0e1e3414783fc819301dc146819b003a09341278251002a0f1406488a111520b1c0dbcefd1d561c3c1488175912202946de40c98e120f2c1e280c90f1e008c0e8801501a201dc0cd824d049e037c062817482f3066c06f83d904a6093c13689031286519c94c895082eb37dc9048e0681cf066c06f802303a200540688077049a093c4a2881925662cac1488e068193008c0e8801501a201dc0cd824d049e1ff406480df01ce4acc06183af1c0e264414783e481cf08a4071d1b907ca0da448140c98ffa1fbc0cd88a1115a03244544077833605e40db88c907960f141e788ad1152226c4508225036601dc3f787fd019346fc91a4077836e05e446483c51152094c12787a3019201dc18688a728ce224444988b9112e148446240c9836e05e446488a103360f1445482c704a609447974077848606dc0bc88c911420f3c44d824d04a622241e588ad044a066c1e288a9036605d407380e300ee0754064876b0f5e076469781b702f22324450819b078a22a416382511e8107660db8179119222840cd83c511520b1c45941d583aa06e60a3833680ef066c0ba80e301ce07f40db817911920f2c45083cf11360f1445481b3058e22b41128023002a03444448077049a090c128836707060f9445387f7068e1f0c186830f037237d40ed81d51c320bb401e91a5206506e60db8179119222841e780cb113505d60db817911920f2c45083cf11360f1445481b3033622b4112807707b20ebc0ba839b0706225c4538177040105d60db817911920f3c44d83c5115206cc1e588a1075e066c16388ad044a0f64129824f04a205d445381b91dfe3d0c19f82008373066c1ec824f04a208041a0833d1e0105d60db817911920f3c44d83c5115206cc1e588a1075e22b4112819b07b2094c127835d02ea08020dbc1790336037c03b8343004600540db83cb078a0f3c06881b903b2088c47d8905058e0eb43be87f50f8e43c448a8761018e4aec3179232875b0f3c3ad8757122a24641ce860b0dd10bde16380df0f9e1ff417b422380ee05e40db83cb078a0f3c011801501a2076411183c50cb22512111c07702f206dc1e583c5079e008c00a80d103b2066c06192bd0ffa1e3c25193b683b306e40cd80df07b2094c127825104522294483899101860b1c1d78e131c0a08041a08175090a25f20dcc22f0446241a0dbc179036e08bc11189b90792) (ReplayFast.packedGroup 6 0x90c67b87330afa1cfc3738cb513a640a41fe86db09ea4fb464e412d861e30540a3812d067e4db42078cb4867f0c3c60a8081033204b469e8c9d0062051c654851b025629cc2dd87930b0e1964874412d861e3054018808103320d9c10b820b035e0d0465484d3186a1e4c3ca876d10461e044168825025a32d2040c08118390c361878c15184e01043ab412f861e3054265802f184e010460884fd09521d3434c96370a4e1d5a017c30f182a1704265824319ee13d42778c11186200f434b812b025e12b42818c2b182e108467d802f0dae0eac6c2412f8996090c67b857b1056208c3cd886720e64dccab640818102340a08cc24319ee13bc6be8cb5191204ac2818033032a053c37687950f0204ba064c4951add02060408331061a0464064830f0436085c2be820b035240a44e984fd069a00cc2e0833f051a42143d988590d621b5c67d860d023e1b54677433f819215f410b820b0352517c19f86bd074d0d366328ca900620654095851b0f261e64411886d095a346c2818448867f0c3c0648119061a085c10581a90afa274c27e83ad20520cfc6328ca9192a00c40ca834d0a36322c3c983ab0eda33ec260842119410cfe18780c902320c3410b820b035215f44e984fd075a40a414f829119f60fe421085070256419c3c98823095a140c19f834d1981141e637834d0a0d0eb62be90290d561af41d685c1006615f481484ab0ea20e9c1468d2f0f6a1e143198cc48ea30c2c10b857d0e7e15fc19c836520f6453c6408c790e23140c17c46bd848633dc2bd83c9079615d2355cc65195200c40ca851b0f261e64411886d21ca346c224cca1084233ea207cc9518ca32741a3c1952c6d0c36064830d048633dc6a3857d042e082c0d489d309de0d1c1d6c19518d90d1e636963719c10c369b68cd884af165430841198192090c67b82170afa082c2bd85870d261a6434b811903520c3481489d3032a0fe426484ef024644b412b40c9861e1ccc39f8387073a03241d686e30b0e1a4c1fe86990d2e17ec08c830d032a12ac1a383f98646344a1a3c57d0af64db4264958119750c362be857b190504661218cf71a8e0c9c68940c98da60c3c1218cf70e661cfc08c830d18da1b8c65a860323020322186cccb0c120c346b741198996090c67b811907f24ddc9c08d6f1ad2113c6c6411989960e7c1218cf718da06542698d3d270a31841218cf7270a4ddc10d820b0afe0d1c6b48d6f023227e21d6c6d30e6615f439f857b0dc6115435e840f099613442729377075a320463f8c7d0986113c0099157190d0eb612183ad19ed103e21085fb061e103c65286ab061a3192207c39d070e1b4c1218cf70e86086c2be857b00661704358886710de1db43db9085052233946778cb900ba4e3c144905900361124674847b081e140c67984ef09851af618783f927da3274064c03301910fe61218cf71a7a0fe46a18c89099e351c6be43f99a7a090c67b84e109a231d46a38d3a875b351c9c08d6b1af2113c6af40c98afa15ec68187510d321a5c1fc40818416085c0648147034e30941878c99075a00cc35e8d1f01021e0c3cb83411a5a04ac269814e8683090c67b87330afa1cfc2778340810300cc1218cf7025e32f402e863301020a7c0808cfb0b8e34a40828c4f203e28a427785031a591af62e18a731a5a4db469b96371a0903260648c72895700cc1488caa867b1af46a240c9842e1ccc2be820b0e7e06bc1a0824319ee351c696830f193215ec27a8d371a3e1a5c064870902de15d2187c32f19ba0c3c36d8d02861f1cfc19787330dce30741878789042e15f4105857b03322ae452d8295216633144408503067a0d82187cc1d03320c3c3c4832f0e7e12ac39986e71a06090c2be857f0db62a7c554860d0e223012255c32f19f6345451c873f065e1ccc372828d0f121e1c2658217183a064c018879f06520d8468e8a8902520cec0a78cc50f2a1e04255479f865e28e460e8193006233ec14685b3223a4994662479190a221a23c5c69906764efc82d8cb6861f0cbc1874789865e085c10581ae8eef085c2be820b0eed135661e8c3109aa309a3c3c32f042e1ccc2be820b0e7e1b9c3bbc1af13a516ee2bd857f104a1e0c3c38797101630d420085bb190e31fc991844b18f91d5e613918318791d4667091831a051d362be857b18424d4c618470f8146274a378c0a101461b562bf8aa7256a148451446bda11a04be019805b05220212096cc0d0d2e090c68c865900ba39c4256840f01021b54096812f01c21274118919b0b051ade4fe851d13fd1aae121936319ed196665485031a31146e654851b18c9167e0cb912c8ad7177c20f45578a06130492a932a8aab4e8401545338b36480228bc03f10e1141e633829118211306281909487fb1a5c34c83fd195112162be857b1a1e4d4c6af43fda6da32521fcc33d19b10fb601084c8878f0a4c64843af86ee30fa1d6c195032e30921d5c26b19a60a6460a43479afa13046ad4343807a53f21a0c6e713a50cfe68985031a150cf69a98cf2861f1ccc10590b284e7168c2ca864a8487090c1398ce884874cb4121430d842e082c2bf8147032a06a455342f78b96192a164c05b00ba3312139c44d19dd09be0078d1084af1a5c34c8d3b26da341a121c57b0afe430c1218c5d08ce35b2121c46508e2315a114c55f1fed)) (q (ReplayFast.packedGroup 6 0xc489749899be2365a366c6cd0d9216b235bccd10d6d26160e3854492fb12842518a2a92f7508c889496d8da20cfa4b0c6210b592576010818e92b30bc40cd83e10c420bf449340b9876e02e46a849558aaa16b24a8c7150e320cfa4a5c5cd0c9d251e04e94c2928b082410c811e9287193c37b85ac8dcb25e437247518db21d4249ed05d1c9524d605d8d88926739a4216492997760dcc550489d8bd22272493c8c50c9124766e08dc508a636fa48dc26b015212141ac86870b592466367818d0af6259248acd25085d244e02692e292170a240de89230439242600d8984920f013c33093a1120b03549e980d892072304b2d82f692031e0c3cb814c91ef0ab489d48ef816223bc90948f387523542477c0b107fa078c036844891b7063c10e48c9846a413a463c5cb0c9d23164bc83aa9183013c06a48bd857a22ce4598430917706940cf857a917306940cf821c916b08fc08e48b387063492458c05b0bae327a456c043279922a63b193ff0d1d0e463058763220a0e44453c3c7051522962bd80d491472f545d88373152922860de821c913f0184a2d489b925e1c7a068c01501a2225e48f907e8c3318647cd489581760872448c1c70a85223e38a84ac911b02741d5488b8412086408e453f8e0614fa407c80f269d2226397873d0d1920660cb8818825704ac61a850321d21e4a443c13b031d07de5db8a8703ed220e5ea836b177921ee5f08f8690ef3afc79d82e51f4921c62e093b890b73f847b848518ca21442426c62128d5212e4c5850e833b02ec05b819c86370c6c04e83d09093388c75d82e31e7120961b4826d1fdd206619d907a902b1c0c2a245318c2a14c2407d1eb26a513067738eeb1d4a3b84281812b0d2e4da426041c98392071401547ef8b8a4d323f4c4d525ad1f9e70e8f7908a23dda3ebc2670c9d1f5672e8f351f22112c7bf47cf830a05123e5c56912351f2610392288f5b0f7c0c0821c8f57055c0b388e28f5308ec078821c8f3f0e1492747918a3a149c55a47898b9626623c3c18303550c2647183088eef01b4034821c8eaf01741508193006202123a8c5b32be91d362e1915c8e8f13b461447438b7e45a239fc4ed02a243dc9d447338ec6576a378c0fd230d1bb605c821c8dc70e7437446d59d8a3eac14f8dda8d7b0e0c4b646ab8b8200f498f90f910de1edc9dc469f8d3e06640ca8e788d3f36c40cb8da484bb16f412e402f805e21ea035c02f00d5075601781d482ab00bc0aa41d7805e075a07fc02f01fd1a1e017966a800700bc0014659805e265a2ddc02f288115fe01787ca8afb00bcad7457b805e54622aac02f2add14b601790208a3700bc9dd4507805e56a20cec02f033913560179390895b00bc9d14485805e1a7a0e0c02f038111260178960827b00bc09e440f805e465a1fec02f20f90fe60178886878f00bc89143ad805e436a1d5c02f12650d360179074868300bc84d4135805e04d219fc02f0e8d0876017821c861f4bccab8430d96a22d2a164cde91bce11b46cd4243805e55bc9ef421b81661eac6c442178a322a62105c20b0a4a147c5a3420b94aa146452b413792f21b9a096c5b30f221ac2071c3b5062a14b2064c6db230500be0648cef08c6038c064802f025a3164620412d8996038c1218cf70af632fc636402f989600bc67d8217019204b41058cc4805f04dc017842519c904de10b80c900824bc440181210eda090c67b938b0436351c1648d5f026e13046614137848633dc6a3938b1abe00bc0218743049e01943d281190672551c68781370aa90b26064844b19dd086e0718c6c842f355c071cd0319de0324071844b0436121406486992c6e149c78440e3819216fc01f84ed0802200c411869714e6085c071421b819233bc2318461265a4e2c62e405f8d2e017a10bc5211e11082e20583ff085104b6ace80c88233019415791f4819300bc1218cf70e6615f439f857b0afe33842118049025a4c8c8ab842709de33ec37180c91ade35246ae8d6b0dae140c9b740c98232086c10580c902390466399873f19c200bc21386e319f615fc5148119025f1b5c51640c9825e032208cc24319ee33840178049025a455c27784230232356a064c7330e7e33841218cf7005e04b421386e319f601248ab84ef0afe15ec99187430afa1a3c10b84e9078e33cc66285031452027c60285f10191085e399873f19c200bc21386e30de104be399873f19c200bc09684270dc61d0c8bc868f0de104b6670802f0846109c67d812d1ade35246b6812f1ad6002e2d9800a825f33841218cf70af613bcae6856e825b338401784270e661cfc37187430d0e33ec2bf812d0ce6363436b954a825b338401784270e661cfc37187430d0e33ec211857d0afe301495b86d71ab636342278d6927164df451a81198a0635f2064c57d0af615fc5f98c03092e10dc6ae4081a0a6358a017c0c9010200bc6134081819202041b38217041606bc1218cf70e6615f439f83ff187a1b9c36d89d30232351c097402f819202041b38217041606bc399857d0e7e30f4373802f13a504660648c3d1862135434b830c819302041b38217041606bc096829b061e090c67b857d0afe0cfc265819918520b246a184f50232032455242c9810204b41649304867f1cfc04083670e661b9c3bb412d861e04b46328c1501020d9c10b820b035e) (q (ReplayFast.packedGroup 6 0x3dfc6ec94d10faa444c3158bb9063e3d7c61383311d2a29a40ca874c80e7452426089bf01c607142128c2d218e01cc32f8873185a2224a68943b18a101ce0e2842100e513060e284212c4601ca0e2d3b300be18042fc8c2d01c6431c7cd8cfd11123b0c7c38073009e109c2048dd929a2145422c814b28be11ec1488f911e2a07149d544598476476c524407380be30b407190c71d863e6c2fc81011efe1f542e1845f20ba3e948eb81f1039a472462c405f80be30b40398c0921161d840789203084a038c33093a123ae108432087d5120a18ac0258a692a562acc2938c0080e7017c2fc8c2d01c601cc8eb81cc80e7017c03980e30162109c071804f0bf230b406c81c5a7a60732039c05f0bf210ac07180b1155a21cc13580a9049e30b40218115022604643d2886127f61a3448489e70ec20f4202fc601185a038c86381c5009e109c21093b300e631fc204805f275602cc7f48443046e169c3e5811e80bf013c20484cb00be113c2328ee9230213bc2608e7a80bf013c20486370c7e31c47718ea71d5a3b941f880ab08b23bbc8c084ef1de639f4776803100bd31fe8a48c2d218e26fca014073985a0714071804f218e0b9403986a308ca113c79d8f3718fb07c48e3407381c607140278601081230b421084272292431c12880b1137e036444494d125ce01cc8ed802b18f231f42278f0b0522517a63ecff117f131e66e8844f1ba531ce3288c7c838b30b407190c718e6071463c4c7d9246315263cc461183107166399149185a038c86389bf038a595263ac41d00550716639825101c64d1c0589149266a52f44df81c5020211842278de7211e3c8a0e2d62310e6038c6168043022a044c212809f011e2224973802b038a087449183a711023d9c7b2847b029531ce61680e3218e1a8c8a489bf0fa92a061e88323150131464f18c5098e3370c1728db298df247c0158135035512ee1ef85ad0d9a1214a6940e38c12046c9c6862504a2222ca6793fb18de109404f808f012e45d42fc929713a631c439787310ece1d844f1811901e219641e880e305aa0b4c25d85ac98e3422c34681190e7a196ca35836498df046c9c686250c321e948a489bf084e394a173ce0105ce3aba636cc4919fa0ba46474c6787ba0ed41d68336908316444204c658882319422142db85b60b64632c5930022036a630c329065e0d8260ccc191efd31767be8f5d2c6e3a4a62ccec31e2a2f346ec450d8a1a13f262bcccd19fa0b9464746a18d4213f262ac5dd0da1314644083a701d125ae11d896b1645313e9619623046e471a625c60d05850d0e2eb8342987b4d0461e4c418c86191449789ec987f1c5430e864e985b489461691d7014230fc126804d0c1a4fbc4a294d10d161fa42e6832f29d628a43eb88cf0b4630943978986987f02849128c2d23ae183416182bd24e653443458a2904d602a43f488cf286d30f666692cf189130ee3f384630896388261acc9b010d30ce2da8c318b623dfa616d2b9244a4b148a480a1185a0ab44d64c2da44a4ae496280a10c42183416196690fad30ae01f8e76810302046424c2786c2305c397873d20713096a9182c2984316f47874c1d832e06646d44c178d9a0d8260ac6cd242d267e109964a9313267c4c44c118b8a193a606c215041209c4197938d034d08e63b3823898072ea415c49c993920f425fcd45f02f22fd625a8510911f223cb064bf3a9a206a259bca510a3e2cda5f2d5490ae9223e447919097c3023c9074bd5835a2ef60b5830c976f012c0d647c98476027c90180ef01da25ac3e448759dba49ca045c08b012a458a382c5bf0b8621d477d470187761c043824bb189fa3a740fc4ba98bc214b24b5c16712d52e66310930b12f21c6437349ab809626aa0a9c19302a52d460f594fa968f02c4a0a933485fb0bf415c4b2d822209c409e4b2b8d9e1af2580c5df2b352bd63a082150a292ae6316898a956b057c0154a878e6e2a1a05cd2c101724d04076821c81a3314c0684391857601941c84981819a3f0c4c04391857648bc3a0839095571a1c3244aa5819a2602548c6dd27790ee631483b8950f18b43664a818e0e5022539d2c10c4251cc0eb4a498af60362520c3df041a084ca678659258a28aa4aec01912b928e60ef857b186603fa51ad15105150ee61dc82da94570eec1e84a298ec2027434748f98e5a23e2356c4e90d450c36356830c93231ddc14147178e2e26424fcc6a9040e27e24fec383058527e6a39859b0a5927de8b682bc93df190c3b086450e2a27b6366833e805f0c5401749eb87c20c0c82c806913a927a6034828892130a04178819b07c20ed416983b7124600ba430c01912110fae87a8432871b1d941f5838d10c2141a4f3c0cf121522de01f88b693cb0f441da949493c756341b146eb8d8a0e1c37549e18ebe141a4efc2f103360f840788237229208743bb82891246033ca6749dd9cd210a24edc36b165927669b28c39243d275ea388a5c93ab0f1c14449c986460eea484c00f1211270e92e86cb0b59085e10b8a970a3e2f5a494c92917cd17b620d85ec842f149410b49b98cc20bc40cd83e10c8a23124dac5cb211126c611689f6935b241c21947058e0a16b24d4c49b144d26860cc81971b55267e6f881971b1d266e20a89d2932f0b5c2d649958e0653724c9c75f2b45264638d833e931f) (ReplayFast.packedGroup 6 0x2e0e1d38acfa52e2212564cac9159e14645c14ac995922df25ddc16702ae00aa5c3c0a9170e0a541478c1281731b0c05c4b138a3a2c4a5dcd57916e20da45b44bb7a38e18b25c3c0a918460a4464b4b798a3a57fc5894b2d965a2dc41ba8a6e965b0ddc1bd8a6281d72d840758b76838b06f40e24631817208742dd94428a6b2dc45c78aed170e18c429a4ad3961a29341b58b08878f02a41e34acf8a462b2628e8b788683166c2d186d1068105660ac9466956710c403781a88103221402fc05f185a020454dc5cd29a929062a6856115a528fead8841e838f071cae249df901a24b24eccb3d06de2eea46dcb530a3e297229ec4ff09fa078429e85748173103c46d408181725904040488784da03aa0bac3d1062a5252040c17528ca017c04080b9110e511c61f4887817202040ba805f110e046c4ec80c104220f7410a9341063e0f4413891db24ed276602f94d108b310cc93b804f08b126d62b08559159d0c3e18792e482eb05d404080b9136a0f7c08d962b24e6534448387e913c6017c616957d039a59c434749b5810202e42194175810202e40ba805f136a1d9c6648fc3288e261a0bacc2d074e05d404080b90cde04046e58f6f1d6616dc01980e309823d947348f04936b0f2c04080b9185a0e9c3b08c2d02ea19bc0808dcb1ede3acc2db8033098259a43478bf71e09061e0c38bf48bdb42042d686cb0bd921762ba885d0add260651f8fd708c638fa45ac66121d91c567168ec505c63d02165ce1b1ed2118c7b14081813e1c5443a80b911f2044c08a804300be30b4337808f0596108c2e593b31872221c7e188cf136a193c8eb85a30cb607344c3923d0e6a08743cf863702ea176c7b48f051ede3acc7b38f650b6e0202165c05f0e2a22d432f8c39022a21d408987450cba023c05c88f9110e276420f8981243e0b2a4ecc0b9085122d638a808f10ea02e447c8113022a010c02f8c2d247a1a3c39a8761043a3f0c3cf8175074e3da47b1844b08be3d9c63e8f6c8f3f248c32c93a107a20c545204715a8ea017c38a865b01721e7c2e58a290c9d1e7e38a94cf0cc230b4876873d13c61c5432d86610f3e22d4a399633187621223cfc7150cb6017c443864f0cba1e7a443c0b914511c5602f8c3d017230b447c962b299e48f434787611f86233ca3a808f012e1c542c985cb110e1e7c4f1920123ae03c432c83d105a62594015833112d6555ca95899a92d758e42cb479f80be172c616817507ae0e9c3cf8e1b017a2a6a443c05f185a02e4b1594cf247a1a3c3b094750e2a172c21447cf9c463de42368f968f3f017c61683d7224a45249604715919e193c844965b2402309a286d5951bed02e630480b887033aec7bc8e8f2c9e052e75d8f0d051e3da205cc0b928ca052a05cc14b079202e402f871502961e7ca68823f07b6292402785c50c9e168c61f834d0d0a233c939808918724f8c34183810a1a1b423cfc23f07b6017c2e2804302261e7c06681df187e193c7e1821d069a168c639479f80be1a140448c39047e4f8c1ed84270086017c34185c510ea30fc52480d9069a0d544ae850d93b20b2e2ba859682971c5405c805f0b8a052c04f94d1128a0b2c0f58c3f0c9e233caf1834d0b461e7c36842cb80be02e438a814b013e49cc4a294d10f52458c07792c5047615ec2e28c3f1f8627244b5414b8e2a02e402f86830d0a171461681010a1a0334067823703be07c40f58c3f0c9e3f0c46789df0c3e0734b118be10056048c3e794d1128a0cfc56483390d9e107c18b82cb1566052c75f844d1d71052e0198bf90296430412c82912232221c83d8f02956737542268dd085973aec6e98ff11f3a0b2c7ab41b183623732443cda91cee2f3473f47cf81721434066871500be3f0c06782370b8a193c5f0802b03be187c0f581f10182044c2138b2d15920c5c3e7450d80be02e438a850d24e60f442e28c2d020230fc32788cf211227241dd965b039a0c540ba8dcb1d663c148a98f728a1b017c02191c70d0a1a0c213811507a20f742e28875187e422496b8a49063e0cfc1dd835b110e2b2428685788e2b0f2c1e780b900be1c7443a87150c861a0c34285c52ad24b5c55994d1128a12b419f8c41129a262c34e85432156588c20f8ac904762924027842a959330b41d381751eda3da42268f66956702e402f9569175a4b5c213871d131a165a445d2d7228502e602f94cf111645f411f80b90236109c42488b5084a4ecc0768bb69117222c5598bb91591309e4f183d69773017c11b811d01da212408d84252766109c5dbcd8918752b2602f8c2d0236222c55993af15920f42565ce1d1d6a0b8c7994ac98b8a30fc04f83bb062a0f5a559c05f0b8a4222445c05f1116046c34186850e3a1c54256833f013e10949d983cb00be222c3418685185a2acc1eb86cf0b423102559c11b084e4174928405f80be1a2a03fc03300fd28ae56b8ac906da2b2a18fc1eb063d01be0378183083d279e2db8bcc92131c5c8434363ab160d8a482c135027a13f2458c3d1062a0eea439d1fd1d4518fe17282e91c2d038e2db80e28c6f08344e480cd019e18da071c03301c518de491891f074d130614c88b0863f0cac51541c583920f42071c29f2889017e304805e80e72edc4ba405f985a038c863805f1d8607142128c2d0842017c30085f900e6093c6048e6923ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47147114a5f94be3de42378f9a94bf11a42318f7e935b26b422f84651f9128a65a58b3506f229524edc495021127661bb8375155120562a389a31029270e2a384ef102926b67ec8fc508d63f5a4b5cf5b1ee11f264c087c908ce38e24adc5550a2525365a58b271669231699488c491a7517c0bc92e70a261074a0748d19fba3f1c2308fd6827f04fc10e48b381520a5460d47eb81520a3c64747e986ea0da454247c993023f1a3c4ce3f08a23f423a5c9d915411aee4ed8a5c8d4352ac4a44637a3da16b22acc5a30c52315419f453d8ca2144a29dc637220514d629e966f09fd0f666ea8f1105223afa045c6a109fd02062bc853b09f9017e2af855917dd003602f860d0019017e1ec8080801b022c02f800d12421f2404041778932060c21281ae810305dc5148080812f19143b0894d125e4972040c17716c2025c8a480f12902022c02f868b1992233c3c4808104ee5092040c09700be0204a1f843301422dda04bc09702ef2d84045805f0c1a509204bc6bb2c5614d413580a9049e2d8400693010e96028413e827b29a20b0c08d8c25009a0c5c627879f012e53445b0800d2602017c040943f2a9e4a9c5828a651bd606640bb474b8d1614d43a5811b119e07323a5c68b0a6a233c90046bb8a6a1a2c13580a90d760284a68811b24e6233c3f4828a8d77233c1424535801a53045b086ba88b30c64457438f93860cfa006c00d04d602a422c823b0a6a1d2c15582ad071e458c939868b11f203c445396710a591d2e006845912d60f6422c453584d602a403292730eed1166006845905560ab408d89ad001a12a615682ab1165116600686bb0ec60e1c1ce961b0fd50f6604f94d1128a51d422c868a801b0f64006808b00be0e6c58c823b0116017c04f94d10a4634d458843d9873e0032044c3df0ec23104346400d8e9602248a4860d0116017c5838609001902263a58088812f58ac02f83d900be0204a1f92a70a2612a429385348113452404b89f70111025e04b874b87061d2a08ec3df023a221e32c8a488e970e1c35dc08b00be50921ecc88714c507064bc934482ef297c5314097a2920284044c08b00be2c1cb20800d8116017c1d3800d07960224587400d80be022c5268b0902ee0f6458c83a70d760ef41e583c916162c6c56286f30e9608840d9800c81170a3404b823b11a60704468895b170e2c8c2f0808b28661ea44d5919c8f53580411d87770f520a1a591c8d311a20a3404b81c112b64c045b0805f15364ff45dc4a9b87ee3aca4b5c5e1047655fc901408b849e070404b828d2286003c00c801b011523460e080970476234c14688d1218e0ccc8de48d191a623d4a688097047651d42bd823b2a1a06a20e0c8d3012e08ec14688d115360c3c4b581c1260e0604a19832d06c1070614688d3012e08ec42091d70cc203c490d90c5274201340e04841850a21041414a9b812e0e1404b88d3153603c48b141c18382036254dc8d1051a09ac05480970476234c939899091a3234c14688d1233d25ae8bc896a951f19845fb4a8dab0636ba4add0c7219e045c4ad496b822e447c4adc0511645234e04f809690eb0cdc1e283208c6f1cdc4e143638176110a0bdcb6516da57dc5af40eb9cee0a4c73f4097951a03ac04b876107be0274347868d02f617e42d58c4082f71d8402f868f0d1a40e42fc864312b6149c46940978c6e198404b811b29a21974075828d039a197432d873d06ca0d8c5478253233e18042d640978c6e1cc407594b50c6e21d4a67865f0cb63fa404b8683084e1f5204bc875299e025c31b8661051a43b439c873d02f62a6a43ac6370cc20a34876873d13c603aa3cfc0cd019e00aa31bc79f0c6e03ac5468421252e020231bc63710ea475c54680812b6e41743ea48758c6e22243cf85f912d6534408d80eb07be49cc3f4828d050e278a31bca8d0f3e180407583df0d0a193c34386cf010105ee546828d229203ac4f18b4710ea18dc0bd89c892d703ac546879f00be109456748d18d1645e408d479f851a1e7c345811b22f2467c2188433120e30223cfc68b119e017c4688a8d01d60a343cf8097011e0f7c90080f10cb21a2c8eb923d07a20b4c01590890d16596c47c85cb17ea563c4b54bf580be523444248d191a21494406479f8d1648f404b808f2c5623e407583df13c6084c3cf94ce951b03ac362845481d72d84075828d0ece4f8c81b83cb01122a3488b833107920cbc5fa8ff100be29925fac42700be0204a9d943e951b2d84075876727c648f41e583c906620c8cb15868b00be2214a1f94ab099620344a485cb085213f427f850b2a9d03ae5b080eb00be2a32075cbf5051a0f8c60983a71846017c04095b7287e03ac2fc8761290203c484588e1129903ae53080ea98471d8414696690fd62a6a609cbf50c1228a25facb6100be29841468885287e56dc0758b77a90203c48a48e6921022ddc30085f913322f86a0d88890a292dde84080f129021a2c21488cf0f1107062c885932b22506c0e082de95370a343458a9b0bb529c630488a894c30dd41b48a60910f221c5388ff694cb29942938a7096c31d8c304963e94d7058cae84a65892a2dda52fca5f14ca29ac3ae823329ae153494d4a71892a2992443c55f14e103ae8bf87f50f8e03ac293888714bd03ae5b08b6904da03aa443ca65110e298255cc7371571) (ReplayFast.packedGroup 6 0x2c14ab948ef8dd6108c21380d102120124052806300ca01844888be721ea23ba4a3c4511f2123be4a3868111dd251e9908015184a10fc94b851108860e9c277957307960f2458249118b9e100ca0681790942564a084c6eb21ea0422487c6b7094a3012323c59b2cb64802084c6eb084603442e5890f299e023c21381090dd2012483c864b0c8e166c2d3861f240224442ed8bf8921f1bac02480a500c2019421184270b96042437480d10bb652dc83c84911936325a084c6eb0846109c2e59321009203440848947011e4f74a67947b2b8e1b4c2e590790c96169c30f891102be0c8c4878a43954e128424a8a429953114475c49478dd6034402481090846109c2e593dd014a018424886d320f20c8c198897d121f2124487410981a251743758423195203442e589472b8e0e9c94b9079170630140848848997b388c7c5845b1f2d32a63758423084e012406880a500ca51741d39297184932568138e388dcb1d7c3724c7fa0ba18925a3d57b1efd1bae52f8c9514be0fcc37549ed87be27b2545c37506d22a2a375c6eb14bd1bc67b18eb319523552375c0d10de21f9c853864d168e0b2c05e86ea968f19343f382cb1b12429c5a392c10dd731fc59686eb14c131fe565884908c6117c38e8e26968f0f1494446f18de2325452f46f1997a1bc2400c801067d1bc652f83310de231fc068838718b644945a34cc198fa19325a3c32321e61b4c534864d0e1202741e2871d079e0c1c920925109fe2d1c853803b08024d1440386c310b2121c2d486b5019638b263fca5f07e62f9c378838701a2297c3f38d89197e0cc43f38a5f0da619344df8709064629a45a395ab18fe457c6164cbfacee4b42378c6f1197b0fcc52f4c7f9aaa37dc2318eba8de3297c37880d10c9a0e9c1ef833118fa1c7436784ff13a51bc652f80d1074e0f7c28d83a717ce31fc00a86f10056019c032929711dd1bc60228be70de210a2648ca2513a51aee35d874a95a71b144b241f5843a0bec0fa4a6194c22b4a01dc04100752f8e5f18a5919222ce25f1d41d17c532ee7b88e1b1ed23dbc7b28d751d65317662e82970f4131767498fab032e31723d0cf031e0e39fc3d08f1696c72a9c5e9837509d1298e968905c94c329845b1836f14c532e6b308336996f56d4052490f9d1e3aec7ce8f5709ca243a65ac739013a2722655cfa91d2a3b0c1a18f1496671b0ca3d92e7299e2f9a592c673059f0b3c76149dd8f4a2772509c4a71425095e2ce8256896f12dc29f4a5394a62c941b58b32948f3dcc74384ed1ec519a65238668995346ec7b94afb9c363dcc7b195971e9d291e27084dd1ef516a657d851f148d137e26f85a909ca3e9a652cf111f460a4c75f4c8999123df2084c49b021132866dc8f6f0dae3dca64fc0d3287d32767be8f5d1f561cfc7494c9ba842594c25394209933199c248403b807637da64bc8492b26509264ac0d128b9191eb2d91df013a191a648c37916b1322e7bc8f571f3a1cfc7474c899e0e0a4c75a4c878e7e3ac2641c44b1ecd0c1698c8065262e03c4182451b8a3654ca640c5a32ac531fe009912698fb02744a848058b6a20142004c7398e631f476c845b1bf131f622984571bfd31ce6fd8ed508da3ba25a3cacb168d23be44286b728be031c286408b8116274a354c6a911dd26f624b89bc83b70e0c0ed43d389360f4a4cccc59133131c60f593e69373190c4dc49f985f627e239fc03f0e7d1e8627687a091bb168c46e494198b22502459c8b319b51fae3f58cda98b3520400a4c518a7213bc2c98447004216542634c4f8c8a190c00680150b590f1e13583c693f7136499d461b892a27ea0dfc235037d146e30d851a92cb52fc4b24c3b891e3022616ce771d060b8c6f740d1801a2f9c9e584bb2c5603441f9800d17ce005461684230092029497380652c8200346124c2d801a2f9c616865f2a3a1f9a616c4bb01a200345f3868f0ec610a403380a5008a1bc63f38d892cc6266a25dc00d17ce4f2c0068be701a2109421384bb185a1bc4341848b0c3e0f2c6084c2d8bf2182434185c5001a00541d380890c9e309e30f87e6897700345f393cb001a10940688685097642cc1039187084e2f9c378cd890fcd12ee0068427084a03445f385f90c121a0c2e28685001a00543f38d890c3e1bc425d888105953096a2f86b70946564a3f3cc3b0fce3e2c22b8e22850341dc140949c97cf00448c2457b82d62b22068c68b184a2f9c04c8427001a03440d2819f0af60352068c00d01a22e1e05987d4932f2e1c6dd8996984b1a2c611c42714bd2c4e5898b18982f3ad47bf82e91c39304e73b8e9505d237ba5fad601000605d25f3c00d17ce2fbe0218d1101492cb65968f1e97cf1a2c9c684250c021824006801517ce18945f78b830ece1a344a48885210250fa5f7c68b271a2f9c3128427084a18244448bef0ece42cc102851511092fbe312868b0c12221494b8a7b1c852f9e3458427084a2f9c378893c97cf26fc72549ad935a11847e749ad9fa6112c7ec48d1935a23425c3c38512c915eea8d857b16ef1cd434643af875e2ecc1b88bda96db1d9c8c741d7816a075a5b2d0630f571eac4cf4b479f023d4475a890f1d112c9e2358f9696471d543a78be696170d84a5f89229543305c127835c8a8b151c2a28a6589de15e2488c02b012a244252fca5f1c56)) (q (ReplayFast.packedGroup 6 0x12ec2138043120a00ac4c6879f016217ec30181d513a20bfc2f286c5070e22342b293ad0c9a18b217fc6c3111a2da20eac8e10bca0e1c22c40af81a2109c0318043049e4c640328119026a0294482802b117e02bc17f93ac823b018c08e8115822a2fba09ed6090b8a223c38c8648823b018c5f7808f01a212ec08e8135084e010cb049533023a581c09e81d50faa02cc1aac3c901b107561d38881206104f632c8b86826b083c08981d4823b0f6c1ef83a7199503460318135192a045497781350dd20cc41ad81350da643d406880a918d633e41a18c8e81a304d41c38423192a018c0898115011e003408e804327ba501c09e8a4927560364ab485e5041a02c436180d1268a18b42a287e1080617b209ed0f5001a1b4c09e85a70b32192c20483cf1956132c40685a4827b033487a800d154a1e7c09e83c3274a07c41e784fb0c9a121c1aa92b08c8f19cc7d2435b826a0d6c3744531a832126c529435b86620cbc03180c104e204d41c3835b192a045402185310bcb03644ae8a488a63010c3619345280e036405780b113910d6e09a835b0a5f0cbc374435b80c632540668c7700c6325408a8113011e0474638835b018209c40e8800d14d2277c3cf813b193a0f3c326835486b710a40608271154a10542d38fe911fd0d561058cd1156d0d3e0f281df04390c164238c08823b04d43748063008601940528113022a047418291250162166ca0a82de826b0d5409a834f00c63254089842300860f2c1e4800d0c9a43d49d580d9091a02c41ad86ad28490d6e326959306b62c947d48449889e3e3a1adcaa70a4e4ada1aac135049e0d3c1ed8063192a0454047835b21660f2c397835500c6044c21190f5022a010c94b8521089200ac09d8b0a88930034058945f110a301495886a301d219cc974435b869e0f6c0318c9502260454047804306b60d5681b9316869f018c64a8113026a108c1a78355001a43d42ed844911023dbc7b48f651e0a14c42978f708a6319cc6579411109e1404605452f843612342744449a52e43d42ed945e86ab093c1a78ccb00c632540898115011e003409a804321ea0d544409317060a44947b78eb3197e02c42cd85d30b6e00ac48182df1fd204f409d8f7107523d9c7b585311e9d0d560318c95022604d4211824f011e010c1a78ccb0cb24eac246929721ea003406c80b106aa22143518b6301d10d5600685cb0c8e192a1a7c13508460e9c94b8063192a0454047804308920e9c1ef8a4906aa14bc1d3834f0672003419885e5074e4a5c5c185a18c7a3012297c3df001a3302224c3a707be018c08980430b4219621adc24f06a2221a09fc73d150d04d62978063196e023c1ad893b262e24840898115001a24c41ed83cb089204d419a85db1906581409f4c8380c600344c68b698c9a1f52498c881126124ee089811507c2112465d493180c63d8c0f58c828a5f24842978063196e044c1ef808f008619644988cb700c60454089835b07be04d4047898d001a1934492c71d0b2d2486198835a92174fac1b78b68919b12545ba413f924224ec466892506e603a209dc13b027d0d6e1ad806300860f244858b8699a32c94ac94b87970e0362645c50b0851242e1ad8cb707961486006864c86b7242c65b808f0a42018c1ad88811ec6320e7b48043238e320a4b5c5e912a210321adc90b196e023c290835b1263018c5d69569131a1f521adcccb00c604540219179001a29243268c7d06b60cda485ccb7011e0e9c0318043022a0f7c290800d175a2924ab4898d06aa33043ea411d849e0d4408e452180c6010c0898931199603340e88115001a0f3c1e1864d121625ac29088811ede3da47b886732791148665385210cb125ae2ed8329191631744b5490b849e242c32c859b05be0c12498c3a707be1964127825328ce07c4273880d0a4324ec46685211261332e1ef888119b533165b1896a996f018c0218cb6992b2fbc0314149a04e052464a84531c75330e9d385a32c2932ee18293d6992f13f427f952b0a724dea385cc971c3a1c2c7bd4c97992e11ac2368e2a992f3e942378e26984b216c2434bf9876a1892313c6532329188e3118627075a5822599ced71de237f2567d63b09fd2006a8e8800898714e42614a638946128450649d59ef23aec7ce92c91d1d251e1498f169223141c4ea490d921a3c0a469cbe509f91baeb04953282130f7c362868681a34d1432640638dd643d406886eb0846018ca67947b0212244421388d3017a189467f86e9070e0c14ac9850d08d20b3c7d448d381a21bac2118063299e51ec08489110092251c204859311a64b44222494780c6023c06886eb0846533ca3d810912221b4c02484270dd20e1c9ee95c720ba111431283050b4e33fc015959302be32ac234850c9223042422e40d192220424068845c922343d437540d182121bac211842701a2244447786252856128464b491180c60424375842311de1894567830491df298c4df406381a21bac0248423084e0424052806500c2018c00a8b3321ea11749ee849120ba290c312959319fd234e2c9840305ba1894243445d88ba234c4a38e2a91a711a42278e2088bb388c7c5845d1f35018e3758049014a0184032806317ce00540848423084e034448888ef21ea4c842ed8cbb28be234c340843f194e1444397873708862204277871f0792) (q (ReplayFast.packedGroup 6 0x5824a11935687d30fa4074467992221ad48a145a990b60fa60a48051116604f436983e921ea431c1948a4715f511de2fd90cf001e17148a091f52bfa084c4cc43e98b8a0144459813d087e05241f480d2887f09445cc43e98b8a22cc09e82ff8c9a09cc61f94b7079e27841f441b3a52e211a0a4c33502921ab20b9c30508610526af98149087e05ccaf880e882e757cc0a4843f10b505260b9804b03d64b8caf9814901d105ceaf9885b0293014432693ad0aca0cd41e787190d5e0f142fd85c525fa1afc826833501a5007e883833500a20c3c00f910680f704ec190401f803e149429381732c1201eca06888d18020f3c1e2847680f701440b981490a4a149c1958f631b963dcc7a7807b278d05262e384f5227605220b9c051003e06cc2d482ff0bf6149433c81eb009605ca33cc5a9065614942938afa82e754bc0b984352c4236d408e863b156d0bfe195852702e214940748afb01620bfa2d4c5650656014c0d9801f0bde17ec2d486c52cfa57f483b8b0b29a6239c106867902de0f4416988b08b5317ec02980510b522a6c21a884703d630922d4c16f09ea052414492d710b506ce0a3801f0a4a147c116852700a24bf49d6875f0e6e1b0c89a854903de0f2c1e2832b036613d43578afa836716a45eb8bc70366548200fc43f003e441a35ac7651971007e00f864c8cf3149428f822d023a2adc33c8bd68293364c2c0880d1d9d007e2e292fd0d821b0c35f8737275a149428f80510e3a0f2c1e783c50656413400f814917ae2adc1c585a88293171497e86c10d861afc0b8815f2a66429c2d38148803f1d7c38485250a4e10849c990a709e61abc00f81d910ce208c35a85810f111ad67e58fb521ca3f52357c8b325ae244454d46ad861e014223bd4f905be03a221fc7e100a110d6a7c817300362b4c14443e9975a21d21d9d34f09f5076635a85870d5d05262b284f7099220549f78148837730ec8a7405180a206ec0ec8ca114b50766028945502f2517c293843516ba076431d864d07d20ecc4d04435a8be0fa41e78ad687d3128431e8561134e032c4e686550cae20ec5a18b21102e105482b843508ed0766116852700a251540bc8b5d0c7619344e3899d1bca20ec393819510d63a6c0ec83b382de2b5a0ddc05128aa06ec52d83b30db61bac31e84a120250ece02894550dd618f42508fd8837717bc028945502f2149c11681bb0332065c375863d094236ac33d816f10c62b5c41f856129dd06ee02896072c1251540bc945f0dd618f42658de5032a3a6c0b890cf1da230a47e485c7084213cc42540518dd201441d993cf14b2147c2b293ad26522d3c36192fd067e2d6c3b29419167251a493e907707d22cbc5e58b5506161fd40dd90d6876717bc1d9870925fa1b0c31e84a10cf6218c432883f0ffe10fc1e58b3723ca0f3c51d443f894208b428f94ef0ac223fa1d9c64d0c7a17bc02886d30766040421f8a5d09421ab46f68865010e1ffc3c183e90fc60dfa21fc1991bb10ece31e84a11bda10fc0cc83b30abe2972028c0510dd123fe46d83cf15a110fe50689f10c7a08b428f867b1416218c361883f25fa271c5084051924e180c2f78051084223fc21f890314b110fe28f8903279e24dc5a78405124257a4a3d843f168213bc08b90c3200a2d52481c63d094219ec7ec8d2710ca1934a5b89510ffe0f2c361917f166d23fe50689f10c7a128428f8fd91a4e282c32694b70d862542028c5ef120a014452c863d094219ec7ec88650c9a1ffc1e5917f14a1014621586030a3e01445a786c3082a4bf427493c912050146292863d094223fc6f08c29032a0142482ca0d13e2147c31e89051415249e0808a631ed101467668e9900a2036a490d3ad2b8d241636192fd0942240e3268fd891ff3f147e484e9214e52dc3e648e182e22ad245fd5ff222d224e006801524de197c20a8491030e10ac07b84050055223e80b84a72b8e28123f0c7e12321223631d8f708cf345fc3fd885f0fee21ac31d86ad0cf2160493d48878cce1f32439c77723e9211e734941b28f520968378e690a1e14442f4941a901b378c1488f1c8fc3178454d47c98ffe0fa2356c63b0cf51966aff828318120a140c5959a8c9303c4a39463184661954a7045ed8c7a4f222f2c7c913023f122d2c667091516662538a0e8a8b128c24a8a20897f128c35b44bb8d8602743af8773067d116622c849b153911665e8852515290d0e6ff85811bf90bb60e289c883ab17142fd8926826b1b5c1a1411da1922fea068ca09169a1bd459a40cd9c062cca05cc0cb05d902be54c851d153d023e247914e80c707a40f0821c804703440318425084e17bc03a90c7023a02bc05c808f004620d408a8a6925de224c066411583d6570a066c19b134a24b44128982817308643a2821519be4d1c248947b090e33b462b844b1872339a047c063022a047464a808f00c604d406880af0bf6180c2138043019a2eb4524898d041a07544bf809d111a278405c41d58af2165a066c11d192a023c031813501a217ec30190c70976109c02181bd154a1e7c32c863103e2146c06686230fa9033606685ad097e111c3ea40af80c60454265811d01a2018c863842700860754057802305fd0d6e4398f1485ff036463b93e683ab1b4c66f8c5f191e010468093c719ad02be0318c950226023c08e80af01a2) (ReplayFast.packedGroup 6 0x2a0a017c13d003e029c069802f02f2274c45981490c0217e441288bf030a18940e7828104d1073e312814905aa22fa0c2c661001a005434281cf12a900be06980a7027a007c006801504b2517c45981490c0217e4017866105920bec13f831f0b5a1b3418c9137066e08140c2816f02e24ed401582d307a21d84620897712110c7e310862b08b90bee33088810ece1564134402f8bf218040068015222e0a1c00c806d226e16b416482d90c520f0c1de83b7048200ba164c00d097e2122134c8812b224bd212cc0d3014e04f400f86010bf20964134831f0686209417d84b313323fb436d8a5b03320b221a1cca720c643ec440431f8c0217e4134800d002a052441282fb096616b44cc82d585ae0b5483b86cf252e09fc19589650842015a16ac8f1110109a633083e1001a00543129059039e084c31b4259803e180406980a7027a003400a88bf2bfe0524440876721660ef410291ed12920964920868c84b300344498245940e2122069c0a7027a007c00680c101a605e44e988b3029218042fc8825117e19849d0824505f61aa419b92a128464d3c1ab8359293a0cfc1a783f90ece32e2122c66102f2003482c8fa101ba081c9da940b06ee0dd44ec875d13fe127490840d3814e04f400f800d01a6517c0a4826f23ea19849d088c1048a0bec354831e848b003433093a1118217e40fac8d50855034e006860103ea2204665906f2bfe1b3c94b8ca7050209fc1fc842101a608e69f38cb883eb003411c40d3802a05bc0b882411231029e09e801f001a005466d8eb31ee6170406986010bf2029c0bc89d31536209445f8661048a07d42d686850aa9091645f8661274220947b98cdb001a168c0e780e918a60bec16a8337220e3a1c0a1832109ca1b3c0c681f907f21ad20e7c6610d0a187431086870d9e27aa053cdcb001a005430085f9039e16b40fa80a712ee33220fac25901d1029e00680150b5a1a4c2658eb3006609143418685090a15541c783371e9e3dac0fa8c5302623d940539616839f003413480e9039e02c4460831fa7c213fa134c65b0b4617e43008f731d6617046e5800d002a1a1406b8d1702de0f0c19b9107064212ac48d8f0481a73acc6e58cdb027a007c006801510b6034c34186850b8a18847b491090d6e2f341c78f0507724a842f088250502564212cd3570162314ca1141f582de314c9b38a3e839f003434441559d7e0a6c6ea413d94e2007a028c33f02aa1b42016c0190036073c035401f803e0fac356801f803e01440fa802d218e0522016c1f5005a581cb04813d003e01440a490cf002257cc87a832904b210d497a888084b3172419486cd06bd07d6028801f027a00b40fa825907920dba12cc051003e04f401681f52276171c12c81eb03e2307453484ff04d2502a12cc01f005a22045f18051027a07d489d85c70b92581cb0485ef11660c7c3578259197255ac3299355013a0a6c2a48ec526c2415218fc32b009641dc4e9815f063e1cf439c83611616083405888b1013a035a18fc5e1129e0c7c0588cb101f200aa18fd05925ae47d212cc33717c622041ac8cb90e2e13fc4e9940b144a0ddc1ba89d914964d7c55841f5a276171c2e485af0c4a3fb460b82c50db6138401d832b17f2304c60e8a9322be145c12c8ac0805b014400f802d218e05242b293ad03ea1d94a7f850707ed07d69d68051003e00b486381490bc2093c09e85ef11660c7c19b8c1d082607c40f281df09be1ddc439828927420c5c1ab802b043a07d402780fd183221dc27f846b0685104e9d68565218e10fc1e88cb90cf2508c209431fa75a159486381490bc257c418f443f93c2222a1fbd143222e40dc9b3436f81ae4b5c81b91f4863f07ac4d592d7063e2784144414987ee2a32016c13d003e01440a490f5066a433c194802d06de10fc53487a1052a376c85a8da921f2372221fd3ad0aca433c008832921ea09348a086c513c210fc4e882df0d4e0f0c5f2870a887f18ac725436f82920ca419a90f5027a007c028836f086b43ac14a87a086df05249d690cf001e45048fa86c52522318217fd4d3222d0b266ec8daf05d236520a4c051003e04f40a486250da600ec195897b1c95096631d94f280773fb460b84e10076460c34c8eb1053637220a4c4210c4a23bc22e413d803e014409e86eb1166052432690a7124905269d68565218e1714853842105fe122c0f5864d25ae0f2c38c8b631222052a09ec01f00a222cc09e93ad029209641b782c9049a0ca40ea85a308ee1e8414a8da91b9a376cb1b8dc886df57cc028801f02920b26459813d0b8a10fc84190a718e60a6c48e82c905c636642298d9e84b322cc09e8565275a147c1ba836f0c9a0f2c4a889e10d862ed20a4c051116604f49d685fb0aca171421f801f21ea429c210848b029209621a1ca97155e18c455142598c9a1c74553825906863bbc22d8ee484b30a6c6ce82e31b85052687a851f0a4a0dd40cc819706de05244c48bf10d3d0526195805302920964a7f84591ba5096621a952f115e57a45df414989e657a432683cb13c22ed200fc149003e16a43568149003e09642d4d0f507d30ca41c6ce871ec63dccb1b8f4e84b3052400f8051116616a41f488e501621abc3698a9b1b963a1c7598aad0062096463383371ee64cd481689fb1ed64d3c4f0838d06ae1ad61a78cb88d5f)))) (q (q (ReplayFast.packedGroup 6 0x6b4af98059007646ac0fa82590c4a2de458c4259803e07d4812802e83eb003404480d3003e06b4af9803b177a42e40fa82350c4a2b1458c8b0d161228141b680c51c3507d600f800d02ab50c485c40d3803e06b401d80d3030a05548c89147177906161288059035a486c849804b0162247a0aac01f007601640d695f301a603f407c81411626298c30c4141994e073c52f40f98112007c0d695f3007603e48a386110b8e050458c8b0d16120db4721414190b6305c7f686db09c205ac5a540d381a603e207ec251009602c49a3891f07f903e601d8bd5003d034e006801f035a016485c8209046a417c06986010bf2094431086850d0616b42aa853a81a7060c34088890a2a108449e4089803e06b401d90bb1779016610391a28077034c45980fd00761824301805901121b149d689510c9902262f09117275a25640a4405981f2007c45980fd0bc200ecb008603035e08d412780590d8a4eb41d5817480b303e400f90ff116603f42f087a900761824b0081af046a06149b38059035a57cc0c89117011232fc0e693db16d6284c1b48f711d66372c7b991090b7221e2044c0fd003e43fc45985e10f5200ec0c296010c061b4c0d7823526ce003c0d695f310b605ac20481408077007c07e85e12c0206bc11a90ff11661ea40c2936700e200640d695f3007658248ac808904fe4a5c16e86250af5022607e81850076073c2f080f9003e43fc45987a922b258040d7823526ce06b4af981f517721bc201dc01f01fa1784b00824f0c0200ec3308949226e0a1201dc185003e03f403881ad007610ac0b593928077007c07e85e12c0206bc11a90ff11661ea40c2936700e2093c0d680f900764a5c2bd95f30112189201dc185003e03f42f09601035e08d487f88b30f524d9c0388019001e093c0d695f301f200ec44492e70af500ee42d816b06560ebc7f684dd0db605549b1803a830b007c07e85e12c0206bc10381ad228647d40c28603275a1b142f0824f20b2059c4cb418581fa007c2f09601035e08d487f88b30f5206148ac81cf03f3035c52f41f590b63fb436d8140830b03f48fa9143003e1784b0081af040e18040c286610bc2093c342899912361b2490b4185803e03f42f09601035e081c8fa866120b2450c11a824f01f202220a0c32b00750226444808913c903f600f81ad2be6232a07cc0d3003e08f40d7817f213a06b4af991431195029e335905701fa50e200fc0a70dd2029c00f942501a70fac18740a7814e007c06980f9028243d4af98185090e420c27f414181a603e42fd80a7003e0504853842103ea232c0e681b3275a122c52141f599fe06163618184828303e4053842b028239a43628185a5fa19320a0c42b003e232c67f8415028103e637580a681a7029c00f86090bf22214a1f94251166034c46590f522f2447caf9801104b1034e2e28659030a2092053c0a7218e43d452f40a7814e07d400f848719fe232c0fc93ad0bf61824215840501a61b1407c845d11de07345218fa104d3124411cc0fb23e9073675d8dd305363da207cc1cd01f24e844b241cda3ea073413740d3829223bc22e91172286034c9e992d683f317ec038841f181239a47d092890d8a0b4c0fc942283eb029c2fd8609003e1b0c97e81f528f64a5caf481b3040a232c9778b171636520c5868a6109624eb458a888f0a9e3fda0fac0a70d86180c2fd8609003e108420e84150282093c6958659108e209483b82810cca07d43528703067e1d9452f93a112ca012c66289d483eb196441286030bf6211c1408665082a107421086c325fa49f42b286e70eca245c31682d712ca05c411c80568283007c4658a4d202e149413481f4814f007c442943f014e5824b03814121ea431c86785c9002218444c585df25be111c7254141814e582400f9425287e221446581cf0bc2196441284b105964a5c852941b001e006428a872f0e6e1cf44f582df284605bc278881101b20502165c885082a245c3ea40a7803e509444285f9014e43d421088cb252e2f82053c42b003e18042fc94251166221420a8889014e431c86780111c86392c59687671001029e20a800d003e029c60488f1165a390c9f088d0814f329c0538a9a84d31b0c65386e70eca29820fcc17112c907d67668d551f89029e6c9890b014e29ba0e7c5c7227505e606580c7140100be00680d6803f00bc1f5801e827b13f427f85092a9d007e017813d061e517c0bc801f104a10cc2798ca114b6022e60e9106803f00bc187813d003e05e4a2f800d002a329c04580d70d16073c20181f51992193c4a48621247a0f5a0fac3cb1942220450780c71c35073e017843281170f240b788811e0a372c7599107067a3dba017c13d003e00bc87a90cf218e57cc0078011011607e42fc81cf03ea47d20e7c9d3039e0966b3187e683f300bcaf990c721ea04f400f81f922820ca483b41f9994e29a41658c1d110200a41e581f92a722ec20e7c1cf235a307419486db086a296a045c01f027a00bc13485f928be22cc00686b7219e004caf990c70b9243d400a808b0592096452f86830d0a18844f642c9a2123da212cc2fb04b109a6867800f218e172487a8269181e17848fa8825030a297a134d5f321ea073c653834304b322041de82da839f441c1f441498bc217ca069ce69228610ac00c88c0814f0dec1b889f5093a) (ReplayFast.packedGroup 6 0x60c34186850b8a0054af1905122020614310861d13910d061988051072e10cc1c2842b0bf2481c1a08235035201bc1a195c886831a141e883411821014621986830d0a17e400a83310646220c43c9467074e0f241ed8c1101ae187c215805124a1220e21983311822187c4e984ff27c21f9a43cc5c504d64fcc43c80a9030921e613580a90c421a1c1a9814890cb30b428b8aca8d4f069406082710d4d216e6148c871ced21562718e8e90970e7436548479e9a2a5212fcebb1c463e747b48f830b8200e436d825f0f6a1ec43c2877118c6374c2138d411f31205eb1295a08f5b41dc4e942fb8f5a0bea3f0cf991d760a747b4465981221bfa040c081145912e62bc84b92c71020632c8a071dea1b5c7d140518aea15e4b1e87e1010214d4028481585860aec04983c70515204607b9186901b12fc7cb48018abe158456c47e191a615e23ddc4950946289a2f8c5f11f2d1eb63668c14882f105c64c47a9885a30240fa47a1817e1442042c785000e0212365c60f0dd11abe357888283b731640ed40fb81f649c2332c6cb0cc91e2661e8c6c8e97083c4fc437187060dc239fc015001a273a39cc015001a255a305c015001a24da040c6fb01010e46305839088230fc420846f18e7a2ae2376c70313851b9e9a08a728257134c09546cd84a6246a2cfc4e30b3d1b260068c448d7f3204a16876912d90c762d2848d063a0ff235dc85505811ad66a684a713511ace2938a3c8d5f0de455e44198832177a356d46127b502fe1068213017d05b65ca8a75173905760b6815d00551aa601184328c0b0ab4155843286e7128c51140b786e602dc30246a7833e026445246a58942128c50c46a191c61a7e4af90588d13128c50e46798d9a25ca333c54924a1199620d850e897300840a284b9088d071e10781c70919196680886d7201d12762478c09093919461fe8667102518de7478f9d1ba63aec78685c1032a12aa09ace8f1f3a3aec7cc81351e1918c67c9844d1f4d18ae4be8cec8be706542ac45f19baa041471345d1a09638a22a3ca69076e151c2e88d550be10ede1db86771dbe16cc76d45f18a2e39da1bdc39d06f5177e1fe84908ba33df47c08eb5026a3a222d7d06115f916a61fe898d091902860508599813e008a2bdcec51e2e0a446ed453b8af614ec53e457b8a4e2e9a2b2c16f13a5156648080848aa72d742b18ad68a8f3a8c6aa8f068a7714742938a78811f023c21644ad891e25f224ec48d091603ecabe4485890a472c7cb4485a83e387422f8e2288ef36a46e68dc90e7e376a22cc26b015110fe75d8f99053e374a21ac8e320b1104e75f8fa3053e37521fec0f713750fde0348490864f0c9c46e43eb9df24c8a1f4c433232610aa05fc0bf0ca10f5e36b953c87ab12b48c843b992460d921dbc6770b8216dc7fe438f8e5e0e3a1d7c5f10cf50eae00795b8871f1cdc39e838e82170314085437f8f76154a1bdc39f00450dce30f95c486e30e14011436f80c615e21a1c61f18210cf63818546863f0ebc4a64079846201e218cc0df24c10c3e32086b285f71b3490240b5816a1bb216fc37317550b6e160801e85ab2f041b58bda85970dcc1bc8bb28503280c24e8ae284ff003400a86a084b3183400f425191b22bcc522837315f1091650a8a1b06f227ca05bc0b7043907d600f860d0581075655d851d158504f627e850b0279061658085ad1316256a0bfca290ba22a5c1bd8bda82c328bc2918519146d05564d68fc91dee3f120a0cbb92ae903f69ec8b1681cb0dfc1ea908481a71d2c54586ba8113171c204407388a63e4201dd1070719007e039803b01a6007c0d69393086501cea53801e8077007c0d6816301a61ba40a080d3007601cc6508b1880e702240728015003e06b419a80d300b200ec0a390ff01fa05543d6821f00e62cec56b8b59141e16643ae92bd138a030c3fe81fb2ab101ce0b080731521058636e92b082ab2ca4515816b19422cec5078b4b0aba486207ec85b01fa03a20a0c01f007605040d6407380b206b407e80b1047601ca072c68b01a7007c0b0943b003e034c0aa80e502c203e402c8015275a204c30f81d482c303940aa80d3003e06b402c803b02c24a0490d801502fe326c31795f310922c5c5028b0f057e2c320bfc5c51731058600f805922c6039400f81ad01f2016487f80d7046a23240b281af24ee05fc2b5842a81cb0554069801f035a57cc2f780590076058494081f51f42061490d8625162e28145868b07094e08c49ad80e483eb007c069928102c205540d695f30bde016401d81852436189464d8b17140a2c3c5868759046219549ad867e830b007c02c9163003e4fdc0d6416181a6007c0d6805904a2061407e81f5046a05940b08975017a180c2048e4a83eb034c301801f035a01640c280fd01a64a0412881f5048a26fc315928d0cd625e42f088c502ea32fa122c01f035a061402c80fd03ea576472541f5a0ba11720aac60901a503e61048215035d034e07c86eb003e06b401d8bbd001a0224069801f00b2005407c86830c5e06b4af9803b21fe060c85c8b01043e082411a80970d02035c608861d0c3e487c1228b0d16362c54582923a81f3007c0d6803b01f205068498183177903e60fa80d3003e06b4af9803b01f2409406b862502822c4a07cc1f5003e06b401d80f902aa2ef20fac0d3003e)) (q (ReplayFast.packedGroup 6 0x21e65768aeb15b6037c28f8a3d29362b149408ae121422b741c993ac8eab08c407085270eaa28f2432d4cd15891d563aa86530e7a14742918ae715ca440c93184b108162ba42a6939e90b71f64116885b0a3e2b9a42dcae5001a2bac111c7590ca61cf44ce8aef268a20c42f78ae90cfe46bc11148558d96007a359c6b3013e07fc1e58aee8d672baca3286b28fe3008c00f41ff8abe1d3c3ec8a030462160c41d886b03fe0ef456f46398e9e157c3ec800d013e2bac51e8639045a438c2c147d98942128c575800d1405023604f808d00451f3e04f92250eeb008c08d476f813e008c08f4763a75a124238dcf251c123c9a387c3db07be22022b9c57324911c16a5194ad12de1c0630194ba8dcf0adc1a046e185560d02336c2a9056a07d231fc03319450fde69283f7051515660188558850b0d4c142462981ae05bc93b80508bdb37dc6ca829f1c5103f62f680fc8c0b027c442457f8106446c6a0413d8eaa04f216ec62905b913f619f8353114d103619880d887d314745c5413d8eb22e2a06cc11b0c0a0ab406c809d079e0e741c182b307d210ac31b86e109fe13f409e840c87d302741e79569175a108402785df0cda18da06cc11b0c0a17fc3038323072a0ab4159828d001a193406c83e924e629a408481d107a255a4380863f0fa90366006864d0bfe181c027927329a218dc06c823727a60f0c0f892c30afe07e42c0887681b30f44ab480d901621c02370c09f001a1284a0646d1a87e1cac24346bf8c96187c44346a7813e276a336c09f001a2a9c293954a8c0b181419788bc8c0b0cbc15e827927a6046c62c8395175a19b402786048d3b13bc2044533aa1e25ac145413d827a13f429984fe8cdb4fbc3cf802b2c5a02c465a45338a661c5a31fc7d9137d17de018911c8beb0fc402e876e8bd316e42d88faa8a8f175c13a45338a12179c34e86d089734f942fb449392c606aa244c17d2c9908ee24a8bea813f027ca84823b06622fca0bdc17b1621112e2fd866d0759103638d87170aaa31521fccc0305850fb62ae855b15dd0fa63828ffe80e3093c038802a817702ec2224327a03230c47fe85b91ff50c0e1ae83610bd21e72173d2e91ee10afe2df877484ff293c2998aa08487308476185b11d8109066e382e70c7e371a0f0c3ed03c107e625088cc83c3530c20686be82b308cc1f4406b9efe30a4761402d805a05ac0c48051060601ac9c686a700a2297a035c5f9046a0054903910120a210ac8ed95e300d6056448f806f2a5a56c452f41bba17e36a20c4c05103f105660078011002615ac64b95c8805b09fc02880150d161834304860100460e9c21583df005a05bc27f84fd02b2063419782be82b305bc27f856909fa0e9c1ef801526a60f0c9f081e103d22214035856b02b235dc3f84159837606242478c46805b0cc4191832f04fe014434586090c1a0e9c1ef8023085618042fc801501ae015c01686cf02b21074a3c964507f200ac1e881c505ae1c02016c33109fa13fc13f80510d16182430683a707be008c2158327159e0904b1e8761078a00b42b5952d0912090a193c0d700a2392a13fc44b00a21d9c1cb8395002a0c0c30080230d1a10ac32d827f064e46a2225c3c900a21d9c1cb839500461a34215952d26ce297a1b2c45f1efd0c0e028868a857f0c8c9f0806302b2015cacc4189827e0d9410981892b9215aa028c05106060adc15883b701860aac03a828d0c5e0d9c1ca839d06460cc45348493021212e436b844b16fa2f6c5198bfd0eb64bec15f80df17da4a345d1444b81865574326412f90aa3de2061c30300a20a3415b82ab0562030c337839d025e575c1db85010bea12e4249844b082a1b5c969444b8972151c7ba844b1e0d04be33780c300a20c0c15882ab056e0a342658429082a17d4265828d073a12e409784928d534a1c7604677804212d429e45f59f323c347bc8ebb0bae19dc2fa8b908a8f19dc6148eb708963a8a25ccec118523df2249cf8118523b12225cc691909030e028839d0606030c387805081875574028830301260adc06184290c9a1d8c1a140c380a20c0c15882b7076e132c051828d06460cc427f93e1110a042435b80c31c5237dc6598e1c888f035c0f388a487db316c13994b70da22542181c3ed00a20e6c181839d06620cbc215860514d218dc4cd86b487db5574181864c87d308c44d843dd87da111a181c0510c1a10ca0d1d1f3099104260848eb51d12360c7a841099852216c762405180a20c0c30481090046068c1f986a7214e1f9a084c0510606182400a86df0dc204244bf85c5214e52dc1d68cdf19ce112c67641098c121714369849319022aac985861f02120f740548cdf048e0fbc6808c1b199a339c27085bf00b63c6c01a80ab1006201c3b5885902460c8498f8cd6860701441cf86a8830b46ac4f4830280a301441f98023030a1c740d186a70909014602883e8830b1934028c0510e3a1b24242408195f2147457b405180a2008c1a083f30d4e06441b889dd010207441e184b92682061225cc3f321e629a44328547184e30420c2c1d71aa10206028837113ba0c8c467818500460d041f986a7002a026404881c5033e0f441ee8953139218840eb86e7182200ac65f9651097242443e78b0501010d0ea96868e8683068c011418580a20e5c011405180a20e5c21983410662) (q (ReplayFast.packedGroup 6 0x3e0c7ca8f9d0e223d5a27bc09f001a2a9c5e983792a95129e3538f6883c317142f0824f0b5a02840f0860f0dbe007a0f0d1410c3e09ac054824f0b8a003489d81e1055a0cdcb2d81710a66349400c92d710a201dc92843b38bc2171419586cd0765127e00686be88e3028421943d9814205d21a6c19513f50cf604f8353113a05241d392d7212d0c7e050843085f7251420642f781422512142c61f05ed0a06127813b06ae2254015427f82de0cda0e2c2890b3a01ea0b0c655093652920a4c7370e5e0f1c14240e78d2e2afa04bc60d0bf2003430484710d0a1a0c00a81c504fe030c21380e7012e313c38e85551ce60cc436483cf09f644042d7816081cf003413f80c308421714327861f2d12071434190890292182423880150bf212041a68cc918aa109c073831f00ee0a04532833d05f50a0630483c905010cf658284b116050bee17d8f96863f5a2400680152d1a14441d3820d07920cc419e8b050c6e15d417dc3d9140d05862f8816084ff003400f84270b8a09fc327861f0fce4f842cb427f801a00542e285f90902007c0118b6d0132024421381c50c1211c43428683189e1c741e785550cd213dc4488afd063e3db20e2c5f9001a11c434286830b8a00544f7849f003e008c048809916da0bec0c081c50c4218744588003046a4b7413f449f870a0cc400680c308424a5c21380e708e200542fc86090b8a12041a68353097e18da24cc00d097d0e3e1c7850e890728b42a28377140d120630e894288e31834006847115ea10842128051003d11c6304860d07be0f6c006847101860e9c21390f520a223d45de447187b60854104801f199606ac9c687eb1779116e2e395d2853b0a74b2741538536054a22cc5c100660a6c8424455a71a1a2a217d3e10e3a14821f6c195116d0f4e45d8be686d30ac42064363813e1fc21a4cc050d6e14ec954854d0f224a3c6b042b38916204c2119206854719dc63a428198aa578c1d3426d80b60a4431f4259856619b2111c0150026006c68b89c08213139c08442038576008a0ffd0c306c607ca0fec0450355061e2068459057905d6161801e805b003401640259d620094781415d92c605744e940df850207fc51e809f1406037c57584a506d207fc51e818715c205d4576837710c905d60fe8175158a183c1f641fd81be2bac136818715c21d6c0ff8a3d013e280c12c81fd10522b8a0fec1ff147a027c501818715c208bc06f8aeb29d21ff43c7825904da0f4c3fc87bd044607f4562928d04d6080c15141fd83fe28f404f8a0304b2061c57080df15d61d6c13691e103fa08bca7487fd0f1e0f4c3fc87db23de2b741f685ef09f21ca41a4826b25190fb611186e886d3088c7b4426d83fe28f404f84a51405088e136822315d909b60ff8a3d013e280c0c38ae1045e037c575836729d21ff441f875b04b21f6428e882915ce2b8c0c184150a0a4ce4574422383fe0e7c51e40df8fb2037c56281ff299a28f206fc175030e2b8412c81ff147a027c501875d0fba20a406e80df15c62b6c1b48aed07c2061c5708ff70a92088c1368ae904522bbc3b086fb067e1b044dc908686d31474aef8ae682eb061c57081ff147a0d9c1b48add02ea0ddc57641758d8a59740ba426d830e3434570418783fe28f4136942882d3061c0b483fc84db07fc3598a3c84b307fc51e807508aa0964573851d2ba22bb212cc28100ea07fc51e809f07da2bac136968d08b613cc0168259085d116e0ff8a3d04da498c39b82810306141457a83ed15d61f648988075035206b411e8ae106ce088c47d8ff70a922e2404b908684db07fc51e87d904da2bb40c18075013e280c205841515c611540d481ad047a0d9c570839b158a58447fb87fd0f1e207c934845b09010fb6140826d15da120c3678add08e207fc51e807507da4c22238c75303fe28f40c1809f140608f4570836d094e3fdc47687fd0ff61e3c2388ae3082a14142a68ae888e3217c0ff8a3d013e280c93484710cf9120e0ff8a3d030601d404f8a03222a498c571840b26ba20843ff8455035206b411e836711da2b8222ac28107db07fc0b58a3c84db0a040ff8a3d0306027c501947b04da1b0caf0840b15de4a9c5718ae92b762bac9ae881b1072459a140cae50fb207fc51e809f140608c4291851915da2b9c3618499030657842058ae301c209b457783ed2a7e1954575839f293d09b60ff8a3d0d86523a0ffc52715da212c22a8aeb04da2bbc3a7822d158a07fc57082810ffa20fc4e341ff88aa2bac1368aef03fe09b431c8aee88ab088c293873315d90f9e0c8802284db0f9c562822311f6149c28f8aed15ce1d7c3b986c30a0e0cfc56e83e1015209b456d43e78a4e147c5768ae70c1e1caa1e9d03d15b50a061ba83e684471cf41e98aeb0446115457642238446120c04f828115c61d5450143d38cde0f4c111848315c6027c501849f0ea904368ca87fd0f1e207c9f8810c87a72bb41118aeb013e280c2418ae3093e0f4a241c73d250619aa111c22314790f4e1118a3d013e280c0708aeb0eb2194c42d88790bde19fc1e98863103e116c24148798e621cf461b485b844628f404f8a030ca64d842f793dc8447149c576887915d6216c50184a715d62bb42928ae5045a147c1118ae690f3149ca718aec8cd72b9c32f866b0a3a2bb443c8a03013e28f442dc52510b5) (ReplayFast.packedGroup 6 0x33b222bccf9035e31242d38cfd012e337c236845719ea339c38e87ee8b4f337c0d7846f189105069978140897313b43c5403580b600d42da85d7097116660d782708b2f00c42f942ff8bc20bfa2c7c6d9054235022bfc193270515c61fe848c8aaf003404f8a58857f00fc27682be870b13940ca80310b4d06163308385030914ae5578aa30e262a5a052c0a10149131604b93c2857f0afc9d443b3801a0eca257cfab0d323d72224c05d0afd0f4e2cc83d288230f4c06a43f58562008a1d2c47b0c2a1042187c35113210be6018944485ef30248fa842c84c7183c1d2425d8b3a36ec144413180fe11a47cc407f87fe01fc7008e511ae6132c1318e6b061e38d42d5825d230237cc73a85b9026239642118da100620d3436d832f1c8104c62dc813104960fd487285570a0620ac41388231c1a0be43cd88670672419c2cb8da10c6a0a9c17b858e861f01fc1948e0084c701fc700958904bb39bc2328e6680ff112473384651cde01fc735824198a213bc20480110026330a03fce7500fe37cc12a84490c5e0c3c2958d77048216bc41b407f80fe396473384651cde46042248c51065638d473585911cea16a426884c50aae439421882f91c1a20ac19c806505121edc146825c80ff399c2328e6f089239d427a918118a239ac19581ef1c6a04c434b84231b4200cc268807f095e14ac2b8407f8b7a20ac41187b710ce01fc13145f983f200340c344c58a02140c73584f3098a1654ae945af8b7a039a2d5c6991ce916a612a92e0810b00f44389331010a1ed2224c449089e3e6214dc29b266101fe320956c800f4cc4003807e8b4f04a434c915a88931124803459789a255b2187c5b90d2e1364af6882b10461edc433830f106d039e3d988590f6a00f434b867501cd161e04b86e88a670e243ce4419802619da00ec01d08310fbe2d583ee896f003425b451387fe1f52287c2890b3a093c2c8869f05050c76129831c8a13010c2d44507846e2a9220cc00f0831141662c86a087df16741f7437f86fe4e1a113c2270ac2032c85e95ee89f31a3c04b868c874b0e9437440c38cb6003446380c282f305e406f80c5140908ee250823a896f02843109533288e41e2259c0970d1d12a611a89c0894f172c6a5449f813e1dd224cc33728464d3a229c371066d0ece93b80170c99096602685c904b2036a1d6c3ad003d0c960219412820b04145e1425f8e3a0704006805107650706192833508a60c9432180970c8a1b24006801503821d8414690fd130e23e4b15966919424b2ca9a8a2d04be51ac4244453864a0ccc9c08643012e003400a8645038201dc36484530cc2197c4b483eb28d632f424aca2d030e11c635486d70e29114e04b962e864b19143218761012e003400a94cd0382114c19289872cd212cc254832f093204d2192c00d012e114c32180150c8a0704a668643012e19140068761002a261c34796692ace1d142548325259a04d41c784be88a7101432284530d3a0ece32180970c8a003400a81c10d921d8487e898719420ecc9918a2d1979114e38e84fa82cb0594afc43ef8d8e26521f2d30d13810f8683b86cd194d0ece2ce90a9126a12da1a4c21306c227a2166d14f06bd084622a81f482a33d8c0a88f7280e711ac03941af8692084404f9223035e337c6678335191e0cc45c982cc869306bc66f8cf508a656b46734219851a23d41a087ea835f06bc108821904121dba108c1eb07661d1490995b10c5506be1d98745043206bc051842315ea12445218cec835f06bc1cd8349042206bc054826b042a1d044e98333259a14521a4c16f128a035a108c7350e8252c20d7d329035e084405182150e82274c2118514842306bc1d982150e7608443a080c109e613d4289854301460f840508348835f085410481af07be0f6c66d89450d1233b21d9c7450e6a1a3c04b874516ed0b262c585870542324a0a8d38d1b9600d42e485bf07de0cd474384ed0e86200c405880702421e6c42c83b307ca0a341548f05048e016c6178101059201341948f4f02520544adf876a87cb184419486d3263e3d3a1d9d38d03ea45041948339277e3d3a1c4c0f10edd0e061cf82ef85de1ba217bc5d322490bbe53582ef046a59ec1e1809f0f4a109c212839f275a4ca4248938d14d20e0419b86b511ba01ea177c39f133d09ce027941284a3027c45641878946125450b41718f9e005e00b80a102e20cd40bac33102e905c61e78bad001a09cc00b80a102e20f7c1288875263a0f7c04f81871ce509461e7800d07be4b5c62d83e10516005c050916d22f105c60b883cf175a1c740068273080a4fbc14291c1002e31f43f680a109f6142421841e1881a0b0a0b8c01708e102060458aa6802f1c64050811b05ee0f2c2e2800d04e654cc2d381e10c1e02041e7849f0bde18bc04f952702e2158412881f7002e0e2c45142518e3a0784050840d02e215847b6417182e20784050860f081a0f3c04f95270102030431780df04a226bc1f287f70f860bbc12a82b8810317140b8800d2a661a1c0f0860f079e52dc18385ef0c5e027c36783892a4e1814602853b0cae53844d3808083c30284006851b003d05c600682730b8a093c2f085ad0c3e221c43f826b0152259c19f871d001a0f2c1e783c50766078419c86c50d9e0d4c89d914f055209ec19b8171130a4d6426584a709ee))))) (q (q (q (ReplayFast.packedGroup 6 0x17547c140ab820202ac7d58e931f0a3d7401893bf00ba531a055c09f001a17547c38f651f123a2c33981930db22b02002c0dd065e02ac3098151049616247a98f5d1eae00146e4415182da05446ec8dd31b9e376c6e485e9195e0fc460f415182a63e6c7c18f691f3a3a3c2f4815082db3ea47d584af1d263e147ae85e9277e0fc4699415382a617a42d98fac82a700147c38f651d1619cc0c98c34800b00147b88fad1d2a05460c986d90bed00163398cad288a213c01881211d2e001474240ab9962048c05541418152037419781230426081c10788410e9614b4692828d0b36174c19a8329015705140558dd91bae374c6e78ddb1b9236f42f4861707e232bc1258c1e815702ac7cc8f9b1f063da47ab8f9d1e8a3ce42f4861707e2307c2c740ab81560c9c0a0815302a23a242308e9482a73eb42308f8082a300c40a884ed068e15fc7a741519ec63dd436c844882833eac7498f5d068e3df2055cfe92b1205047c78e931f0a3cf40558031049217d20a0c1410ce6408c3238f711f5a3a547c384eb131d05060a88141089e3d9a0a8cfad1d2a3e1c2d982f8828317a46568c35109e064c3b68e8d191a3a2a06ec2a9218d020e0418081049a013404a8113013e0cbc475940101b60a3406c83fb01ba10840a0815102a605b47858dd103323d520a9cf8922323c5c0a98f6082db05b46e98f5703323c320b6c44f1f0e3d7c78a847b02a70cec1bf41519b963da47b88f4f1e0a3dcc7b28f67143e092c34c85d90b720e920a0c04d049a03cc10393ab22f60cd40f887cb03fd0376040804d02260cbca0080db01b217fc0a8811301020cbc126804d012a23aca0080db01b20fec2ff80dd0855038e07182cb150a0db454b40e385aa2ac206ec081065e0934026809501de044c079809f083e0374b22808b14d22a1454b836d1561037619a808081b302a41b482c081070ca4040c0a9022603cc07880ed001a020c32482dd01b2054c0a080dd001a03c407981130106192407682dd01b2054c14680ef02021d2c15680e320ee15ac0408dd31f3605b47c14081801a0364041864901e203cc08980ed05ba054c156809f18ee02020b6c5bd2b09038e078808301da038a06ec00d01e203cc08980830c9203b416e80d902a626fc16c82c501de084c10380dd013e3aec75c81af04d61d2c15683b51d660304afe836120ee1cbc2b582eb21663adc3e0847b0f8e0bd40b641af8152044c00680f101e6192407682dd0282054e05485930b361844225801e8283103415c40e385b20c543a540d98106044c06080d91d763b0c760867301da03c40778141058a03cc00681af05d60af43e08b1f179e2d0206cc0e301e2044c04189bf01b231e46ec40e38b7a16dc7d440d9810619242cd8113040e038c0f080d900b6054c78a40d981b2038a0f0c113020207840d78bcd1e19078601981010ce6130407889bf035e113c78541af8c92166c10381538a6627f43a540e381da03c408980ef01060504324859b05b203cc10383b501c6017402d8f851e26107c299874b070641da0a0c28d1af6467a071c1011e51036608095068107044c07980f1040e0404351956b01b2050495881530a6630242cd887b00ba06bc019829f01c6020c339877f0eda32347f48f90835f03640a982070a66166c35180f301da3b0c22784451d71054e089956b0d46050495880d9001a04048cf835b048e175c0a98ec31d56118433985b1195a185c60c89390c161304427804f108a02540188e77065604e4758869b1d79054e08089e6828302a406c81132ad61a8c07980f101da081c107800d020221cc1ad805b02a6108443d8141034e00cc14880830efe1db46b18f3705ca3e420d3d4871d85054e08980d901e603b400687d5028302a42228623003d0366089956b0d4603cc0768101051a31dc0a080d918321f54230845f08863b0c74a88770b8614e47cf84d702a630bc074805b055a3c5206cc14101da31dc089956b0d4603cc109809f001a108430780d90e5e2a9c28a8195180a18f474a41418152044c0f04071ac6a01c206cc0a901da31dc08986a301e6081c06c90b3025b13dc07441058b82021207cc6af108e2aa2073c5bd095502a607c8cdb065e3404647810518d6170407c8cdb07be0f6c27280a919f204b443887b50f66039c3cc885919e24d4466b8129263e4cc483386d30322306c15b83a6825b09c421388f48153323c0828c6b0b8200f4054829304c21ecc073885919e231349a88cd6820b34046478219035e1e240828cf9189200e41eb80a8820b06bc6248271015234042e08427183633b402d810481f309c41b3812d19f2115c0a080f9034e31aa07cc271025a33e42138c1b08ae34041b380a907be0cb407c8cd703331b6c0cc833b1511069e68086db025a33e422b814707be0854138842704120d9c0d38c1b032602a4544833b0652335a22bc36726510506054826b084e0ae407c870e825b17bc22b8cd7028231ac9a88cf101520a5c2eb8d010db21a5c26c812c82830d9c054826b07be0f6c0d7832d05761e240a0445781521d4468042718152337c138845719b6169c62f8c4919ae06bc63584b91a01115e66f832f08ae11b4624445781821662138c45719f2337c635803f0b4e312462f8271268e335c1978ccd1a024e346068cdb0b7e13b499f93491835169e66f846d88c6) (ReplayFast.packedGroup 6 0x124a078c183046a06940fe90b8819f10c4604803680bf183c0eb403b8076085c067805f163a027c52a822b001a2d244de8b3f291a082a02fc21701e20e2c0bf8217019e03c408e805f174a2e6c31d8160823b05fc07880a1019e085c079805f27a22bc202fc4a10c7a027c02f948d0fa2047202fd0a302c2017a0bfc22902fe085c0cd803b019e03c411980a1058a18f413c42c5819e03c431e8217007603c404f823302fe0cfca7487fb10be0d3c8ca867b058a194c2f7849f0f9a02849d58432869f05fc04f8217033600ec06780f10466028411b82290c7a09e419f920d05890cfe1b3965d0fd10b1611991950caa2fa428f8aa284f31d7c3618773003e08541b3862684531284078417f813e085c01d80cf01e20f8c0bf917f045212843fd885f0c7a0eba114c09f22fe1fec42f84a10c7a54442a5865313a64d945f641d382360034326813b800a047a078c00d042e027c5578375014200ec0cd80f11fee503455b8549003e1b0c1148bff0ee61d7c38f82eb268903c6006809f156e00345d0948d0475033e10b803b16be2c440068b7b0eb6027c53391b30ffa20fc1158375019e271c5bf40cf813e00340678b7b16e61c4c2f786d0819f027ca46848680771f3c0cd8217067e0284067809f29f6027c17d80cf01e209dc13c800d007608ec7d083b5251100ee04f82fb019e03c413b827903a6123c9d5813b007509e609d8f6883a7003411d40f185f603c4180891303a509866148f6282770f8c36580e2819f03c404f82370786028496193c105f6033c918827704f20b143cf81bd04c204ec19b8d7301ba1aea0e9c0f1060e074c180433f96be00345d084a10c7a085c04f8a77045626f48f18b9b0a3e194c9b28b9e842f066c1a7833f24862e5c04f8217291a0b2c5e8800d17b219545ee809f152e08b44ce434f813e149c54b433f97b640dc5d1432791ae3a8474b4315862a118c2378f2a862b383c2308e0a815302a41e9430f81520c3a181c0a9117101ee054807a838b02a40e2428181520a020cec0a903390bf60548a3885f302a41c742f5815213f2175c0a90a350ba605483f885bb02a422342d981520f5216ac0a906dd04ee054813a80c702a403142cf81522aaa165c0a909750b160548506854b02a41a7429781522542149c0a90e2d09c60548a4884d302a45d4426381521dda07fc0a901fd098605485ba849702a42be4249815223a2123c0a909a90876054840e843302a4152421581520cfa104c0a9043906860509138816b02a4a6d855480074a048a58317013e5394104821502324e34032818107261b1400a948f00061eac65c93ad02ce068405a8434842b0e4c374420984c60e4c00f41ff8b9a172c02882c2821b08bc32a80e1021a23b20f0c95f23bd075e05483ac83a7028417e41af880a015a05ac0a9016a31ba0d2c0a9046a22820ccd17702db025c84541538302000a0a0c5631fed03ae32f84f8816f1d84834403782a6564c01b80b71f52054c23481d70a1902de0548153028200dc0758f7d2b260a3401185db0092172c0cf81a5013e1024452850d08a2119c7c78ca5094e159c05b40eb82a6176c14681410046027c1ff8050806f00dc0a0828d004607fc0a9819101d6075c28681e119120edc65281d30a2d00de0ff815301d606640eb850d03c232241048037035e05b41718ea30e3a085410c416d83fe054c07581d70a1a078464483b7041200dc200880b0f6e1c7410a816d106e3a8c10cc5d710ae201210ac6d702d9082623782ce83ff054c0eb850d03fe3294233959283ff0504146815303ae14340cc81af0046027c0b686d703fe564c10482e30e3a11442538eb884131a945b084a3143507fe0a981d7059e1434234959283c303ac272816c83af02a40a08043051a008c04f81530822176a0d7cefd05263aaa0ccc0a902a605040cc8043051a008c2ed809f03ae03520ccc0a902a60a340a080230bb603ac0b684e5013e075c0c8850d006e06640d783231eba23cc87041af82a60664760850d051a050401180eb02da13940c88fa903fe06ba0ccc0eb02a6143401b828d0282008c0b684e503221b5c2d981e1059e07fc0cc8eb1263e04a499e41ff82a60c8c2ed41e1815205b407581530a1a00dc1468141004606442ed84e5013e075c1918d510752438475882931e0506be66a8f5c83330a4c174890c82db054c76289471f5503ae0a0828d02a6176c1a080eb1d25056e345897c82a70a3487a832f066a0ca40a8c28d0282008c0c88c5d0719051605488a48283467c0a2814105420a547894145a33e36dc6eb829702830cbcac34113899e30a2077cd2520de453a076c65f25a209a2055c2a92275020e050842300a10206197811310aa0204126804d012a083c1098329028a020c00285cf013e102425a888481070134076835504260ca404190c705520d74002809f0c1e29ec818408382260b6c041811301e22452041c329049a013404a80ef022603cc07880ed0426081c475830304fa2cac20f842c81030934026809502b653c2002c10101e203cc0898081049a013404a808302820cbc0029635229d001608080f101e6044c040824d009a02540418141065e03b41098207062e0c0c63b828d0426040407880f302260204126804d012a020c0a0832f01ba0c5cafe8339041e00140a880ab1bae17546e741519f32)) (q (ReplayFast.packedGroup 6 0x1a4401981130342007a089c2af055200cc0368691049e183c303860d051a04cc102820d04520634174811300a61084015951705f2168c16b85048227044c285842a845353444878f6880671a442f081912c020a3415482af1b963acc7b980330b8242143da878510123c6c7b184210c663d92089ceb31ed6044c7b1421f8306493203fc46900fd0786960924100321bf4114803683b70a146d3848a83a711942268f90830f15148ee8186823f020408f41cf8a9a157c5ab413f83ca0512096c71905e902d61e7864c800b171c80f8005084e069ca6884210b8e50149d5956901620ecc05a86f10a2902d62e38005275655a421381a724e604b487a85ff0dda501415493e9009e0cbc36583b329a209c411f80b1013e003406080b50aea02741e2892f0c5a19e444280af0a76301431e92bf1ee20b7c13740b58b8e00149d59569084e069c939812d21ea17fc376940505524fa4027832f0d960954a688271047e087c5d6809f001a0d24060813f09f6132405a8749110a02bc602863d23b904fe19a812d834e0ecc0278005084e5344138823f280a02c41a48421027e13cc0e785110c1e0bec04f812d0d462212096c12d0bf1073e198801e827f069c0028427280a02c496b800d069204fc00f82eb03a6450c1c381ce83a7027c00686370bf22a9c0ed84e8827f069c0278005084e5344138823f280a02c496b9569275649cc00684210b8e17fc17d82870dda0cdc0e9813f0516477c18d81e0827f0cdc94b8cb9027e4d4c04e829309f5001621381a729a249cc0068349079e08dc0b793d3048e193408f80050bf2020431b824f04d247d43cf8383062e0cda0d3c349084e013c13980d703d607941a7801f21ea4f340a286910c6e25f450385f9012e55ac1ad8291034d0d3e06b81f10b8e0f0c0f281eb069e0aa41568337203e013c27d814506ae4d3a1a7c60d051a035c0f881eb03a20d24213842109be25f46e98e8f097a165a1a4c349002a108402782731a2e15c21a4c421084e54a4079811f03ca4eaa196c2450efd074e32681d3188909163dc81211a424a920b6c60d003e05b4397832d16ca1e942f0866110c2003400a860101320912196c60d0fe109f6940802284f716d42cf41c1850a070425342459b761eac4b285ad05ae46aa0edd0c12ad506f6146928100460e6400f4161994e09f41f040ff864a36e4006836700520d240318245079e2e3c37a8b7080c70c946dc806281c33eb436c8fa880c7058419280e106ce0d241e1832d057609ec16181db001a005404d81bd00c6063494b8415001a03fa031c2c301360aec13d827d03b6003400a83550d7a0d3c1ab8359083e4b2ca9680f72b62018c24243599022003400a82c3013606f407fc0ff001a1a2c9208a2d10910d561ac834f8aca114a196c161064a03841e7836700520d241968329069e0a9cb15835e859b41dc20f85e705990d3e0ed800d069e30744ff8a9f14fa1d740639214869f099400680152c561a2c35e87d7087a28b2196c367069203840b7832d0f590b7e53f837905bd09be5d78bc481c30c9434588f906ce05841e780e10e62198432d87d7102903861b38029001a0d2450e8a7b018e0c940b0801509f21d240ac868901c2388c13795b11a2e00ac4b880430585038607c80e1079e031c934878d107a160c2af923912510d26192836711510cfeb3a8a5d06f22cf2192c60d02c10c564b794ac82ef08f41d181772bc90bfe7bf87251eed09b67628ddb04da3c5a178d38d003d04ae34b812a85cb12dc8ef4181847a0604836429f8b660a7c04242c58dae00f44388d850f66162c42c8d1a851f143c01b428785f60ae2140d103292103fe0f280fe84f3097c66442338ef21fd2115cfad05ca3d02114c3c7050d082600680151291066e178819b12bd05260a48036815f02bc28f852717bd080e1018c2b1d69080e020803d1d1107fe0ff8f9b06ca3e920ffc1ff1ef211947bd41ff88c22c9a0f7c16f272507a604b82ea80df082400684a700de0c94242406f8c3e003410484a700a2193c60888cf03fe00542148229045607bc0f4856f0a72080c0118099112e06ac21d806e840707bc0068e9d03d210a403380510dd20c942e6923d0146026c10183c3066e444c64f80e320de443c140422b8af208a630f8cc9094e3044214822b045208240ff85752c7a590c119955701dd08ce033800d002a10ec470422b8c3e15a442e9323082a0f72114c4a7045205acb1e4229801a129c30f8c1100a2082432785cd04050826253861f182210ca0ffc61f001a197c33086830882082429c84a70c9e01442e6822903fe1ea2114c683001a014432e86610cbe1cf410bc42929ce03bc88182028413187c32f8fe9094e121205dc61f001a0054322871d0966197c32e868312921104a8e80bb07d652741f794d900320d0c99041e3854a0f420eec0972c81062e1a4905905fd045600085e2812b08f4984404b8272012c04f952f022a07740f1879f012a062c104420b818e037a0fec5b50801074e00b9276834b00dc9c6828d004608d401b81a5002a0d9c0e981df084a08740fe814b004214244be94650c12120a0e9c1d3019b033414783150e3507f604c809112c6225a0e9c427006d0696146809f02c105fe04f8023046e074a0b0c02306ce007a08ec00f00321962030c235013e0054109806101ee) (q (ReplayFast.packedGroup 6 0x2d740a192af15ad053658c814315ae15840a68b5902862b5c0a791d9141d053e0a7814d16b2050c56b809f02a6210c4e6849b28be03cc5a141538ffe47941e08b3a829f2cc40a68b5902862b5c1138b18829b0034507814315ae128c2b090a307962cea0a1c14d1676050c50783cf0dea2d720a1c14d1676050c1e787d116b9053658c83bf079a2cc45ae86f30e9e19042af930f10fa20fc0a68a0f013e050c52d822d022d053611884a323f1052e0a184a3141d050e00684a116b1045e3a78e4e81e703cc050841523d21a0421593ab022d04ee05081398276046a09ac6c3106102f605e95c88013002448741339a2e1422093c19b2af904967108d951c52387c71685ed0b6632148298c8c8243127401b41078b961934050811b02e2407a07fc3cf01fe1932081c5b50265011e1328047003d01de9c0807681f3092c19b40e5aa5200542b840c9833a2eea009c013001e0e6c1c1818e8177187c327864b0e3202ea038cca700e24b9a046c0f9093607da032c019001e20d404693f50439005e6048bf709210026ae7896f096a177a003c107133d00067ce80171d1e001c7bc80090002374c0ca963702850006032828d0046027c0c88009000e3de40008ebb0b82005c74784e50a2e07440c44065800e3de400b8e8f00021d1c75d4009800e3de40008ebb002e3a3c2728c29002e3a3c7b480011d76139436d86ab1eae094c0038f790aee374c090828d0296008c03287a5023206040a98b91100e21640ec87091971001e00080c9000e002421387e08013005c74780011d7600f40648f69032e170436d89fb1f2a0cdc18584e519d621c407293310f5e1ed43d98009024e04943df879910b21f8c0a681d90d620df42b982252492163434a83390ff21ff424c87db04023ce41a582f305a1001e00b8e8f01923da40cb86db00023aec2e0803d09ca33ac6e981cd0096001c22c829b01ca3e643da87b3024e049411780050f322164711814d03b2040c11992488193005c74780011d76032414688710f6a1e6409a8dd320ce04a40a141358002005c0648427055604d2064c14300023aec2e080171d1e139409480c90f2e1e643d9886d10e220dc98f8c4d0da63e6421380050b8e3fc430c80972275032600b8e8f00023aec27290671a460f9c6e9404b832a139414f4001802e3a3c025832f1ed20ca4000801e8097005c747832f1ed2065c0648f792c6e012a064c0c91a723c32064c0171d1e0cbc7b484e50272374c064803f1ef2109c7cc878b0095032600b8e8f065e03247b44139802e3a3c1978f690062032640c804b86523d5a00bc3350272005c064804b1d763e642db8f9d0dae0cac7ab931f10de21a43db87711a8a35046e984231f0504e60258f791d76005c61480c9851a10fc1a087e0809758940258f9709ba3e72025c0c91f2a132c9c082412baa16544d1845d03da012c06b40c989a23e7200bc0171f2a032426784cd02723de2064c0171f2a3aec1988f691f3a1a5c2e086db01921ac46e9886d084e20245c88f7882734d8c7cb40c98b821b6c9928458802f3aec0648f97002e3e6c1988f691f3a137436d870d03b221bc3db84591ba611ac2138f78802f03240a7813900ee0f3c0af8051013e028408d80172951053e0a7815f89e6116a0a7c09701923e5c75d8f7909b6053c614828d039a008c4ee800322b1053e75d814b185103260a7815f031a3e7475d8f69002a4e047bc80412c4a171461480c9102e4dac0a58693109217844b0418da70201420afc09f0142488c08d414f86623e7475d8f6902be3de42138dd30842053c170415f89e204e41ff851314be130c02586b8829f01747c141218fc20484747412f825e07f20a1c3231ead04be36b90d282433aec7bc8cc71f3100060008367037100066e9819300023c347ab8129051a0aa47cc812f0dba0df43ef87e30242214c1648310825f000478682a9025e3e646e9819300623d5c09483391ae6132c0a787950f021d5c7c18d2500023c340188f570252064c265814f0f2a1e043ab8f83105a1dc43c981210dba0b2429483130a020ea4b33412f9f323d5c094827b1ef100067ab8129051a0cec0008dd30062064c02d8245188500067ab826b06ce0a340a182bb1d76109c19d8129028e3de446187af0f6a1ee409087990622162c13a812f032e00020a1c2b51f3217bc1b3826b05760b047ab833b051a050c0cb86dd06fa1f7c3f287b90f3200042a34143854e3c341588f691eae0ad47cc828d0676051c09781970dba108c1be8f8311561f7a099cd8124f207f203bc1330a42014419985cb094e0054664864d00ee233c4a480970a7e050c0af8083060a48f4b158b61233e0a040e785f10f4d057e0a1864d012e0d0421841438a42005402885cb094e233c03b853f0c9a025c844813300a6050c582815f08621e840518b611019057e290801500a2172c253807719924e4c844833300a64b340af80ef8ca2141407741438a4207bc02841338a4218a2062c0c50415023e216808f1a49044e0a1833680db05b48fa403380da00cc30691f50d2205b2019c033055e0a34348820502263a1c0c68eb3011600f4099418d80660a34348820502260632019c69100661fc2102c2a905e106861578022831b3acc52382608267372c2108f6529a23da4319877f0f021db43d890850b0a356423c897c8227) (ReplayFast.packedGroup 6 0x37c59c800303022c7c2ab80f915aa08840718b5b014e032c1de83b1165d03e6001817f01c7037c1e58b3881bf155c293814306c6037c5a78367013e182c0538ff7279e1c1427440df8a3e155a068c5930b46187c2d240958bf20002045c467089a38a410d8f8e80fb035c7134051800e014202fcfdf0dd2050a00dc28d2c120522003c007014200340838432800f001c00680a105f60baa003c521013a0284003805f0e6e0a5a003c7cf0a42022c0b8807d013a028400690a70f9a001400683c5079e0274397873705b20b942ee83cb0bde027c00d8335000d006e15c828b00360eac07c408b8a42027414b407d801a1bac29087190a4202742e2816102e2027c4e94007813e00340a58a690116038c2954003800629b4003948a8007001c5c080030a322dea001c16b012a08f41cb807d1716000c3b283bd2ba21ba49d6848904964e343f9409596de05ac04f8007170202540688549214614743568b8b133e06b43b184250dd1034604a816b000e2e0428e8b8b2ba213fc062c4270dd102560038b81073e0fa203ed4b3000f001c04a8b7b018a037c068942700fa523c53640d18aba001c36786c316ce2e2c0a8836d021903161e78006812b001c1e780d100fa29b4003809f1432037c0848567170a1a9406281b5023a1b0c09e94ed2c3e051c41e878d021601d40d6809506ce04345b7411d81be01f4536809f1432001c08486a50ace2e14068823103061454205819b25062dd2084c0d100fa29b404f8a1901ae031471340d1800e0f3c08e400780fa29b45c680070a92158c2ad854f01be2dec0ce8b84800f01f45368183013e1ce4068812706ce04d45bd810916de428c35680070d0104d6a13807d14da060c04f81772bc22dbc35690a2824f037c5c6817916de04245bd817916de01f45368177284d042603e8a6d047a4c6c03e839714d9034603e8a6d01a20d9c086839716dd034603e80d114d901f60c8942b0d8604d4084860f00fa09f4084860f026a1b0c03e8127003d01f60c881690c1e2c5c2fd86030e722dbc1ba810d0a9201f4050801f05d6157c44d8b8c80fb2c5c0c88a1900fa008c1e78b8d059e46da0b4c60f0e5a1cc401181d682130424000413581be04d45c6816916de05bc5b3836b02f3158c086416f8a4e2e2c09a816928d20f420b4c19128561b0c3b2947c826b037c9ea813502a30f2c5b741358ebe14945bd81350a822e141b385510219049e1d081bd162d04762b080de821b04345c0851f14da027c3528ff6821b1ce40868b8b2856148c04f818316f63fdc356841502d21a02086c6c3021a2dec2928a6d013e4a0c3568ff6821b1ce47fb81090c060c542fc41098d4a028421884150bf1029e05383cf2cda157c08480a70a92073c1e4810d16b604740b788db096213ea08ec19d16a614745b08142821b19bc0868a5d033a2d4c28e818f02850436508819113ae064459e88db096249f436180d3299204345a24109814e027cb3681cf0abe24fc52e852711b6050c258939d0cca1cb43808702814f20042a48561148226d437d811d014e524cb2340a7814e003408440a79476029c37d851f15a212c4418854321a21cf49b28934814f2b543178a3b140205e48c58475159a2b1c053851f15a1029e2588825082a4bfc053411d8ac2027c084ca0109460002074c28d051d03460b182350f0d01ee21580050861015e01b8ca10285011e04f8015046a047400989b7079212a41e780470146015c87a8189065e31c4194914509ce05440684057808e028c04f8015046a047400983cf09520f241e189b700ae084c0be819f030609444c68337101e071403d84fb064e0c0466480d102f606940744057813e00540098235023a06e2023c09f002a08d408e8013095226dc90381ad0dfe0e6c058850f035a0e6c04f8015002608d408e84a90dfe02c40598323065e06a40be95d12bc60f3c0e8819109be011c0d3803702860c3427d840300ae30fc66481a280af00dc12180570dae065c13640579d263b047ae92b104b5011e23b81270211004e11a811d136e074404f80992bc606a40d6804700260e5c02b81bf079e0c8c02790a509ce13fc0688477024f15ec0d88025068e42fa02bc0992bc606b411a81a90026011cae89207002204744db81f1078606bc02b8407079e07340e1818d05120974093859b08f9070e90393a5038507369039083012e129c46795c91565070e3128ac8823b027c00a811c83730514254419d8386087a0c3c43b0add0596330830882b3338c094833b065903063ae8b22805f096434591790b9a0594017804d04aa1a3c3b08749001a1a2ca09862f247a030400a8d17199219440008187266e05620b2c02f04b20034060825521ea0cbc345923d0d1e18bc46080d724ee1d24ad8816502b2061c000402f8cb6096401783cf12961a2a0cdc437036a066c30d85370e4620cc40e847e83371c8439394a12c3d065e1158ec4829f053c625406180c201620c7c163070103b630680ec821b125c0864035853200d20c6c20d061d05362c8814c808f0cbc0234189865e0bc2055c5c90155060611f8388804f009c20c401d80360072084d0f30211057e0f282fc82a700c41a6414fac360e420a6c59d082d052e04f82fb074d050e58c8143029a154c5ae8ad7029e2d640068a0f029601e603c924503f61bbc41d414f829a)))) (q (q (ReplayFast.packedGroup 6 0x84c0a287e6804f199c05a4021919e01bc03c809b0846019c04b80492c56008420f848f2b9228d407b89648043012403c82a7029e025cb1588f9199201bc04d80a3001a00540108027054600ac33082772c4e10d4169832104fe0f42015c415119e108c0338049042e28d464582cd109a00ac1958534805701240154021882a012403c82a7029e025cb1588f9119e3324037809b0146108c033800d002a008410b8a35191658d41668071098e21340e5921f0057057c07f80cb0bf23da2010d62b11f2003400a86610176322c010802b0222044a010c02101ea131c16a8984817714f46b393a124a102d650e8a7b0182412203cc097001a00540248433289202ec05a841b083a030cb1582c3005e35cc02a827900f2009c19480bf0a0a0862061c049012e0b6a05ad449012e012416d80bb0092453cae4848f04263494b158c610585015e15d80568113328496940598b96012414280b512fa52dc0ed88130842108c02c86e9121d014e1cf8053018a06b2029c0530dd2109c0db808881730e7c374842726c606b2059d27d0115029e6d680a7065e3dc201acfa91bb23c5401a8f7e814f3ea41508dd881273b0c7d68fa9058a3a52045cc0703a901b62f0806d0c210026213832f0142002400086e90107328451640098b9e01541268009113e35cc211848b091a169418e80f711bd00266b990f50382109c34580a10b9e000487a832f00aa093437484232386002203cc0492112097c00f407782aa02cc7214073a82601ca028c889031500ce2f0860d2c020c94019403b80ee2ffc0288aff007628c4001807917b21d743be87fd0f460f14a298bc880f3020c03bc05115fe000c01d8a3100ee01e2041c3cb17fd01460288083007628c411883e30e122f6403b8bff022e1f24421408387922f6203bc03b094628c201dcb7b007608dc003813a8077027c557808306ce00ec5ec837506f201f43658bfc8077000c57f803b07962ffcb058077077a2f22041c08317b2027c921940c8107027c55b8083013e2abc39f82cb0a4e2ff2041caff17fe0504079823a80ef0b1c96c87c5017101461e78bfe809301dc1e78049014e4222024c08300ee0f3c66480510b960824467800d0c9e0cbc024860d073a0e0c045809301960252049c0930106003400a804907ee4b34068408b81060124028800d00ee0f3c2e5864f118210f41ce84a70c1a0004516842f0c621b5c0458fa2812701440498049010601dc1e780c3001a1834000832f0b96332484489410556241c24a40cb81f22122061c5cb21123e82049d61b010501de024839500a2030c19780830b96012430688f900ee2264049809b2112003400a82ec80ef01241c1808300920aac02880c300ee183447c84a7001a035c2e580152112332406580cd0862038c69240cd880a58e427780ef0861032e06188cf00a2172c8448083009201dc30688f9001a035c2048579001e038c14540c380a20cbc04185cb0092097c3b08409001e026c44c84f903325492041c00100a2001c19782850b960054024897d0c9a316c6d3848103b603ec2478421010604b415e40b592fa10540ed40a78b960142024c00103d2012405a80d500a2001c503865f2c560f3c262923d00ee129c15995c9093a0e9c10989e2809301440538049019a035406180cf079e00dc06584a70939029e06180d5019a01442e580a70d3a15b425388cf006e48040b940cf80a2001c02781e705ba063401b40c3819a001c02880c3118202a406740c381aa01442e580c3009202ec1e78037093a032a061c0d5079e014405a80d5000e172c197801500ee129c84480c301be077424a40f988e228b205ac0b501a9037e07d83e481ab01442e58007017603544be812114c50356066800700a2172c05d80d7065e19bc06a87310cbe030c2fc8a070e3a00dc0f08c09116a037c09240d5ac5602ec91e829721122a0458285751c4e11447c640cd81aa03340289669120e129c24780ca81c746ac107820703e62722065c00700a2129c2e5832f0bf2281c84485ed019632a206ac0cd2cd2035206fc45108ce3d2c1718ee881ab008c02885cb119e42240c240cd800e014414284ac8197014417185cb000202ec2288f3680d31be437b85fd2209005e65f828300d2005a053d15700a101ce039810e80c30004050897d084a029c0308c22814f0054068953280c30184050897d084a0054011809302650186213806100a2297c050801512fa02640308091084a028c1b380e32c12071c18180f701a901860508091084a25f400a806101be02840518a63084e032c05380cd256a0ddc244823d06e50336050897d084a0054213860314be034432540a78142109c06580a314c602644be842525a2046400a83fd0bbe05343988663014e180c09b40a79d52464406640618142028c5318091013225f421292d1023200542138163112e029c030802104ae326428485c5034a032a06ac09901a9038e050897d084a109c1bd8091002a029c06580df9a121422065ce4321061792039c07305fd029e0b182ee80fb01f45ad874f01962834118800314c603f4053811700f220ec4218ad510d61ffc417930f16720efc59740798ac601e203ec07d16720f3c56a92bd01be1ff203ec0e30196283400180c7014e0f3403e40e38196298c1e5854921462ce206fc0cb141a298c05389ca8197) (q (ReplayFast.packedGroup 6 0x461cb44821301ee278c440809700fa4eac884404f80424ae432f801d03ea0bdc0b6868a808b01140524049809200d400d81f103fd00d6002832f003607c40f581e5006a0194211800100f201fc04e8088806b00d400d81e5009e0204aa08069057a01242188d2500023e84050403580f200d400d81df03ca00dc1318037009e01ec0348081015a0d440744003800601ca015c003005502c600193ca815f000c9fb400d801a0322053c00304e50286001815a813f00340e4409d8006088a04dc00d1775026600683b8812f00340ae409180064daa047c0030f75023600186a4811700342ef4089801a1422043c00d07f90206001814480ff000c4be407d80061ada03dc003118101de001941280d3000c9e6406380064f8202cc00325690096006891e8037000c06b4015800627fa006c0150007000c11b80628007000c05082fb0006027c03b8069065e0e9c02c87cf00920004050801b0e1202741e292d7004a0d4c149800d1b5a1194209400d801a58248fa93570ef5009600183310646028401b857b004a001434c81b1057e06ea00dc01b0aea01ec03e401b80ee0f4400680690ed2000c04f83a70f9e028454087070162534400d9673155a085200dc06900b21f3c00180a1001a1cf419e8307003632c203ec003009207fa03dc09f000601dc034832f074e01643e78049014200146d686d508262c14581870d016501a600187cf065e1b4c02c80a1070e0c8c1988069000a29a4101842b1cd215ec0d893c7004901a60018059070e00dc734831e80c7000c0248001014201a202cc00d006b016403e40078ce601fa001c03501421f3c001808700c654a49d5842a8007018c040809f082a274c1b180a10586132c03184150102001c1b1828d013e003421080030b4201aa031c081000e01dc031807b07b21084818407b8f9e028403d4087846e001c1b180010142003409c92c303f102061b180a10c1e0b0c1b1860f0a5d01de00080a1047e0f2c0178069a9a249cc09c82490bf100ce003803280b7008405b4035800e028419783350652022c04480070102028408d807707960cd4194808b010e01341e7809f020201a487a892b238e023c01b805b006901a600380810142046c03b832f07960cd4194809d01160f1402683cf049a099c03480d88117028408d832f218e0374002828d0119021e00380a1023601dc1978081066a0ca41e28087218a0a3404580dd000a0236048809900b63a547af89a12c6e3dfa02dc099014216e40468e891cfe016c6d4408d8142040404b8dcd1e0e05647a8408b8142046c04390c5065e0134384824d01b2022c7438f6f1ee23dcc6e58f4f0b620e12045c09d07960f3c050811b00d3000404f800d00d24a24371808c80d3000404f800d1a4a19c4ae380690119021e19783cb013e172413385cf2062264c440406980d22edc372408180ee028408d94d1079e01341978329013a41dc1ae80dd238e1f348a7831e80ef028408d800700ee0cbc0458081014253440f183a9054a0cd4194809b24e6040412680af014e0a341338087016a19e44898fb8810f3a546ec8f5f1f5a26840949631298a021a05ac3a90002027c00685e90dd229ec0fb90230ce618ec74987d31f55029e05094d121ea02d405380bb2bfa24ca05dc001013e00345f18b2d0ce618ec7498fab1efa0cfc8af40b58142534404f800d00fa02d4afe8b2d0286038431d833e816b000404f800d108232fc29840af8142534404f800d020227dc01b835d01a643d45309419125618ec01a409b8142000486380dd000a0a3404c809b0b7e02bc02d84611bb102be2308f1480b7040402d8097168e30ba04dc0a102023d446e68f071d1204a4b1894c519c502667d68f81012f1184000408b865e022c3e7833506520014048ce871ec63dcc0508f4f068e372a045c0a1066a0ca4044ce871ee63d3c6e593711edd01de00380a1047e047c3e7406389ee0002001c00d0006016625080008067008402c40298b860fb2013c033013208d40008027001a00542fc865f00f2109424485de804f00a40068015004e00ce0318078804f058c0488026805301e401980a302c629c4014800d084e10944cf8001230e120c03b40638c1a008a019c03314e200a40578089001a1adc06380631c35022600686b700864f3468b8165079e14ec04584bf063101de010800d00ee4f2c72140338066068403c4033846a058c0d5803300f1020e213807880a30ca4028407980421a2a038c021042101be01092b880cf004400c80a480af065427286db03b221b43cc8785022900be3268021804200040068049012e077404140218042197cb4480970d1e1d842538428805756c49e54027933e03c2010c0210092007c1f98027012e003400a962b0fe248bca328057003e019c2f58c0917ea4492013c021012e01243b08587003e0fcc03383430d1e59a402b95ff151d008604b804900f2108c01087610b0e1c7412f800d21fa00043348088804301e404d8097001a0054024806f004200ac47e8027005e01c405f402f812e012401782ba804f01e404d800d004e04fc06b4027812e332401080bb009200ac65388fd00de01e4051842300ea003401380b48177003400a80490ece261c2e682ba816b01240378079084638f2038d0890b9a015a015c8cf00de01e404d842300ce003420f95c9040e) (ReplayFast.packedGroup 5 0x246ec8f7100ba00447618c21087100460048dd9001e00340088fa9081600240d68e951bb23dc40c9800100260a3414a8f1501562a9c96882390ec5004e00680111f5200246ec805d081606b474a8f710326178c3bf876d00264ccc84a85d31e2a0aa405581b314ad004e00680091bb2017474a85e30f061e5c0008055081606b47b881930a063e7c7d684e500ae419c2ac856302463e94553824101c9004674a80091bb23dc40c98031054231ec7d640099d2a004401180211f52004c2118f870baa009c7b8801f00123b0a013c0111d2a008c010828d07ea024a009ce9500223dfc271801280430adc15a84271ee23b0c0138f7e802300340308e9500423dfc271801100d60044051832f00bd0046051802103223a540158011006e00f41978ec2807b3dfc271874d1ebe432c214402b801a01847b88e9500423dfc271803f1f520b9c61981fd0dba201c7d68859263e0ca47af402980c20b9a013c00d053a0062010c00d084e3ea474a80a3084600040048f871d86175400f8f7100a63eb404986d7006e0dc400b954a803f00f436e8d70803301847d440139d2a00fc011828d00263dc4b278ec3054e0ad478a81031f51004e011828d07fe0fd40354011801a0182007cf7f001e3b0c0088e95003200a4009902a80333b0c9648fac802700a40e8801a802302bc52f400f9efe297c289804d00ed0036006801f00421172006c013012a01bc000804921ea004c632800f0022006406d90cf0b2258ac0138067001a539c5679103011e14e42734027865e01bc87a804703e9003e0248013065e009ca8e84450b3601c4007832f00de0084028400f80de164c06d800f21ea0cbc038802b008f10b419480468093007c010801318fd009e009905c803f007c013801f00de02a4058401f809201bc00f4047859a39a2013c027003501163748058806701240d6402d811a004c2fc402b80421152012c033000100760008033004219341e7801b21061212009c05b0026020c32f802b0042297a009c01d008a06b400980650059004e00e8045240e461c0278021003a011490395c9002615e400d870a802726cc0098047030e0092032c01d008a481c0279186803b01e400e860d004211cc03283a700d200b464840698c1a0084239801d00ca0e9c51289d30c1a0084239842100ca00741d3918701da03dc32f840501160c5c444809880cb00841a2401d8c02183401084730cbe0074011860d00da07d2027c42100f1011607587670ec21cb432f801d008a058c1e881570136059c195809f010e02f41dd40458662197c00e80212572011402780eb0ece1cbc23980010d161804210806d2946))) (q (ReplayFast.packedGroup 4 0x5e0988015801a0044317806126c6171c0008469000a36546f7845d006206541208e2509a600546fb85bd1c5a02144fd80e7051a1b4c89d8e06802b00349b18def00c236540188421065e387c70d812b1c590046008800108ca113c0538f8c8023003c0084013806a00340008ca10089004671384650001003e23480008013003c6ec80151efe00242118f868013000400485811f4900260078dd9002a3dfc2138fa90baa3eb436b80131d8600240088f711ae200e40488e2a802b3eb40098ec30082003c6ec800909c2005c78a80151ee20d04373828d1f52175c0974015801a005c78a84e100263b0c020800f002a376200bc4e1001a004c7618009001e37643708029185100560818018801f003c009c335001100461988008801f003c03a81750011003e00780090b8e46040008fa508ce074c0538e2a80130044004800f1bb10046008832f1f5a3b0c0048dd91d2a004c0258fa880273a540048dd9032a00340098fa51d2a00447d68c210b8e17bc1b380091bb200c42558f1509ca0ab447b86d3017227ec7cf824109de12742954013801a3a540088fad1842171c0048dd909d604142558001051a3c5489d807f070e005a008c0091bb2003c0088f87084200340008f711f521b7400481ad1d2a37640c986e9002a129456040119d2a) (q (ReplayFast.packedGroup 2 0x13fa001c007001a00740088043000500460068033015e0032001c0630005003600e800c800b0014009400b8c7a002a007c01d079e006c006c00714bd002e006803a800f001c0128008800f00343178011002a004c00b85b1001e38b42e8800108ba001c1208e2509a2002c01d8e1f09ea108c6f781531b29) (ReplayFast.packedGroup 1 0x1005a003c017800d000a132c001934b0025000e001800d000a132c5a8806309cd00160068063001a0024057800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34817 : (runProg 6 (evenMask 217) (s34817,get4 s34817 0) p34817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h48 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7774,(R u1 Z3 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4751,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1736 u36 36),Z5852,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2685 100),Z6914,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3881,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,Z4980,Z961,Z961⟩,⟨(R Z1999 u47 47),Z6148,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2885 u24 24),Z7058,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨(R Z1176 u88 88),Z5176,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z7295,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4438,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1421 90),(R Z5405 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6694,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3352,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4851,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1847 100),Z5980,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2733 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z3986 u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z990,Z5011,Z990,Z990⟩,⟨(R u48 (R u38 Z2044 38) 48),Z6200,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u113 Z2955 113),Z7159,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4190 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1287,Z5220,Z1287,Z1287⟩,⟨(R u44 Z2252 44),Z6458,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3232 63),(R Z7342 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z602,Z4522,Z602,Z602⟩,⟨Z1438,Z5491,Z1438,Z1438⟩,⟨(R u113 Z2533 113),Z6728,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z810 u112 112),Z4908,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1918 u102 102),Z6032,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2773 38),Z6979,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z247,Z4038,Z247,Z247⟩,⟨(R Z1021 u88 88),Z5054,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2130,Z6260,Z2130,Z2130⟩,⟨(R u127 Z3049 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4254 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z5289,Z1355,Z1355⟩,⟨Z2343,(R Z6566 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3259 127),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4630,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1530 94),Z5636,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2550 49),Z6785,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3527,(R Z7622 u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z888 u26 26),(R Z4939 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1936 38),(R Z6100 u122 122),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2841 127),Z7012,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4090,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1075,(R Z5077 u86 86),Z1075,Z1075⟩,⟨(R u44 Z2150 44),(R (R Z6364 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3115,Z7257,Z3115,Z3115⟩⟩,⟨⟨Z496,Z4318,Z496,Z496⟩,⟨Z1390,(R Z5325 u86 86),Z1390,Z1390⟩,⟨(R u48 (R u38 Z2363 38) 48),Z6614,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨(R u127 Z3292 127),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4692,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5745,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6822 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3582,(R Z7687 u122 122),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7801 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z4777,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u102 102),Z5866,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2690 100),Z6922,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3895,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z967,Z4989,Z967,Z967⟩,⟨Z2016,(R Z6168 u122 122),Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R (R Z7085 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z375,Z4148,Z375,Z375⟩,⟨Z1181,(R Z5195 u86 86),Z1181,Z1181⟩,⟨Z2229,Z6414,Z2229,Z2229⟩,⟨Z3177,(R (R Z7311 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4450,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z5411 u86 86),Z1425,Z1425⟩,⟨(R u49 Z2513 49),(R Z6706 u122 122),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3392,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4877,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5994,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4002,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1000,Z5034,Z1000,Z1000⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨Z2968,Z7186,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z414 1),Z4210,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5244,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6468 u104 104),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3241 63),(R Z7363 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4530,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,(R (R Z7564 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4916,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R (R Z6046 u24 24) u88 88),Z1923,Z1923⟩,⟨(R Z2801 u86 86),Z6993,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z264,Z4046,Z264,Z264⟩,⟨Z1027,Z5060,Z1027,Z1027⟩,⟨Z2135,Z6288,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z7221,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,(R Z4272 u86 86),Z472,Z472⟩,⟨Z1366,Z5295,Z1366,Z1366⟩,⟨Z2348,(R Z6576 u104 104),Z2348,Z2348⟩,⟨Z3264,(R Z7433 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4646,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5690,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2571 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3538,Z7650,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z913 u86 86),(R Z4946 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u38 Z1940 38),Z6112,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2850 127),(R Z7020 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4100,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1095,(R Z5083 u86 86),Z1095,Z1095⟩,⟨Z2154,(R (R Z6372 u24 24) u88 88),Z2154,Z2154⟩,⟨(R (R Z3121 u108 108) u122 122),Z7268,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z500,Z4338,Z500,Z500⟩,⟨Z1399,(R Z5350 u86 86),Z1399,Z1399⟩,⟨Z2381,(R Z6628 u122 122),Z2381,Z2381⟩,⟨(R Z3316 u112 112),(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u94 Z713 94),Z4724,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5817,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z6859,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7741 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R (R Z7829 u104 104) u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4783,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),Z5960,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2695,(R (R Z6932 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u100 Z176 100),Z3931,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z973,Z4999,Z973,Z973⟩,⟨(R Z2028 u104 104),(R (R Z6180 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7091 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z379 u24 24),Z4168,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1259 u26 26),(R Z5201 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u108 108),Z6426,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3199 u30 30),(R (R Z7316 u24 24) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨Z1429,Z5436,Z1429,Z1429⟩,⟨(R u113 Z2525 113),Z6714,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R (R Z7544 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4886,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6008,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2755,Z6962,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1010,Z5040,Z1010,Z1010⟩,⟨Z2110,Z6228,Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R (R Z7202 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4230,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5256,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2304,Z6482,Z2304,Z2304⟩,⟨(R u127 Z3250 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4542,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1470 u30 30),Z5600,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),Z6752,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7569,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4926,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1928 38),Z6066,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6998,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4058 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1049,Z5067,Z1049,Z1049⟩,⟨(R u44 Z2139 44),Z6318,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,Z7236,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u26 26),(R Z4290 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨(R u48 Z2352 48),Z6588,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3268 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4664,Z671,Z671⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5725,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2593 u122 122),(R (R Z6798 u24 24) u88 88),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3543,Z7663,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,(R Z4951 u86 86),Z925,Z925⟩,⟨(R u38 Z1944 38),Z6122,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2860,Z7032,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z4116,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1129,Z5095,Z1129,Z1129⟩,⟨Z2169,(R (R Z6378 u24 24) u88 88),Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R Z7276 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4350,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1403,(R Z5371 u86 86),Z1403,Z1403⟩,⟨(R (R Z2396 u102 102) u112 112),Z6658,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3320,(R (R Z7510 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z717 94),Z4734,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5825,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,⟨Z3596,(R Z7752 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7852 u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4796 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1798 100),Z5970,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),(R Z6945 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3976,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z980,Z5006,Z980,Z980⟩,⟨(R u38 Z2034 38),Z6188,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2921 49),(R Z7111 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4182,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1265 90),(R Z5206 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6442,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u94 Z3218 94),(R Z7331 u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u44 Z585 44),Z4492,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1433 90),Z5462,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2529 113),Z6721,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4901,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1874 38),Z6022,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2767 38),Z6972,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),Z5045,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2116,(R (R Z6240 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4243,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5265,Z1341,Z1341⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4550,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1482 94),Z5606,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2546 49),(R Z6772 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z877,Z4934,Z877,Z877⟩,⟨(R u38 Z1932 38),Z6080,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),Z7006,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4072,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z5072,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2146,(R (R Z6352 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3086,Z7253,Z3086,Z3086⟩⟩,⟨⟨Z489,(R Z4306 u86 86),Z489,Z489⟩,⟨Z1382,Z5310,Z1382,Z1382⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z6598 u122 122),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7495 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4682,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5735,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7671 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,⟨Z949,Z4960,Z949,Z949⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z7041,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4124,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2184 u108 108),(R (R Z6390 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7291 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4366,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,(R Z5397 u86 86),Z1413,Z1413⟩,⟨(R (R Z2400 u102 102) u112 112),Z6668,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3327,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z4743,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z6907,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3616,(R Z7765 u122 122),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7797 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4752 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1752 100),Z5855,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2687 100),Z6915,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3884,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z964,Z4983,Z964,Z964⟩,⟨(R Z2001 u47 47),Z6156,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2886,(R (R Z7068 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z354,Z4140,Z354,Z354⟩,⟨(R Z1177 u88 88),Z5177,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2191 44),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3164 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4442,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1422 90),(R Z5406 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6696,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3355,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4856,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1848 100),Z5982,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2738 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z187 100),(R Z3988 u86 86),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z995 u24 24),Z5029,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6202,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u113 Z2956 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5236,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6460,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 Z3234 63),Z7354,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z605,Z4524,Z605,Z605⟩,⟨Z1439,Z5492,Z1439,Z1439⟩,⟨(R u113 Z2534 113),Z6729,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R (R Z7561 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z4909,Z811,Z811⟩,⟨(R Z1919 u102 102),Z6034,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2781,Z6980,Z2781,Z2781⟩⟩,⟨⟨Z261,Z4040,Z261,Z261⟩,⟨(R Z1022 u88 88),Z5056,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2131,Z6264,Z2131,Z2131⟩,⟨(R u127 Z3050 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4262 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z5290,Z1356,Z1356⟩,⟨Z2344,(R Z6568 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z7411,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5650,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2551 49),(R Z6786 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,Z7644,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z889 u26 26),(R Z4941 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1937 38),Z6102,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2846 127),Z7014,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4092,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1082,(R Z5080 u86 86),Z1082,Z1082⟩,⟨(R u44 Z2151 44),(R (R Z6366 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7258 u104 104),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z497 90),Z4322,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1392,(R Z5341 u86 86),Z1392,Z1392⟩,⟨(R u48 Z2364 48),Z6616,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3295 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,Z4698,Z708,Z708⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6825,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,Z7733,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7806,(R u1 Z15 1)⟩,⟨(R u79 Z746 79),Z4778,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨Z2691,(R Z6925 u104 104),Z2691,Z2691⟩⟩,⟨⟨Z172,Z3903,Z172,Z172⟩,⟨Z969,Z4990,Z969,Z969⟩,⟨(R Z2024 u104 104),Z6172,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7086 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z376 u24 24),Z4158,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1235,(R Z5196 u86 86),Z1235,Z1235⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨Z3185,(R (R Z7312 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z556 79),Z4458,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1426,(R Z5415 u86 86),Z1426,Z1426⟩,⟨(R u49 Z2515 49),(R Z6710 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z4880,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5996,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4004,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1004,Z5036,Z1004,Z1004⟩,⟨Z2086,Z6220,Z2086,Z2086⟩,⟨Z2977,(R (R Z7188 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),Z4212,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5245,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7381 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4532,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1464,Z5587,Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6746,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4919,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1925 38),(R (R Z6048 u24 24) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6994 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u38 Z267 38),Z4052,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1031,Z5062,Z1031,Z1031⟩,⟨Z2136,(R Z6292 u122 122),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z7226 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4282 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1367,Z5296,Z1367,Z1367⟩,⟨(R u48 Z2349 48),Z6578,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3265 63),Z7464,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4652,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5699,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2573 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3539,(R Z7653 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,(R Z4947 u86 86),Z917,Z917⟩,⟨(R u38 Z1941 38),(R (R Z6114 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2852 127),Z7024,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4104,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5085 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2155,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2155,Z2155⟩,⟨(R Z3122 u108 108),(R Z7271 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z501 90),Z4342,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1400,(R Z5365 u86 86),Z1400,Z1400⟩,⟨Z2384,(R Z6632 u104 104),Z2384,Z2384⟩,⟨Z3317,(R (R Z7506 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z714 94),Z4726,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1657 u88 88),Z5820,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6865 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z7742,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7832 u104 104) u122 122),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4786 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),Z5962,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6933,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z177 100),Z3955,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z974,Z5000,Z974,Z974⟩,⟨Z2029,Z6182,Z2029,Z2029⟩,⟨Z2912,(R (R Z7092 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z380,Z4170,Z380,Z380⟩,⟨(R Z1260 u26 26),(R Z5202 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u108 108),Z6428,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3201 u30 30),(R (R Z7317 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z579,Z4472,Z579,Z579⟩,⟨Z1430,Z5447,Z1430,Z1430⟩,⟨(R u113 Z2526 113),Z6716,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4887,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6014,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u38 Z2756 38),Z6965,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1011,Z5041,Z1011,Z1011⟩,⟨Z2112,(R Z6230 u122 122),Z2112,Z2112⟩,⟨(R Z2990 u26 26),(R (R Z7203 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1328 90),Z5260,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2317 u47 47),Z6486,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3251 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4544,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1471 u30 30),Z5601,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6757 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,Z7570,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4929,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1929 38),Z6068,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2806,Z6999,Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),(R Z4060 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1063,Z5068,Z1063,Z1063⟩,⟨(R u44 Z2140 44),Z6344,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,(R Z7237 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R Z485 u26 26),(R Z4292 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨(R u38 Z2356 38),Z6590,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3269 63),(R (R Z7492 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,Z4668,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5729,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2594,Z2594⟩,⟨Z3553,Z7665,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z926,Z4955,Z926,Z926⟩,⟨(R u38 Z1945 38),Z6124,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2871,Z7034,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z335 79),Z4118,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨Z2171,(R (R Z6380 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u63 Z3128 63),(R (R Z7277 u104 104) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z507,Z4358,Z507,Z507⟩,⟨Z1404,(R Z5390 u86 86),Z1404,Z1404⟩,⟨(R Z2397 u112 112),Z6660,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3323,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z719,(R Z4735 u86 86),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5826,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6898,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3613,Z7755,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4797 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),(R (R Z5974 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3978,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z984,Z5007,Z984,Z984⟩,⟨(R u48 Z2038 48),Z6194,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2932 49),Z7116,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4184,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R Z5207 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2246 44),(R Z6446 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u94 Z3219 94),(R Z7336 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z586,Z4502,Z586,Z586⟩,⟨(R u90 Z1434 90),Z5481,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2530 113),Z6723,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),Z4904,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,(R Z6026 u122 122),Z1912,Z1912⟩,⟨Z2768,Z6974,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1018 u88 88),Z5046,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2119,Z6244,Z2119,Z2119⟩,⟨(R u63 Z3025 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4552,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6777,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7591,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z885 u26 26),Z4935,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1933 38),Z6090,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2834 127),Z7007,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4074,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z5073 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2147 44),(R (R Z6354 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3087 44),Z7254,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4308 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1383,Z5311,Z1383,Z1383⟩,⟨(R u48 Z2360 48),(R Z6600 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3273 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4684,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5736,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,Z7674,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,⟨Z951,Z4963,Z951,Z951⟩,⟨Z1978,Z6138,Z1978,Z1978⟩,⟨(R Z2882 u24 24),Z7045,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4126 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1167,Z5172,Z1167,Z1167⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6392 u24 24) u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),(R Z7292 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R Z5400 u86 86),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6670 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3335,(R (R Z7527 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z732 15),Z4744,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6909,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3617,Z7766,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7799 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4768 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1753 100),Z5860,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2688,Z6917,Z2688,Z2688⟩⟩,⟨⟨(R Z165 u36 36),Z3885,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z965,Z4984,Z965,Z965⟩,⟨(R Z2002 u47 47),Z6162,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2896,(R (R Z7082 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,⟨(R Z1179 u88 88),Z5186,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2197 44),Z6404,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3165 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4444,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1423 90),(R Z5409 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2509 49),(R Z6698 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R (R Z7536 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4857,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1854 100),Z5984,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2739 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z188,Z3990,Z188,Z188⟩,⟨Z998,Z5030,Z998,Z998⟩,⟨(R u38 Z2046 38),(R Z6208 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2958 113),Z7180,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4202,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1316 90),Z5239,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6462,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 Z3237 63),(R Z7355 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z608,Z4526,Z608,Z608⟩,⟨Z1440,Z5493,Z1440,Z1440⟩,⟨(R u113 Z2535 113),Z6731,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R (R Z7562 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4910,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),Z6040,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2790,(R Z6981 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R u38 Z262 38),Z4042,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1023,(R Z5057 u86 86),Z1023,Z1023⟩,⟨Z2133,Z6272,Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R Z4266 u86 86),Z455,Z455⟩,⟨Z1357,Z5291,Z1357,Z1357⟩,⟨Z2345,Z6570,Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R Z7416 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4642,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5661,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2568 113),Z6789,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3531,(R Z7645 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z904 90),(R Z4944 u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u38 Z1938 38),Z6104,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2847 127),(R Z7016 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4096,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1083,(R Z5081 u86 86),Z1083,Z1083⟩,⟨(R u44 Z2152 44),(R (R Z6368 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3119 u122 122),(R Z7265 u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z498,Z4326,Z498,Z498⟩,⟨Z1393,(R Z5345 u86 86),Z1393,Z1393⟩,⟨(R u38 Z2368 38),Z6622,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3297 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4704,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5751,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3586,Z7739,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7813,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4781,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5886,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2692 100),Z6929,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z173,Z3907,Z173,Z173⟩,⟨Z970,Z4991,Z970,Z970⟩,⟨(R Z2025 u104 104),Z6174,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7087 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z377 u24 24),Z4160,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1247,(R Z5197 u86 86),Z1247,Z1247⟩,⟨Z2231,Z6418,Z2231,Z2231⟩,⟨Z3194,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,(R Z5416 u86 86),Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R Z6712 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R (R Z7542 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z35,Z35⟩,⟨(R u48 (R u15 Z765 15) 48),Z4881,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5998,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2750,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1005,Z5037,Z1005,Z1005⟩,⟨Z2107,Z6222,Z2107,Z2107⟩,⟨Z2986,(R Z7195 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z421 1),Z4226,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1322 90),Z5246,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2300,Z6472,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7394 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4534,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1465,Z5591,Z1465,Z1465⟩,⟨(R u113 Z2540 113),Z6749,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4921 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1926 38),Z6050,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6995,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z4054,Z275,Z275⟩,⟨Z1032,Z5065,Z1032,Z1032⟩,⟨(R u44 Z2137 44),(R (R Z6294 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),(R Z7231 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4284 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1369,Z5297,Z1369,Z1369⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6580,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u63 Z3266 63),Z7486,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4656,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1542 94),Z5700,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2574 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3540,Z7656,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,(R Z4949 u86 86),Z922,Z922⟩,⟨(R u38 Z1942 38),(R (R Z6116 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2855,Z7025,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z4110,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5086 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2156,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2156,Z2156⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7272 u104 104),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨Z1401,(R Z5366 u86 86),Z1401,Z1401⟩,⟨Z2393,(R Z6648 u104 104),Z2393,Z2393⟩,⟨Z3318,(R (R Z7508 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z715,Z4730,Z715,Z715⟩,⟨Z1659,Z5821,Z1659,Z1659⟩,⟨Z2645,(R Z6867 u104 104),Z2645,Z2645⟩,⟨Z3594,Z7744,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7839 u122 122),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R Z4788 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1796 100),Z5964,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6934,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z178,Z3971,Z178,Z178⟩,⟨Z978,Z5004,Z978,Z978⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6184,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u49 Z2914 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z390,Z4178,Z390,Z390⟩,⟨(R u90 Z1262 90),(R Z5203 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2240 u108 108),Z6436,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u94 Z3212 94),(R (R Z7318 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u44 Z580 44),Z4482,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1431 90),Z5456,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2527 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3413,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4891,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R u38 Z2761 38),Z6968,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1012,Z5042,Z1012,Z1012⟩,⟨Z2113,(R Z6232 u122 122),Z2113,Z2113⟩,⟨(R Z2991 u26 26),(R (R Z7205 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4234,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5261,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2318 u47 47),(R Z6490 u122 122),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3252 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1478 94),Z5602,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2544 49),Z6762,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R Z7571 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z4930,Z864,Z864⟩,⟨(R u38 Z1930 38),Z6070,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2814 63),Z7001,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4062,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1064,Z5070,Z1064,Z1064⟩,⟨Z2144,(R Z6346 u122 122),Z2144,Z2144⟩,⟨(R u44 Z3083 44),Z7249,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z486,(R Z4294 u86 86),Z486,Z486⟩,⟨Z1377,Z5304,Z1377,Z1377⟩,⟨(R u38 Z2357 38),Z6594,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7493 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4672,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5730,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7667 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z941,Z4958,Z941,Z941⟩,⟨(R u38 Z1946 38),Z6132,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2876,(R Z7035 u122 122),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z340 79),Z4120,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1150 u24 24),Z5125,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2180,(R (R Z6386 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u63 Z3140 63),(R Z7289 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨Z1411,(R Z5394 u86 86),Z1411,Z1411⟩,⟨(R (R Z2398 u102 102) u112 112),Z6662,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3324,(R (R Z7522 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4738,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5835,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),Z6902,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3614,Z7757,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4827,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),(R (R Z5976 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z184,Z3980,Z184,Z184⟩,⟨Z985,Z5009,Z985,Z985⟩,⟨(R u48 Z2039 48),Z6196,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2952 113),Z7131,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4186,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5215,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6448 u122 122),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u94 Z3223 94),Z7339,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z593,Z4508,Z593,Z593⟩,⟨(R u90 Z1435 90),Z5486,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2531 113),(R Z6724 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z790 79),(R Z4905 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1913,(R Z6028 u122 122),Z1913,Z1913⟩,⟨(R u38 Z2769 38),(R Z6975 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1019 u88 88),Z5048,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2121,Z6248,Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R (R Z7209 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z5267,Z1344,Z1344⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4624,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5630,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3510,(R Z7596 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z886 u26 26),Z4936,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1934 38),Z6096,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2837 127),(R Z7009 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨(R Z1072 u86 86),(R Z5075 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2148 44),(R (R Z6356 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3091 44),Z7255,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z492,(R Z4310 u86 86),Z492,Z492⟩,⟨Z1388,Z5312,Z1388,Z1388⟩,⟨(R u48 Z2361 48),(R Z6604 u104 104),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7498 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z702,Z4686,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5737,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6809,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,Z7683,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨Z952,Z4964,Z952,Z952⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨(R Z2883 u24 24),(R Z7046 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4128 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1168,Z5173,Z1168,Z1168⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6394 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3154 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4426,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1418 u26 26),(R Z5401 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6672 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3341,(R (R Z7528 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z735 15),Z4745,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5850,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,(R Z6910 u104 104),Z2682,Z2682⟩,⟨Z3618,(R Z7767 u122 122),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7800 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4776,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1754 100),Z5862,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2689 100),(R (R Z6918 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3886,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z966,Z4988,Z966,Z966⟩,⟨Z2015,Z6164,Z2015,Z2015⟩,⟨(R Z2906 u104 104),(R (R Z7083 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z374 u24 24),Z4146,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1180 u88 88),(R Z5193 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2198 44),Z6412,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3166 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1424 90),(R Z5410 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2511 49),(R Z6700 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R (R Z7537 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4876,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1860 100),Z5992,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2743 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3998,Z194,Z194⟩,⟨Z999,Z5033,Z999,Z999⟩,⟨(R u48 Z2050 48),Z6210,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2961 u122 122),(R Z7181 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z411 1),Z4206,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1317 90),Z5240,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6466 u104 104),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u63 Z3238 63),Z7360,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z612,Z4528,Z612,Z612⟩,⟨Z1445,Z5497,Z1445,Z1445⟩,⟨(R u113 Z2536 113),Z6733,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4914,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z6042,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),Z6992,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z4044,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1025,Z5058,Z1025,Z1025⟩,⟨Z2134,Z6280,Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z7218,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4270 u86 86),Z459,Z459⟩,⟨Z1364,Z5292,Z1364,Z1364⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7432,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4644,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1536 94),Z5687,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2570 113),Z6791,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,Z7648,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z905 90),(R Z4945 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u38 Z1939 38),Z6108,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2849 127),(R Z7019 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4098,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1086,(R Z5082 u86 86),Z1086,Z1086⟩,⟨Z2153,(R (R Z6370 u24 24) u88 88),Z2153,Z2153⟩,⟨(R (R Z3120 u108 108) u122 122),Z7266,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z499 90),Z4328,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1394,(R Z5349 u86 86),Z1394,Z1394⟩,⟨Z2380,(R Z6626 u122 122),Z2380,Z2380⟩,⟨(R u127 Z3299 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z712,Z4706,Z712,Z712⟩,⟨(R Z1629 u30 30),Z5752,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2634 113),Z6840,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7740 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7827 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4782,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2693 100),Z6930,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z174 100),Z3927,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z972,Z4995,Z972,Z972⟩,⟨(R Z2027 u104 104),(R (R Z6178 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),Z4164,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1248,(R Z5200 u86 86),Z1248,Z1248⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3198,(R (R Z7314 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z562,Z4466,Z562,Z562⟩,⟨Z1428,(R Z5417 u86 86),Z1428,Z1428⟩,⟨(R u49 Z2524 49),Z6713,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R (R Z7543 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4883,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6006,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2753,Z6959,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1006,Z5039,Z1006,Z1006⟩,⟨Z2108,Z6226,Z2108,Z2108⟩,⟨(R Z2988 u26 26),Z7199,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4228,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5255,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2303,Z6478,Z2303,Z2303⟩,⟨(R u127 Z3249 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4536,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1468 u30 30),Z5596,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2541,(R (R Z6750 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3488,Z7568,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4924,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1927 38),Z6056,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6997,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z4056,Z284,Z284⟩,⟨Z1046,Z5066,Z1046,Z1046⟩,⟨(R u44 Z2138 44),Z6298,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),Z7234,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4288 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1370,Z5300,Z1370,Z1370⟩,⟨(R u48 Z2351 48),Z6586,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7489 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z669,Z4662,Z669,Z669⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5705,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2577 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3542,(R Z7660 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,(R Z4950 u86 86),Z924,Z924⟩,⟨(R u38 Z1943 38),Z6120,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2859,Z7031,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z4114,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5087 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2167,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2167,Z2167⟩,⟨Z3124,(R Z7274 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z504 90),Z4348,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1402,(R Z5370 u86 86),Z1402,Z1402⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6652 u104 104) u122 122),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3319,(R (R Z7509 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z716 94),Z4732,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5822,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R (R Z6887 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3595,Z7746,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7850 u122 122),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4791 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1797 100),Z5968,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z6943,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3974,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z979,Z5005,Z979,Z979⟩,⟨(R u38 Z2033 38),Z6186,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4180,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5205 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,Z6438,Z2241,Z2241⟩,⟨(R u94 Z3213 94),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u44 Z581 44),Z4488,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1432 90),Z5457,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2528 113),Z6719,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4892,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z6018,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2763 38),Z6969,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1016,Z5044,Z1016,Z1016⟩,⟨Z2115,(R (R Z6238 u24 24) u88 88),Z2115,Z2115⟩,⟨Z3018,(R (R Z7206 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4242,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5262,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2319 u47 47),(R Z6492 u122 122),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3253 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4548,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1481 94),Z5605,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2545 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,Z7572,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨Z876,Z4931,Z876,Z876⟩,⟨(R u38 Z1931 38),(R Z6076 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2815 63),(R Z7002 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4064,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1065,Z5071,Z1065,Z1065⟩,⟨Z2145,(R (R Z6350 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u44 Z3085 44),(R Z7250 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4302 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1381,Z5306,Z1381,Z1381⟩,⟨Z2358,Z6596,Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,Z4676,Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5732,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R Z7669 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨Z948,Z4959,Z948,Z948⟩,⟨(R u38 Z1948 38),Z6134,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2880,(R (R Z7039 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z341 79),Z4122,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),Z5142,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6388 u24 24) u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3151 127),Z7290,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4364,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,(R Z5395 u86 86),Z1412,Z1412⟩,⟨(R Z2399 u102 102),Z6666,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3325,(R (R Z7523 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),Z4740,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u36 36),(R (R Z6903 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3615,Z7764,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,Z4836,Z758,Z758⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3982,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z986,Z5010,Z986,Z986⟩,⟨Z2040,Z6198,Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z7133,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4188,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1274,Z5219,Z1274,Z1274⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6456,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R Z3224 u122 122),Z7341,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R u90 Z1436 90),Z5488,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2532 113),Z6727,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R (R Z7555 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z792 79),Z4906,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1917,Z6030,Z1917,Z1917⟩,⟨(R u38 Z2772 38),Z6978,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z244,Z4032,Z244,Z244⟩,⟨Z1020,Z5049,Z1020,Z1020⟩,⟨Z2128,Z6256,Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4250,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,Z5285,Z1349,Z1349⟩,⟨Z2342,Z6558,Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4628,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1529 94),Z5632,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2549 49),Z6783,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7604 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z887,(R Z4937 u86 86),Z887,Z887⟩,⟨(R u38 Z1935 38),(R Z6098 u122 122),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2840 127),Z7010,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4080,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R Z5076 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2149 44),(R (R Z6362 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3106,(R Z7256 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z495 90),(R Z4312 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1389,(R Z5320 u86 86),Z1389,Z1389⟩,⟨(R u48 (R u38 Z2362 38) 48),Z6608,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R u127 Z3291 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4688,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5741,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6812,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3581,Z7685,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z162,Z3880,Z162,Z162⟩,⟨Z960,Z4979,Z960,Z960⟩,⟨(R Z1998 u47 47),(R Z6144 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2884 u24 24),(R (R Z7054 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z349,Z4130,Z349,Z349⟩,⟨Z1174,Z5175,Z1174,Z1174⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6396 u24 24) u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3162 127),Z7294,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4428,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1420 u26 26),(R Z5402 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6690,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R (R Z7529 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z738 15),Z4749,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1712,Z5851,Z1712,Z1712⟩,⟨(R u100 Z2683 100),Z6913,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3619,(R Z7768 u122 122),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34817 ok34817)
