import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s27305 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117658684096528) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 116559910109230) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1099000915765919782) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 134151425392676) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033271307) (lf 116561320345664) (lf 5033271307) (lf 5033271307)) (node (lf 7315169293) (lf 136353670414390) (lf 7315169293) (lf 7315169293)) (node (lf 14027440272) (lf 909835982755938374) (lf 14027440272) (lf 14027440272)) (node (lf 16980598971) (lf 129755526299716) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 136349105946640) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 16644751572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 86322065875085) (lf 981901277469032476) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 891789698409218060) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941733) (lf 8707691942095406694412) (lf 1941733) (lf 1941733)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 89620667269148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 864793387331960884) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162635) (lf 13556768842) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846315699) (lf 8707745998485074772004) (lf 16846315699) (lf 16846315699))) (node (node (lf 5167521805) (lf 16644595788) (lf 5167521805) (lf 5167521805)) (node (lf 32439284441139) (lf 136352327368768) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 990907373118521426) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067245789) (lf 9002839868166017318962) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182836931262867980292) (lf 116557897138192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565532897448) (lf 136354476015706) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103322218653) (lf 7231970428395444469768) (lf 139103322218653) (lf 139103322218653)) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 123156577026088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 1004392886789505044) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 6936714443421567451156) (lf 16040911047) (lf 16040911047)) (lf 3227987))) (node (node (node (lf 11074117765) (lf 95668450787374) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 113257214492724) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 936846585403932722) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513108) (lf 108863060230186) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301723143) (lf 14362894448) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834789) (lf 981897974504865868) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 6567707497755597504520) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345131196) (lf 9002947960054632546364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 9297915703657241051164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393243) (lf 14966390792) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890896033) (lf 9003001974662858768392) (lf 123709890896033) (lf 123709890896033)) (lf 3178789)) (node (node (lf 1564833) (lf 864783494948585512) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 909808494965243924) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 7231925398996240449556) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 13087146036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 138555109113908) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 936852082962071612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150697582724241866934) (lf 114361557975096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728584) (lf 702640711807500304) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93089501971846011145191444) (lf 1135026961187029068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 8707601867903835865096) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 12550627475) (lf 9297996768450533867548) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 1099000913752653832) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 7305676342096147333132) (lf 1990887) (lf 1990887)) (lf 3408183)) (node (node (lf 532513) (lf 1135024765116842024) (lf 532513) (lf 532513)) (node (lf 127008023109831) (lf 1004406082002976804) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 93469494558756) (lf 138554371817700) (lf 138554371817700)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 123158389719056) (lf 1204357) (lf 1204357)) (node (lf 1026913085091496068) (lf 116559910404142) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291179273090748661770) (lf 990885382885965866) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200706640) (lf 7305712384087305895972) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 11476770955) (lf 107215269527616) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 864793388137316410) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1099000917913403462) (lf 1728595) (lf 1728595)) (node (lf 16846250171) (lf 114362765934666) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 1116998270368350224) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 16644833492) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718491165) (lf 134149546344456) (lf 68725718491165) (lf 68725718491165)) (lf 17249018049)) (node (node (lf 121506572230797) (lf 1135023664799907868) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 936825694683004940) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 8117450174931155845132) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 123156242333724) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 105558217064500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 14094426194) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675407238955417700) (lf 8707773020082839044132) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 86321394720901) (lf 123159128072270) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 117661972824128) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929188018558074372242) (lf 5460866824533992112136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139105067049149) (lf 7453367409167124955186) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 954848892909928580) (lf 981863891120898064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 138553498501232) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 7305793433487435923464) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3293461)) (node (node (lf 8117414155484147122316) (lf 7084369471799921393704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705601568) (lf 12819005460) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 95668451278894) (lf 13221798021) (lf 13221798021)) (node (lf 12416524455) (lf 15034122292) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 1004406083345154104) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135041812513980628) (lf 7674674290458467172394) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745239183) (lf 123159933640794) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 119860995244108) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 8707529810309797806088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872510601273245884) (lf 7674755369545411149892) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 172041) (lf 837755296490618908) (lf 172041) (lf 172041)) (node (lf 7010609527555859234970) (lf 882810539452432392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005126304) (lf 6272631652368769122316) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424553)) (node (node (lf 1564827) (lf 981877083783921704) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1004418175557320724) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 9002839851673342902292) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 139273) (lf 138551552344116) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 1008911881861595190) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465229) (lf 891820484734795844) (lf 5436465229) (lf 5436465229)) (node (lf 17249018101) (lf 134152767569976) (lf 17249018101) (lf 17249018101))) (node (node (lf 114908697059465) (lf 756683905725431824) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 16643915852) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 8707610875103090622472) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 8043618171440365453450) (lf 1116998271173656604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575925) (lf 1004392886252634124) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 103363488743436) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 15100813469) (lf 123156577517608) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 1004411579561197604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16913375460) (lf 7305676355290286866468) (lf 16913375460) (lf 16913375460)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 136352529252368) (lf 1204359) (lf 1204359)) (node (lf 30239321546759) (lf 136354475655214) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416439435) (lf 14966784056) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 7674674287159932289060) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 14227701795) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 136351924715578) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 990902975072010314) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366109) (lf 120960238452816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 123154966609936) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 138555109834876) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 8707664918298619166728) (lf 123709890978005) (lf 123709890978005)) (lf 3219847)) (node (node (lf 121506840682645) (lf 954858789788827688) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 990896930777956364) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 8117477196528920117260) (lf 16443547813) (lf 16443547813)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 878301994170105896) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 136352327270452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 15839256684) (lf 51132727140421) (lf 51132727140421)) (node (lf 1675407238955302964) (lf 101166210285606) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 85771571798154) (lf 119860996104282) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089973376620322978) (lf 136353670496320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206611) (lf 6936606350433440595976) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224653533) (lf 7231970454783723536440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 116558702747780) (lf 756690502795198492) (lf 116558702747780) (lf 116558702747780)) (node (lf 94902964506261946789871642) (lf 860268901815189512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 778273) (lf 8043600163634562908200) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 1004400583371014164) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136354878750888) (lf 103364025614356) (lf 136354878750888) (lf 136354878750888)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 105564055535668) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 15034138676) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967755) (lf 945860937456959544) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 8707755008982864412714) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 15033983088) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 138552693194828) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 90169080578056) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056863) (lf 8707800059272789360708) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 123155771719708) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 891787499385962504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 7231862344203410636812) (lf 942187) (lf 942187)) (lf 3457325)) (node (node (lf 1826967) (lf 954876381975134248) (lf 1826967) (lf 1826967)) (node (lf 125358554259650) (lf 1098983322371915796) (lf 125358554259650) (lf 125358554259650)) (node (lf 15772246187) (lf 8707745989688981749780) (lf 15772246187) (lf 15772246187)) (lf 3277173))) (node (node (node (lf 92918464454789) (lf 136352529563702) (lf 92918464454789) (lf 92918464454789)) (node (lf 4093992997) (lf 116560446980150) (lf 4093992997) (lf 4093992997)) (node (lf 5436465169) (lf 936856481008582724) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284664) (lf 115461338054716) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114909770817673) (lf 756683909751963664) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669491) (lf 116562057887822) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 6936741458422261956616) (lf 121510733373595) (lf 121510733373595)) (lf 2023647)) (node (node (lf 51131384569877) (lf 117658213777436) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389140541) (lf 12818939916) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 114358605185036) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 303139) (lf 1134999473396514856) (lf 303139) (lf 303139)) (node (lf 4765294601) (lf 1004418176631062564) (lf 4765294601) (lf 4765294601)) (node (lf 7449731119) (lf 103365099356196) (lf 7449731119) (lf 7449731119)) (lf 89619861766160)))) (node (node (node (node (lf 1335435) (lf 89620667072540) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 116560446799924) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 13154115652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 8707709969688055742500) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 119859854393420) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 116561118068800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 945870277333106768) (lf 133605361361107) (lf 133605361361107)) (node (lf 114852675792889672658419772) (lf 129757136912476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 1008919575892967440) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 16644833494) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733455517) (lf 7305739390291907379208) (lf 121510733455517) (lf 121510733455517)) (lf 3326211)) (node (node (lf 103914386137229) (lf 864783491727261736) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 1062972117002059788) (lf 1581247) (lf 1581247)) (node (lf 1958119) (lf 8707854071681992327180) (lf 1958119) (lf 1958119)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 123156577935400) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 7516815412) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140365) (lf 1004406082942500914) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104933028069) (lf 8707691956389057855526) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 16644735171) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 136354475802688) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319253) (lf 8707493781512778776584) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664527037) (lf 7674728341350577111096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642899) (lf 963862689703329820) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 738665112055087112) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 9002902895471056437256) (lf 1827035) (lf 1827035)) (lf 3522845)) (node (node (lf 86441664369572614215221262) (lf 864783492532666408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 882786897200971796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16644866216) (lf 129752305074196) (lf 16644866216) (lf 16644866216)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 14228676660) (lf 13355835527) (lf 13355835527)) (node (lf 3959808043) (lf 16644833332) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 882808887433527356) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 134152364916786) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 138551552344176) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661720085) (lf 16644751436) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917328870719638) (lf 7231862342004387381256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974943) (lf 8117504252211544850506) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 954863187030097948) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 945860934235734024) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 93467883945996) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 270365) (lf 116559507750952) (lf 270365) (lf 270365)) (node (lf 1026937276495052932) (lf 14966620196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389533805) (lf 8707773011286746021908) (lf 8389533805) (lf 8389533805)) (lf 3449251))) (node (node (node (lf 92368171745412) (lf 123157785894970) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365931) (lf 954876382914658358) (lf 7315365931) (lf 7315365931)) (node (lf 62127843418129) (lf 1062957271447494724) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255135803) (lf 108864805060676) (lf 8255135803) (lf 8255135803))) (node (node (lf 936836693155233932) (lf 927820693310439440) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100617327796375) (lf 981897975981359182) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 101164197019656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445859000902036996286)) (node (node (lf 85837127663781805736280084) (lf 136349911449628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 828739303625916428) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 134149814779916) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 1351843) (lf 954863188238057518) (lf 1351843) (lf 1351843)) (node (lf 663621) (lf 1099000915631702052) (lf 663621) (lf 663621)) (node (lf 16040911023) (lf 114360215797796) (lf 16040911023) (lf 16040911023)) (lf 107212048007184))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117660831580176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557105701) (lf 954876382377787438) (lf 3557105701) (lf 3557105701)) (node (lf 50033081294923) (lf 12819185706) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171728) (lf 6789203550022498926628) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5033517067) (lf 981891934036115520) (lf 5033517067) (lf 5033517067)) (node (lf 7315365901) (lf 123159665098806) (lf 7315365901) (lf 7315365901)) (node (lf 123159329751184) (lf 936857580520210502) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315739) (lf 134153572876356) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 954863186224791568) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 123159933780058) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 115457848393736) (lf 68725718605901) (lf 68725718605901)) (lf 17249050849)) (node (node (lf 103914386186389) (lf 123159530668060) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 909832137485139980) (lf 139101174472861) (lf 139101174472861)) (node (lf 2007269) (lf 8707709956493916209164) (lf 2007269) (lf 2007269)) (lf 3260741))) (node (node (node (lf 1089541) (lf 107212853313564) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 116560715268148) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388921869) (lf 13960208464) (lf 44535388921869) (lf 44535388921869)) (node (lf 16309182643) (lf 9002893903664964468772) (lf 16309182643) (lf 16309182643))) (node (node (lf 5167620109) (lf 138551552344140) (lf 5167620109) (lf 5167620109)) (node (lf 63225878470707) (lf 1135012667535753280) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361344659) (lf 1099000918718709842) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067245757) (lf 7674692309255023198258) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117108525670547) (lf 1135023663994601488) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1135030266030424154) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053717661) (lf 7305757404690416893960) (lf 139103053717661) (lf 139103053717661)) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 92366493351976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 1004393986301149204) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 7231862348601457147924) (lf 16040911015) (lf 16040911015)) (lf 3277139))) (node (node (node (lf 13221601413) (lf 878307492130979886) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 136353266909236) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468941) (lf 990889780932476978) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135043461982863588) (lf 114360618450986) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 16644751555) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 123159127375948) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 6789068426640514777096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513900345000124) (lf 7674737355146901635140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 466967) (lf 783712102170083356) (lf 466967) (lf 466967)) (node (lf 102816351084699) (lf 860288693024784392) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564942032) (lf 9003074032256896827400) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260709)) (node (node (lf 1826977) (lf 1116998271978962984) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 936853735786283028) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 7305712375291212873748) (lf 16846266603) (lf 16846266603)) (lf 3375473))) (node (node (node (lf 1140924423) (lf 16644333620) (lf 1140924423) (lf 1140924423)) (node (lf 129205167055019) (lf 954865387798216758) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125265038) (lf 990895278490615868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130805) (lf 115461069619256) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035389081661512712200) (lf 954848892573417488) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1499191) (lf 15033303116) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 9002749773083725561864) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 12550627467) (lf 864776895462899740) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 860268902083624972) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 4362346513) (lf 1008926174573445160) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 882795693293994020) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906717924) (lf 6789167521225479897124) (lf 15906717924) (lf 15906717924)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 89619862257680) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 136353670348846) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233316286277107722) (lf 12819251250) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 7674647265562168016932) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 136352328081472) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 954868686601584698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1522279352254488642) (lf 936859779543466058) (lf 1522279352254488642) (lf 1522279352254488642)) (node (lf 16846119099) (lf 120959835799626) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 927820693310636048) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 138553499222140) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846287716428) (lf 6936777487219280986120) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 17248821441)) (node (node (lf 121508719730843) (lf 123159664885788) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135012671898730652) (lf 1004417075508805644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 8707745985290935238668) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 123158389817372) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 116561117970484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625469003) (lf 14093639762) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675407238955417652) (lf 9002947946860493013028) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 702640716170477700) (lf 113262784806990) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 981901279884951616) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206032956583854226) (lf 6051162634893771505672) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141304224719085) (lf 9002893911361545863218) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 116558702747794) (lf 1117012564019724304) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064487979) (lf 107764958093380) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 7453367386077380771848) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326229)) (node (node (lf 8117414157133615890572) (lf 819747496258879528) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705568800) (lf 9932890132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16711999657) (lf 93468420816916) (lf 16711999657) (lf 16711999657)) (lf 3473755))) (node (node (node (lf 4764803079) (lf 136352529498158) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 14227996724) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465358) (lf 882806688410271800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982748884) (lf 8707691958588081111082) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892722831) (lf 119859854573658) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 15034122316) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 9002677715489687502856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056891) (lf 8117477227315245695044) (lf 1056891) (lf 1056891))) (node (node (lf 466965) (lf 864776894657495068) (lf 466965) (lf 466965)) (node (lf 9224227824150620029098) (lf 882780300131205128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564843680) (lf 90169349013516) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522857)) (node (node (lf 1826971) (lf 123156577222696) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 990873288258060308) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 9002857866071852417044) (lf 16040943787) (lf 16040943787)) (lf 3506545))) (node (node (node (lf 2751602697) (lf 864791194952532022) (lf 2751602697) (lf 2751602697)) (node (lf 1053937981793255562) (lf 864791191529979958) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434573) (lf 1004411581708681284) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956283577) (lf 107764756545596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88520417976457) (lf 954855489643282448) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 117661972938830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 93467615510536) (lf 138003542139091) (lf 138003542139091)) (lf 2056431)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 747674510333100044) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 107761535320076) (lf 1925283) (lf 1925283)) (lf 3440955)) (node (node (lf 12953329809) (lf 136354475606056) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575395639430) (lf 909817291058266148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 8707628904894762926116) (lf 1957999) (lf 1957999)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1135014318145765392) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 837769590141796404) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461643) (lf 12819333180) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 8707691955289546227748) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 14228414540) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 116560715710522) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 1062960575552520266) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329366077) (lf 129756331606096) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 79172354015248) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 123159933796442) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 9002812823478508863496) (lf 139103322218715) (lf 139103322218715)) (lf 3227907)) (node (node (lf 103914654638221) (lf 1008901985317273640) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 990868890211549196) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 8707773006888699510796) (lf 15369543845) (lf 15369543845)) (lf 3260747))) (node (node (node (lf 4630683653) (lf 878304193193394216) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1135012667535654964) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 16376127604) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028083) (lf 107763280150566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771370446980) (lf 15034122403) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 1135023667215827008) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785941) (lf 7231754255613330292744) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224653501) (lf 7305757431078695960632) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237015) (lf 7084306414808068325404) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 666607518017028104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 9002893888271801679880) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 221199) (lf 1008906383363850280) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 860288693830090772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15436906664) (lf 107762072190996) (lf 15436906664) (lf 15436906664)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 107215269134388) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 123159932780596) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 1062950674377728056) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130775) (lf 101167015591986) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 16644833443) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 119861129461836) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 6567779555349635563528) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007735) (lf 8707854102468317904964) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 136349911253020) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 1004411577682149384) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 7305649320498383061004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 1564815) (lf 117661972627496) (lf 1564815) (lf 1564815)) (node (lf 116561454579844) (lf 1099000914557960212) (lf 116561454579844) (lf 116561454579844)) (node (lf 9224444023324234301610) (lf 9002893894868871446548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309941))) (node (node (node (lf 756683911430455428) (lf 1135014320695902262) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2885984269) (lf 981884780365316150) (lf 2885984269) (lf 2885984269)) (node (lf 62127843434513) (lf 1004417079266902084) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056315) (lf 120958896275516) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 954858788178214928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1135023668155351118) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 8707628889501600137224) (lf 138003407855819) (lf 138003407855819)) (lf 2023615)) (node (node (lf 51131384569869) (lf 981870486714155036) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 9396019212) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 115458116829196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 319523) (lf 819750793317351470) (lf 319523) (lf 319523)) (node (lf 663623) (lf 990882084351082532) (lf 663623) (lf 663623)) (node (lf 16040943823) (lf 107763145932836) (lf 16040943823) (lf 16040943823)) (lf 819744752043212816)))) (node (node (node (node (lf 1597579) (lf 107212853116956) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 123157516566580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 14966882372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 9002857874867945439268) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946263563) (lf 15033720908) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664227982) (lf 117660629696576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 990906273606893648) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792889672658288700) (lf 134156257230956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3556941843) (lf 117661972430864) (lf 3556941843) (lf 3556941843)) (node (lf 136902151184567) (lf 138553499238524) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 8117396129536604045320) (lf 139103053766813) (lf 139103053766813)) (lf 3326221)) (node (node (lf 121506572181645) (lf 92364077432872) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 1098983321835044876) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 90169885884436) (lf 2023655) (lf 2023655)) (lf 3490127))) (node (node (node (lf 11074084997) (lf 107213658914856) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 16643620916) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 882810542271004722) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104933028053) (lf 101166478721066) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154255887) (lf 138552693776508) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 136352327663680) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 6051198663690790535176) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664395965) (lf 7674737348549831868472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159239) (lf 8043537106642709839900) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 1004392885984198664) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 8117477194329896861704) (lf 1827031) (lf 1827031)) (lf 3359007)) (node (node (lf 1319067) (lf 954868685393625128) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 1004410478975811604) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 134150351650836) (lf 1925227) (lf 1925227)) (lf 3260771))) (node (node (node (lf 11208417415) (lf 14362894388) (lf 11208417415) (lf 11208417415)) (node (lf 3959775243) (lf 138553498501172) (lf 3959775243) (lf 3959775243)) (node (lf 131405532717199) (lf 1004410481660166204) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781975) (lf 103366441533496) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 138555109695612) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 123159932780620) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 7305649318299359805448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 909407) (lf 8707800062571324244042) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 7084387479601361141788) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 990866691188293640) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 6789167508031340363788) (lf 1876163) (lf 1876163)) (lf 3326259)) (node (node (lf 2214830097) (lf 136353670299688) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1004400584444756004) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 8707854076080038838292) (lf 7584194637) (lf 7584194637)) (lf 3187075))) (node (node (node (lf 92368641532038) (lf 105564055633984) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315218445) (lf 1008919578443104310) (lf 7315218445) (lf 7315218445)) (node (lf 7583965201) (lf 1062972120760156228) (lf 7583965201) (lf 7583965201)) (node (lf 16980599027) (lf 111063828348996) (lf 16980599027) (lf 16980599027))) (node (node (lf 936836693155233928) (lf 116557896646672) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418983) (lf 123159127654478) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 103363220307976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067569)) (node (node (lf 85837127663781805736280076) (lf 1134992876326453276) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 860290892316508172) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 7231925394598193938444) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 1368227) (lf 954865387261345838) (lf 1368227) (lf 1368227)) (node (lf 5436383241) (lf 12819152934) (lf 5436383241) (lf 5436383241)) (node (lf 16040714415) (lf 115459727441956) (lf 16040714415) (lf 16040714415)) (lf 927848735286345744))))) (node (node (node (node (node (lf 1106053) (lf 981891930814890000) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 981901278676992046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385855918146) (lf 882798991828877354) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242064) (lf 6936777502612443775012) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9597722763) (lf 123158188548160) (lf 9597722763) (lf 9597722763)) (node (lf 1351139265865924620) (lf 123157517041718) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 123159329751184) (lf 990900776048754758) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315707) (lf 114362497499206) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 954865385248079888) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 119860995424346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 120955406614536) (lf 51133398229021) (lf 51133398229021)) (lf 17249050817)) (node (node (lf 121506572230805) (lf 116558702444572) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565801365660) (lf 909804096918732812) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876165) (lf 7453367388276404027404) (lf 1876165) (lf 1876165)) (lf 3293509))) (node (node (node (lf 872488965) (lf 927848736091652124) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 136351924568116) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 13959422032) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224480056519836713138) (lf 8707755005684329529380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000833945388945089052676) (lf 116562058567758) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 954876383585747008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056162730178) (lf 1062970465587028060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139105067180253) (lf 9002857882564526833714) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108525670533) (lf 136353804320784) (lf 117108525670533) (lf 117108525670533)) (node (lf 136351858475176) (lf 136354072494170) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520916) (lf 8707709954294892953608) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522833)) (node (node (lf 8117414157133615939732) (lf 136350716559400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 860280997248581652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 7305649324896429572116) (lf 16577781959) (lf 16577781959)) (lf 3293523))) (node (node (node (lf 11074183301) (lf 95668450983982) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 14363033652) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 1062954527366152242) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135043461982863572) (lf 120957688315946) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956875) (lf 138552827994236) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299827) (lf 113257214492748) (lf 64325524299827) (lf 64325524299827)) (node (lf 990909030104334484) (lf 6936642379230459625480) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872513899808129212) (lf 8707755023276515573828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825475605) (lf 954858788983521308) (lf 3825475605) (lf 3825475605)) (node (lf 138001260109979) (lf 1004403881100640264) (lf 138001260109979) (lf 138001260109979)) (node (lf 1013431976714698912) (lf 6051198665889813790732) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326245)) (node (node (lf 1269911) (lf 9298023796645367906344) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 936830092729516052) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 9002812830075578630164) (lf 15906726091) (lf 15906726091)) (lf 3408241))) (node (node (node (lf 73733) (lf 16644595764) (lf 73733) (lf 73733)) (node (lf 129205167022219) (lf 864791189114060854) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 1099000917242314812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775554745) (lf 120958627840056) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79724190736521) (lf 1008892088101863440) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 16644833356) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 6272640657369000624136) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105567)) (node (node (lf 14698111115) (lf 954868684588318748) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 666609717040283660) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 97865930522636) (lf 1892515) (lf 1892515)) (lf 3506487)) (node (node (lf 10805813393) (lf 981877085260431400) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 1004410480049553444) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16913375466) (lf 6936741473815424745508) (lf 16913375466) (lf 16913375466)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 107212048302096) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1135023666007867438) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 14966734898) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 9002812838871671652388) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 136352529645632) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 9298023806540972556346) (lf 96218744414351) (lf 96218744414351)) (node (lf 1522266157645053970) (lf 1004417079669555274) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 9298289549712696230074) (lf 129755928952906) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 116557896843280) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 16644735088) (lf 3825655861) (lf 3825655861)) (node (lf 1567303803656044572) (lf 7231925392399170682888) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3162371)) (node (node (lf 88521223348365) (lf 123155772211228) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 945860934504169484) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906676901) (lf 8707754992490189996044) (lf 15906676901) (lf 15906676901)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 107212853608476) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 123158187737140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688525) (lf 14765514844) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675403390463279156) (lf 9003074047650059616292) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 702640716170477700) (lf 136353267867726) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213598867) (lf 123159530963008) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 6272523563778688778248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719069) (lf 9002902918560800620594) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 116558232961156) (lf 123154966904848) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 129755190755423) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763703452) (lf 7674728314962298044424) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3424537)) (node (node (lf 270363) (lf 954863187835404328) (lf 270363) (lf 270363)) (node (lf 106115557171361) (lf 14966489108) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711983273) (lf 97866467393556) (lf 16711983273) (lf 16711983273)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 107214597963828) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 16644735028) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 1004411580903374904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 8707709972986590625834) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 136354073174106) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 14227996748) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653250196) (lf 6125057697579801018376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1056887) (lf 8707773037675025088580) (lf 1056887) (lf 1056887))) (node (node (lf 466953) (lf 85767007666204) (lf 466953) (lf 466953)) (node (lf 9224227824150620029082) (lf 1004410478170505224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 6789140486433576091660) (lf 942181) (lf 942181)) (lf 3375405)) (node (node (lf 1237135) (lf 92366493548584) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1062954525352886292) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 7453367392674450538516) (lf 16846250187) (lf 16846250187)) (lf 3539313))) (node (node (node (lf 335881) (lf 123157517459510) (lf 335881) (lf 335881)) (node (lf 1053944578863022218) (lf 1116998272918487094) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523155985) (lf 909834883244310596) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114361) (lf 111063291478076) (lf 16712114361) (lf 16712114361))) (node (node (lf 114908697043081) (lf 8043537100045640073232) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 981901280824475726) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 6567806576947399835656) (lf 121510733439131) (lf 121510733439131)) (lf 2056383)) (node (node (lf 33537050976269) (lf 927827290380402716) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 860280996711710732) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 108861046964236) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 15100813457) (lf 1135030262674980904) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 936838888822538276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 97867541135396) (lf 7584211023) (lf 7584211023)) (lf 878287698908119056)))) (node (node (node (node (lf 1597575) (lf 756694358065217564) (lf 1597575) (lf 1597575)) (node (lf 56627600613383) (lf 864791188308672564) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173398212802) (lf 14966816828) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 9002839860469435924516) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 14228676684) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 123159665131578) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092925651) (lf 1062960569982378058) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329235005) (lf 134154378182736) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 136349106143248) (lf 14161436819) (lf 14161436819)) (node (lf 3825639465) (lf 119861129642074) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 6936804508817045258248) (lf 123709890977949) (lf 123709890977949)) (lf 3285391)) (node (node (lf 121506840682637) (lf 819747494782468136) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 1062954524816015372) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 8117504218126684389388) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 107213658619944) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 14227701812) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 16375513183) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641320661) (lf 114360350015526) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85771571798148) (lf 14228414576) (lf 85771571798148) (lf 85771571798148)) (node (lf 1089973376418857106) (lf 123159665180736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319301) (lf 7453115184498247565320) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224522429) (lf 9002857885863061717048) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 450583) (lf 756690504405811228) (lf 450583) (lf 450583)) (node (lf 94905178124558541550600218) (lf 1004384089891045384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 7674737322161552801800) (lf 778319) (lf 778319)) (lf 3473693)) (node (node (lf 188431) (lf 9297978760649094119464) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 1004403881905946644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136354878750888) (lf 114359142055956) (lf 136354878750888) (lf 136354878750888)) (lf 3293533))) (node (node (node (lf 13355786375) (lf 13086851124) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 136354072313908) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967695) (lf 1098983324787834936) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130743) (lf 114361155321906) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 16644833475) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 15034138700) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 6789140484234552836104) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 9003074065242245660740) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 1134992876326256668) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 909801897895477256) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 7453223273088327909388) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 8191210140627507527822) (lf 981901278274338856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 1004393987374891044) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 9002902902068126203924) (lf 1941613) (lf 1941613)) (lf 3342709))) (node (node (node (lf 79174032212100) (lf 878307492936286266) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315218469) (lf 123157516746806) (lf 7315218469) (lf 7315218469)) (node (lf 7583965261) (lf 945863680263340100) (lf 7583965261) (lf 7583965261)) (node (lf 8389615707) (lf 129754989428796) (lf 8389615707) (lf 8389615707))) (node (node (lf 7674566190327676371080) (lf 819734300642934800) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 123159665295438) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 9002776794681489833992) (lf 120410684874907) (lf 120410684874907)) (lf 1958111)) (node (node (lf 85835946946058649289785356) (lf 123155771916316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 860285394758287372) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 120955675049996) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 352291) (lf 116559909912622) (lf 352291) (lf 352291)) (node (lf 5436399625) (lf 1062939679261450276) (lf 5436399625) (lf 5436399625)) (node (lf 16040943791) (lf 108862657576996) (lf 16040943791) (lf 16040943791)) (lf 864780748316999696)))) (node (node (node (node (lf 1335443) (lf 878301993364799516) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 100063074762804) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 13288333382) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880243) (lf 7305793448880598712356) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946296333) (lf 15033983052) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 981890277923455040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 1062963868517261392) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672121417788) (lf 6936804531906789441586) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3557007381) (lf 981901276663726096) (lf 3557007381) (lf 3557007381)) (node (lf 136901614297257) (lf 16644751472) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218709) (lf 8707691939896383438856) (lf 139103322218709) (lf 139103322218709)) (lf 3375377)) (node (node (lf 121508719730837) (lf 116559507259432) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 1099000914021089292) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 6567779561946705330196) (lf 1892551) (lf 1892551)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 136352529449000) (lf 13221568645) (lf 13221568645)) (node (lf 1333096278779019272) (lf 138546787221556) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59929625468997) (lf 1004410480989077554) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905641205973) (lf 103365502009386) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301739535) (lf 119861130322010) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 116562057609292) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 6272559592575707807752) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104127525053) (lf 7305793462074738245692) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642887) (lf 1008898685977034780) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 12818907144) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 9002920909869565952008) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 1319063) (lf 8043645199630836695080) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 891794096455729172) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 6789203541226405904404) (lf 7315742795) (lf 7315742795)) (lf 3309923))) (node (node (node (lf 13355901063) (lf 15033720884) (lf 13355901063) (lf 13355901063)) (node (lf 7181131819) (lf 16643915828) (lf 7181131819) (lf 7181131819)) (node (lf 8781650092566125297862) (lf 1004411581171810364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389073414974177288) (lf 6198808649475800924176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299797) (lf 119854284357708) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 7453223270889304653832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138689183988937637950) (lf 8707854105766852788298) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 837755297698627612) (lf 12550643867) (lf 12550643867)) (node (lf 4094124085) (lf 1062924286098661384) (lf 4094124085) (lf 4094124085)) (node (lf 1876131) (lf 6936741460621285212172) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 4362346525) (lf 1135023665605214248) (lf 4362346525) (lf 4362346525)) (node (lf 56630151012359) (lf 860288694903832612) (lf 56630151012359) (lf 56630151012359)) (node (lf 8389501005) (lf 91270471270436) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 92368641532036) (lf 107215269232704) (lf 92368641532036) (lf 92368641532036)) (node (lf 4093943821) (lf 123159530881078) (lf 4093943821) (lf 4093943821)) (node (lf 123709085573265) (lf 1098986074036666436) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155217544) (lf 123154966413328) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 15034138836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 107761266884616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067521)) (node (node (lf 85837127663780156267462668) (lf 954876381169827868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557187741) (lf 882782499154460684) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 7453286323483111211020) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 1400995) (lf 954868685796278318) (lf 1400995) (lf 1400995)) (node (lf 565257) (lf 990883183862710310) (lf 565257) (lf 565257)) (node (lf 1076488969238724782) (lf 120957285662756) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 116559172468752))))) (node (node (node (node (node (lf 1138821) (lf 123156242235408) (lf 1138821) (lf 1138821)) (node (lf 125355601207458) (lf 123159530815534) (lf 125355601207458) (lf 125355601207458)) (node (lf 99739700883462732043010058) (lf 936842187357421610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723024) (lf 7231925407792333471780) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10403029131) (lf 123158390112320) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 136354475720758) (lf 1433647) (lf 1433647)) (node (lf 15034097808) (lf 1062958370959122502) (lf 15034097808) (lf 15034097808)) (node (lf 16846250203) (lf 129755660517446) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 954868683783012368) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 15034122352) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 129751499767816) (lf 68725718605853) (lf 68725718605853)) (lf 17249018081)) (node (node (lf 103914386186381) (lf 136353670201372) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551351550138) (lf 1004413776973873164) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876133) (lf 7674728317161321299980) (lf 1876133) (lf 1876133)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 117660831678492) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1135009369000722484) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 14966980688) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 9002902910864219226148) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 117661570195534) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 1008919579114192960) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8043744303020015894674) (lf 1099008066416705644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105067180221) (lf 7305793456577180106802) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85771907383428) (lf 1008926172962832400) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261800) (lf 16644833392) (lf 136352328261800) (lf 136352328261800)) (node (lf 1008927827197329564) (lf 9002857859474782650376) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 1134999473396023336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 765693306889125908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 117660831825966) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 119860995244084) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 1099000916571226162) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498644) (lf 129753781469226) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956871) (lf 123159933378650) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 14363033676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 8117233999950018412552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9335178535360133824700) (lf 9002902928456405270596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825377289) (lf 1008901984511967260) (lf 3825377289) (lf 3825377289)) (node (lf 138001260044443) (lf 1004406080123928584) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 81373255860236) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162407)) (node (node (lf 1269903) (lf 116559507456040) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 945860935041040404) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 6936804515414115024916) (lf 15906726059) (lf 15906726059)) (lf 3457393))) (node (node (node (lf 2751602697) (lf 138549404860468) (lf 2751602697) (lf 2751602697)) (node (lf 837765199679471754) (lf 954868686333149238) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 891820491177246788) (lf 1712209) (lf 1712209)) (node (lf 16712130745) (lf 129754720993336) (lf 16712130745) (lf 16712130745))) (node (node (lf 114908697059469) (lf 1116978479158755344) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 138553498501196) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 91268592222216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535)) (node (node (lf 14698373275) (lf 1008911880116764700) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 738667311078342668) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 101164465455116) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 12953329821) (lf 9298140890235679752232) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 891802892548751396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 138554371817700) (lf 7231889378995314442276) (lf 138554371817700) (lf 138554371817700)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 136350381768720) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 1008926174976098350) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 12819300408) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 6936804524210208047140) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 1135014321366990912) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 123157785182266) (lf 131403384971431) (lf 131403384971431)) (node (lf 1522279351784587282) (lf 990902981514461258) (lf 1522279351784587282) (lf 1522279351784587282)) (node (lf 2072701) (lf 115462680232016) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 981863889644388368) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 138552693194864) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846287716380) (lf 7305712368694143107080) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3187075)) (node (node (lf 103914654638229) (lf 136354475507740) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551351550108) (lf 945832893937762316) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443547845) (lf 7674755338759085572108) (lf 16443547845) (lf 16443547845)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 136352529350684) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 105560632983604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 14967079004) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798452) (lf 97867675353126) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 79174300680324) (lf 14363033795) (lf 79174300680324) (lf 79174300680324)) (node (lf 837769598262853778) (lf 116561118363712) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785989) (lf 76974940848136) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224719037) (lf 9002947954557074407474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 954848892909928580) (lf 136354475409424) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 630578720997998600) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232471708) (lf 8117450172732132589576) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3490073)) (node (node (lf 270351) (lf 963870387090145320) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 860285395295158292) (lf 141300197728441) (lf 141300197728441)) (node (lf 16644882660) (lf 101165002326036) (lf 16644882660) (lf 16644882660)) (lf 3178845))) (node (node (node (lf 9597689991) (lf 102265520603188) (lf 9597689991) (lf 9597689991)) (node (lf 12416524453) (lf 138552693194804) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300615) (lf 909828286174543928) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 8707746001783609655338) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 15033720944) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 16644735052) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164807) (lf 6272631650169745866760) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056879) (lf 8117504248913009967172) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450144256008) (lf 116558701953052) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 9224227824150619963546) (lf 891817738707189768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 6936714439023520940044) (lf 942183) (lf 942183)) (lf 3391789)) (node (node (lf 1564823) (lf 1134999473396219944) (lf 1564823) (lf 1564823)) (node (lf 11953940561512599404548) (lf 1062930883168428052) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 8117450179329202356244) (lf 16846250155) (lf 16846250155)) (lf 3178869))) (node (node (node (lf 92918464454791) (lf 107214598438966) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 9298023804341949300790) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 1004413780731969604) (lf 7583965263) (lf 7583965263)) (node (lf 17249018041) (lf 114361826410556) (lf 17249018041) (lf 17249018041))) (node (node (lf 114909770817677) (lf 1008898685171728400) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957911) (lf 123159531077710) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 6789167505832317108232) (lf 138003542139083) (lf 138003542139083)) (lf 2023663)) (node (node (lf 51129237020685) (lf 116558702149660) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575901) (lf 765688908842614796) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 111060070252556) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 15101075617) (lf 136350717050920) (lf 15101075617) (lf 15101075617)) (node (lf 581701) (lf 945846088077295652) (lf 581701) (lf 581701)) (node (lf 7584210991) (lf 101166076067876) (lf 7584210991) (lf 7584210991)) (lf 756694357259911184)))) (node (node (node (node (lf 1204363) (lf 878294296783290396) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 100060658843700) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 13154902084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 7674692301558441803812) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 14362894412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 136354475753530) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211795902611) (lf 1062972121162809418) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672658419804) (lf 129756465823826) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 954876380364521488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 15034138736) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 7231952413996934955016) (lf 139103053766869) (lf 139103053766869)) (lf 3293443)) (node (node (lf 121508719763613) (lf 837761893560385576) (lf 121508719763613) (lf 121508719763613)) (node (lf 516143) (lf 1062926485121916940) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 8707800028486463782924) (lf 6912794663) (lf 6912794663)) (lf 3359055))) (node (node (node (lf 9463472261) (lf 927848736896958504) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 15033008180) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625501773) (lf 1004403883919212594) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104664576213) (lf 134151559610406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 14228676720) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 123158188130368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 8117197971152999383048) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664527069) (lf 7305793459875714990136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 954855490448588828) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 860277697908342792) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 8707754990291166740488) (lf 1843423) (lf 1843423)) (lf 3490077)) (node (node (lf 778255) (lf 1008908582387138600) (lf 778255) (lf 778255)) (node (lf 1153027620231151776) (lf 1004406080929234964) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16644882600) (lf 120956211920916) (lf 16644882600) (lf 16644882600)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 14228414516) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 15033303092) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1099000916973879352) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880279) (lf 129754318340146) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 16644595824) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 14362214476) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 6936714436824497684488) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007711) (lf 8707854103567829532742) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 819740899189112860) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 936823495659749384) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 8707601870102859120652) (lf 1925349) (lf 1925349)) (lf 3506479)) (node (node (lf 1318945) (lf 123159530766376) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 12819136548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930637) (lf 8117477200926966628372) (lf 68727060930637) (lf 68727060930637)) (lf 3252619))) (node (node (node (lf 756683911430455428) (lf 117660831924282) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4093992973) (lf 136351656280118) (lf 4093992973) (lf 4093992973)) (node (lf 5436448785) (lf 990899676537126980) (lf 5436448785) (lf 5436448785)) (node (lf 8389615675) (lf 134153036005436) (lf 8389615675) (lf 8389615675))) (node (node (lf 936828446616682632) (lf 79169937899536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669463) (lf 1008926177123582030) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 97865662087176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958079)) (node (node (lf 85837127537679366701088780) (lf 85769423781916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 1004400582834143244) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 129751768203276) (lf 7315693637) (lf 7315693637)) (lf 3473729)) (node (node (lf 417827) (lf 136351119212590) (lf 417827) (lf 417827)) (node (lf 581641) (lf 1062972118612672548) (lf 581641) (lf 581641)) (node (lf 16040911055) (lf 111061680865316) (lf 16040911055) (lf 16040911055)) (lf 878307490117713936)))) (node (node (node (node (lf 1597587) (lf 878307490923020316) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 136351656099892) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140427) (lf 13557555274) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846315731) (lf 7453367401470543560740) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 13087146060) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 123158187835456) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 1062972121565462608) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067245805) (lf 7231952437086679138354) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3556941829) (lf 123159530569744) (lf 3556941829) (lf 3556941829)) (node (lf 136902151184553) (lf 123159932960858) (lf 136902151184553) (lf 136902151184553)) (node (lf 123709890928797) (lf 9002839845076273135624) (lf 123709890928797) (lf 123709890928797)) (lf 3408145)) (node (node (lf 121508719730829) (lf 117659018887208) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 738671709124853780) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 6789140490831622602772) (lf 1892519) (lf 1892519)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 1135014319756378152) (lf 10000375941) (lf 10000375941)) (node (lf 1333096278779002888) (lf 123159127375924) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 51132458639373) (lf 1004411580500721714) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664461525) (lf 107763548586026) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723147) (lf 15034138819) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864371) (lf 117661569237068) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 81372987424776) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345131228) (lf 8707800054874742849596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 756690506821730332) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 9127583752) (lf 138001394393259) (lf 138001394393259)) (node (lf 141302345474257) (lf 8707854069482969071624) (lf 141302345474257) (lf 141302345474257)) (lf 3522847)) (node (node (lf 1319055) (lf 1008911880922071080) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 1004411578487455764) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 6936777493816350752788) (lf 7181262891) (lf 7181262891)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 10939662388) (lf 13356032135) (lf 13356032135)) (node (lf 32438747488267) (lf 138546787516468) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 909830485197799484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 108863999754296) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728588) (lf 7084252365015470014480) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64324987297813) (lf 136354072313932) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8117306057544056471560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 8707854109065387671632) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 954865386053386268) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 1098983321566609416) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 270353) (lf 123159664984104) (lf 270353) (lf 270353)) (node (lf 12027736546106338197510) (lf 1004403882979688484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554371817700) (lf 8707610890496253411364) (lf 138554371817700) (lf 138554371817700)) (lf 3391869))) (node (node (node (lf 1138699) (lf 927848738507571264) (lf 1138699) (lf 1138699)) (node (lf 7315365925) (lf 116560447275062) (lf 7315365925) (lf 7315365925)) (node (lf 15034097870) (lf 1099000917779185732) (lf 15034097870) (lf 15034097870)) (node (lf 16980599003) (lf 120959433146436) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 79172353818640) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 14363033712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 108860778528776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969217)) (node (node (lf 85837127663781805736230924) (lf 1008919576698273820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472891) (lf 1004410478438940684) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 7674674273965792755724) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 1466531) (lf 1008911881324724270) (lf 1466531) (lf 1466531)) (node (lf 663561) (lf 1062940778773078054) (lf 663561) (lf 663561)) (node (lf 13577380161132323242064) (lf 129753378816036) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 116561319952400))))))
set_option maxRecDepth 524288 in
private def p27305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9e1e383e688330f2420c441b8792106a255c3cb0955135e29d84d689b314ec26c43b387320eca1dac39907690ec61cc83b08a8f14dc2a344ff8a7213fa27dc53909f513e629c84f889fb14e427e4ee787923b9a2a2c5370a89150e29b85428a9314dc2a44fd1878e3faa252c3cb09493ed60fe8fb48ae315c47e84f7d83ce3df278fc53b1e3d3cf60ff8f3c9e570e747954fff80863c0a78ac1fb1e290f5e02383d68fb3027c51d47598b06190a152c0ff054a1d64090472d8fb21cb2097c10b025d3ff62ec8d1c9ff70a5406880c900e53fe62c185b11fef158432147498fb21d227fac25914491d8e3ec87628f0b1e143164ff382ba06823c2c7850fa53fc60f383b69fdf1ca43e9416582ca04c27f6c6f9052607527f5c05f0b520fb27f4c0d1019a00827f3c00d0ab61e8a7f2c51d0a8d36de6db8e7302da35d27f1c67f0a361b0a254c3cb09513f860fc859f1eda00141174fdf83ba0d640a981788e731df439c4fdd8d020d2a7edc26306953f662cf85b09f27164c7c94fd78dc21ba435f44a98c4612a27eac3cb078a1322254c1150951204641e806710213f4e1e485d10ae53f462b18015045d0d361cd834c9f9f00ec02980729f9b01241ec4fcb821612aa7e4c00d002a01ca7e3c053045d129629c853b0949169e2d385a30df10a960fb82a49f8b0a0c6a54fc38796042c2544fc18d020d327dfc70507693ef60fd859f04553eee05d828a869f0e6c1a74fb987361a041a74fb782ba069a7dac5d1012a09b27d9c521090d0a6e1cf829a9f630e640f383b0841707e42c8820a9f5f35646b482791aed3eb614b8fab8bf217d42b943b98e160ee27d4ca5d14aa3e145304fa79f4e3ea46c484271b313ea67d38fa9084a362a7d4c42b1f4f364c6c8843d1b093e9621c843508463b2a7d1cdaf029233e250fca6d143e0c3c5184fa18736185430c83509f3f10b42148ed29f3b00bc7cd4f9983f23e627cdc577079d1e163db87848e531edc3944f998082082a7cbc3bd087e05bc7928f3b1f2b1e1c395c76f0e553e4e02487a29f2310f421f8cb88d1b157c2b0868c9df316a477c4f8f8b02167c7b144618a6e11f406584609f1b1c143624f8b8f921f1c3034f898e1607bc1db4f878bde0e5c05d82889f0b1bec33a85d70a061a747c1c6051f031f7c3f087c49eff032407c4f7d87063dee38283b69ef31bf41d347598eb21c9a7bbcf630e021be27bac1ed1ebd152e385854a9ee7199c33786f88eb31f6c3ac40fd8bb2176c57340f781fa06fc07b420983f20114104454b8a6e07bc2a54ed59ee615f42bc8ed49ee738842ba8e229c6737cc11b8e329ee315cc31985de9edf045425642eb872a0baa7b6c5870f453dae2c380410f453da604584169ecf14ec2f4802102b207523a9c7e90ea53d960a48da99b3608dc6d447338fc21cca7b1c67d0cf615ca7b0c1eb1ebf032407d4f5d9bf238d411b8d00816b17242fe40b18162001c05a422d83f608b27adc08b08313be60fd8ef89ea73a4c76dc4271d113b461cc870906360ee26cbcd971da23d4c7644d979db610a42138d969db73b6c2208d8e9eb30e641dc4f578b0619b42d84f5582aa139a7a9c42f084e361a784c53d01aa3c227a8c08b08353d3e341849909f53d367a68ed1087e365a7a6c43d0886361a7a5cd951dbe11047674f498b0217142f14f4783d603ea7a2c67902ae0cca7a1c53907361a2c37c43d5808e0f527a0c04509993cfe31d86c29e7b188c08a82b2835703240f580f2835306a40dd81aa9e770b2c07f81209e730c5c1888a649e6f00fc0934f35821200fc0cc81269e671af42f24f31867a0752797c19301d602aa796c6930c5d3cae32f813f06011e363c687db0efd3ca6007800700e93c9e00d800707a93c962bd8033079d3c8e310868b05693c8608081209e3f197c09f84da9e3b198c33486f89e37010c1ea4f19837e06f414d86ef060504c633f84fa8257161c103407d82620024095407b80fa001403d4f178a6e152a788c3c91e213c562cf824905e6016c1174f139e1a049a788c5d1012a1062787c5730bfa185437c4f0d820e04140ea4f0b8eb21f6c3e74f098bf6118214cc39f05311b2629e85fb08c91b1e36386df0d913bae0ff8eea9e0f14f423047898fb61e32387c70f0f111e8e0fc820887af0f141eb478b885639fa38ac7150f451c46388878a9e0b164c77f43d78b1e0f5a781c3c50b0a0f521ebc4c107ad0a561cf82949e030f141ea47478fb61d1a77fc1f904151c863e487208bd304e409e80208bcb17a42ab85e4826f04ec09b8020876f0e641db4efd8cfe057c27d4efb8176038277cc05f045d3bde1be81e7076d0ea61c883a89deb0424159464b80de01c401046458c9615643224a6d86260c345364ef39ab20a047234ef19a9637fc13d8de09ddf0a046bc4eed86ba2a2a775c1090c320aca773c15b02be106a750c1bf038e069a74ecea11d3a3b9c70d82bb1d493a8675082d105720b347064ee98dce1b7c0ae834c9dcf0afc16a8e049133109427188989d3b3a74750cea1058a0b6c7014ea19c2a0b047504e9d9c1e3a741648eb492332464772c47508de2b0a48ccae308ee11a448c4d4580ae016c0ea4ca980860f62013c03f025d00960138ca9004a00a46a24ca9804e32ec0168ca8804f009c015803119553b8e14182791ab13b8613c827f1bc1) (ReplayFast.packedGroup 6 0x67c2a347e780d203823d4c6810fcd111651d902b14ba111481a8a590e0607b43d485490a3a293252ac04307a51ea681a8a591476176c4a9835308fa290c2f687a914621bfc81747a994b240d423e8a43088a28ec4a980a306a61c0c0f6837f144a07642a381530a02144c0bd8a550e621ea4820503d852a0a6c2fa826ca06b40d452e47e7889610042018a550a261f9a81ac44514b21c0c48083531476176c81a86bd207a1c0c0f78546a07b40f451847878e8a1e1a822c7530e39410e2898546a08319e420184e6889b030c226503f88ce150a81ec9530a861f6680f87790e46077403487d8a0771a2c27f4445888a296281cc4ff09fa124c297500d8bda403281bc009056540c601f80ac8d9f0ea480b80de888b1114385838e888b28ec5308a5d0bae1b3c2228353071e17941c681ef1eb20c6481a90311d2540d651d8953014640ce0588d76a06328ec4a9847d1486182452a868b02ce40c427e84fb1e223cf41a850318a222932817d01f205b400c30246098bae1bec28481550cea100c34e860909cd1f9e0b384fc8e731ce43f3502b88ea2972814c0cb01f53eb60bd8fad01bd409e2cf822ca04b162c1e85023a02e0ea2810c1e90a42152280dc58d040d40660af84fca02b17b42254f9d8b520faa4d2c1c701e91e5633a84e6888b296452e844514761c0c3858a3114c2175c1a986cf0c061d3e3e6877b03c24072367ca5d08ea28ea304c76f0fc917e60b3868b09f9111622285f9202a254a2fcca5d147611d41a985f91462407c3bb87bf0bb6180a2fcc9a514ba28ec23a85db0146180c3e587230bf224040ed806b01c517e61bf8a2506a6297451d85db08ea180c3e2874f050a09644fb82570f861d4c80c82990bf216da301c6090d9e180a222ca591476297423a8a610bae1bec30487cb0f2a1f143de844512a60d4c0f485e51f3a1a7436a901b1f51111652e8a610bae1bec23a83530a121a7433986d50cee3ea45128167014611142008a4d09fa144452c501f83ba407637f83a8a037145474c5019816e03244fb85ef04b20a2280bc7230ef140568088a58a027032414c50118a423faa807c03b0f45403605e844aa01739fc21a8d74a01300dc803c08b016540162198d6aa0071dec3e6500183da151a7f6c1ed1e2d1cbe39787789fd707a42a34fe58e7a01da3ecc4670fb13f6e2fd82988fb31f64071428b8be20a2a3a5c74b0f993f162c283d09f77038439286069f5b1c8439a4f9f8e2a1e0a1dcc39907713e7628085469f3701147b6473d809e01440ea47178e2e1cf236ec1b90db93e5e06f86050e4b1c943e64073801e01ca7c7c6750f813de605e80e09ee300ec7b64f55814228ea7a6cdf30af638027a5c0cd05293cfe08a862305693cee1cf8fec9e5f16247b84f19873e3eb277dcf4d1e951fae29b8fe48fd30e7c7ed47e1885e3e7a3efc4411f391f6e13f8fc48faf0e5c7dd47d183f63e3a1c8c3911ef11f261de8f9a8f8f00cc7cb47c18a663d523dcc1c11e311ede01b8f2e8f5b00cc79d477d8e023cfa1d5c39107550a261cb8288881b0f04206448f83c63bea10dc1f304350a2e1cb828a88130f04204420583e20812153c1f7054d0e9e1c883a6874b0e441d243a387220e8a1e7c3bd079d0f7e1e1848e877f0efc1ef448b8786122a246c3c30919139629984e489cf14cc273444b8a6a112a39dc77d0e751dee3be877a8e971df43a547258efa1c920dcc7b903711cde3dc87368f2b1ee43ca479b8f721e6a3b7c7b90f591c8e3dc87228e5f1ee439740038ede000a3a2c76f0e891c6e3b7871a8eb71dbc3ad47178f6e1c5a3dac7b70f691e963db87a48f7f1f243e347998f921e623a8c7c90ea11ef63f087de8ed31f843b4475d8fc21d723a7c7e10e9d1c663f487188f531fa43d447978fd21e5a3b3c7e90ecd1d7e3f4875e8f771f043e847b38f821eca3d8c7d70f611e463eb87908e1b1f6c386479f8fb61e7a36ec7eb0db9154e3dd85528e7f1efc2a9473d8f7a154a0dcc73d03711cee39f81b88e331cec0dc40038e32000a38bc71700051c4e38980028e1b1c340014fdd808e12f41ec433187260cc2199c39306650cd61c98334889b14d422644078782101a205c3c1081510161e0840489230f0c24841658a7205927e7c39b1fb904c629c81308487090c7e74fbf87323efa1dcc1ef07713f1e0fd8fc699530f146544fcd878a3f327e9c1fd1fa53f061cd8fc09f970f2c7e54f6987923da27b7c6231edd3d461e48f509e4b0ef47924f2383fe3c8a7a2c3931e8904ae0fc812a9eb70f247ad43d5878a0f5278dc3c51e353d3e29c8f4e9dfb146c77e4297873e0a5a14ec39f0539081e0fc820688cb14f4232426783fa099a135c1fd04d509a60fe826889ef14e427b43d3878a0f4a1ecc3c507b10f461e283d0882f0f2420b44158792105277ac1ff1de9117e29e845e88bb14f422e44638a7a118a17fc39d05fd0c0e1ce8302860b0e74182435187360d421a5c39b06950d261cd8348845f07ec117422b83f608aa118c1fb046109b60fe826c855f07fc15742b383fe0aca256c3cb0959129e1e584a6845307ec11443eb878e0faa26fc53b09bd137629d84dc89b714ec26d42fd873a0bf2180c39d06013bde1cd8ef6856f07fc15b42b183fe0ac215ac1ff056909be0fe826e87db0f1c1f643e9878e0fa21f2c3c707c9)) (q (ReplayFast.packedGroup 6 0x174404a826ea26f161489b5141a28229da8a2c70d0e8208128a1c55f083145061878aa0a26f2fec89b8f00a27f0e6c1ce9118a27b15f41648204a27714d406181b8a2730e6c1ce82b0a26f0e741cf80050b3e08c289ac39d073e16a402f8230a267157c0078230a26317147a8512f8b0a0f52896c0752257003c05651298b0a3f72893c05507d5449635e819f07150ade1cd839d022a188c15b51238b8a177a890c58521ed447e1cd839f221144761cd839f208d446e0cc8384a233186415851178b1a3e6288ac359144d444e022820aa223066c03e510f802e04b2886c5830c8d009e0cd8026a217185c35b864886b7252c4a4835b12a944260448266a20f16741f551058c22040c1ef5103807212e4880c10b025943fe37386f30ce143f631690fb8f761d0a87cc68f02d60e2287bc03d1e0143d6307862ca1e71ae41c350f18c2e3f2a877c311061e2662876c39d07320c82875c03b0b221e8a874c5ef0c09439e37f86cf83c61b3a82fc1fd03f60a5a34ec62120bd19de33b869ca1cb027c0ed817aa1c7163c78d50e18c6e18fc7d550df8bde11ec30350dd8b8e177a86dc1c509fd418e061906289cf06cc27350d982ce1a2c27d50d78e0218ec33850d58e0e19c2869c0c5018e0082868c51f219f1c1c7f550cda02e0eaa613c1ef184d432e32e8304a193120478b50c783d6430e18f90c2a18b0a6c81e86e31ded430e3848f58a18317a426e50bf811202ca85ecd67050237ba85dc0fd1652177457150b9827e137a765cfa70fc23b2c2208edc821f044c08781d4a16f124c26b50b588ca11fa859c6e31eb142c6002800f016542be0f0836d0dfa0c4c1d34fa98dfa19d42818fa8a15b0e6c0ae81d4a15705741a747a984d617cc3d450a98bf6035423150a784e62f5a852cdf11ad209cc71e50a381121d362e3826a851317bc1ab8259050a1d343a887530eee0a240d7901ca14309ac046808901f141e61c090788fb305747e04679813a352a19ac679066916e60ed86fb013e1f622dbc5b70aaa16e284fc49309b51d562fd8754a13b0a540e68304a1371c2c2a350998b9e09b284bc11d03b205e284ac6750d39424e1648d08a1230ad4791862309f5423e01c8074a11b0a847a2508b85420cca844c109055d421e09f84dca10b1ba427d508387960f2427c50779bda406c72b475581aa0a6a19ac2591f0e1d5419a506184b23e1a7edcf091f6a28923cec011024d1cee39d879c984f1c2c2a44c23838e3c1a530c3191eb2297637086e314751d563b487549487071c27e4a31843a0a5c14a86ef146128ee10e829b146307341814a2581aa3f6a222c44514b9254e1cd9060920300e439e802090cb071c07d4863807a0f4a3d4c5d11e0d111651d847508891dee0af8515034d1116480895303ca1dec222886510c6309c6118e6f0f5228c41b8835714c228940ae8681069a3ee483b80a70152290c13580c901f6075439e810d004141de340815d069a079407b8fb70342148c01c8f53821204b23d4c4450ef6240483e8a610f52297252ccf531cf9254e48089530ef629640f687031e2d41ce2ab85670c8d41be2c882069d7f3db410380070aae09aa4a9c9530ef611145308a3b06f617742f28ebea09f00ec817c58d1dfd40861d4817b20231cdc3bc49f7817a037a480c77b210628c448084451cde0dbc4a98357144a05741b88a611f7227dc5218a5d1476176c7498f558b02178a521c5570b8e3e64749827f1bf127de3bd8f551ae11f662eb904e8f9b1c0c81047a98bb240ba112c225055200823bdd0831462078452e908314621bfc3ec8a5908fa290c2f68a3b03da14dc222886510c61ea44fb839f0192176c839860514c21f34381877b203a0dbc1ab8953144a41bc0ae8fb70d0207541a681a5014e02a483b86c28f871c0c80847a9a10628c43ec8a5908fa290c0618a5d0dfe17b451d84450bb641cc3028a610f961f0c3cd87530f51056e0ac815b0c95420e52c84451f1142060548f66a0ff05640ad8020a0fb07ac7bd507b80d63eea83cc15d1f7141de09b8eeaa0eb056409181a49feb1b8437486c48f5317c482e87a91fe91f6622284871f1228c43ec81e914ba41bc51d85db20e641ac53050738d1e0dc42f28e74a0e31c0c34086c4a0df29742228f891462148451d8a610bca176c1b88e74a0db35d46b584251add41ae3818546a0d310a474050678cae1be2832c40320c717c422550618d0a0d3482fc61d0df141762f88288a0b7079c7db5059808a3bfa82bd057087e10b473d50579cfe10a474550558b9e09ba829c689069d414633f85130d89413e05d85ef1f2d1f6652c895312021f6452e504d816235a2825c3730dfa0ea23ecc7d9088a3e241b78a308fb311147c487d914614126375834ea08f171c13450418b1e0f6281ac6fd1f530ea4526c69d0e9f1ef43b9444594ba28ec23a844514b207a43a787030a42151a3a7ca5d1f5228c437f8a3b06a629842eb8a4d0e9e1812526ca5d147629842eb8a4d120229642f68a4308fa40be2f28e929f5329344808a3b088a29640f48a5d06a60e0c3858a610bca175c749847d148617b47d485150a8d293651d8a5d088a0d4c52683831462078c2ed901d20571ddc3df8602949b01a45268a3103c60d4c52e901d0ef21c8c51d80a101c5293652e8a3b14c2175c2228a5903d21c2c2f280a11aee) (ReplayFast.packedGroup 6 0x145c0f98a630bce33820f9c2af07120bc417783ad075e075422d86f8804700f402480471976102c16b8cd505ba335c67a81010c1a16140118009000a0f0c04083df0f4e1e8438a875b0f222cc467085750b7a10241ee81f303ea333466782ed18aa0aba1eec44700060f742a943df809200f40238cbb020218341ef440b809200f40238cbb020218343948049007a102c67085750c1a1f4c31643dd8b2a0f74633440b809200f40238cbb020218342c28023000e102c66e841b09c212443d3872b1e4205bc66f85170bbd102e024803d008e32ec080860d0046102c66f873f19ae30ec79687268e7f161459847298f4a0f7a0f8c1f10aa215f439482df0c1a18b479687ce8437013410d4729807a011c65f41f18136001c023803d0202040c0f88cc0842b15842d741f184fa09cc6628c511979026e01e8049008e026c08081f0813700f40248047013607c665d8281199209cc2e38cbc8137154439f860d0b0a00f4024802301360b2c0f88b3b166e33741ef840b0f4e1e7c66f872b0f9e30ec66b814b19aa18b42ba912d19c107c6140803d04e6341c01e85c719d5026e01e87291a8209f40f8809b1a4a09cc2e38cf083e318343d383de8137008c6a0857d05be012401e872903e216ec30683c30e561d14790820502de09cc04d8003042a2d7c2a942158466157c2c2803d000a08540a58cef19ca171c6228d3e99cb33b438b8ce4988b31146834cef9a3633bc6228d1c9a83012401e87290b0a33842e085c3166e2cec2af814b19aa3dcc2d741f183e207d467085c7199d1ca613d80230aea1ca42b3803d009200241408ccf19a62d8c66b473f8e7e00f42e285d1050234f61398cf28e7f012401e85d10b8a1cfa67accf505920b2c65d4cf599820b7c669473f8e7e33822a8c03d0092338c2a882811a85154601e85511a7a012467180070b8a106c2708d410f3e1844689827d19e93506003803d0aa234f40248ce3008e332c0808585004643cc39385c5024205b40b78d27166235022a8c03d008e332c0248ce30b0a008c85c8d43221615425cacf730b6915462058b951a81102e040810102de10b427181210e4e1e243cf840b0aa21242896c6bd224b177c2af85c30b823dcc89b510b800e00f40248ce3008e332c879c2c71a260b6467accf51a4d42e601e80490502338a67ac28104e6350c67a85c718a140862ce83e89f7b0cdc7da4c6787d2336a62ac329066e334c16582a698a30cdc1364c458d7a437261dc2dd02da3c825e8c67f09ed2f362718ac89767171c2f14b9584e62e542e38cf4975f171420c4b9584fa179c35e8d2696f7174420d45258a4a057c2974b758a4a14bc5b6c15f09fd2d8e19b82b496b30e0415a4409810216f42044a63866e1cfe13d8cce8e530b74633816d0fa61ca4790471785da08ba204c42f08110a8e17682b284bb197c85c42198aae155422783e9001e106210bc017016508462748fca80ff2f5c03f82111876304a108cc5516f501fe5b88bd700fe08445ac84cd07360e6489242119862447c5d9407f982e08645eb89d304222d8c4e98b75042e2db407f82c70afe00d41de8b4907360e741cf8a19144627d4151820f040a1d043a2807e84b7109c5ca421781fe0b1c5a4839b073a0e7c50c8a23042e27d2109c1dd204108465d78c0b0e7e2ea45e682110e7e30ca108c0ff0afe00d41de8b4903e60e6c1cf860f04be081453182110426083c4fd825b04ba1c5a12fc60f21f9085e12f8216979b0b241638bd08e7f0e6c1cc873f188a09d41c386b9179931160418b49073e09d462282c701fe298c4fa82178afe00d41de81f3041e085c8a24a6387360e741cf8a6304b227e2622c39b073243cc622473f8e7e2d6413a8c9296b30e6c1cc90f28e7f09d461886b918a1184608186110921086610c8c128e1b1adc2c4864884332f5c5ac8c5480ff2d240f9839b073e086410b873f0e1a16ec03f826e98ab09c413f8b6d223a2e525accbd713a62d62628c589224530ee1388bafa23e300a5acc39b18762ebc1608a2306562d6261dc39b07320b64511835714552e962c4910a96b3447c5d249d393a62f5c1cd839d056215647cc8b7093a70a7c4e9857f0afa30ea4e9c9d316b22dc25e3c00f015d2f0e01b912c973700245c6c01701592d661cd839d055e2d3e0048017015d274e60b803517f60adc5a489d3060e08d45ac8bc7227e2f445a7860d21fa08125afc7bb0c592d665a489d3046a305c01a82d3040a1d0c3dd8b59227218646194b59a272182c3164b318d7a179a4e9cc17006a2fec15b913513a62e345b18bc3227e2e6a4e9c035056e2cc44e98b5f17860ff45ac4b5fa27e0ff45af49d3966200d415b839b073a274c6288bc3223231524e9c2b7227e073c379825309b613244e94bc385be3ef41024b3187fa2cc407683f9178544de2c085aea26b08cc1ce83990642303a7dec60d02021d04796c79f07bd319e3068f2c97f70e6c1ce9088976709d46014b4f85aa0b7c5d94b4997f644dc5a7839d073e3ef4125913518ce0fdc5a44b4f873a0e7c7de824b226a0ff41f78b4ea2670e6c1ce839f04d244cc13351538abe177a094c19d025143be2c486b70c8126568778994a2a3177c8a7c5670c85453600280110259452e1cd839d073e31f615882af0ac200441184c3b87360e7463e9119187545261cd839f228f))) (q (q (ReplayFast.packedGroup 6 0x4842927c5cb04d5493604881d4a49715bc25548658376219290ad215099148c60de9230a493172c134524780a205024acc11d12b149162ec85db1479490e28e909aa437146490d509d83fa07ec0ff909ca48300fc059523f8b3216ca91ec1dd06d60e9a91dc1fb03f209520f9c1f30a4d48e62b085670bf948de0de84daa46b058c1355233839a03ea918c1cd01f1125624a84daa45f06ec1db522d838a04c2915c5c10bc148a60fd81ff05fd489e2e58feea44b16642d852238b3216ba910c5c10bc545762fb915ca43f003400d80b2a43b07bc861521b893245f290cc21d063a478209ec4db09ae04f41f4521787960f1c26b521583fe0f2c311857294c30c6453087b9843a1ee2909c005001e48460c480b2a41f00dc03c520d83fa07ec8d2520b8d761912904c3130889375626e8dd509ad481e046826aa40b13fc0e284de8e7319d40aa869b0e7205e2901c76305d548061f4805901e547fe28d9018a3fb04fc18251b9a37240f28eac985023a292a0d6c1ad23a9261e08e8986a3f706ec27d51f983ca45928fbc7c30bc9375609c84aa9b4b37546d251f58a2613f28dfd1bf03a947ce8dc90c5016547c601a83cea3df3c340a04aa788de2a9a8f6c6f70dea1bbc182834303a947ae23e8feca3d304440ea51e7843a0c8a69ac3ef1a69165e2cb83bea3cb109c3e451e382ce058425551e1827e0c0a8efc03504092906008807491ff23fc2388a40a3bb0e04362421b8b2e086a8e8c11123a13b160ee8373072134de08784aa99eb33d469b83ef1a6133d61fe83f71d89332e08e814e835b080467a8ccb058e344a0bec17d035a05fa713c3e901a20a52704c19f071d36967138da5059638228e3c087238d476e04580ae9c5338846ab84291c51476656685d915a108b60b3835080bf017c1164e1d80b638728ebc0430165273e2ec85db139d46e606691b8a3ab33d467151b38dd61b8c8d951bf838e46fc14a51d382ce057c1c651d186720ad28e7c5fb08fd47360f2847f01f5472e003800f00f147260298051060944ae002912aa38f061c0554b8d807e2e328e2c00523853876179822e99b3387466c83ef19b538761fb83fd1c39112e217844aa387021c0c380b2a383017c81051bf867a024481e51bd867a09b28ddc19d00f946e60448294a36f0dfc15a4f4b88a23c447a551b5839a03ca8d9c51d0d7d46c60f58f58a35f17ec2414b8d83322e3409351ad833e02c28d5c10f095946a62288f10a34f015481051a581920a528d1c0c92343079407d519fa33e387c2178d50a33f11042138d54a33b0224057519b8376071c0794f4b8bfa3d2c20c5199821a0aca8cbc0ed232b00dc057519383ca06828c8c9cd0bba27c27adc4511eb50a9e02a83e881ff183c07f82a6a2eb0794079515f88f6457a112c1ff044918a62ba86288b7311e42dc51698b3245d289dc11122d12cc60178b308eb700bc3ad4397872e44ea832c0c320c92e962588ba49d8f04ec763504b86de407a3f5c1dd20951dee0f4877a8fd31a243f447df8e061faa1dec3bd0fbd43c625c90f09dfb14e477e518f8376071c07c518d870e462e1c7815d06a146260219006a30f13a420d5185a07a099a843c65f210d460e2cc859b0df146062c38254a2ff02240428298a2fb057c27d517b83d215128bcc05d07cd45de0e281bd034545d62e085810ae545ce2d083e8a2e301640ea516f922211c4561492da2de24b423a8910a2df11ec23b8ae29d8f088c1814ead83ca031c0ea4dd59d5a0b241638dd49d5b370c16f8eac9d4f3b1c1648ea6a2db09447b8516b969208dc59e5169839607248b3c69d0569459629e80cb03a9458e4b2811d145524be50880bb125d45862e880950a36106a8afc5ed0aa545762f98572a2b71bac78351598bb21bec302509b83de426a8abc08904d9455637186eb0d7d454e0f383b498a300c416f8c50a28b0b7c1658bdaa273185c25651358c32190a896c11d1341442e126807899df14ec29e8ceea1f70e0436150f38b1e32a285cc199206141b687d8204a0bb18ec1c75057848e3f1a807c5670ab2179a7f7c08904d530de61b82bb059a30e261bcc49058230da5e6c42517993f3617682b09f3b162c78d45938b263e62252c4b1094918a634886289f1718343164f6f802e049a796c109024d31ce23f8c729e43164c7e64f0588fe3232294c19d0a6e14e425f85289a83171c136449189661242677cbd51fa22fa2386c619097e1c32676c6bb0c911cee39d844a99cb00e41238cdf80a601e266ec53b0a7a30047e88c888c23138c3084ccd8c32331608482b499831ae486e4cbd849a403a5b1c61916c5319e01d8efe98ab1adc2954c518c1a1cfc79047138e261e442044c45876e0c9a61dc55522a52d7e2c58fdc966310a41e745298d7614a2024c0491e091d3e3a7869894c716447cc49a5866e0e1a3d2c33707091d6e21f83ce8e7f3fbc31747299eb229b2393c0c320b916561d585539f161dda2a8c74f0d35129e08584ac892314ec29c8490894b185c25244918216129a205c3cb1edd0f7e16f820487bb163482c43c38a7214f42e2841483eb01541f341f38d16059c1a741f1a0ae41b204dc05f1f3900f60dd89a4804707c401e8049008e32ec2a88fc50136102c16b8cd505ba335c67a8b371676161400480070912131c0118cdd0832106c278851909de) (ReplayFast.packedGroup 6 0x3e7c3e453298d22142a7cfcf9f091516f6042808b1e0d101629a85330b7a1012203c081080d4c9e0b7850c891b14cc080848ca64b101c991c7890f5d4c860858020a63f015403c531d8b160f52803c199200d4c6e38283b2a49349248a38f06a63318cc31c915ca62f0e7432a86f8a5d71bfc9754b7b812a2dea268c4d122c94c560058019015d35166a282309b47368c16f82c91b8123a603488e8a627196c26e5099867e42626d1cda30596381a985d30b052d4c462af85570b69376e34e82b09ba30fbc67f461f9bb637442128dd88c37187c30d86f8a61f2ebc788930d819a0a62985c0cd04d94c26127812aa60f167c11753058c2a184c37c530384923f62980c66d24154bfe2c88648a5fb1a041a852fb83c60a2e1b883a88187030c14550df8ca2193c2b9472588f61bfc247872521bd4be632990d6a5ef121c7ed46058bda11cc30250cd83c6433297ac51d0a85433686680e0a5e71c248d852f18e021afa977c1e523261af40d152ed8032106a3d6c65309b91cfe2bd87ad0c1e1cfa975c5ef01763b32974c55f0ace12ac00883e8a4c70f9493192e78b4a1be2972d1830b5d4b8e96b85b6a5c3167c12a52df81360a6c2fd926291ff1c1c2a3429d83f60a7247cc8ff08f611bc47c52dd83c64b2a89cc4cd2272131296dc1e307514b660f186ff22be0ea296bc2550b3e16ba776ceed06d20d5c5114eed9dda28aa811d02301c549462b09250a5ab11cc873405987d60164783407780aa01da969c04707a515461b686fd0aa242ba967c5cd08294ab62e185e0a43717b42378606a433148c363502d8e0e3c5a1d2c6ff205a0e928ffc59d0b652e562c0855f0b862e520b9c16f02e636c2211c3c7084531462be8c50825f066c09751f58baa4ab246fc1df11bd125632b8494a3c319fc8fa45f18caa4862226c5f108994496341921aa0f719fc8ff4f5b8cbe478202fc5a900bd3bce2e48f5a8fb30e043ec473b8a6a1cea778c58122493b3623d907a9c93114c8b94d979cce39742208d66884716842b944219b2e108c219843b084236126f1c2811bc538460f685489aff35fc72482731c21379e004801100f1360e6a48d829bcb10c420f8e7a9abf3bc49678ef304e635da6a8c5990b0a16ca6a7cd4f050209ec6f34d4f9abe09d46a8423d847a1d243ba4d499a92353a6aec5c90829108e6ae8423086a3b326aecd8b083a364a6a4c28304f209fc6a44d4f9bca353c13a8d5c9bcb0a046f24ee58016004c03c474b8e9608fa234cee508d22b8a57dc47513d111a6772846915f51cbe39783a2a5a3071427d47b18a161e063d887809b1f10946c752a38a0a2c0a052ca9906de25ba000c16f024200040525003887210fc73e4e4b819203ca2d1c5a3045538e680192a49c274a8c9524ddf995e0ff46b549ab93720c3c4d54ce999d2384c6ef8ce099d338e46ef823519d138e668e82371c71377e11d82391bbd36067098d8104e6392a967cef104ea3bca6f2c27b05063792656ccad04f60a0466752cd8b42114c2fe5003a0064a82965d01d2547400c95152c99a96366c0b78dfca58f162c9104ce78476339a962c57d1d353d367a6857d0afe3a0a317c60f0c5d04be01f84b3025d085e0048216a587183431752c19a0e33ae668827519d54afe95f83ff07f233f295fcd0107fa39f295ece9304ea390a95dc599257316042d952b7a466219407d916524a14ad644d8475119d4ace2f98f5124e132b66568275195534f665c8d3d19c14ac6147924e816b115c05a528383fe4a0a93fc62324fd4abe2bc8204a55b15dc76a4ee19bf20a046b84e4d9dc23932955c421086639ea71fce3f04ea37ca720cdf504ea3902770cee11c8e09c46ff4e3d9c7a09ec73a4ee384ee3b8c723525f83c2497a726ce3d1cea09d46f84e19956e11d454f45538dfe154c80f4d839b0639341398e1895130d8c54442898bb60a22954c00b003202ca953c6ef0b4204f493152a58dfe0eaa951c6ff0c092a161878a84a5431bfc300529f8dfe180494ed003203948d67e792351f814a6e0de81cd01e94a6637581611d5e0d4294bc12709894a561878a86a52712642974fa78b92114420a4ecb8a2e1afa3f0cfa71d961f84221843f1d994a4628a8feaa51f175c33b528d837a151a945c51d0d854a261af836112d54a1e28a901882ff04740bf52858a3a1b1246fc1e103b2237a941ceaf00414a065cd8f36a4ff045425549098a261afa2cbc44506262422026c04d0b2d49f601b8074a4f706ec2a4527989921334249852aa4ef042c26152759e7e333426252059eb206f418151e98dd61bbc902488d911a0c3c4384ec18b12177a757c6f70dea04348f44ea383da032c23e80f89c573abc1608e2a9c2f385c75182c91d81045e03e811687db16841f652738c320aca938c0cb08bd128e2518624a4df172c137526d8b06488a935c585244549a68438b18a4cf005c15a5265a00211fa931c5a107c946d60de91b480c3004c0078005044604dc03050c19632485c860526190fe11a443e496186aa0dac1b68960a46706f4919525f83b2259a91ec4dd1631485630c921482ff0dac91e901102fd2a9e5538ab6a4bb1604911525b8b92106292cc0cb08fd495e37b86f524ab021c04281d4a37f1bdc37a828f052246fa798c6f70dea49249038f30a4a7044419c82aea4a301641f45211810e)) (q (ReplayFast.packedGroup 6 0x1922208c6830b7e13f206bd33301ae1b843fe921708ce185422d84110dc62c7495a8573081e3c1c065892c8ffb4d1430ac61508b6035c38384671249185622d80d70e061c1c20886e107c6119c9ac93330c8114c60f583b0893b160c2d7445b88b6035c37386e30dbe0f8c29985311e3a2c8222dc0d70a661c1c8ad8b2488af07b42a2441181ae104438382158ab20852208c4110a66119c06b86e307c6185c589856715b611dc49380cb1e0e3d443708467084748c426d441187c6185c06b86df0dc2104486c84fb22fa06ec0e2842308ae136c57e445781ae119c36f83e30c2e104427d81bb0a89108e233854507c618dc30c86e1092a2c6c56a898b14a22a5428483791886318c150838915060ebc180441188ce035c36f86e307c6185c22b84110ade15b42b384230a2212ec31a8b19092a17a457283e30d5a3b049a9445788ba4d5c783442381ae0f8c35686e70dc61b7c2988f1d0c89035e1f1846701ae1ff421186170c26115c22d90db09b5116e1f18533160618d49a8445787c6108c30b87fd0a62119c24e845726a9116608e8a4888474ccc23387fd0846116c06b8531256a116222dc3cb07920f1c9a54459a2ba2c749ae86830ae6103c78381d326c21be2211c4230ffa035c1f185330a62119c4648b03118e12c49aa83e1266645742b984590dd21bcc32992e488b3136c0e681cf1e0e173437c442381ae14cc9a087fd01ae0f8c23384591846290c30b8493099e22cc211934d1e0d108e1f185f30b06108a22cc7fd01ae0f8c2988615038e074c22d8459260a4d34374865b09f6124c459935b1595185620787fd01ae0f8c233934312561ba437586150cfe2c54005855d11363c042f38b2a962b0f241f185830ae524ae29883e30ffa2c542339343081e0f2406b927b207e15cc2c7892b165a2b2a81fc0d7207d49ee29883e30ffa2c54233934301ae16fc81fc92b11652c5630b84fb038a072499e930492571ff41f18531092613ec0e281c9267a4c1437c86530b061ff42339343081e0f2406b88d30ae5247618d915292371a0c2b9840f09f91ff69a280d7a07e035c3fe851116291ff606b84670ffa3fb448d47fd81ae49ec56340d78ffa40fc23b847b159a035c1f1853308ce12c4288923725e91ff681f83e30a66119c3fe84b10a2248dc7f6892a8ffb0f8c299853108ce3c5c7f681bd037e070448e85830ff905fe189817ea6c71674893535b87920f8c233935b26b94d8637484cf26ad4d3606581d3039a14c423386f926c20f1c1f083e3269a160c341536189be13cc22e535b8b7e163c596d35b16594d7e477847913d12cae298935b16561be42778b2d98ee10cc6524b2b965610cc596535b886210dc63c53438bee0f84231515b88ea2b7a56cc58f07a116fe1e485890b7d127698286170c26073c26d43e3a6860f8c233915b1e2e07040df81bd1252150c2888fed15b24ccc29887fd08ee2254449849c8ffb1ffc3fe849d963a4d6c377915d093a136a9adc6830df23c1c32b840f0ae54d0e1f1892908ce456c2a185111fda14d448b84771579456e9a1935f26b6469c8ad535f88ce24a41f18ad90dc240ec9acc511213e06f42a2534388ce4ccc4948ad90dc2485c58e83e30e0e16ba58ec5610aca0f849ae4ad987c624a423393430e0e249658e8ad908f224940f685450a222c029a1c3e31252119c2a185111fda4d0c5634f6f800e3dba1f1d33307c64d6c87b83f307fe2d421f1c59d07c64ccc1f482a726b14d768ae845d08c6103c0e693130ae54d6e1f983f918d10f8e9a283e31252124c99983d11f3d4d660028f0122b70ffc1fc8b4a87c70f8c9a250db838a07348ad84fe87c724a4233935507c61bbc375845721b6136a1f1c46726aa0f841e3892926664d640e68f0707c613bc341800b1e02130c45943e388ce4d549ac84d5125207347838411081e04e41f183e1078e3c7c95a8021266614c40e786f908ce4d6c78d90f7253624b29add2b5266614c49ad8f770cde1c242ef8e1926a629d485d830f18a54d6e99985aea6a70fe49a9535988ce4d5449484db0dd24d5c783846726aa4ccc26d8929081e194c1e388d326754d5e0e3845909fd4d5626c84d7039a1bbc23153518a662c8258ac533162a11d45695237a05a194c91b4a4d949a0e9a976d2ed0ae54bd656f847712552be638192f492534d449aa89290dc61c1c99985350a66119c2d7859d08c62b0423a8af892534d4423385331fda4d5c4948475121d4d5e23b847b15b94d569aa85350a6611d423d8ac10196243a9aac5350a662be456e80cb08ee24a29a9cc7907fe10ec5a5803716f94d462999340a69f073426f4a4388ba117c3758a42984713dc27c86eb184540ee99983d082cf059c81d534d900e11dc44d51e18e06478293dc47915fd4786289927b23c14d2e8f4845c8d071a0c3438572a693032c2315347808e0f629a2cad508ea2c5a9a1c47712354d0656d8475163d4cfe049841aa67b1bbc22b84dea677166c32b8572a673101c0b787930f66143299bc7070a8516fe2e28572810714d429980830b7e103299ac55f0bc5442e01d910aa66716147cf5323880a4c8c99453318a2a45ea997c27f18b1401e01f9006a65b05ac05844078a6a14cc2034fcb89663f2a108c4b304214ca62999328891714cc306848aa657022c0104f9f87f230623e4c5330c1a) (ReplayFast.packedGroup 6 0x19e40b5801b001a02ac3fd87ff10120c6c61148099fce1c142b6801f002a006c2b48563056608bc7e0903d04da06fc6af86bd076d1ffe2b6801f0ab6006c2b4800d14c20acc77f8fc104da178c6af47fb82d6006c00680ab0e0a156c00d8569001a1ffc1d947f98792364c458840311491fb67c091588e17202438593830ff6156c00d8569001a3e243fc87ed0a423bdc0cf8e968ff33e242ad801b0ad200340b580ab0ff2204c3ffc37f0d7a09b444f47f99f120d4c40687f90ffd201638581ef20d91fe628887f90c12201233bc5d90ced19e630286792136202233cc6050cf23df444c519f8ab6006c2b4800d06fa066474bc26d0bc2227e77f8d5e9133420c2ad85690bc2227c46c88991147176c451489f878a0f2474b919f113d3a5e841855b0ad217842ec8899878a0f241e58e8d1d2e3a6444c8e809f7f079c1c18fbe8cf3181400d800d015a19e280ac6df076d038639180e090ab006c2b486eb0d0209b414c4679a3c219e241ac3c907962f42411c09d0406352a33cc3c507921f8480a8823106a3f9c33c820310a9227e44f91e18ab615a42f1489f8fc2227a80aca610ab615a42f190149f831c141bf922f1f8140562b6801f0ab60f1400683c90fc2208c04e8eff056621546b28d4b058e049c6a34edb878a0f1c76b83f11da518163fb938310fe2224239888709023b6c30288810df62be44474f978a2a420a76dc3c51cf9181643e938310fe22242f68473017a0f2476d86050f961e6c80a8403084a10a44418f9723c2076c595881f0a2a3b7a76dc3c91db54e163e5872301b94e0e2fd83c7079203542325381838a06f40d2537f8ca6485a841c15f21051b2606a86c8a6fb3ba47f8519f803600340574e29a33e38a288ac37306b525861ad89612229383670682db1b8938367068da7058a3672706c2c305ba38329bdc75522e60a6a81cc6f909e640e29bcc6b10d4a1be28e9c1eb1da140e630d84aa8683474c1a0868c9c3f0c0c2d2865f224d355681c852a992711042148c92805b00b46aa802f1c3d00b601680351b094dde2e7826aa6eb169432991269b47173c19f826e8bbf1a7c2ef4c8f887e10a46474d4f9b46353a9b9c1ed205926a6189830d13514dc62e085c30df14d369a683b6a6df3eac2b985c705314db636f8624a6d7195486b5369833645ea535c75524b629aa8a7c557229d4d9e84c83af0df129ae7888296945f29ac187830d145d125e24b936582724d02209c0cf08254d8631986390ae54d760f680f8a6b71d54788535986f22a329abc6e3202529ae50e831314d54d5632a8304a6a713a42955351897e46ea9a5c5c726954d360df829aa6973504134808d0535104e2098f06a68b1adc760534381920a6a9a0c65309b54cf62e39156a6671c1c8f550e988f243a2300c6971f021802771c3531dc63eba3edc7db1bfe09f46bb51fd8cbe47f2711ce59058e36ea6a7cd4f1c453a962588ea489df1734277841aa6572dec5128416a643145403e52f588a211fa967c4ef259d4ba6029824b00f14b5610c844f1e020014003914307d14a6e2c78f00a51f113c1f44ea58c2e13a42554dbf85920b6c16f8dbe9b8b371416382d91d4937166e582c11b8949ee10e829aa047078c1b7809d2045405e80b80dca493099c067924888b7155c22d435b86b62584944895aa49b16042ef511b87360e6488d524b89d243c2833c53b20cd47be2b085590b69461e23992caa2b716242f150a18146084a842c4cd230e1322836c38d076d411671d8e530656396a0d7c1e50349038e01c932081bb03740d780e2a07f07141a6503b817a4b523c5c4270f153ede1018cd09f3f1b4c1994f8d8d023e32751d1c1210d393e1658e009c631bec947491d8e12247269bc0d50c3634da710c267011a49323ebc0bb0bde1f5c82280e09bab08d411b8cf899cf339c7184d998dd61bd437191831ead21ee43e887b0041362e21c84371b15358e2e2841a94cb29941868a289aaf16ac2d68572960347bc0ea4a959aae09c46b147cd8aca15742d7442388662a52089d33122f6147c0f48f170dc2108c58092170dce1b8c3e6853722da044c9188d990ad615bc7a88dd508c2469a089d21709b6137402a811303aa459407280c90bca357c97490a09ba707f46af4d9981ca029c0c4873d2101044e089924b20fd353e1008da31d560b1c6e94abb862e2aea621c5db0bba2c3a611c5630ab616c2596c56b0aba177a595c5690ab6177a592c55f0aae16ba14ec1fd0539108e0548ea303d24cc48bd851f1e2e1b840548b01164a002415385610956108a592d23109b92c060f4902d22f6147c5804b1da10e017c7ad4b1b8caa0c0258acd4f1c9e38841398d8a95eb113c8d34a95879a3bec21a84311b312a0e01d825100f1290e7868173807204b20b8c1731a8e05c46b4492b8b0e4162494c53b0a7a0f8a493c57d20da4b0a492c58b2245232649f811d1345231e02f80d523811ff63ec815d1f6e069401f8f528c830dfc7e045bf8ca6135a27ec63d0c6a15ca1f1c59d07c900f601e83e308ce3e7c49487fd0b7e163c2a2854303761c1c27e8617096a19023fecf9f07c600f4494851115b1185625d8ad88b7f1c0c289854289fb13ec36f854281af00dc995403d9f3e40ec06b853526662bd42998af707c6119c24984bb123243dc78d929b007a421484f445b8ace)))) (q (q (q (ReplayFast.packedGroup 6 0x9741cb8827115e15b628f88be87631c247f8439784ba0e5c4618707115e14742888897118a22f41d884e389c6229c30488c089c74e0c8f58847100616e446043b186f2216a1cbc8bf04bb0ec41e383c90796097490b84d926fe193437086e90dde04cc0e281bd039a13fc23284e30cee0bac3b2875f0ee2233445686f5105e07640aa83971096005476288db0ada235237ad37f11aa147c45c456d8a3a15b233bc3c707964dfc12e887089c70c1c271456da6fe22e21d8c3c507960ec49bf83b30ada1aec33b456d8ada156c1e283cb0c8619de26488b8876322bc00f800d0cee0ec233cc3c907963f7c2a8887702ce22f22a8c1dd02aa05e21d8c3b10ada156c7ea86bb0cda190a1d8c56d0ab60ecc7ea86270d76190c33c85010ada007c1e483cb07620acc15a936b02ce231445e86750aa2006c1dc88be876319e41e286f51c0e3a7c75582d30762370237ac6790dea209c86888be8deb007c00683c702d6047409383ef1b8519e633c83b3833a0eca33cc6f50cf1084e04e82128deb15b42ad86bb0c864dfc42d41cb83961be233ccfd510b119de0ce8126876312fc1d845718afe477a2b4c65505fd158e3c6840889c70ed44464449a22a25821d9c01f001a049a1d8c01f001a04a2185c709076507c6122822e82f71ba436f8670815b1ba4360401b910e05ec447870b02f6223c44381f1003600343e180ac83e31fdc0bd888f110e0ec40f88521061507c61e283c903e10ec60bd888f110e19dc44183c907960ec46b784e31ae507c60f8887c8763221c6ba817b0cf2223a185c87d013e207a0bdc88702f6207c185851f11010c2e43e868f0616222459585d70ae20264233817b103e3e5c4418503002a210c1e48edd080621fc23e88890fee1bec8748edb27090c2e0bd881f1f2e220c43e850303d21a3c1e383c90a921b8c4448b2b08ba175c76b887f1dbe112476e417b910e21f400a8843078e0f241e5817b06ce21d40b383b110fe22242dc830b0fed0ec6441887d0a120054421844708063e3c3d5879924c241920bdc87d1112005442183c7079216e43fb817b10fe0c2e23e927082f7005442185d70bde1bec28483c907961824235888302ce21d47c18e30802b05ec18585630762214c0bd830b0ac60ec41e583c90ad2059c441881f111e0de49c1887f003e005400d800d1112182443d4569861605ec2b183b1103e223c1bc855b003615a400683891dfe09b42f0921f1b050ec60f5873114c21c6480986f501920e7c3e283b1067a1f823e2c73101921c643e2829a8fc3007c0f580151eb21b8437287e103a91cc606487190536003466f87308e330054006921f035601e40f586e3076e1c648df86ef003e005453087e1a42e050238cd21f0ab648ac006889e8deb07ac00d8569071a09b49ab83b68ac70c2c0bd80c90ab6006c2b4800d07920f2c38c907d1dfe21541bf826d23c2158c27f91c31abd158e83e837f003615a413690130dea032481e8705236207ac1cf801f0ac605a40ea8e1d0f8b091c398d21f03551c66443817b0e171c0c0f685470cf3147444046778a2620d2185c17b06161c2c44788890bb24e0c43f855b0ad217841e483cb0cee059c33c4677911e222437d85ed10ea0d9443e846b22b23e143e288830f7a420c28086768e17156c2b485e3270605ec185887f10fa22242ed83c920f619e6441887d08063a32302c2031bfd15c61e283c90fc221f2185c1e5019215b400f855b003615a41e283cb1efa0c2c8628605056615c439890c304da190c80986e30cf23fc2302c30b1efa15b42ad83c5079629848e986430c0a19e68cf84cb11711816064801b218a079400a85690ac60edc1d886e30e2e404c398826c86170c2c53081e50192005400d85690ac64314302901304da0df43988717076118160f286ef0dc61bd437591b11fe20bcc0c58f3a861703242b6801f003615a42b182b3218a1cc413690130dc646c47f89057033e06aa0bdc6050cf205ec38c870b06151cc61be937c8e17156c006870b2706006c2b484830bc602bc398470b8e164e0c00d800d0a2a147c2908b2b015e22ec44a88b70bb202843fc47a39b7e3712185c70b105a4e0c4128473103615b4171801f05661fec40b830b0f460ee42428e608f47205c2ad800d0f46206c00f85631f92049c0338f5703591fee3fd831f105d1fee1dc882a8e3305ec30287190cf11cc61e283c90842227238cc70b0e321fec7e487ff100a0c6c39848058ab600343d1801f1f7e206c093881700ce0c546618cd505b20b7c68a86bb1a3d1ffe7be882e8e633df440e47198e62156c0068eff0e161fec7e4871910e620fc46d820300ce0c5418d8cd48ff7298440e88710fdb079c86147198e621c2c28093831f921c640338811106e205c418891d06ee0df441d883308e61bec2f687ed0ced1c662ad800d1dfe006c2b487fb102e20f4418891d033e0df42f0871910751fee2ad800d1dfe3eda398c3c70796213412e885a8e3309b42ec8d3c82f7181433c87fb0e1602740b5801b001a02ac28093830ab615a42f087ff14c205ec6bb85d9114505ee04e816b07920f2c45588d910de0dec0bd88cb02ce2014468417b872a02f429a81db02aa05ec39881350e311ffe385816b003600340558fe70ab615a42f0809d0ffe352c6bb85d9107e080c43447ff9076208c43047fb8c0a) (ReplayFast.packedGroup 6 0x217a3fad3150d1e2cb43fd47f388863a02197c30d06260cba3f7c2df1b79159632986708027004c40780130aca07fc0fd87ef0ad21fcc18688c08fdf004c2b2829d03fe07ec3fa87ef1172083c3f991fd10011fd61838013053a202c2f78565063e1fd40f082530b2a0ffc46148cb9caa3a541648df8918b352c6b282c91af122e60ff81f903f622e2009c5650026002c03a8069118707fc0fc88ba918307fc0fc88bf9cd237bc1648e528acb15943ff48bd83f207ec45e45658aba15942d7801303f207ec0058075117b19b412a48bb99a2424c67b48b99c5e37741648e36916f36ec6d682c91b3522c61f881ac915f160c324405d80ba45c2367c09d0d9d22b604a85d104d522ae0ae8381035d22a6898841b0b9a1b12453c5ed0bb64b2a452c7c313bd228e70d82cb1c0922860698020913f02a48c9489da16203ca44cc493213e145c9164897a1ae18ec7b9886f22a908261278208912b135c84386570565223e37d85d72129042e2888547037a427a023c047021612dc096488d8b3e07ec2c186691e3a4c142e785729117167c12585b291131684973400380064dba443c00326c1038e00180e29107000c6ab44fd800613f2208c0030821035e00180d69103000c976487f8006246a341c0030d0521f6001933a90f7000c8404879800641fa43bc00321bd21d6001931890e7000c941415b8006056a030c00300c121c6001915c90df000c8b4486d80064382435c00321a521a60018faa844b000c1124861800624023e8c0031e311f1600187d08ed3000c7bb476580063cba3b1c0031ecd1d860018f628ebb000c7874137800604da2f4c0030bd1192e001864a8043000c0104573800615ca1b0c36121190cc63ba87710ec61d9c3e242e18eca1d8439b875d0ed205d417082730661216e788932b1aba4c3242cc0031e3a173c27e48559c9e37b2429c131071113462689020839707240e5484f83fe07ec9aa47398ab21ce200ac5ef002911261d08448909b0d4c706442388ce108a425c6f71b31212633f8eca908f078c975481fa37e207a3d5c1610f5521168b58bd68eb715ec3ad484383c64a92420c0892131104e2f98412907f00f45e2483d807a309241dc03d18e120e601e8b56906f00f464d4835807a3102419c03d180d20c601e8bec905f00f45c4482d807a3272415c03d1915209e01e8c98904b00f4641402b80060a1c14e8fe8800300ac00047398ac24852283c5070e71208e959934882ff07840bf481f8b963cc240ec3552511206e2ad8ddd1bde08e4668481183f207f4406d2bd1bf10cd614e8259109d055e0ab8334900f032c78348039ab209c46a547ff8aba15942d946dd8e064142197c88b10d60cb60ff81fb063a15a2174c03d18c10b9e0de83b4853b1ffc0fd81fd234a0b9c3ff829d1006120a173c8030ffe0a7445488111072233c2f6853503fe07ec0fe920d20be0a54403880d0dde1bac05b81c7037e42741a8886d10f20b9c44290c311a50b9e1ca81ff03f607f437f81e31caa390c71a832d065e0b9c17486dc902f4bf41c248138dfa4bea408c7ff241a08cc40181f903f607f400588cf101a3fec7ae480d9006201c40187ff053a11cc454480983c20c5c2ca460783c61bfc30348058dbe3faa00dc1e300350a7606a85fb0539200e3ff920d20be07ec3aa81fd052a06fc37190c88fff1ffc2b5855d0bc61fea3ffc8451092176c2b5855d0bc61fe40ff81f9255206646dc8dff1cae0b1c42047fb83f2374a3fcc1f903fa39343fbc55d0ad6178a3f0c67f0d851a6637d85d90d311f167cf82ea86930d240dd901506951f060f687de8f570aa41a847a78bf6496a3ccc59f04963f1a3b5c34d06921d7e2e78fee8e7717b42ca470b811640c237ac70b0dea0fe469a47318e623794745841d1cfd1cc67448e91084a39f238cc36d12f51c2e37a8d2907e634b237ac3f707fe0ff4761417182e236da33cc367146519de27f84f90cfe14ba326c64d06da0dac4c4464d949e0dcc4a746099ade39ec2208e8c8b2b1bfc2ca4607a2be4a922b6c0692199156e6ea8ce689cb32b469e44e38dd61b0a1e5c65506050f261be9152878f3a643c58e8a878b1ba436143bb82aa14141b790a0876704746cd43978a46132a12ec705236107de71d8def04ea399a099c3150889040e71d8def04e6359a006c0c924f5000e1e383cb001a13640de8003242e1b842a383b2803f480c3b5401b8bda461a006c003117e003486788c2801b000c00f83c5001a0f2c94b88ae8007006c37a921f0005030623f8487017f032c23240038006156c0068efe805b1bf486640158dfe181a001c01b00064dfc450400380360ecc00d839700364dfc081801b04ba485c37083c7079613640de8f17026619dc9bf8501017e03040ec8467072a0eec1e283c9080600b400187ab0f32418c46d884b11ae18241b980148207147445c40c1878e0f2c26c81c50792485c37484ff26fe233205fc3c7242e1bbc1e483cb09b20734232937f1159000e0aa81f70f82139436a8103220a1cec3d380bf0182000a1d9d37f11a90e5e9bf88b90a3e20ba00dc8af1186006c1cb88c506a622fc28f87070a22209c44b84e311790e5e1e283cb0d760ecc264401b8ada209c280839700361934462851d117d19361b9885b023a42bc80886788b730dcc84b9011215d0e5e7c488be84bb)) (q (ReplayFast.packedGroup 6 0x2186013916690bb009c9724801804e495230dc0270c351fd601393048f3b009c9314769804e35123aec02717291cf601393168e53009c756470d804e460a37cc0271de11a76013869c8de3009c856410f804e043a372c02710c1169e01389528a7b009c39e453b804e169a29cc0271ee514de01387688a53009c78e44a5804e1d72248c0271e2512260138f0c8817009c37c41d5804e07521e1cd3b1a5610fc65a42c1804e186c8d5429f90ee19c20fac02703023c4a0e1c02700ba0fa2029c0530496409a0b9c5610ab216ca013c0270a6e14ec5284027804e4c24160817312522fa20b9c173058224a414f8bbf05be32220b9c1c3058205cc1e18c2f237612f40fa42c18582070c1e18c2f112a0fdc7e284bd053e2d8416f8b348583070c48d41f592522d4c1fe8c6a83870b0414f840b02e6070c1e18c2f0a7614f40ce803923763cb425e8c3d07de07d461f440ba242132429d853715f90a7e14f8026858716246604173804e05cc14fc66d0a6e14ec58c4173853e070c1e18c2f05862fe46238c6505b22f4c084840b02e62d841fe912918fd102e161829f17f2319416c88d717a50b0e16181c318720a7c5f082df176e04241e18c2f0a7a102c01c91a718ba04b425e83ef18b5102e161829f17c20b7c5db83c3185e102c8948c5a88170b0c1fe8b4685870a7c16d82c317ca14f420591a711b5102e16d829f16760b0c1fe8be485870b6c16e912f17410b061e18c2f09121294248840a853f4c24013c0271821074600b826c8387009c0e882c505860b0414f81c3176a444c5ef429f8a722f4a0e1c66d06a61b940e1829f049e311214fc66d078630bc29b8ba1097e2c220e8c1d1058e009c14f8bdf004e45b45a2892907ee313214fc1d126120b1c5ec41d1853e009c1e18c2f03a214a45da93090fea1aec980866d0b0612ec3218bbb0de2094c8f746f187fa2cd2294c0270a521bc44958bde8de30f0c6178529033a08248dd84bd17ca2404324c0050f3914e662b820917f114a61e18c2f033a14a414f82c9237612f463f853910ba3cdc00888d107de322229cc3c3185e14a40ce85370a7214ac35e8281194d07460138c49176e0744400820917c107465db802718920f0c6178537097e19b45844027878630bc0e8802722da2d043248c0d0c321bc45d682cf182a1aec97f84bb07fa306a378c045097e3d4a324c1d1078630bc15e82b9175a14a460a41d18386074418386f10c92083418186e51eb219c45364649804e161c0959059048a300416b8ba2804f0c5401388d9078630bc3248bf905a22f840ce870d114a053459d4649804e23641e18c2f0c920c1c37286f105aa33743388729097a0fbc63f48a580723cb2394c53716111c3646688cf188d009e0a583070de207443948301078630bc4528ba1097e14a4084870d17c2009c5fb828316d1229629d853d060e1bc40e8872906063f441808619078630bc46a88a5115e12fc25d8bbf07de2eea452c3c3185e14ec35d88d3097e229403e48d5859a14ec29e83070de2074439483031fa20c041e18c2f0496235435d8b4707ee317246ac619078630bc45784bf097622545df47298c9214ec29e88d50e523f443cc891d177e0fdc59a491d8c922354394879905a633bc48dc3f716751ca65d182d317a9192618383c3185e0744378820d06061ca446988d90d76246c16982bb1762160c30c8649056612ec0088bbb11a20fbc5df491b860e1bc40e8820d06061ca446983c3185e236435d8ba1057a2f6c30c82b3002222bc25d8be51203234446dc3ef17d1236646c8bf905ae2e8246cc2d305aa2f4a394c3070de20744106830311aa1b9433883070de207441068303060e1b940e1872891af0f0c61784bd18fe0fbc4948c8891ab0c1c1e18c2f1dd614a461b8bdb05722f82469c8d311aa2ed41668bb691ab0b4c16c8c4891a72f7c5d082cf17c1234629d853d07cd07c62cf81f0919f0b545ed48cd857e0aec5fc48c3861a29a245cc039024d20064008c650582311a44ac3f707de2d32433c59f0b65200616482db1871102e29c853b0fea102c4008bc88c5f15f4164862e8e7f0b2c39f47878ae215fc3c391f08f0b15ec3c291f090bb2e741648b76903329d41848a369017482455043c3878614dc29d8ad49003328c16f8bf08feb1fd45e98ba105922ec23fad145188e0b1c5fc44158ace15642f143c3878614dc29e880b083e109463984150786202c29b853d08fe10b420f8818882b20041e1c5390a7a0f0c3fa8414901714dc29e880b18de10c4782480b8a6e14f423f880b191a3e7421c8b8690a3162c2f148199f3a2e2a407c005178d20064008fff101e325c2128c7a901f10f42158c6e9017202c21b842b1919202e64b841f193d20064008b99085a325a400c44308562e1a3fac5570a7214f47b484171e4e1fd463d844316fd1fd621e843f17311fc62fd853d073e34da3a0c5131c210b9e38482e716351b3e01b8fe48a931bf4284809f02fd0cd602f90868413161c1044213912a04e426c40198b0619b489a4013802600643f840ab8e824aba00cc7f500261fe400c81fd0016219c109885106fe0e0c19a8819015602746ac421384261bfc42f421387420a7405d87f906a607fc0fe92db0ee21d4c4008819070a1b3c97e846702a206ec109885d0a021c0c2a44801853a1fe41c083351f0e) (ReplayFast.packedGroup 6 0x2d0c11b8bdc9d170fe41f98eb69d130834115853b969214ea59ac39d066a2cd25cccb99070d0cd619a91fc9b0b3b3c7d28d8892ab0aac190494b92d6252c1b8895486c70d8c4a5494986ae0dbc4ae434b86ae0dbc4a44161869e05845a2834a94df27141888a6e935b26fc18789b2887326ec18789ac883f10e420f84311b0913b626684c9031613b4295420f841e030a728c9e30a0a24f2727c5091279390e1c58f430a5939066b88e7d1d2a36d472a87c71d2138f674283ef1cf938ce6fc8e35046a39826f5c39b03a9360e7198cfc99e70fe41f98e7899e3338471e8cf2999f122408784c8952b2a54667827919ad2a5613a827f19e109de6c18a9504ee09f46f54e3fa396430271ec2711a4938de2f481371c3538c62e7840a9c5f396c6f7827f1ccd38b673583fd19f5378e81091c5038536065b88c3105022f5a6adcea323f935366c08d4d04f6378a6a6cd4d04ea356a712cd671cce0a0c72d4e219dc638f47d74ceb9c7e3a021f8cb5319ea38fc1f88cea89a7134c2644e1d980630c413a8bd69c37166c3304e119b620b7c73b4e079cde381c67d4e0d80864afa703c3fb1cd53816601827117ad37866fc82711c8525ae1b4837506ee25aa401d0a5100609f413b8de09bcb44746f247db8fb637c46b482811ce9380e35392ac9bd3194c0a04de59806429c5b84ddd9aca0a0472b4ddb8af24b1217bc2f70645375658c865f064535760758d5c9ba7052c0a68cbe91cb077c4724dc787fa0fdc75346cf987e0c02039c03700e61b3a6e2c1cd1e2a0a6a6a7c09123791ede00790c50c911b3e3db86ce835b06b41fe8fff1a9d370e19b82b10ace455a65accb514ad370612a91811f3136fe3e18386950f0c345434dbd8cbe2c626dbc4cf08151a2e8b691210d1536966a982549b230e6497987090cce36426ccc09104d9364e949852a9b2323547aa4d8d873202246c64cc18b0233026c6d227119d35ce3868f569adf04dc1924d61833231926aec0e50912192a2bfc57b0afe47d47164d598b061a8c42e4c4986a21a1462446438b061fd43214d57964a3fba458cda51162353a6a9c59f0ed1351646a85e29a7b160489b8c3b0d661a9c42e4d3b9fde203269bc28f04a934d69a18d2d8dde1b8c3384d2b81c601fc0874d298d0a1a244414cefa2aa14da673c59d26253376810926899ab1a141a84cc387fa0ffc75c433d867a2292345c0991e521a2c85c807e8d1700dc8e38f290d1649f220ec41d1b211eae3d5886a998323542f0487b814e21ea64fc5cf193d32d608e898c8d171edc29e422d8d1608b2367c037238e1b3a656c58922a1329e40080b2994705840ea810d06a130960078c24993f0cfc13441c18382074c0794c9d84ce09a400385571dfd326e384873c9933009c1f54c9780b608a2646cc83100205a2645c1e503453226374833b060931163548c4498ff44cc0df8c7e990703bc07381d498ff481c2af876898f730fc2054c738dd20cec1804c719c2a380c1658d9e98df01a44784c6b8e021cf2632c2171e6d26d618789b498c314ec1174c5d83b623ba17ac2f50815084e79e82129187230c5164c5ba0ce196c2b94c578ace09b2626d0130dc646c2624c6890ae5311e020919c987330e47cc4c458d6a102a620caaf061e29fa1f4c88907d130fe32e86590ae517362e6840a987b010c85f4c398aae455a335c6650cd6102a61bd00116110a5e9a58296985f171c2b94c25802e050219ec33d03a9308e35386b30815306e2c38f98982b34541fe8eb0982303ec0e992b6981b192c4358096980f052468e4c01a06e3bfa5fccf1108412fde044876b04cd2fc6122812a97db08345a481d5026e1da25f4c7010d812f9609b81d497c300dc9744bdf838e06fc0d24bdb832a06240ea422581920e7c054815d0fb21bc4112805b0bd22d825eccf8908fd2f4e2c085c717a52f5675a82df1b8d2f4e2f0839f051e167c2d78bc990ee14da5e3c7010ce12f165df922122fd2efe02180ae9777010c8ce4bb79e0e24625dac1eb01f12ec616b8e1a975b160499a85ae974720040574ba18b8e3d525abc109004121565ab8854973b23ec08e88e2973307940ae81a2972b1d8435f4b8b85a60b5c70042a9855209940104b899c023bbc74d4b879dc23a4a5bfcdf91ae209f47374b778382074c07c4b698d0613da5b0c10d02812d5e16f8e2296a7390474343df9bfa391413a8e98806315f401883de969b42f4733413d8ca604f214fc4fd053d2d1e6b88df904e6390a5a2c69d05652d06237897e947f28fc2378a5696032c045a08d8d04e639425a0c2750502358259dc67f02d12cd616084c696570b6416d8dba9603354c712827b1bd1058e0b18161004129b62c0912294d312d456c47298e5242c252cca5914a34aac746841d1d0103d643580f49487462c1a548a383ca1bc23d1c7a311463682130c26102c6412414c49898b0247fa4b0c3371e7d254e38190429253133c27584ed123b102c0138e48923715fc8f8405b80b6015c0ea49018122075246dc1dd0626332a46cc0bd0bda3b323e2c5810f8a4ab202ec05d029a05246cf405d99aa052c65d4027804e0172367c0270d9d2236013888c9113009c4444897804e225a42cc02710b1235e0138dda91ab009c9b848d3804e40e2468c02726f1233e0139366919b009c58048a5804e388244ac0271485))) (q (q (ReplayFast.packedGroup 6 0x2a0e7058d9a949b043475349ad9dba17924d4c4890259222e38387030c891ce6340870c8bbf1d5423f4507934227a44f6893d13c61bec0ec850688730c544d444198b1223542ef40f1a39603c2137c315176903c64d684190072337c6f3812d00f210e42db8f71117243440288f1300f603a407886f108fe1d5413787391d82357a39cc0551a5a43fc2328ee70a7910e620c8de7117226b403d80f1007201e47728439073214f40c2818321360edc3708709149910e620c8de7117226b403d80e901e200e403c80510de204b47728327064219548e48ce5199a331479f81850ab243dc2614419a242222c20c90eb1dc61ce42db807b08724bcc70f488b8b6e0e7420c8ee30e7226b4445847f159618243f9845109de14a2445c07b0b6e3b8c20c84390caa48a438390011e26160c91f85b318f61a8444544398b6e19b420cc4191dc61ce42db807b1bba4bcc21c8a829bbb106477187390b6e01ec4d6832107321c24782847d2002377430484ef24b614e26eecac722da469c6ee8f3d0b7d3c1623f8acb0c121fcc27784510a7110662db86550e7210647b88b8b21aa292220cc07b0b6e474c7718739135a119c1838f130cde106423e8acb0c121fcc27784510e79106620c8609159a2af47878a98976b0c5c51447398b6e3b947828f130e7218ec27e888b8b0648fc44585b700f619b497986691e2645b45da86090fe613bc7978528976b379c7728bb518f615a47918baf0d191ce6789916d1e0a379c84286090e72377645b8ddc8b7305542dc4bb5a1d62ed239cc739175e0ad2782cde71dca16dc2c08f13257616cc43b8ec10ac23c142668ce7039e234461d4f77a4e618646f5c111021a37ac1584b8b971637bc6d782df1cd13da615d8d9a9ea736bc73482cb1ca51fce7a98d6b0fe639fa7a9cf53087a10fc6bb4f539d3211046ba4e3b84f638ea78ccf110c11387e5da84391b2d2ed64d58b4c975f357c19b87da8c133c6430449ada2423dc44d68b870b0247fc20b49ada24226b421a8f491ea526b64d68baf1ee601ea5d7c9ad1ea62ebc5da80c51ed12ebe7bb89ad935a45b41fc8eca935b01ec4d68581257647fc9a449ad80f648c45d78f8113864dcc20b89ad2382387a7c0cbaf07f23972778cdef1b5e0b1c7294bafa24201ec8e58ef11ea62ebc7c09349257610d27c0d1ff0b0210d25d7cbaf08693b0631d8ec09de301ec77883992462463c0f591650a9611a22e6c5c90b993dde2a5916e9ed345b47b44f7381962ed27b4cf11175e357a7b3c49f26813bc619083270caa01ec77291cb1bce463c9188ce526e63c4c3368f53224242145654ce5873a3392764c2031b35361e6c3842d1d912e2e5c58d9b05aa36ea705c2dd1c010b1616282db1c1526b65538317135933966728ef106093d8e3178e52938704cc90489c29ea744847a94f5998d60c827a9cf53082d3d5e29b8c230ff13d4e8b6807b23fe469c8e585811e12201c796d24f1abd3bc601c8ef11e5938467088df09e9b0dec1b78a3299e71c2432a8cf29e8736d416f8e949e77173c2e5866a8a0f04742834f39873a195446a48b790aa22da798cf1324993cbe7458c169e4f1b5481a42a7889e450c15346c38e021b0a78ec1bf08c931ee1ce8c7a9e333c648348d769e33109c2178d6a9e2f49246af49b5936a29ba78aca251f6a1b2255dcabb13dd3c4e2af85570b652a0e72e8a8307de397a541c05515062d326d1c40b2686368a6eecf4d1d8a2e247658f250f061eec87a8ddd1bd93c3e0f0873a9d4b137426b81391d493c36375862510e1299e4568d5e887310e418b831114cd3c1626484cd095a145c9264ef183ca1b925a0cb41131926ae79c89aa9ddf379461188029dc7160476d85b29dc31d747aa4edf90d20a6a76ec5890d56351276dc555266933ce18d9204855307f415448a788d6229a001ced700051076233841c86970da41a54c7f851a31fa447c503111d1f4637f921a8e73159c39c46219dae1f42130c62119e5033606682608e831c0c3a042e786360b9a76cc47320193b5e90680129d9f0cdc2ac855724ce09b229dc20d0a75180637d8600919f0e6446747fd87021ff23aec5c10eb926e64dc83131335372616c82db1b913b2e6f98e81050235aa762cd9b1b720a046a34ec38992133428c84ac9d073a0c6f982df1b6514b6341852c9d773aec5168315137d3aee18983171341365621e8e908d9f0c04914813685fb1b3c0fd82fc883f107476c8d9508523b3a20ec41f083910d621a8d77200a35c221ac4351cfa11047494435887610d47404eb995660de44b246238c46478c79f4eb7a3fa2c6275ac3f71d6d3ac694a8ab89187230c757c30f0626286a756c30f14f93aae5e4888721fd3a9e08881d49d1730c42208b709c7f3a2c75c83ef1d75293603c80551c7d0f0e21683c28e9f1bf4526417da02205f21c8c6fd0e9e0e42751cd0907fa3a0a6c2c9a113da0de449e4d558d06189233cc6791441207640e9358991f17a426d44ed89da35542664b91991e2e4220ecd851f4a107274fcea31eb53a5e07880e903a9316e62d840a90ab046442a4e3d9d5e0aba2adc55b1bdd33ce19d82b0882f33cc71e40938126105a5eeca5915a92d0e05380a90041228e1c788a3070d1eae90387aa966f1fd488648178dd61b1211cc817071d08de5a48237047208d459b42379692) (ReplayFast.packedGroup 6 0x185c30c8635022d3a9e5129013053212040df902c9d1b1d549a184809ad728945bd86c8820f3cdc9408105020e320a40eca2b15160d7c4b24621944a47043109251052919e633c900b1d2119e68018d6b086235c2001c0030b47071c0df81a0889338c4096813702120c121a2c2ef05e20d140e581d486b719e41ad84491039017e02f82290b46015c2324679889219e41ad48a19dd63cf426245fd8bfa102a067c0cf1141390e46a92cd081538e6438848089c71b8c27143c58dc20f1270bd26509010e962f783a48de71bcc26d42c5858a385a718c007221d17f629d85fc9bd7166c4684db79f9613ac6db8dea9c571f0c243434583aa0d146c4401b930a2594471801b12f9387e09b83049c1f253c51a8505148d382e00887169bd7186c7e14aa395462b2a6eec4750c05374e2f78e129a63027c06e416182c23266158923911ad05861a78161038e48e464c475d8eba4932162c2c51c551bce37486ef0de6316a659c5c5267d2e8e6f582b291fb28dc47e8a56967706345d14a89845614ec340820d169208ac1148c970a76003c0088b3a95033e44698844319651a0e4c1809d123d13fe34184fe86132ac42228309150125264a48a8912c5363e7f78e4c9b0b1d843604901811a2402697d2070679346672e8d67087e3992069c3e307d6003c0698d631e0d340e7308e5d07f633e2678c9bf06da27b2326cf070c9a034c1f5481990322a7a54aca9519e133d62208d2e99cb36e46d5827b1a8d2ae612a813294df447c7189156811f023c0ea4a5b888a0c4c55c4a3d8d020e124dac1a922261b1a4d7c5591dfd26ae0918181004e00824cac6370c7e15ca283c81b13bd10e62838eb51a2d08de11b843880b301641f14169802205a2315cc3f19f1008e65780231a0504ce77181330b6e0ee43158f930b0a3ffc3ed8d5f1b02265486a86510b6526560fe87070ab61854867838f0d4628f2315c1330b6e18ac86a86510b66161c2f085b7026618ac86a86550ca643fc4ca87071b0a07b4800819f19ca00fc68f462b8256160c2db8663132a26bc4d5862b1d9526ae09983b90b6e1c1c6c29001033e1aec82e8e42932b3c4c09983b90b6e1c1c3fc8a5b14de43540bd865510ee1b044ca8587136a3be467a85dd135529be2c185b30b3e04ac4dacf130b6e26bc3ed8e4d011209ac9a18d18932b29bc18b89b4887310e44ca4d85816246b48674d1f9ba63e8a68ecd1d014602844714d1d92de02744864d198266296c2db80b1219e066c6e94ce9884a3a3264dc09d1ad116968e085a4993329341594c3f87fa397252dce2f1cb6399c7b582831acd28f6386888694371674232474f83fa1d3a4d9c59d193126be6968583247d21663ed8baf07091d3e42c82268dab1c342b9468d987e0c0a2d2cf5b07ca45e42d283028c6305ec39e4169801e05a402d462b87fa0fbc2d9859d19fd178676583fd0b6b341c6688281195d156e2e585cf0a511536318854d0c550f263bb87bf16390e460f092a48623176c7334237862a0c5c1888a14844f19a433185370fea22ba099c5b7046e268411b8227026634b40bd830d0bc2326c4d94237844e04cc11b8d2d02f60c5c1888a2d1936286a11bc3150265089e11b89a1046e089c0994237846e04ce09985010ab626841c8817b1a5a43fc0958def13ae277c329840b21ae1c244f68a3d13d20ddc0f083c88ab701b467c43c98bb238e436a874e82670f24099906f23de160c2da910d0b36167458c89eb088a135c10184b519b1141e1fe83ef1a310f264d7813307230e442c1906f0b66167c2ad43919342160c91f85b30722303c29443918b3a198c33486270ce60e444eb89df0c7642dc28383c90d190e4631389d7137e27a431d836903c227b42ec8390935f04cc4d78237a0de0c5452d82370b0619a4331923f0b66102c2cf841919d1296e52b85d914b618ec5244b1d8bb2180a4d7c1331342089e2c1830d13be26cc58e8f5b044e16ca2f0c313137d04ce2f0813313d62c2422282031bde3e4c7a08f6c826704cc2f0d0ff1a5a36142f089af025605ec9788d8f1c1e37740368d1f1a36382c68e4ddd9bba383e0bd92f111de27b40348e0e9b1f05ec97889af1b1e26840368a571ffa296a707cd1f1a361a4468e4ddd840637ba682c58523fd26be69690ff1b0a17846ee817b1b0a26bc4d092f100da341c6828d091c171a4452d49af9a5a05ec70587090ce21cf43298315061a26ba705c17b25e204ac1c38b8b171a2ebc5c482d51bcf0afc6f64ddd9b0a34b487f85e11b1e4bcc4d083171459178678985810bc216cc2cd8c229b1f4bcc0bd92f11e2604ac6c2838f171606646af91751b1703249034bd597aa383a6c4ca4d056936167898f551b0a3ffc36390bb1b0f3a041fe8d069b0b04ac7898f550d8e35224e7c9cf232104ce09989ea9a931f6c40185c7249923f623c88fc8a0f3614283464d90e21172211c64d1d7228aa20fcefb0846362c769843b1b11107620e841f1b1e361a551d2a3130509de6a48276947b080c4df484d95322b441b68a348e331c64514894d06e628f219cc2ef067207523d1c84d0f451c6638c8aa306f2258a38cc36b0e3131ee355869f18f50fb62fd83ec9b1f10fc6c7428581460a120c5c19703160752078d12101e2483c02a807b01da105a672c0b3184a329a66fc193030e07525dac5551fed)) (q (ReplayFast.packedGroup 6 0xc8c269886524661ca430d8cdc8a432c947ff81ad0492093c0f68f910a423fbc064865d19f91b9e37193431b1d186e58a8e4c89a703bc0738b251eaa06b4124824f0646134c2908fef01224d0c375903f23d914865928f551c99134e8ab8e4c835b06b412784d30a42431c0d5837f164a34f41348d5e8a43134c29085811a7a1a9c91085388a43134c0d680f708ce46d412783070a42106423f81d703ca0e14340861b0a7217ac22987ad175e2ad445b859514ad186e20c81e5070a357c19b8f868a43466c0f6870301e6031c29083850d021afc28e8fc51f3d148629081a289a706b48da824f0df2134c0f590c703562c946978d5e89a706b48da919b11460e3c0df80c70196068c20c90210a3e3f1467e41ad849e06b40f590c706322c9469e861b1efa0dfc8ab86e709a6219491991650f55134e10b8fff08fe2c2460884d28dcf0dfc59291571a7a07ac7ff8f911a560fc230dd0c71a7a2c9410a87cd03d63ffc30d86e710ca48cc7a38f6122ca481c3d5c46910191b9e0738a530152029c6e38b088c3707ac7c88d2b1ffe33f20d6c2490c3606b437385ab0b5a199c33787ab1ffe039c23f87551892067c45986c30d4e390a459c4cd116633ba624c47f255214dc608c45319f91b9e37387ab9ffe4afa373c3231a7a1f3430d80e70f5602a405381370dcd1eae12480ef01ce0c8c1c283391d6d06b61248387071e02a405381ad063a1f3459281371146322406487aa835b0e3c0f28fff049e092430d83230b5616b4333866f035a304437a41ad871e029c0f28fff1c1213341c3815d08fe1d547d181ad04c2247467e41ad989206b442b4fa3a44e368a30dcfff03da3e446958cfc89a713342648517188a186c26987b69f3f3e447cbd02119f93e4e1c592a9016602246244f9183da032c23e80fa94a72c2493c8b1892a328dc52b8a2d12a2367c5294f8f946e11d452b43479ee22e8c0ae8685068e0d3a76ac75f21462fa23d4c0890f5102d605a85f88b43327c40f840a816b168405a4c439886476275ac2ed174519761918eb51ce219741f24eb5864639c404891790609024617780909ce347f409f809181220752736c4c71611386e37588412025371e2668bdb0bd23ad26abc5b71e261ffc2c092bb1e6221dc4684cdb9496293c2eb8a34848309047b546c18dc61bac3604cd9915e1a84294488991120faa66bc21522192bee66c8dc719b5186e35a8c450c36386a33bcafb1395127e24f8676979b39c47398e6b179a39b24d7c2af056200244d743479fde2fdc2b38ba28397072c1a38a6e8aff15fc76a496b8506335a361c58108fe3d24910846486871fe43b086c2812302441a18c571b11137e43e84de8ddb03546b546e7833e337c45186e70dda1afa4a5c96b129534e68838cfc9a1b46e48844cdb99b234341f78cda962b1d546ab44f196020fbc58a409389e2024a687ca2d06de254220ccf8f01ed0d8e37486df08310d2e1a5836290a743644294cdb9a1e336a343d0d91f6a09b434384f69a1f343c1648d3894f711bc53d4f8fa4b203ca7c3c8b708893d9e4f489cb0bae27b2218c4311d013d3640f8d5e9e333c646af4dd7887a109c6eb4213a10e084a797cda1100538167028c129c2b162470a4ea9843a1d52684ccbf1e5e34224a5cf4d12952d167548b44967702c401f8b3a9dbf43b47704e4f882a3312722c3692595385620a86469bcb19b47fc4d93837e1f7a29dc53b046133c667889a09aab393c4f6452b8a56364c6aa47298e52203a0fac1c903e9378e381928a9bc33b5c76f4dcb86fa416a145c6fd0515372625f920a9b0304e47b34d599bca360263fc1c718fd0a462e5829096af07fc5ab4c2f83fa30ba695c59d1bc5323600e8d2a8f6f03bc64640d181a21eda112c0a7044930360388c0c97db076c7d644d189a2441a5e2c6af1ab1256e2c58bc4915307ec5f641f5837607d243cc08b115110462c4841086bb0b4477a8e9c834f21e40d3434b86ea0d2c1ae895a951b0da41ae83771519369e0928123004136862e39235208d358e6fe82711c8930966f08e6e811f023c6128d6282230acc15881111f710d8e1a5836314411f8638185130fc1367e37f83ba99674d6c45642918522481a047ccb3011e358a5eac32702652ec6434829885a32f546e582d117623682168c2d1059e369a5eacbd51b92385416e8d9e9f033f6440d4e779cee3e026e5c2d3059a0b546e54f838dc24a326dbc4b31b6d39de7c18dbb059e39da7c1c2d105ae36c27c0ce5b1cd20b746d74f71949a0aba783c1d30dee3c1a7a0c39d05e223520f9d0ab03e517de783845f0bee0faa797c2df19a131466288e8e80bf3be4364805e9e47033c4388f069e1f47440d14f0584a603c238bc2a30ac21c5a77dd001163114f60c781830a7929060048a4086770bc419d840a9dcf033c2314ea987360aba73cc8950341389e06780d708bd091e12380f09ba31c0c8004cfd99fa0ff46e84cfd99fa0fdc73c4d338492219a310c547037a1eb21f3ca250c41035696f80d101aa0f9a1a4c349069e1a1415946218c4247042aa8e269a1b34cc1648d0c889311241914d7b9af610b475449ab831a26aa772c0e721693b4e2ce859b24793b0e34f86ab10b938f693b84cc98fb4d6c8a3429398fa235c1498e3c9d73071427f4eb5999e3b0a265cf3f099536de30d8db6822f) (ReplayFast.packedGroup 6 0x7407880ab0b5a16ac089825308fe025c22880e3224617143fb8eaa81c7044c00e847f012e03c4125875501da09445334097803a03b430485e5012e044c00e80e901561c047aa86c326ea235204bc7f70252044c00e847f0dee02fc9b180e9022e03b40e4809701e2305c0e780ab181a125c071849f0a4e2a8c5c840e38156007407680f100de4bbc07193408253044c00e847f0dee02fc9b181c9022e03b407880ab04a62cb49268c0d092e116c87f411781e2007407680ab0b5a16ac12981fd022e305c8a48129185e171c80786f71d5504a6649825b1705045e0fe80f10496044c00e847f015616b42d5806f00e2094c09c8117025221d4696412981da48ac304411781e201c4037824b015616ac2d6801d022611fc09c81fd01da04a49ba8537022e182209ccb5f235204a2081c01d01e2094c12880ab0b5a040a094c1fd017e1d3c04a85d11fa631f45bd802110ee1a1415684a2822f403c617410381da040c5d98b4c810f2a9c1878a7b1509007666e80f1015601bc12880710196045c04c80eb0252198c0438017003a323464780d7a6c6105a043c0ab0252045c07580f10b5a431c2d5811300de01c409c864b01ae389c5a180870b7a495c04484131e0e3c8c26886eb10ea436c7d084fd0c322dd41ad8f93179904e62b581131eaa4ad44084129815603c412990ff01e2094c05590c70b56045c09481d700e201bc0758139004215ac2d68d2d02f64d24403936326ea19c4380821b09a213d47a8421b8ff215bc2b581fd09b607141a8821b033e45f4440421b87121fe20ebc1ff0c9604e669685bc825303c412880cb00de045c07580170132323405580710b5a0074094934926ca4d8a094c6ef10e63c3208bc0cb01e202ac129918f24622ddc07c81e50252045c69680f1015604a400e825126924d8c09c84a126c904e62d685ab100e220c7e985c51abd045e00e85ad0cc619a408b88070fea17344414117803a045c4384129819603e40eb80ab01e2094c12592310796431c08982510252192c09c821b145e2d3210dc0f104a6044c05590c70b5a032c07c81d70252192c2098b770b56086c078825304a2044c05585ab218e032c07c81d70252192c209813903ca0cbc27e852f083e2b2a197c0f10c96032c07c81e5218e3dbc1c7894b05a2491473a421b9792221c696413988263d52094c8850ff21fec2ea8b2d02521ae442f832f118104a63fc8353053a17bc94f40aba2422c9408980f1049601bc128825304663d540948139050e1d54064934326f611a49368e851d2637e471a8e611cfa3a5410d803505aa1d1c055413982522c947aa91210f9a044c078824b00de09440388253117211a406585211abe07dc7268e1d01d6470c0ea8b190272285c06b8a50942f3d6c2f49141216616f2290c0cb115a14842fb8421169a3dcc7ad9140917334ec5c34129964a3d54890811301e2092c12880ed08fe1d540948a670c1104a6078824b022603b45928f5504a2094c0948b4d22823d6c56a412981e2092c089847f0eaa03b45928f552242085412882530a62097485d8d771bfe09cc723826904d60df400b87591172294a089c11302522c947aa8c4884cb0c3c1898a16825303c4129811308fa16ac2d68c8903fa1c1c89080e901da0ee40f6825100e22ecc6ac87db169a385c09490d1053e147482e8ccf0716099432541298fb635640a58ec5091204a2644c70701e2044c23e80ed04a2385c4018f331abd044e9b98b251eaa16dc5928251189232248908fed02261b8c804880719bb469c20b4c8983da4d747bf92071abd3126624847d234e16dc12991210772202c72f83ef1cb9312623e80ed0b6e44841288f18902f1b8c40b4bf78b022f2489b4b5f8b3a4a3a337c66f0b6d235e21e878682171444249810b0a8e1ba48fd473988160bc446b42cb8ae61ce48ab40ff859603fa58ac055211d22ce1f084dc914702c48fb848682ef076c04f8176913b46d407980c911492166063889c85eb1d542fd82f48c3716b41a141ad8396186c0d647ab96be162c1a1461b8b5a199c3378d44835b06b410487ab01ee2194919803f0c36358407b47ab835a072c2d682090f561f6c3fc83d5007e03bc08380a70302320c2f489b319f91eae0e581ad0e521eac0f2819d219e10623d5c1ad039616b41ea90c70c920e3c1c286810a72392467e47298332041a373c6e126d9072e5d681cb233646d439481eb03aa03140d581ad04121b9a394c1ad039608243d581e522ea031439447ab864606b40e58209236a09243d58f6f0dcd1eae9a186ef10b20c12394ce4b0dcf2c9432ec26b1abd11266bd843f084a35f21a3c51d0d8d072e0d6803f03961fe4124834710ca48cc32e8c650e521794053819b1b4e0f1483e84488cbb0d1c9198865035a08240e5803f0c37319439480a723462d5c269cbf71c990d1e0e587f9035a00fc07380ef020e07d40ea80a7026e17a41918f891631072e6b081ad89a616b4333866f1a8a134c3378667063a06b4124824f0fb61fe42d685ab1b0a431c7ff861b257e039c077847f0eaa19741a38e4d17ee489c0e5465d929638b230dcfff0b5607b47c885470c3606240e18cfc8c373e447ff90b11f2d134e5d6824f035a134c3ed452181961d543d444d3835a09241278b2509a607ac83e83b7249a1b9a269cb25035a092412785211eaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5406c807f14da04068b68c0f028e2cf206ccc1701322854745401593e62ea41a98b49073a287404c81c1028a0404605812114da303c8b682bd05ca2cf400a80d911e9048650e80991ab1040660b839b07320adc89f8c29186604042bd8f250f061eec5e1812121f24b0a5e1c2df05ae2f5c5368c0e828b287404c8d59175229b40a28c0e94db093c8764a1d96e2306c03f4a15982e10fc2148c2d183e1af453649f3925607260e48d58838300740e04015873a0e7c1cc89f3142a005450e4bb1857e43d2425c587049e07e43368ff910964c442d0460f808242fa152c60f05492e460a48cfa8b633b6c2d8496b995625ac670410d855e494c64c810d22c92e0e0788cbe8f9f186467645798af21e7c3e785dd25852dde291851b24fd2db629f86ad0a5d2d7e3a187bb05be3e2a225c1c91ab908960f2822483a7074c22541078392041a36ac1fd0da9075e0f081d696b30e6c6514b3b83922cea484c7031211217e377885e968b0c7407848b386fe3e3232dc65b116508be117856103f615545d8822881a71674069464d90e21932113c583044d2cae1198f808b9317247a549ab807e26aa1e1c501078521ee0f2887a95a73bbc6af422583f60892553c1fd17a50a4e8a5829280b3167402c474f8b061d3a551c58918f52a36340852307021df2542c63b25e12a0e0f6851111fd242633f890894f724041354a5784d209b46e2890094a73ffc6af49c5835a0c821b9c373138a269c1b5894094a303246f048db882a3d2443788068e5f07841b5872f11b528ce07689b8945f179420a8b4f16b202c243fcf4f10fd289e29c8132944308cc0784a1b806e476a50bc2bb1cb1276e8f48b6d08ca1ba49a749d387c216fa4e5c58124ba16bc6f58c3a937349f45e1804f00a22f6a4ccc2df0f0d24c601f80ae8d2b488c50d85ae86b710f4674427983361b1a100cd1507ee3aca0e4d11b03922f5c88f8c13180609e41ee8c308393072461980991ffe274c605869503363ffc60b803504020e6c1cc8845182644f43a187bb0c5e1a3c1ad469581323ffc4e98c17039224c460d8bd7006a30cc6058c2d059244f43c38743084a1eec60f862f200e1a54609493184663e6c422c23301e221120e4d113223e0e7477581c91c0923067578ab48393447c0e48399033208e244ecdfd1aea0a0474c4121806604847ca83ce910b162476146f78dee1b8c3778cc08953084c25443658192049a0d0d1571b3206821abca8d06ca28cc1ab8a2686cb0d941b88a2088970234225488193da140c4e54873811a0a449bb853888bf1174148845e8d3b430c4eb45a7835a0c9a1dac7050769073e37981cf18b50ed60f583b4868b1a741a241638ff2058c2d3486b8c76148c263485f8dc20bc45a2423d80da078437f823d03ad0fce1f983ff19fd206612484d0902f19b42db423b8afa00a416a823b0409204635c8cac8fff1624956922b0cd632b2125c24b01e11fee1278f6c86f309340d643738ff60de41b989988ff724c41b689328f9b38445958a828f8f016c9834781a02e210a3a3c44506262ac236ac86924dd1b0e30c87d88d0b1fe438085ab0b5a361230fc633110502b637080ac8b431ab435087f50da9036e0f180da8a4f13d45a782b48a431a048ee44f59e1e06a2268c58510cd12868ab84a0897b187c6eb8dcf0856373225bc53315a501861918061064d128e12d86be8943353c0d141579496055c511449f8f020f3a24bce671c76359a248c26d04ce157c2e5839f0a6d116e37786f709c63b7440b444ba1320a44205441f9a22342c3498d1288272a7c05189668797203c93e43898a8213321a2c34517450a8e2ac85551c160a8a01dc01d0076094403b43518d8e4264978432f9cca36bc6b38e5d1ca61f1c73442ad8e7a37a2137d17319f9096e33d867d1105086e240854483eb100c38e87971db1075e18b83aa83a3384c3bc87230f36112c06f41cb81e204ca0d3c5c522b504e63fc811303d60e6409c8491034e03cc03780f08273031c0658139184e072c234910b16fd072e07b813981962f62093c0f101f5041e0cd81068207039c0fa8c8281eb04e407a84b7097a426c4f589df1a0a16fa07ac0f11f3604e408981eb07321ffc78985b70e120edc0e580f50922049c06480cb240e125c1f183f081eb03c408981eb0246040c0cc80f4839703c44c48cfc820703c408981eb0732040c091832510d61c240798729076d04e67cd81eb073204e41d7807d01e23bdc0cc889d1abe364469e413983d60edc38489da822f4ddc2054113807200fc0d5804503d60e648da8113022e1c241db86670b42357a08bc139022e00fc0f5803901e606ac98892068273044c01f80451abd045e0898399007200fc0d58045000e431c0e58117229e197208bc1eb073241f41bf8116822700e401f81130732466c0f591b522ca03dc03e85e5248611fa094c399218e19140e54113807e049401c80451efa07ac1cc85e502261c2477b8117913a357a089c04502260ebc0ce8feb1611044e7be8d488207048c09281eb073221ac07981f5014e2f92074cd5f175e074415740ab855e0ac400b8c56812f48a417f86190ae501c613789b8803b03c403880ab0b5a3c0400e4015a53a005200ec01d012d038e1898a56803b03c412582531eb600740898ad4812f007408180f10156431c0898818803b) (ReplayFast.packedGroup 6 0x386c76883b723e6470c126c05b119909060f580c9218e03c40798709076e3dac70d8ed125e604a400288cd052a46e45d08dc306fe090417588b70499090665f8db91b52273a094c9a9007200fc07940b78806249c05b8645019207ac00e80f3048204a41928f6b055e0a540488bc310aa2912157c1eb019203cc0948f6b0bca0bb442a824d99b60524683424183d603240798c4d0a6211144c38b8b06fa30e205bc0b70c4e17b412e40b7a0fa0dfc12e80c9048203c4126824710c602dc3aa829523722e8478c42419efa475483e837f04ba03240f580f323720abc12085db147a06b476f8e9a947b41cc35c915702924b02493cb0d124e097466b85ec924f2c442ec85e51b7117b600e81ad0b6d100e5588a2b0bda259403e916306ea36c41c783850d022ab43808aaf03da2a642ed9333154a2aa432993730816385c4a982b90d7a2aac2018dd88bdb2abc5158aad0e0e1f0c54c8ab308ea0ddc9998aa50bda3e149488aaa8fdf1b1c51e86be878308841e042c998e2388c16487ee8667054c199402999f237bc73480290afa249c1028e630e863cf43dd8f6297af3d14199815313012f4e480909894671fcc8b08608802b005451949c5802a271252bc01514ad212e00a884a821b00540864873802a21ca5e4c01523f126a600a89a88b4f00542d34885802a22124dcc0151371272e00a89ca8a7b005429e4901802a24021bcc01506f1168600a85a082070054081475d802a1d723e3c0150f8d06b600a81ac8e5300543944bc5802a2fda165c01505951ce600a8738911300544444091802a02421a2c01506890ce600a83389787005473842f5802a0bd25d4c0151aad2dc600a8cee96bf005466c4b49802a369259ec0151b8d2cde00a8f708677005419d408f802a023a548c0151cf126ae00a89aa8bfb00542fe4a7b802a36da0b0c01502c129de00a8d7294db005459b4a65802a2f6a52cc0151a5d089e00a8226949b00546c449b3802a26ca0b4c01502d11d3e00a874e8ab700542ad4a27802a29320c5c015031521ee00a887a86c700541b14a1d802a3cea50ac01519bd173600a85cc942700547ab49f3802a368a4d6c015135924a600a8c229247005474b491d802a3112485c01517891ede00a87b68c87005432148f5802a329a46ac0151aa5234e00a8c8291a3005469e43e9802a0fa2466c01518c119ae00a866a9167005464b48a5802a24a244bc0151791016e00a805a912b005448e42c1802a0b020e1c0150385009e00a8026911b005444b4861802a235242ec01511a5211600a88d090870054466480d802a2292400c01511291ffe00a88608feb005442e47e7802a20023d3c0150fe91e7600a879c8ed300543b446f9802a1be2087c015021d1b9600a86e48a73005429c4537802a14da3b1c0150ec514a600a8528894b00542524489802a1222205c0150815075600a81d48edb427c24992d08ed7005409981fd0c8a156c33488830fea298c69b8fee8847108c1cc4717802a0a3c446415793ea055c47d46d983be1f9a369c1111f9d0f069858de083a34ccc1e040bd83c617b405e81d110850e5673a8d69088239aa1c1c5570b0e16046c787da8633005451342eb802a35cc3518de485c300541248ee0855f00541c1837f016e1c147b580b1216203c463282af05c2266c175831b1dc24c1c00c91b91eca442496042af802a0e0c10b90b1016e0dfc3828717236e0abc430855919e64892175c0b70b6d0b8600a88b70d4635ca05bc76b03d60c7c18c83070f4e1ffc00a8135072a1c141db837f06a63df422289791522076408e815305420b8417586d90da6490c199807d0eda36b40dc80b71ee11ffe18f8ae48f4f0c7c18c8a768ed70c7c48a84451efa25e4058809d023a351c03e924315c91cae6b5847e8e37007469b42e185420d7c0a982e084cb099453247138b5a0a7a386c47b08de242a22fc11d14690fee380863b002a194c338801d03590f0618e8e9e873f00543864073802a01ca1cec0150ffd0cf600a881f05360cf21cdc0150b064d1435b922b1876170c294913687330e641fb83ef1a410e6675e83fd1a450cae85488ad08bd0b9600e80f685733e9c228851308fd0ade3d390128553005453d410182021e52000c2df0e561c6c3a2800100ce00c2148c09d127d072635e931a8383248c49085d712190516336926c818b09147b540439836006600a80c701ca032407380c5028a362c13388ad1e26070412a8873035a072419b801920fa0c8c154804314b22a8422283691c0d072600a81451b16032407280c51e26070412a8873035a159c2ab88ad04ce039c0e3876b0c8e1d6457c86bb11661f6419191fd23ae2f720e0c1451b163c4c0e68c7f0492070458d8b248383032407281451b16031463f8267018e039c70682a8828b039496080e7101a3ffc1fd8cea822f005414881168243099c537828f230904061e080810e25036600e80fa802b00546078a6d03922ea45eb8015181e0364619913f18160b1c336844481b32f5c0e48ba905be15f442280310e862d7c3dd8c29056e43d46054015802a44840a68b3c80ff448412a401580fe00541cd839f1826300c823911f18620a0c5b8407f81b201fc12b80151c09036612b80151c0a00545fd8b4907360e746098c0b14da0cac60782e50572284a03fca6d02022ea200ac9f31752)) (q (ReplayFast.packedGroup 6 0x20604085350a6610b4992858a84e700c41398c7905be2d742c2803104e643dc63c42df806209cc63c80310b0a0f540a48bce84e700c461a857b07ea3254138c3ef190e2bd41fe8b5c825f110c994405d8a6a14cc55f8ac109262af2018c5c100ba00c40978c350b0209c4139857b07ea2e4c21282df07fa246c597916d16cd0b7e299877f0f061e243d9808308b2142a139c5810a662df45dc8c77085a101c3c987b30a161a3c1ee8be321ba09cc6024271986a04bc01885c105be0ecc20685bb07ee2d2c8b68f33174209c45f145bb87de103216fc82f05be20ea206cc6905be2e021d9c5d70b0248842e0805d006204bc61a85350a66177c53d83b316fa31d4040848b0f421e4420685bb0bc50ece61a85c105be0eca2efcbb905be2d922ebc6b10bc90ece09783fd07662cba2e0c0311e9220ac63685c119020ecc1fe8b548b833d2401883ef18d901760188f49025e017461a458b8a6610b4993405d80ba16047aa92210b862c9429c814b16f111665b7868f21b9017602e85811eaa48842e18b250a72052c627405d80ba0b7e2bd83f480bb02042c085350a6617947aa92210d1e16ec2e18b25081a14e43c98c4b0f760b5c2a64031986a04bc22c81190b164b1c87b804900623d5459285c30a720172018c2df0b8200c41198ee28b831d0c3dd85e50d1e153222cc459263a2d9222cc58b00920f545cf8bb304e62e9a213c53316aa2d6c2169338880b14cc3ad843f0f610fd621484070f1a2cc21f3c3ef19090846305821084e330141388c5887931c1c2b2412f9e923e7460c83c9025e03b416ec3fd167d04be7ce882b10762e8441980830f261ecc38a87bb186a1794347848b104e0f9c41b8f33025e0ba441f82dd0a990f9e29984250a150f26451883c877711fc967853f07d10ece2ce801d090e262489b825326ea43521d0c42708090d9654f8a9b0a662a74550870702162a621abd2451472177452f42eb9bca1abc17543258d2218ba157c5170e550a5600e8e4b11a9098e69685c1110e48aa0aec15d06fa0692123c3571799090657890651609089629c931082ef05dc11289fd062627d211fc3c9102508960bb822513220c544fa4225941648745034177940e280404388f3044a27f423b8069141205dc11f8a0c82ef426c28081ef010e23cc3e1895313ea2514502811d1a62055438f873302ed08fe2eb808711e611dc11f87cb0c0508fe04388f308ee01a439180a101b9089604388f303be282c12083a30ef21dcc39187bd140e1c1c034823f01ba280404f89450f864a441128a0c847f021c479847714010896502888f141108860139020843f10042fc41f18a023742066c459130502de189899c810f021c06689d7016e021c06681e113b207c43bb87bf043e277458e8475138d087e0f089d90dfe1f0c4e3893707760dbc4ea88a70e8211f44e841f18516412c4ee87c3126d043610183b281ab010c07d40cd819a2c1c05b81e1062e02dc95287750e920334036823f04062922066c0b7010e033450481e1062e03c49528f910eee280c3df87d0819b0c5c06680d503c24a943bb87bf0fa2043455e40d595fe033406a8fc502c703c467e40d581920e848e081ed01e204cc190813f23fa3c7c31181d4819b11f40f68364810f02dc1578087003a033406a8cf902c608842c185af0e2e0f9c1fb8e5e82c733e41928f21187d0356336824924da4d0a066c01d01aa033472540d5860e1c6c10e8a630649033618387b90e35021e15780b7053a0354172829d016e0abc00e80cd01aa058c0f8821d035a087c8e080871cc233e41fa8e5e810f0e840438d0107ee3a1210fc71b1e12462468141f1835a032414a860f0649058e06a801d1ee9035611283a102c611f40f8821f01aa31040f0830f114e29e206ac30701a9087e1898a3483e307c400e8fc50c5507c600e81ac82c7058c0d682470bbd058e0b18b091a5a0074809934319f22e8410e821f03e22d3452a8c3e82c70e8475680d5843a34d43a340cd819a032406a91b9003a45d206ac21f02c6033406483a1003a45d443d80d51e2a36fc8e64163819a0794064812902c64d0c14a85f50341058e064821d043e1bc40b19175035a21ec52a80d50e3610e20b1c1e502b603b454840cd83ca03240ae8863043a087c13180cd0252227c7f980210ec6289c4398ee90fd2058c1e980d50dce1bc600e91a28dcf03b4458426390c6087c10e81e501921bc4094801d22ea386c43d8b4316b22d840878263043e08741108fff01aa1b9c2ac88b183e2220c45884448dcf15cc31286e70c9e1fd2439d2b12531218e064801d10ab45d40d68dc0844b0d4c112885510e508961d08eed10c60d4c066822510e70da41b88a4e844b079406482250fb245d4513864a90c70dbc1b4894e90ab03249a1829517421b0238dc313061e2862201c45f12dd0c9606493430e360a52157ca0b055e281c50080b703c2282438388a723d6280a157c0b704830da44fa410d8bb6377205bc0b71416100c86380f1016e100c86389910e1227d450481eb0482080c76883b71efa3bdc4fc810d141a27ec15085d920ed090620181eb04820264079840325e602dc6c8930910e6357a120c0b713ea251408e807d0806431c6a380b713ea251408e807d13223dac76440b7880607ac0648129016e09040f580c9218e03c40798709076e) (ReplayFast.packedGroup 6 0xae427b84f90dd2071484f8ad4846b04bc01380150a6608d425f82dd85722b6a11ac533160604be01380150a6604bc25f84b921360ae41b28235096e2b7478f82df061e29ca11ac5f909ee0a9c36f823515ad0ae60258b73085210fc648412f804e012c5b98015025e10a4220843f192a32440e7c6b7006904be0979321004e01f44029286825f14cc5644027825e073c013801511163fac03e412f804e04bc16d8535158620f42288027025e0b6c0e78015057243c42798529159d0ae641e844f004e04bc16d8ad5039e14cc26b84d90dd2071427d8b02839f009c09782db107a005429984b9039e0ae416e844f09ae136437481c509f62b6a16ec83d004e04bc16d80150972073c15c82dc85bf00f436d81b10b290ae629a853304ee113c56082a782161b84153427789ae3e0c26c41cf807a1b6c56a909b15ae12dc54d90d9046a1b7c8be81ce846b426c54d803d0db63fac0e7c9711292154a013c015107a009c22881cf0a7e1e9c25f82b8839f005425f8afd107a009c2278015249612fc75285bf0dc21ba46e487f9107a114400a85330b06073c2078b02804f005425f80270a6a2bba013c015097e492c013883d05be3c4475285bf09b2184c8778dc9039a08d413b4027804e024e23f883c804f20f404992cf0a8214fc01383e885bf14d457542dd8a6a2b0a16dc04b16e6110421f8ca4857322bc88682b916bd0b0e00e8b1481072fcc0408bea8097005460c804b0b1e0f4478190f70016020c33686690cc618d42e688830265020e60c8f03000e00542c780490096020c2d7859f14d6299a041c58f0b8a0f444928ec11109012e60c8b7305b6308400a83d71756005429a8615009612d40408ca1091a1e843c88409010632941618c0885b7005460c83d716e6185402482db05ba02045d542dd98be09f45f542db97e609f4631404d8b06171402691230cd21d9434f839e854f1b7c3b6427b889e01541dd42438a2a057c0f481a2846b011425f8541135104be2e2915b002901362e288852499012e56c8014806b16249158645249a00ce2e18528802b04bc5b98fff002900c601f91da802b00541fe8032802b0b7c00a812f006230d42998b7d18f231dc34880350f5e012a01ac12f16fa30d40188c79002a31dc34882df0a6600d4025d32d0a1d00d661a803118f2005463b803518da04bc5be82df0f6a1f4c025892b0e1606641d9404b986a1c3c41e803118f2005463b803518da1a4401985350a66012c634844f099a2bbc576890915e5012e29a804b077e153c314403385be00540978031186a00cc5be8c7918ee2d2c01a8a1b18d900d621593228067013416f8013002a00c461a8235194a2d6c0198bcb12562fcc01a82731922022c3858199030206343638c630dca1a4c16d8123149d00ce0188015194a20f401982731922022c15383e6846b013441e8031186a08d4019827b16ba00dc1f78c8715ea00ec98f8c9517ea08cc2128998846b013441e8031186a090c5e78b5d12562fd45f08f0507de2ffc6298c87046a0b5457a8787084a3252121cc35107a0c9413d87af006a1e241d083ef04862ccc4958b388487090c5f58af517cd090e495803b1779013661a82df002a20f40978031172e2e4c597843d26520b743d780350e1e1e245b383a1170a090c5b5804d05d10b7e1e783f505be20f21fac12f003a2cba1e7c3fd18310ece9978be284f715ec13d4325887a4ca216fc0ed167d0b7661a857b025e00c45cb8b9304f710f424f9328802b005460c421187fa0fbc5a8844f0b3a024c0e1401585ba20f400a883d025e00c45cb8b7d04222d940198273170a0ff41928b2e84e70e843c691e4842304bc13d8b67025e09cc0978c3505be2e3c0188b970aea3c145bc82d507661dfc3c187890f760e84316821117090ece097803500622e5c41e91e5170a0c961f782e995ea2e0216fc035025e00c45cb8c350f92122c2bc82d516f20ff47828b2e84f704bc8b6827387fa2cba097c273186a00c441683b3106e04bc4188691080a012441d412f85be209c09787b50fa609f413d832505d220cc4b08834876709cc61a8031105a0ecc41d828110620ff41f78839007620921d9c2df104e12bc1d942df85be20ec140804910610ece790828110610b7e01782de84e730d413983b3005e11043e48c2b076630d413984410a160f3c259857507ea0ff41f78b55190200ec2c544b38a6613a402e8ac9089e12cc1f78bbc879f00bc2ba8441079e1e0c3d9812f0efe1c3c14085c08a1730d413983b3005e15d422083cf0f061ecc097877f0e1e0a042e08c3504e60ecc28586930aea11041fa8c210db614cc0d881b70da213a402e8ac915b6150428f847d12e62b744878ecd139200f436d85330aa60d948618ade8a1700bc2ba8441079e0a043c187b3025e1dfc38785330a1617042748ac915c2147456d45c197e616ec1fe8b5a8b7700ec00e8243190a01345fe450b805e15d422083cf05020fd45f587830f76153416b9309189d0ece60c83b304e6142c024858b85022faa285cc1904e64b54024828117ce0fdc8908b3888b314cc2df8b20885b14d45638abd089e16fc56743b3986a09cc1d98c18881b14cc56a849315b50ece29a84090f261c5424583b3050201245f784af1f890ece217853508121e4c3d99329050201245f942df88821f22026c5350099))) (q (q (ReplayFast.packedGroup 6 0x3e7423f8a25099a039c05380a901da07940cc818102061fe44548137138a0d745a4881b046e00a2040c03d00ba105403a806f014e02a43e186b9135a069c31d863f0ff2116c83d8f1b010238dc081408183ca41d44d680810cbe44e2040c1a7135a105476d8661098a133c772407580de00f402e80e7013207947be87c302521ff40409117082a293404986b906c638542c487f900e9020603781e50ffa00f402e80e70252029c05480ed1efa1a3c04086c722aa061c50a8083026e2cdc4e280ad0aaa155c8ab9013115221547b58237103622dc01440ad9efa020401e805d014e02a4073806f0d8e28540f28129010604dc3fe8b3701323e64049c8b7010e28d45258a2b0512288a041c1f903fe22dc42b4081807a01740768f7d14c602040fe855d0ade191c45e8083046e0c840fb40838ff207fc0fd82eb0ad1020602e8a6300de07943fe803d01ce029c3e18b090e0202040c38ff502423932040c6330c7200f402e80e703ca01bc09487c3034a1a8c03ac47f10e214a2037c7c30a462c243e18f7d007a0174076819f0336148c05487f9014e039c532813703ca062403780750d4219b4531818902662d248e7852880eb27140568bc7161101be3fc80e701da2e8435286b7222e07cc76d8415022227143d1886f202622a45a4881b046e41144cb405d83ca1f0c00e8418807b00f4172404d8a460f4a025c19904f100f602580a9007a03940638f0320421bd2025c1e501b100f601e81e50196049c07d804d0ad615740fc8ed70bc622e201ec1e50f8600f402580cb024e03ec95a804d80ba061c0cf806f0196029c05481e50c961d8c08785f70262013202ec06f0196029c05481e50ff2112c0ad8763035e17dc28d804d9ea2208c2af912680971f0c234403d81f2032c234402f8d721acc35e8381082a00f401783dd0b1a445c024902f1c82488400487fe807b1f0c496402f919637e46628f42804f23f447b8a3925ba28a200ac027002a2cfa013c02f00aa009c01b801d00e900be0178c1c802b0ff400a8c18807716742d7403380661ae401d87f910dd00ce5968c3b006500ee442869f0a5100ce4378583226e00cc2b940358b06488476d83630a5244da017c015005e0fbc41d402f805e00747949197004d00be00a83ef07ee2d2a00ac0150b1e3c6c013c02707de012a013c02f107a009c049854100962dcc00a821104f600ec288851309d200d42168441190d00ee025802f107a009c0498541042209ec5b9801501fa11041cd8c86804f00bc013883d009600ec1f783fd177a2bd4599403b96e6012c01d8441012620f4026847d00790136013804b079a14d455e805d098900f65b9804b00761104049802f107a14cc2408451089e013413b803d159e2b2438386531b022172026cb73009600ec220809321360d9401384b715ae090c11a8970807b426c1b2803d0a6606dc3689087054e29cc487830f0ad900ee0178093107a012c00a82710b8a49340268dd1002500be5b9802f0572038420387890efe1e3c38880270096246c1f783fd01022e7c5de803b1665020604080830b76109a070c02f0572009c0258b730a6632445e0816f0a1a1ecc3c1891b07de0ff45f58c810076109a017c093025e144c288850101c22dcc0258429005e005431386db0dae09cc568860115990386049812f0a2614440138243107a14040258b73002a189c01e86d70a6a06c40db86d11782059c64a844112de2af4568816d08fa1a6c0e087e507fa03820b3c093025e144c2888035002904be5b9804b05b603f6049883d009600f436d85350a6606c40db86d1158211f456e890f07fa3eea049c53301fa2c0c29980fd00962dcc56d843f02ce024c0974167907a14cc29a80fd15ee113c589804b002a0f9c2588458812703f404980150a662b6c62a82b8825f14cc29a80fd05be2bda07ec535025e2b0c56a81cf01fa1404049883d002a189c36b86d105ba0ba4229832502ce3c7c5478a750742145c57383670d361f743b38333054228da1d0c12f15950c9625884eb099e2db420542e9825e03f400a82e909622b2a174c2dd0a6a04bc5618ad523d211940e687ad15c90b76097853515862b5407e883d09d2113c2df8ae4825f20f423f8b730096110407e883d002a0b74207844f268a04ba16ecb7300960b6e2208429002a0e6c64a41cf81fa024c41e80150a6a262c4bf8829130612c44c7863d0b7e4d044e9844f1d7103f629a82db15860b6c571809312ea005416e8acb081a13dc5e8836301fa073a16ec2db107a024c4ba8015081e113c0d381cf21762b2c56a889b002a103431f8131038a137a16dc0150572069c16d423596e600f436d816d0aa5073e0138b73179e05bc65240938126009c01e8533036206dc36881cf035245dc1a9823505b62b6c0af8bc9034624440f3836507521de439186d8846b009c0e781a9002a14cc2c486b90bce380c2e2901905b9073e00a82350d6e17542808627007a1b6c36b85330da2073c59186970fc61efc2ff8b1e839f005411a8519039d08d604982df0a322b2c41e804b046a2dca16fc83d00962dcc2998adb046b10a42208c95089e04be1f78c86804f20f4097847f05be04bc01382e9057200545b9804b0852110464a86b70a4a14bc11a8afd033a1fe42c48ba509fe0f844ed42e9825e2b2c16fc235025e009c00a84bf0972) (ReplayFast.packedGroup 6 0xa43e1848312320f746128199168d000e00180270002009437786e322aa17d42718041005628c43dc821d0942393c17f402b804a009c2fd80291efa1f0c6968a1f235e00f2012c02b0049010634090fa8057000c0138001147608747eb83c507020a5a012c02700523df43e1802b0702009450f92f7090a00f648c8e60804b00ac1c08003000200a4009802f12520a5c329809b1e2a4c3c1c082970006000411980290f861a3c0b58245154e160414c81c7037e00940d1895b00e900963e18029125a121c0cc83d5004900be38084a28057000c3638edb00061b1c000861b226d000e02e80811e1200bc291851b00521f0c347816b123200f401580411db610541ee858d000501067378e93050635c2015c041169e445c623802b0d820a6201ece6f1bf22dfc13f9111169e3a4c038803c8103146c8b08a2510b500be01487c3005e46bc48e81970d521ad428d87c308fe28943aa8d6b0dda1354040402f8d7a067c0ce83810a46146c01380290f863f6c48c885b005e3c842108a37009b3a546da82d71cc100be01487c312321af40cf8b86804f00a43e18093070201340178fdb1232009a037c1bf23ce0a6a02ec0291f65009e013808500de2e1a026c0290126009c1c0808500de1f0c0178b871e2e2462017c09300ba3df41918029070201bc02687c3005e22dc79f82f105de39b448e818b08aa120a017c05d0889009e049838100de017402686b30d4e009c37787391f0d009e01487c3090e024c04289290bd600a47be86bd0baa0d4c3e192c7005e19e40134093810a01340d4806f00521f0c7d9892d16fd0216056838101263cfc063805d009a00a43e18085072e2c22042c085177d024e063808500522efc037804d116e02b40cf8093000208cc01487c311fa121c6fc8e911cfa235c74940c7815a01bc02e804d1efa285419182ef1f0d02b6049921900ba1f0c584409380de017402680ad01261acc3e68444815b00a4037804d0f861a3c0b5851b0a462d3c20a84ab114624b401e4093805201bc026800104661f0c04983c51fc6218489887cd10a2228c47e87310105024e02e80291efa01343e1868f02d61a9c0c98093081601d45df82f70fcd024e9638029009a1f0c347816b00e9020e74a8db51cfa26646fc4075914628bc49680739caa3a546da873f1cf901be127800080bb000402e8029002616b42d58667244214da02ec0010052004c12985ad0b56199c5b885231f660f4495f404d809a0004014801300ba1a142d685ab0cce06745b8405d809a012c02e82090fb50176495804d033a45540c783810096357c5928a56809b000402686a7175a16b49108538809b01340008bad0e020c7402e806190c23d52028c051211d01761e286530a4606440c2914d1085013698e8f490f8600a44968487039a2cec1ee8001046600940ce8b7e804b00a420e8ea1005e39f43c38df880033b8c0008f9b1efa012c0e58025031e06748aa8d5f06420c9c635870117a60bcc03040258002012c7cd87da8003072c02682e100023df4190812b009a0bcc19386670e02017401480ad17a6134403940019efa0c84095804d00ea0bb42cf83270e020b8c078805d070200a4009868f02d6065c0c9802505c222746af8b891d8a2e547da854d054a16143ea8ded1aca33dc2248000809b3df4193812b00ba01340cb819301061c048aa86bf00c2357a026cf7d064e0c8402e83810cce01341828f3f1e3e21ac38080f1025601bc05686eb0cf61aa489d84f51366024a056c6bf0816067c7a6406f9efa020c02e404d9efa0c9c380832100de04ac7be8321027e04ec0e681bd064e1c04078805d070202b40e69107009902b62918849098e4554160404d809a357c049ca5519f901368c28007011245dc0268cfc80e7357c0398a15118e0fc2041c6a7257614e41934081870224041468d4103161afa03ac8b705da2e2a030c6e9193e074c14d405d80ba01847be89c3046e1c04037cf391ea9018602e901b0f9a1f0c52480610a0203c47be8bd5078a0174380886110a21332030c06f00ba406c7be80610a46399473983271ac62a3499e406180ba406c3e1806080e31054255406f80ba406c3e687c30352148c524405d9efa1b0402e806f0b460a6c14c87db00923db41038a33000e155c038826d1c4a0a8c3ec406fa4321f0c7b580618f9a292202ec05d1ed639347f78ed5262101767108ebf0fb500f66fc8db518a23a52014c03d00ba039c05380ed03ca3df403a808114c618ec0148199030212243fc8b431356016c0308ab8805301d404086370c7600a4037803d00ba039c05380a903ca3df44558a4d01060c8c193809303aa28540ac87f91fea2d0c1118e1e812701d4040863b00de242c9c04083807a017403a80810c7e18ec076813314c603b496b4081805201d4037803d00ba039c05380a901da07947be86c722aa012c1c08187142a020c0408c391f323dac809855511524602041d15501ce03b40d689c50b4e0bbc09b8c6b0e023b5c33f8b348103017401e80e7005201bc3638a15030e0e0402591551fae029c05480ed03ca3df404085610ace15642b7915716e217a409b9013143e2cac59b8b490592267a040c05d007a03b4099805d014e00a4054803d01ce0794025807501da48ec7ff8b3c805301d4037803d00ba3df43e1868f1742445c76d84150102)) (q (ReplayFast.packedGroup 6 0x1aec35186b900962a1479e861923324d0488c8639056600241ec820b0d5e00444448337007a13c2025c04b22321864159800904160dfc19b86bb0d72014432388a10646287c78d8d4c80a3012c88c861905660024105837f066e1aec35786b90c7e014461b803c80a30c241918d4c8097160c02e86b900a2012c01e86bb0c32191c5d7927480bb164435786a30fe9014602886bb0d5e3bea028c65f24da0112025c61900960ad4004929a809700f402483371abd00f600080b08063160c1cf85b2805f114c1f24003850e0a7443440019efa000400180f1026619b419340298ca614da013cd9b1b7209fc6d840038002000c35b86b9004e444c01840278002000c2c486b90d6e00a400980270352200c2e3802f0c323bac6178599154500be00185c700021ae434f86ab0052004c3ec8da104da00bc205886d1c6100be2e385890dde184c1e08c2e804f000400186b900521f0c013802f007e476c025880f169e2cec0e68141135a13543778465090600f2025c0010006162434f86ab135a19543fa403d92323092017c0270002000c2c486b90d6e00a43e18bdf2442069c4518bb71849009e00080030b121aac0148013267a171c3ec86190595000e00087c3005e18ec58c804b0002000c0138045005e18ec31f8f7d007a38bc50f90871eb616a42d7403d805e000431d863f1efa0c8c09f8ce70b5d009e0258001005e18ec31b8027046600a47be87c30dc23fd42908dd500a2197c50f82b1169a07dc5dd803c80a31f0c000802f0c762c62026ce571bfe0b1c6dc404b800200bc31d802700063df43e18a63009226d43f9804500960004013802f14c618fc02487f318ce18ec7be880b0c55012e191865f15a9005600a81b8808b1abc351840a807b2d347328e671bde39740cc843d1de21e1a017c02f004e000c000803d14c6164463389b50d5e1a8c3d3840b0c8e199468f403d805e009c0018001007a012c04480450351012e00b800f000e00046af8e4d07be064c04586af0d461f9c820840b19d60ab41ad8ace807b000c000803d1c9a011635786a3004900f601e8003000200a4009826d0abe089c839403d804e000c0008f7d0fb241e41c085210ffa2ebc044870120e609ac0378a5d143e38ba017c027000600047be91131c6200bc01e9073008209b4135806f0ff901066af81991c9900f6000802900261c0431c86650cd6148424886a31c9900be00091130052000c8a68013211e09542cf82270939009e00180010d5a1a842918024800700a43e180270906000c013800100521f0c2c18919170e444c633824f005736d468081471cc1000e00085830dd61b8c001863b0fe9000e000802b004e00a43e190f309061f0c0018aca805700042c1802900263df435d802b14c606540cd8e4d000200a400992270b960684361886880571aec2cc85830dde1f6c710824f048a172c712861f012e287a013c0010052004c2c18875244500962948a6c8007000c74984311d31000e0018e7d086e39fa001c4331b290006015892b004a00ac0cd819d000600bc01e80410ace000413488028003159c0158109004a06140c88003004e000483c82ab0552491c5a44041833606742918cc50fb641e4718874c807b3cbc3ed402f805e009401581850322066c0ce85230006009c000803d00821f647958b4910020734406880280833c7c77a403d805e009401585230006159c33d86570c4a00f483c8e3104d500f678f9088805f0094015819b033a146c0018fcb16ee159c2ac87d904d24164401402b804a148c01387c300561af473b8a48805700ac0128029004e1f0c7d9892d009900ae012802b033e1f0c51b852300523ecc7e28434805700040138e770d0a1112012c02b004a009c0148003171600bc01e90470f8601047ce88fd090e2d1a020c02b004a009c01480031efa2e2c017803d00823cfc77e8397148e3bb40ab4041804a00a4015802717161f0c347816b11fa121c039402f8056009401380010052004c0178b8b088900ae0128027000200a40098f7d0d1e05ac01580410d8e00bc0248381135e01142668308808b39747348daf0e7e394a020c0490006009401e802b004e3df43e19117135e230c19740318b1a3e640d4402b804a000c0158049006200f683c8381214606a2018c02500561634013802900263df488b902f22ee00240188397007a0ad42b38bf10d1900f658d8747065d00c679f8f2b06020bf432c85c5006100ae0128003004e000401480131efa1b1c7eb802f00920e0464e8c1b005500c683d84ac805745dc24b874709960c02012c92b0056009402580290f86120c48c8b8680570094363802b0072063c0c18029002600c452080ce806301440ea402b804a1b1c1c0804b0052004c0008027005e000c7be802b0062012464e87f31016125a018c0071e061fcc4058b4c8057009436383811fae000c01380010056011401e402b831e060c0209059006200ac5a440418aaa15648c08cc50d9e1da201ec003004a1b1c7eb8381009645541338ad280572d5c367402580561a9c35980250052004c3e18581073e23449108929178a194c32785c5090e1932018c18f030614f47638b488057138c0128029005600c42c0859d06862eb2018c46308ba00c4750402b805238aa012c02900061f0c012907907020f74851848512322dfa012c003208e) (ReplayFast.packedGroup 6 0x8cc0788667000a001c06780b5075a1c242a38f330256360c1fe92c0816b08cc07888cf016a35443aa826e819f0024003800500be004411980f1001e0244095866d0cce0eb438480cf01e602a40898fff1dbe038419e89f3235204846c6909902820dfc14384ed010d038611980f11eca4b02067c48700bd03263ae80c7a57624a205ad24f119d017e008823301e2003c048812b0cda0eb407d854b1eba08cc078812b075a05cc47e8ba307fe22ea008c011001e08cc07887091fc202441d680c700be032405a86eb051e23341268a3f000a470c0d591af168d02d61198709001e02441d680c70f8e02d429c40c984661c240078091075a032400885471e6603841198ef906ae033a070c54700023f04354895302d22332067ce8710320fbc740405f818e3be402f8f14818f031c0008a88816b071c0e286eb17a60a62048c2330395004611980f1026608cc7f0800f0e120eb4048837d0192033c0e380110169033e119800f075a1f1a064c26124a60932048c00f075a08cc7f087090526024405ac66d116d0246119800f075a1c2404881830f8d02461498fe103f60e345448091116e192498340918cca0114319863910d100463248f6f119a4264117400f801e0c2c38483b703d606fc7f8823302563b7c1198011260e44ac3ed40119c9a34343ed400f8e120edc0f581bb1fe2003c1a48fb920a62e6c9268e20801f08cc078812b016a1c240078319269a1a24340875f249a1f6a007c233001e0c2c0958709076e06ec37585cb069a00449138edf01d1004638483b7037a06ec375834d1e7a4d0411983ed1aa208cc0b1400f816a0c2c0958709076e07ac0dd8ff1001e004489580c90dd60d34159855901221f6a064c0f10e120c649a69376816b04ac38483b703d606ec7f880f1260e003c008912b06924ac418c87c50fb5017e02f837f016a2894063c22b11660d0474440b58ba2353c19f824c815b233470d8228812f357c50a8e4c805f25e44ba8977012e00bc05688e112ee258c37f831703c2211c11e88d9128608343aa896c815b025c4b186ff03ae1ddc3df87d1266625b2017c97912ea25dc49a80ad005e0c1c04b896303c24dcc99984670e7625b2017c707104225c4329856526e64ccc80085ab0b5a00bc09e840b0a6e12c429640ad926a25dc4bc897511c202b405a896f25f225c205ac0ad00d211ec04b896303c21bfc3838821060e0e4430390cd0eea25b40da80bb0e5a250c0a785fb12de25c408c87df0c762be432981bd0712102c32d85850ec102b6034847b012e258c383882112f602b4183831d072200b4303894d12ae1dc405d896d0ece250c2fd896f12e2194c085840b12e60d84694895c815b25ec04b89630e0e02b44a180b512ae0c3c1c886070ee625b44b887bd0bf6194c2b2840b0c4e19cc38c8698816b17c44b840ad80d2025c3928962812f07bc04b897b0fbe25ba04bc5d9015a025c3f187bf0a96119c30140ad86ee253204bc5d90df6426c280909512e614444b740939d021e2c73d40918b6248fc29c408d835a0952018c08b010a0074608847e805f021401785f308fd00be00e86eb0dc600c493688bd0b0602142cc86ef09fa221c2b98617011a024401792f516e9024603e81e50251023606580c9094900be2cc801d0dd61b8c018926d117a160c2b986170c32221c27e81452362022c0178ef30ed62da48c68a43048d00be2b98617110e13f437191b1233646d464586f3005e0e3c211408b810a00749358d51011a051445e8d5108fe17cc045408d803a354493586e30dde06b4338408583da1b8c00e8547011a49ac6a880850c2a06b2046c6e303da151c23e8599003a33f49008cfd04de070c0c4885881171664371926b0e263f12042c8ff0c2a34b2040c99b0bb6268a03ac6090b9210d201bc03700ed01ce3748653111101c665c8cab04fe32c2027c04f08c901be1c787da80bb37d474382811ad901460a58c0680972e2c72e87871bdd010e7498df904fe2e1c5c68e6e802f160c01e8051008618643408fcd14a20ad400b905500e5010e021804b0e0207b40de8ed30b5d012e028803d00ba01bc025807280df01740288043007a03ac3ed405d80ba32f453180f680bb00f4028806f0d8a212c02e806f008606ec0de8923009700f483e861903fe19b453b910d073e0c8c02589950b96102a037c043037606f44698051007a1f6c01e907d0e02093c193405d80a200f40394051808606ec01e861903fe1aac34f8ba1069e21bc39c4043807a186403880430d561a7c5d0805d02c23d042f1404380de1864038803d20fa000403988ad00ea073404680431b1620349bb8baf0c12287482c83230c8e0bc402881170d5a05c44ba407581223dda039ce4d1f323882038ca5101923ad2037d0e3009200f43ed405d83fe21c4065834480a31c0c942404b85e20bec12a403d807a1aec35186b900962a14357873d0c720174028806f1952357a037c6bb0d461ae40258a85007a1abc39e86190c7207fc434806f022a3cfc25480b5095501be35186b9009600f402e86390d5e1cf402881ff0c3221c49538ceb07de2d4a02ec04b0c721abc351803d0e7a18640ff88710d761ae45428f21040e3bfc633831d000a16941098d3880a3186419b8b63002e1b5201ec04b0d761a8c35c8a850c321abc79e9199268200f48008afc807b)))) (q (q (q (ReplayFast.packedGroup 6 0x1541728055009e2e840f5801901b10156782831f035a015483e82150eb101560d6831f075e01da027c1eb003a013c7268d5f075e006407d8055035a0c7c03bc0311216190a02ac5b7009e007496081eb1abe006407d831b001e39343948055075e19b445b80310689015604081491b71013e00e8edf035a0c7c1ce881120f9010e02a804e806f023c02191211a0200dc74a866d0b1e0fdc0674043808636d495f814b01e2094c730403781164afc510808f011639f402180770c4e020c1fe8d01082e00741298037086a2ea433c408f808636d40a58e60811744840218db50292340203bc04922da4afa021c04300920382023c049257d010e0238e8f1bf2010c748808b1cc2034c06b8e950c1a15f4047862d1a021f5401c801d22421d1473e8571082e08cc03b40d781ae038673e83ef1d0a0ff41618d0081af010c74884bf0b064d1a069c2d505760b3474a8e551cde160c25f87ce81173c1495f804322523a42021d12f0116010a067c03b1d09010e89792bf1cc2034c89780471bf2010c15d8e551dd63c7c06b4043803a010c7a480d30b0644bc73e85011bf21cc4067878681a737e48978e7d0a02011c7478e950c1a034c73082d5011e1e1468086790e6200e400e91da81a73c1489792be811f15f416a90fd0475011e02392bf003a023a067c23310ce38ca047d2bf162a105a045cf05257d016602c808b0392287c35e87f9082a21bc4228653011e03062c6904f1dfe00140248d38811f1af40398001016216045d988028117160435885e31e72272a03fc94713fe367c50740738d4a1af435886b700e601641da85651a5a1cf4338864f003a00045d086bd0d621b4c461851d23d640941f1834b073101ce02c86bd076a01cc28e874680e73d54358886100b21af41da8dbd1d6101be03e91631b5d016635886a500b216043fa405980fe01640378073108a194c57e40598d6e34b403f90250d621a941cf85810d7a1fe442288970ca6171402c8e3e80ff1ac4352839f0b021af435b851d00fe001c3d58fff00920b447c78bb31afd01fe29185170a3a1ac435e86b71a5a159403f8487076a00744c58ab506de305203fc0d31c7d01ce018848680df14743e1806f016234746b3406f8d6e1a9435e87f9082a21bc28e90250e02211432987e10e7a07b404784610f3a007421c402981c244da005c7991a3d002628882a6800f00a403783b90052161487b80490012219c40d80068013030403787070b0a0f440148f01001643dc7ff85ab053e159c045807f001207b4800919b052a185431840098b0a3c040058029018201bc38383d10b560a7c2b3808b00fe0014240800902f619c4067873d00e63f4c364823080131614780800b00520304037870707a216ac14f8567011600240248fff0c7614a469483870fb5022e2c28f010016022c71c407f8052012403f40bf813e439a003c0290b0a43dc1e880c100de1c1c8688f010016001c6a88d051e26219c43b90d521ae185453488ff1c2e0dcc0dd81bd037e1a3423282370836214c100406f818200a42c28f010016001c243847f006201bc6828f1310ce02fc43b80e5083503a6380884881cb0f4402490f7216e141a037c0c1090e431c2d5847f019600c400485851e02002c00283d1009243dc7ff80e5144a3aa48da91750e9e01bc257934107d61bb405f82af081e3f4c43b80e90a5501be780800700920d4403740e588fe121c01880c10b561614780800501ca0fac05f88ad00123ffc87b804909ca0fdc58040e58182121c004858507a2012487b83d51ffe194c1fd80e5095e46d426d40e5890e431c0378b990351038697085b681830384014c0291ffe002402485850b5e16649818e8d1e02001c2af865c805319b401480090b0a0f4402490f71ffe03040d6831f090e434403740c18b0a34cc0048f01000e01247ff8d511e263a3432e406180da23a2014c5851e02002c00280610b3a392488380290b5d0186004858500923ffc030866d0b5e16642cd80450fb50186060858507a23c04003800900c216bc2f680e501d6157c20d84811b261a52075c5851e02001c2d7855f083600240248fff08fe1b2432e40e59212121a030c7010a720184424867d08350306004858507a2022c8d9848680c303043e087df1e3a1202004c0090067018437c400981ca1614780800b082a21bc1e8803300121794070817b21ae4dac3808001073e21dc61785c5056603049218de30fbe06ec11c40e58b0a3c04005841510de00142ce91070b5e194c29b85e480c32eb4380866700c10386024858521ee4b8a067c487090243543838a250caa14ea064c88113c502d67ac832681370b5450b40918002179202fc09b04a901768438f1f114a49fc19a87f11ab500ce0198637201d008e0f3815c802314240be87ea801f08cc00780110122199c06487090046074c095805d14a6017a02ec233025601740738d5e80bf08cc07892be80470044119800f0122199c1d6805f004602d4067803101920172067c709067a071437580f1112a33f205ac233001e024433380b512521d7205ac00f00220a6c11980f10632327c048805f046603c409583ad00ba03cc39480e080bb08cc078812b1abe4b045c68f6480473c0c11980f1001e0244095866d075a1c2406785471e6602d46828fff1f8a12bc02e83f7004502d600780110122) (ReplayFast.packedGroup 6 0x4a440a785011592047c08d810101a9024e56580a50f86024a052c0771532078456686ff014a0c1c1d587750e5a021c2f7807508062b3c18e8a71026a053c1ff8594812701dc54c81e1159a1bfc052830707561ddc3df80870bde024a052c07715322b2c06c80a506e21f0c56840d980ee2a640f08acd203a1ddc3df80870bde2b2c51a831301ca1f0c049cc43254101de03a8acb243a2b3a03acacb159e271c0788075153201dc4868f91010e2b3455e85ef08de202203bc07515322b3418b88470252181c0bb820d0eaa2af203ac1ef01f101b6036806911d5017e9b1805e8097024c1e34043803a0f2c78280430b3245b406c9121003a092c79480751e5a17ec2408076808745b406c9121003a3ca48ca804301e6357a021c10522da03646af824b0eaa007403d82331e520ee48b69121196609ac9bb80430c122c942ad908f0e0e1cf4132804a81e71204079803681b3041477182530bca1c0c06c80590a8503660828ee3003a004c1298111175a17942c08edb14264dd45d98f4904a203642408465037e23fc7998802822316042cc8263244501de03b803681b30364082801d0f8607a492689b911fe2c92082c01d125a04ac01b409386b6024a07dc0b11a8d00264ec89e9001203ec0828c6f0221041628f851d020904460788110820b041449f4111a136044449f90d115760c9c68d411181f62734478816b013e32dc94088c9198d04164f889cd134603ec47881050a922702082c5b703de04143ef89d8820b05ac4f8837b020a03ec478829103de23fc8d68f33139e35da082c0fb11e20a4482640fb93de276405b89c1134627a438390d10f822a0c800893f13e2279428085b8801300244e640f397f201da03cc59d19f900e601c80790a7a1922076c3b9164d010e456924f0085034610b87b68193167489b40c78b3644da057c5ab0159008e164811105aa044a004c0090002002401189d70a02433c2db40238a02031c84d8009018e034405785010192057c4d0912503ce03b401181a31ed603ec2ee85e5009903b689288ef0026049409180ed00422e347d840ed9342057c6e590911eda177405088c501e635da063c0c701a202bc4df86fd11de4d7c7b389e919e240ac96d40c7818e0022068c00913da031e86885b6815f02bc4f680af0cee27a47b385b7016e26fc0f0902b051502de00c92f2815f140400481e511fe16da004c0c7016e355405789410a060022057c0c7016e142428280af13cd031e05b89370a122772057c0b71aaa02bc2708008815f02dc6aa8509015d02de28080d1016e39444eb8105137e0dbc4df80c711de027c62e89e926be439c80f81b30ef21cdc076410581a202dc2808e5113ae031c477809f134219fc08284fb13d606ec33f863b01d21df4058901b118a3b449294105934219fc24c849b0b6e18ec074877d016246dc80d88c4818f268408e8375018e27a42ed80a303b219fc0b28bd10d0e436427d89b702a205d439a8751050a096415b899281db44b40ba40c78926277a05bc1f10a02426c06880c711d6027c23b89bb13b201a405b8780818f0344280850501da2be400984810b6e19fc07487df0efa031c0dd86510b0221fa076c9d511da11dc04f88ed13ca03b492189bc81db01a43c085b7060e0c3c9b589b081a324dc2db893d0a0223fc0de924312661f0446e933708ce18ec40a806900f624e41e486530f5a12541838ce7000e22343b08219127e04543c040099272002449d40af8012278202dcbb50b3616640224041950204ba010c0010bca00fc01080af125606640448e4c804304b402081990ff206040c6803f014e015446980ed035a024408281371dd6008402d866d06460344269412d808206643fc8181007e04b409888d3026e35bc09d813d801e0c8209dc0f5064104c6498812d8336010409680a7064e426c243412d814e433c2434041831a3c140988001006e00fc3fd8199031a066c096907526d21fe402089ab12323b9c19586f71c99010600080890bca0102098c091017104b6098803f220204b49b2936915f904c69b48b08825f32dc67a8d3e809f0d7c027412b803a121a05ec46b017904a618b823c81d318ec0744127855a102a090c3130e5d045e2c185a0822b02641e14113857e0b5c6ce41119b76396415e82c8821f006412e410b8142028c47340d59e4e4b2a05cc0d501ed018e03180b921990396017807d01c9040e243803681fb255466a40fb998a149a07cced1001d03ce61d841081d7001c01b40e588be36ba015c00722423c0c8978fc5000a039499b9373205a12bc25d81bf246e34b4883846300ee00aa072cfff225e4484003802b05ca24b2038c07112d60a0413e8d2481c30e1c000838481b3007405840d7862625a2069c485123200da067c5cb0b9e14e204dc8bf0136379c70040ad8caa16b429b408f849206b4336849d06462ed400b90ca811724b401b40839a9637dc6f98563077902060bd85ab044d01de3868ac508e2244a032c019077101567b58a6306f100669848018809f054c8454019803201542db401983d601540278ba100ee0064044831b0e12003c1db80f51082370c04081c5049a4614320866d01e222dc4d189a70bb2341c6ff8e571d3601946ed825f04090206078833d142a2164056407780aa03c40278ba103d61f6c8da81ab17a6207c1128a5880ab)) (q (ReplayFast.packedGroup 6 0xe4003801d1b0d01be05b85b700a62c2400e809b00de160c2c391b10dc61b7c12e853103d6001c029807708321ca42668729003a026c0038053033e4d4c276805f1dc901de00e809b00de160c29881eb000e014c20c8729099101be0f58053003a006496b8f99083100e60198ee30072431c4688530807300cc2f280731dc600d42c08039000e13342618bad082a3b6c3fb8f4907f6096c2538077068500e601980851dc6007491d8031010200e40198031006a4bcc02985e50e0231ac2b288c08073014c23f8ba1144a0244019808525e61754029846724be00e40378dd302ed02160298b0880cb04740174059972236c2029c00700a607b423e801d2336088467e405380a6016433781ed0a8e001c23e801d19fa0884909902080b3014c00e813280a711f400e8fff010a01640298e8d238233f202cc0a103da17945d6805911fd014e00e80a11b82021400e80a124760194062859f012e0014054823100a61c1c056873d0ebe0292029c0c5014200749718383164a3fbc2cf849d012e001411880a901423ffc032847d071e1c0c48480a701a231cc02985fc814f071417c8238812f167c0f680650166155c7f78097216223d411881c505f208e41c140978166155c7f7859f018a039c0f680a71152071404b40b38b3e0314042801d014248ec07381ed00ca4b8c38380b3014e22a490888fe8167167c0628217216223d4059812701121d84052cd2907163932050c01d0137016c0d6409990ca3d7c5a4408d803a023402d8254811711b44fb40759ea60b5c15f8dac80e3259c08e8a2c80c30c2c04c809b26121f34019808b01364c242bf80191e0a0c6c18f809900c202942648f3d152a01c406791570652035406b80d9014201d46d840d99a4e09fc67140d799a609fc68540d59992350c68880a181fe3c2c05040a58032018a050d0f5083e153204cc70901323fc403e40998616029404c8107014200cc3ed40a58616026c0458e3d014a04e484d8487013102960108f3681330264050c2090615026604c809b80b60c2a04cc30b0132152c007c31b063e003c4d0409981320c2c084803306360ec48448f37175d026674e854b058a0b9c496831f027a03d2045c30b000e152c00c808a811f2e2c79a809a80f7035c222407584fe32ea02dc66d0b0616bc2cc859b26062c9402d87f900f600cc5da8117011e1d5440b824f0132374483880b100e9026602d866d0b0616bc981859d176a023c58c865b042647f40de8f7b0645023e04c80a101a63c1400c88172466023a050c47f013319b4592805b0ff2160c2d78599176a045c3818dd10902150a02dc66d0b06016c2d7407b8cda160c2d780011769014e2db822300a6197c69c4067805a018c5568a49123e11ec18980690f021a0c000823f1615018e03d8afd00ce01f4050807b00c600b44c18a49023a02646d78315061a275c53e8f5b14c208340bb806908f61f5a04cc11d063e02644eb40a180f6247a033c1e7014a079c03d869d005a01ec0008b0b00ce11ec5248315163a080c3a5407b8142179462181ef218601ec0368d06814b1fb4768800f11d502861dc8033004a1f0c0168d1d0bb640ca04cc067170501768728024805b00b44c280411242027403e91d501f500b6525804100ba2abc0168009124201a40008b0f013242bc3bc87710e461d9c2478aff160e05dc58681e900022c3c02088b50e0e194c2f8902d252229fc2408b050bf60d842058d291525026602080d5124101760208921004a02840008c430bca35dc02e800914963dac302405d83ce430c5864041961a01740528aaf03c202640208b0f010e292c85787750ef21cb43cd8b0715fe4dcc99981d101b2119c5788a7f130a113409a83f71995036601280870e0e4dcc999929108ce090202ecb0d00822c3c04c80a5155e2c1c0f6800903c21bf41d58aff0ee21d4c043870726e64ccc5789001041e017453f40a580324bcc2db8019218e03b204cca4b06260c545578009218e2c32020c10f155e00044c28a4b00fa47541b58db1160e1c0c58690011fda2bfc3298085123900e603e91d51b5d00b65838099130a248403383170466078c3e18b0f0dfa0eac3bc87230ede0104578802d036602ec0bb80a508ce03747988038814b1f0c58781e9266215147848b050a0210043ca402d862e248404c89850f862c3c012806708ee00b204cc0251242027c05240399242036401c404183c6019c7bc846d004900e618b89850f862c3c04c8067004a00e458280db06da292a01cc02500ce08cc3bd82430a2a00e4969804081b7078c37e83ab0ef21dbc28186751f5210ec21784e7005903660498920814b0c5c49081e3014a1c843bb83a306d6292a06ac47700490296490806701b606d40908a4a8127027c012401f82a60c4c0ee836b026a0a8419883a70d961b3400f804e80ef17e480c838480eb09a4569406383b2239201dc585007500965678acd0126243423d807715321bfc0348025005e018c18390cd146a06d40904063804a01dc54c8a3506260392012c06315961f0c5688093121a01a43838acd08f601dc54c8075112628d4426831325b200b455e80bb02ee2b1c2fd83c901020092031cacb0f862b440f48093121a01a438380771532078c566847b0dfe2244183802d0756181c3c08063146a21340d981b50eea1de4396876f11fe) (ReplayFast.packedGroup 6 0x19c01a80310c76018c3198639000600b40bb80730096007455281db017611cc02780df17da1c740a981550f2e2a2c5558ed90a26087a027c63b00c6012c00e80930069012e01a80310c7618cc31c8003005a05dc039800103ba407c3bc87710e6e1d4c02580450e4e095c03e80951b6205e47ef803d02a24bf400c404b806a18ec01686ff0052024c0bf4035806218ec03186330c7200b40398001008225944be801b03c61bfc1d4903b0ef21e6c76c842f004900c631d86330c7200b4039802900c60004018804112ca25f40128313017900c61a9863b00c618cc31c802d00e6002c014836b154a019c00e86dd004a00c455540298c76018c000894f14560dbc014403183ea005a014c63b0002253c0318025145600b480f87790e46014423c80691a61008e31d806300021a0433f8029129e01445118a2b005a1bfc01187790e6e383c1ac815300b900a601487670ee21a04351863b00c6000404d804b005a00c480e40298cfe1a0435186730c76018c000807d009600c46d8803500522f5c15e89591cb60c745a2806d19f5012e03e804a806b04744af403186aa0dac4af4029809e42344c04023929e00a4511401783b600c2008c177089a2a92006c02d08f60142005c0090102005c0408035001600cc86a83c90ca24ae4021805f001a008c57d400d806600d41e4808121aa194495c805f008609542c0800d0b8a193c61786550e0e34b40bd8ea70a76015c23280a7002200da040c009006a00cc04083c9018102068b680c9009233f2005c0090102002c2c68c01001616342b385e28017026400582b30c3a158493980330012435489b400b812e026408480330015025e04b80331571026600480818066020432a803521a902060199137018e2c942cf8303037a49344e5906a80270284017809d0025005e02180168097458c40e8db08043010c02980211ffe067c02d819300660024266917b01320094025844f19f900260048080814f002447c40678012019a052c0092329018e00480628147002406940a18012042a04fc0090d1501b6004806c8137002446f40998012086a04bc0091481006e004801a812b00245ce408d80124672006c00d10ed01de004859680e70034438406f801224b202ac009125d014e00480b080a3002447d40458012245a020c00911c500e60048902803b0024483401980122412009c009122900460048480801b004c004c0390012079403b40098022007404d801100320c9c0288009003a48cc00880190642213c006804118ca0114029894b00b1014e008803300121c0402980b5100e16f433f84ef10f1014e43a86c080a3002400e923300220064190884f10ca00340208385071e1a0438080b5008a0bd491380fd10e2161495f4045801a31940088055007201145a0810d147d006600c8010808300e433b804480730044004805b26e617b2008c053008a002400e84690196468401c804500a6025c70c81cb003a01bc593898d06de028c0208b1707f6179485d8b2900a20042037c03908ea011201cc095007201cc0e5801d001203dc91d808d043a01bc06587a911b60534960406f80a601ba04bc01d001207ac12e8096812b00e40e5801d001202540f58098812f179405c409584ca01ce039804900e600ac00e81cb00e6161400480f71f3a48ec919805300762b5426e90870dd21bbc43e809903ca462461e85d28123455c2e58a6e80e701141fc807280a7002422b81ed003a014c05c408b8bb6009200ac3930029021e04a868716f5021628e87ee810324b4081407f8012121a03bc009003a0114814846880e700740048cc31a2d01c601c80b080df11a402240398012007407b85930071014e03985e4808b002401b4039803a002495f400d803a0032018c09f011500a60ee83590751008e8978033006a008a00ac1530029005e0198028801b03dc004c053001a005c0048ae4801b01dc380800d00de00e40188501012100c603b8001002e01c4004805315c60e443bc8737146e0da403b8039005e04742a88adb01d2009200bc07700de014c03f88c31d760cb401880ae80130024038805308ce0784524802d002e021a004c00d00e201dc0378039000e014c00e80850142002426684c90a2e254402289c50b4e1c0498480810c120e5445b8fa706760e12040c06f003a00344e280e701de22dc3e683391e7d011601c80531b5e0c4465a400980a601bc0388085014200e40038c65072a0214632807700de00e400383850d02365c0428c6500de014c92f800d00e201dc01c8007003a119c0d685a7016a3e6c07485eb12a23e9c2ca8e290406002200bc5db0bde3912006c081014e01dc00680010c7601f4038806f0072001c02980cd0142025c6d880170cca1aec1c28045097a02947d34081814e01bc0298077001a000492f863b00fa01c423388c3019a028404086551b62176c02285eb2595029e03b800d0c760092052d1a9045902861b48d0e80ff01bc0298a5a801b0034029807100722b9459384450bb60c4c733400d80a611fc038807700de119c1838323064e02140068ae516122c9c2228b191baa176c44c8369074a01fa006c5fb0019025e03e80cd1b5d024600087ee80e301bc029808500e22adc01c8a9f0bb636e4029806f156e2a7c2ed8085082600e46328d76810b000403b408180a6038a03bc0532176))) (q (q (ReplayFast.packedGroup 5 0xc007c0090889000e006800b0012000c978800f02f5004e006800b0012000422287010006018c3f7400d8016006c006851d0025003603f800c8027022c016400d801a00dc0048f8e801b002c000851d00a6009401184348013002c0048001001a00c48ea801b0bb60192006c009000200340248a6300261aec35c87f300c9004e005805b001a298c00180090002389498d82cf00ee326c03d400d8012004c006805b1bdd0036004800d0026000416c8e5b0066014c3ed400d80120464000803d0d7201340068281058e014c6b2400d8002014c00486bb0232004c000800d259200ba009c2bd059e0b4c6f8803d1bd90026000801500263dbc03e9241006212fc00580030982444c3f98b4d00122ba2009c0151b5e00640098d9b05760b346d6803d1b61004e00c8a631a8e000c0008012803300546d78b8b003e39dc03a802b001600646724015800200cc00a801b00b600a410b80711b3622dc013827510be36ac3d283370e0a0242014c03300523b1200ac00100b600d2004c307002a01dc1dc8008806b00c403e402b80020c1c038808f1ac200f47b48dac802b077c2db802b060e050c005801b0bb6202c00083b914c24c6c1bf8a11131e015454b9061002a1d5a015c445060e287c1dc8a86801b008c3f980331a31001601b806f006e4afc1f9803b00564afc01b83f31a0a093c2c2805b205a4cdc0de8fdd063a3c0c0029107268212bc79e88b7001900ae95f80230b0a011c01592e28047008c0218007006e10ec7ff83ff195d00a602480288063002400087030a3a002c84d87ee805300c40148d1f0b0e093c03c85b2806300a474183fd1a1100a68b68f051715008e005801a803f007c0218ea2803f01245c580330036007c7ff8d78803f0a04700401d975e333200dc0431a0e0ff474083ff01d5006619b80ab193a3b3c1038a6101c1005e383800301090046008800300161a12008c003001600441a380088023000c0058be902f60184984800100fa000401687cd129e0144515899d00d61bfc23d90228007008c294863b00c618cc31c80010e0201cc001802d0062140401a8019003a25945528473002e1c743cb801107b61884554401780c6007400b8024803318ec03180010062140401a809b0c7218cc039800b00461c04362803d06a6000c01681770dde00a437f83a90ee21d4c00d8041008a030c393820d04ae151c0dd81bd25fa0c1400c801f0071006e31d80310a0218e4319800b00461c043628353005a000c0bb80bb0036009423c80be803718e431980730016008c38080310a021b141a9863b005a018c000897d003640ec2218024806b18ec03340318c76) (ReplayFast.packedGroup 3 0x16c68f4009813e000a003c0210005001660d8003800600148b685870092416465f83fd1b65000e0008002800b000400280038bca000a002c119261245b468f40038fb600145a6800302963b12001c0071a96000c765801b077a1e0c3dd8005169a15dc6af800100122e245d88ded134a3ef41dc8083088e028a004c0071a96000c765801b077a1dfc3cf80051abe00749a88ded113a00248818dfb0c22021c6fb4009969a05342da40078006006c14080431bbd001678285e10007001c89080048003003400580090002004c001909b002e1112001c013001a002c0018681150a003a001c00300020e14008800e8007)) (q (ReplayFast.packedGroup 1 0x1c7268089014a001c00280031c9a023401f8027001205246684009800e006c13f8058800f00240028003000e023c00d800106ad002600480031ac2) (ReplayFast.packedGroup 0 0x42f28003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27305 : (runProg 6 (evenMask 217) (s27305,get4 s27305 0) p27305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h12 h22 h24 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u43 := (R u44 (R u36 (R u12 Z2251 12) 36) 44)
  have u42 := (R u44 (R u36 (R u12 Z2257 12) 36) 44)
  have u48 := (R u44 (R u36 (R u12 Z2260 12) 36) 44)
  have u60 := (R u44 (R u36 (R u12 Z2262 12) 36) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27305 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u43 43),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5474 u42 42) u102 102),Z864,Z864⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7214 u24 24) u88 88),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4528 u42 42),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1095 22),(R (R Z5636 u42 42) u60 60),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6571,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3154 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4824 u60 60) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R (R (R Z5841 u42 42) u43 43) u60 60),Z1390,Z1390⟩,⟨Z2348,(R (R Z6799 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨Z702,(R Z5173 u42 42),Z702,Z702⟩,⟨Z1536,Z6067,Z1536,Z1536⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6980,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R Z5521 u90 90),Z950,Z950⟩,⟨Z1927,(R (R Z6371 u24 24) u88 88),Z1927,Z1927⟩,⟨(R u113 Z2956 113),Z7255,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4616 u60 60) u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1236,(R (R Z5723 u60 60) u102 102),Z1236,Z1236⟩,⟨Z2125,Z6659,Z2125,Z2125⟩,⟨Z3209,Z7577,Z3209,Z3209⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4886 u42 42) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5864 u48 48) u60 60),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2390,Z6829,Z2390,Z2390⟩,Z3395⟩,⟨⟨Z718,(R (R Z5231 u48 48) u90 90),Z718,Z718⟩,⟨Z1606,Z6104,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z7042,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4314 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R Z5563 u90 90) u120 120),Z998,Z998⟩,⟨Z1943,Z6423,Z1943,Z1943⟩,⟨Z3012,(R (R Z7402 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4684 u43 43) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1293,(R Z5791 u102 102),Z1293,Z1293⟩,⟨Z2182,Z6735,Z2182,Z2182⟩,⟨Z3225,Z7717,Z3225,Z3225⟩⟩,⟨⟨(R Z562 u76 76),Z5072,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1483,(R (R Z5976 u24 24) u88 88),Z1483,Z1483⟩,⟨Z2495,Z6880,Z2495,Z2495⟩,Z3488⟩,⟨⟨(R u79 Z745 79),(R Z5265 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6139,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z7097,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3823⟩⟩,⟨⟨⟨Z139,(R (R Z4412 u90 90) u120 120),Z139,Z139⟩,⟨Z1063,(R (R Z5586 u60 60) u90 90),Z1063,Z1063⟩,⟨Z2027,Z6507,Z2027,Z2027⟩,⟨Z3068,(R (R Z7505 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z378 u24 24),(R Z4759 u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1309,(R Z5810 u102 102),Z1309,Z1309⟩,⟨Z2295,Z6762,Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z656 79),Z5137,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z6028,Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z6937,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3574⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5302 u43 43),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1808,Z6192,Z1808,Z1808⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7188 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4036 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z914 u90 90),(R (R Z5491 u42 42) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1894,Z6335,Z1894,Z1894⟩,⟨(R (R Z2885 u24 24) u52 52),Z7218,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4544 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z5654 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨(R u127 Z3165 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4857 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R (R Z5848 u42 42) u48 48) u60 60),Z1395,Z1395⟩,⟨Z2368,(R (R Z6805 u24 24) u88 88),Z2368,Z2368⟩,(R u127 Z3297 127)⟩,⟨⟨Z706,(R Z5177 u42 42),Z706,Z706⟩,⟨(R Z1549 u90 90),Z6075,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),Z6997,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4174 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R (R Z5533 u90 90) u102 102),Z964,Z964⟩,⟨Z1931,(R (R Z6378 u24 24) u88 88),Z1931,Z1931⟩,⟨(R (R Z2986 u42 42) u60 60),Z7270,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z284,(R Z4634 u48 48),Z284,Z284⟩,⟨Z1273,(R (R Z5732 u42 42) u43 43),Z1273,Z1273⟩,⟨Z2133,Z6713,Z2133,Z2133⟩,⟨Z3213,Z7589,Z3213,Z3213⟩⟩,⟨⟨(R Z507 u76 76),(R Z4895 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1447,(R (R Z5870 u48 48) u120 120),Z1447,Z1447⟩,⟨Z2397,Z6839,Z2397,Z2397⟩,Z3418⟩,⟨⟨Z722,Z5236,Z722,Z722⟩,⟨(R Z1630 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4358 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1005 116),(R (R (R Z5568 u42 42) u48 48) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1978,Z6452,Z1978,Z1978⟩,⟨(R Z3016 u90 90),Z7427,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4696 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1297,(R (R Z5797 u42 42) u102 102),Z1297,Z1297⟩,⟨(R Z2186 u108 108),Z6746,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3229,Z7741,Z3229,Z3229⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5103 u90 90),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1494,Z5990,Z1494,Z1494⟩,⟨Z2504,Z6902,Z2504,Z2504⟩,Z3510⟩,⟨⟨(R u79 Z749 79),(R Z5280 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z7117,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4420 u90 90),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1071 u86 86),(R Z5604 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2031 36),Z6535,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u116 Z3108 116),(R (R Z7511 u24 24) u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z386,(R Z4770 u90 90),Z386,Z386⟩,⟨Z1356,(R (R (R Z5814 u60 60) u102 102) u120 120),Z1356,Z1356⟩,⟨Z2326,Z6777,Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨Z669,(R Z5146 u60 60),Z669,Z669⟩,⟨(R u22 Z1511 22),Z6036,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2535 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591⟩,⟨⟨(R u79 Z788 79),(R (R Z5307 u48 48) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),Z6200,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7193,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,(R (R Z5504 u48 48) u60 60),Z925,Z925⟩,⟨Z1912,(R (R Z6356 u24 24) u88 88),Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z7231,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4593 u42 42) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R (R Z5678 u60 60) u102 102),Z1171,Z1171⟩,⟨(R Z2108 u42 42),Z6615,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3194,(R (R Z7548 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4872 u48 48) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1402 12),(R (R Z5852 u42 42) u60 60),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2375,Z6816,Z2375,Z2375⟩,Z3320⟩,⟨⟨Z710,(R Z5215 u42 42),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6086,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),Z7012,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4204,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5540 u60 60) u90 90),Z969,Z969⟩,⟨Z1935,(R (R Z6394 u24 24) u88 88),Z1935,Z1935⟩,⟨(R (R Z2991 u42 42) u60 60),(R (R Z7308 u24 24) u88 88),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4656 u42 42),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1283 u90 90),(R (R Z5736 u42 42) u60 60),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2168,Z6720,Z2168,Z2168⟩,⟨Z3217,Z7633,Z3217,Z3217⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5059 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1468,Z5958,Z1468,Z1468⟩,⟨Z2401,Z6846,Z2401,Z2401⟩,Z3451⟩,⟨⟨(R u15 Z730 15),Z5242,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),Z6120,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7084 u24 24) u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4378 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1012 116),(R (R (R Z5573 u43 43) u48 48) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2006,Z6470,Z2006,Z2006⟩,⟨(R u127 Z3049 127),Z7459,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4712 u48 48) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R (R Z5801 u42 42) u102 102),Z1301,Z1301⟩,⟨Z2230,(R (R Z6750 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u63 Z3235 63),Z7752,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R (R Z5111 u48 48) u90 90),Z618,Z618⟩,⟨Z1499,Z5995,Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6907,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3531⟩,⟨⟨(R u79 Z753 79),(R Z5285 u42 42),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6166,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z7135,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3847⟩⟩,⟨⟨⟨Z179,(R Z4464 u60 60),Z179,Z179⟩,⟨(R u22 Z1081 22),(R (R Z5618 u42 42) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u36 Z2037 36),Z6543,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3120 u108 108),(R (R Z7516 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z397,(R Z4781 u120 120),Z397,Z397⟩,⟨Z1371,(R (R Z5820 u42 42) u120 120),Z1371,Z1371⟩,⟨Z2330,Z6782,Z2330,Z2330⟩,(R u127 Z3258 127)⟩,⟨⟨Z690,(R (R Z5159 u43 43) u102 102),Z690,Z690⟩,⟨(R u22 Z1515 22),(R (R Z6046 u24 24) u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2539 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5311 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),Z6212,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2826 63),(R (R Z7204 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4134 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5514 u42 42) u90 90),Z935,Z935⟩,⟨(R Z1920 u102 102),(R (R Z6363 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),Z7246,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R Z4604 u102 102),Z247,Z247⟩,⟨(R Z1179 u88 88),(R (R Z5718 u42 42) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,Z6631,Z2115,Z2115⟩,⟨Z3199,(R (R Z7562 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z459,(R Z4879 u48 48),Z459,Z459⟩,⟨Z1425,(R (R (R Z5858 u43 43) u48 48) u60 60),Z1425,Z1425⟩,⟨Z2381,Z6820,Z2381,Z2381⟩,Z3327⟩,⟨⟨Z714,(R Z5224 u90 90),Z714,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6096,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7032,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4238 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,(R (R (R Z5556 u90 90) u102 102) u120 120),Z978,Z978⟩,⟨Z1939,Z6408,Z1939,Z1939⟩,⟨Z3002,Z7341,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4668 u42 42) u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,(R (R Z5748 u48 48) u60 60),Z1289,Z1289⟩,⟨Z2172,Z6729,Z2172,Z2172⟩,⟨Z3221,Z7645,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z551 79),(R Z5067 u43 43),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,Z5963,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6855,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3458⟩,⟨⟨(R u15 Z741 15),(R Z5259 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z6131,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R Z7093 u24 24) u88 88),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4396 u42 42) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z5582 u48 48) u60 60) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2016,Z6495,Z2016,Z2016⟩,⟨(R u127 Z3057 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,(R Z4728 u120 120),Z366,Z366⟩,⟨Z1305,(R (R (R Z5805 u43 43) u60 60) u102 102),Z1305,Z1305⟩,⟨(R Z2237 u108 108),Z6754,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3242 63),Z7799,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5120 u42 42),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z6006,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5295 u42 42) u120 120),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1763 u102 102),(R (R Z6180 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u22 Z2768 22),Z7150,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4498 u48 48),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1085 22),(R Z5625 u42 42),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2046,Z6563,Z2046,Z2046⟩,⟨(R u63 Z3140 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4818 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1381,(R Z5829 u120 120),Z1381,Z1381⟩,⟨Z2343,(R (R Z6794 u24 24) u88 88),Z2343,Z2343⟩,(R u127 Z3263 127)⟩,⟨⟨Z694,(R (R Z5163 u60 60) u102 102),Z694,Z694⟩,⟨Z1519,Z6055,Z1519,Z1519⟩,⟨(R u49 Z2548 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5436 u42 42),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6232,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u127 Z2850 127),(R (R Z7208 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4016 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u43 43),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z875 22),(R Z5481 u42 42),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1873,(R (R Z6294 u24 24) u88 88),Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u52 52),Z7215,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z213 1),Z4536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1096 22),(R (R Z5639 u43 43) u48 48),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6575,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3162 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4831 u42 42),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5843 u42 42) u48 48),Z1392,Z1392⟩,⟨Z2356,(R (R Z6800 u24 24) u88 88),Z2356,Z2356⟩,(R u127 Z3293 127)⟩,⟨⟨Z703,(R (R Z5174 u42 42) u48 48),Z703,Z703⟩,⟨Z1542,Z6070,Z1542,Z1542⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6990,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R Z4156 u102 102),Z35,Z35⟩,⟨Z951,(R (R Z5525 u42 42) u90 90),Z951,Z951⟩,⟨Z1928,(R (R Z6374 u24 24) u88 88),Z1928,Z1928⟩,⟨(R u113 Z2958 113),Z7256,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4620 u102 102),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1248,(R Z5724 u102 102),Z1248,Z1248⟩,⟨Z2128,Z6672,Z2128,Z2128⟩,⟨Z3210,Z7581,Z3210,Z3210⟩⟩,⟨⟨Z492,(R Z4888 u42 42),Z492,Z492⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5865 u48 48),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2393,Z6830,Z2393,Z2393⟩,Z3397⟩,⟨⟨Z719,(R (R Z5232 u90 90) u120 120),Z719,Z719⟩,⟨(R Z1627 u24 24),Z6108,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z7043,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z5564 u60 60) u90 90),Z999,Z999⟩,⟨Z1944,Z6435,Z1944,Z1944⟩,⟨(R Z3013 u90 90),(R (R Z7404 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4688 u43 43) u60 60),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,(R (R Z5792 u48 48) u102 102),Z1294,Z1294⟩,⟨(R Z2183 u108 108),Z6736,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3226,Z7734,Z3226,Z3226⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z5093 u102 102),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1490,Z5982,Z1490,Z1490⟩,⟨(R Z2501 u108 108),Z6883,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3493⟩,⟨⟨(R u79 Z746 79),(R Z5266 u60 60),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6142,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),Z7098,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4414 u60 60) u90 90),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1064,(R Z5591 u42 42),Z1064,Z1064⟩,⟨Z2028,Z6519,Z2028,Z2028⟩,⟨(R u116 Z3099 116),(R (R Z7506 u24 24) u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4761 u42 42),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1341,(R (R (R Z5811 u48 48) u102 102) u120 120),Z1341,Z1341⟩,⟨Z2300,Z6763,Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z658 79),(R Z5139 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1508 22),Z6030,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2532 113),Z6944,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575⟩,⟨⟨(R u15 Z766 15),(R Z5303 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z6195,Z1809,Z1809⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7190,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5492 u42 42) u60 60),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1896,(R (R Z6350 u24 24) u88 88),Z1896,Z1896⟩,⟨Z2912,Z7220,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),(R Z4546 u60 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z5656 u42 42),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2104 u42 42) u43 43),Z6603,(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,⟨(R u127 Z3166 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4868 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5849 u42 42) u48 48),Z1396,Z1396⟩,⟨(R (R Z2369 u42 42) u48 48),Z6807,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,(R u127 Z3300 127)⟩,⟨⟨Z707,(R (R Z5179 u43 43) u48 48),Z707,Z707⟩,⟨(R Z1550 u86 86),Z6076,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2573 113),Z6999,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z965,(R (R Z5535 u42 42) u90 90),Z965,Z965⟩,⟨Z1932,(R (R Z6379 u24 24) u88 88),Z1932,Z1932⟩,⟨(R (R Z2988 u42 42) u60 60),Z7277,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4640 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,(R Z5733 u42 42),Z1274,Z1274⟩,⟨Z2134,Z6714,Z2134,Z2134⟩,⟨Z3214,Z7596,Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4896 u60 60),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1452,Z5915,Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z6840,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3420⟩,⟨⟨Z723,(R Z5238 u102 102),Z723,Z723⟩,⟨(R Z1631 u24 24),(R (R Z6115 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2682 116),(R (R Z7068 u24 24) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4364 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1006 116),(R (R (R Z5569 u42 42) u90 90) u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2001,Z6455,Z2001,Z2001⟩,⟨(R Z3017 u90 90),Z7432,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4700 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R (R (R Z5798 u42 42) u48 48) u102 102),Z1298,Z1298⟩,⟨Z2187,Z6747,Z2187,Z2187⟩,⟨(R u63 Z3232 63),Z7744,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5104 u90 90),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1495,Z5991,Z1495,Z1495⟩,⟨(R Z2505 u108 108),(R (R Z6903 u24 24) u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3515⟩,⟨⟨(R u79 Z750 79),(R (R Z5281 u48 48) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z7127,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4426,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1072 u86 86),(R Z5605 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2033,Z6536,Z2033,Z2033⟩,⟨Z3110,(R (R Z7512 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z390,(R Z4777 u42 42),Z390,Z390⟩,⟨Z1364,(R (R Z5817 u42 42) u43 43),Z1364,Z1364⟩,⟨Z2327,(R (R Z6779 u24 24) u88 88),Z2327,Z2327⟩,(R u127 Z3254 127)⟩,⟨⟨Z671,Z5147,Z671,Z671⟩,⟨Z1512,Z6039,Z1512,Z1512⟩,⟨(R u113 Z2536 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3593⟩,⟨⟨(R u79 Z792 79),(R (R Z5308 u48 48) u60 60),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1815 u100 100),Z6203,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,Z7200,Z2806,Z2806⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z5509 u90 90),Z926,Z926⟩,⟨Z1913,(R (R Z6358 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u113 Z2940 113),Z7236,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4594 u42 42) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R (R Z5690 u42 42) u120 120),Z1174,Z1174⟩,⟨Z2110,Z6622,Z2110,Z2110⟩,⟨Z3195,(R (R Z7550 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4873 u102 102) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1406 12),(R (R Z5853 u43 43) u48 48),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2377,Z6817,Z2377,Z2377⟩,Z3321⟩,⟨⟨Z711,(R Z5218 u48 48),Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6087,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z7014,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R Z5541 u90 90),Z970,Z970⟩,⟨Z1936,(R (R Z6398 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2992,(R (R Z7310 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4658 u42 42) u48 48),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5737 u42 42),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2169,Z6721,Z2169,Z2169⟩,⟨Z3218,Z7634,Z3218,Z3218⟩⟩,⟨⟨Z512,Z5062,Z512,Z512⟩,⟨Z1470,Z5959,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨(R u15 Z732 15),(R Z5243 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),Z6122,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z7085 u24 24) u88 88),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4380 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1016 116),(R (R Z5577 u48 48) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2009,Z6487,Z2009,Z2009⟩,⟨(R u127 Z3050 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4714 u48 48) u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R Z5802 u43 43) u102 102),Z1302,Z1302⟩,⟨Z2231,Z6751,Z2231,Z2231⟩,⟨(R u63 Z3237 63),Z7764,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5113 u60 60) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z5996,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6908,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨(R u79 Z754 79),(R (R Z5292 u42 42) u43 43),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6168,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2750,Z7136,Z2750,Z2750⟩,Z3848⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4468,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1082 22),(R Z5620 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2040,Z6544,Z2040,Z2040⟩,⟨Z3124,(R (R Z7518 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z400 u88 88),(R Z4806 u42 42),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1375,(R Z5822 u42 42),Z1375,Z1375⟩,⟨Z2338,Z6791,Z2338,Z2338⟩,(R u127 Z3259 127)⟩,⟨⟨Z691,(R Z5160 u102 102),Z691,Z691⟩,⟨Z1516,(R (R Z6047 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6219,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u127 Z2846 127),(R (R Z7205 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4136 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5517 u48 48) u90 90),Z940,Z940⟩,⟨(R Z1922 u102 102),(R (R Z6364 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z7247,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u22 Z255 22),(R (R Z4606 u48 48) u102 102),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1180 u88 88),(R (R Z5719 u43 43) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,Z6639,Z2116,Z2116⟩,⟨Z3200,(R (R Z7566 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4883 u42 42) u43 43),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1427,(R (R Z5859 u43 43) u48 48),Z1427,Z1427⟩,⟨Z2384,Z6825,Z2384,Z2384⟩,Z3380⟩,⟨⟨Z715,(R (R Z5226 u90 90) u102 102),Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6098,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7039 u24 24) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4244 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,(R (R (R Z5557 u60 60) u90 90) u102 102),Z984,Z984⟩,⟨Z1940,Z6410,Z1940,Z1940⟩,⟨Z3003,(R (R Z7399 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z308 15),(R Z4672 u42 42),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,(R (R Z5750 u60 60) u120 120),Z1290,Z1290⟩,⟨Z2179,Z6731,Z2179,Z2179⟩,⟨Z3222,Z7653,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z555 79),Z5068,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,Z5964,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6859,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3460⟩,⟨⟨(R u79 Z742 79),(R Z5261 u42 42),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z6132,Z1659,Z1659⟩,⟨Z2700,(R (R Z7094 u24 24) u88 88),Z2700,Z2700⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4400 u43 43) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1031 22),(R (R Z5583 u48 48) u90 90),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2019,Z6496,Z2019,Z2019⟩,⟨(R u127 Z3061 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4732 u60 60),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1306,(R (R Z5807 u48 48) u102 102),Z1306,Z1306⟩,⟨(R Z2238 u108 108),Z6755,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3244 63),Z7801,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5127,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z6015,Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6934,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3561⟩,⟨⟨(R u15 Z760 15),(R (R Z5296 u42 42) u60 60),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨(R u22 Z2769 22),Z7168,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4518 u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R Z5628 u48 48),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u36 Z2049 36),Z6564,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3151 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4819 u42 42) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1382,(R (R Z5832 u48 48) u120 120),Z1382,Z1382⟩,⟨Z2344,(R (R Z6795 u24 24) u88 88),Z2344,Z2344⟩,(R u63 Z3266 63)⟩,⟨⟨Z695,(R Z5164 u102 102),Z695,Z695⟩,⟨(R u22 Z1520 22),Z6058,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2549 49),Z6961,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5447 u42 42),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1831 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2852 127),(R (R Z7209 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z888,(R Z5489 u42 42),Z888,Z888⟩,⟨Z1892,Z6311,Z1892,Z1892⟩,⟨(R Z2883 u24 24),Z7216,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4538 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5647 u48 48) u120 120),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6587,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3163 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4842 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5844 u42 42) u120 120),Z1393,Z1393⟩,⟨Z2357,(R (R Z6802 u24 24) u88 88),Z2357,Z2357⟩,(R u127 Z3294 127)⟩,⟨⟨Z704,(R (R Z5175 u42 42) u120 120),Z704,Z704⟩,⟨(R (R Z1547 u86 86) u90 90),Z6071,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6993,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4160,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R (R Z5530 u60 60) u90 90),Z960,Z960⟩,⟨Z1929,(R (R Z6375 u24 24) u88 88),Z1929,Z1929⟩,⟨Z2961,Z7263,Z2961,Z2961⟩⟩,⟨⟨Z269,(R Z4624 u42 42),Z269,Z269⟩,⟨Z1259,(R Z5725 u42 42),Z1259,Z1259⟩,⟨Z2130,Z6695,Z2130,Z2130⟩,⟨Z3211,Z7587,Z3211,Z3211⟩⟩,⟨⟨Z503,(R (R Z4892 u43 43) u60 60),Z503,Z503⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5866 u60 60) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2395 u102 102),Z6837,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3399⟩,⟨⟨Z720,(R (R Z5233 u60 60) u90 90),Z720,Z720⟩,⟨(R Z1628 u24 24),Z6110,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z7044,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4334 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1000 116),(R (R (R Z5566 u42 42) u43 43) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1948,Z6442,Z1948,Z1948⟩,⟨(R Z3014 u90 90),(R (R Z7407 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4692 u43 43),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1295,(R (R Z5793 u102 102) u120 120),Z1295,Z1295⟩,⟨(R Z2184 u108 108),Z6737,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3227,Z7739,Z3227,Z3227⟩⟩,⟨⟨(R u12 Z577 12),(R Z5095 u42 42),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1492,Z5984,Z1492,Z1492⟩,⟨(R Z2502 u108 108),Z6884,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3496⟩,⟨⟨(R u79 Z747 79),Z5267,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z7106,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z4416 u60 60) u90 90),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z1069,(R Z5599 u102 102),Z1069,Z1069⟩,⟨Z2029,Z6532,Z2029,Z2029⟩,⟨Z3101,(R (R Z7508 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z380,(R Z4764 u48 48),Z380,Z380⟩,⟨Z1343,(R (R (R Z5812 u48 48) u60 60) u102 102),Z1343,Z1343⟩,⟨Z2317,Z6764,Z2317,Z2317⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z659 79),(R Z5141 u42 42),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1509 22),Z6031,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2533 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3578⟩,⟨⟨(R u79 Z786 79),(R Z5304 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z6196,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7191,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5493 u42 42),Z917,Z917⟩,⟨Z1897,(R (R Z6352 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z7226,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4548 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5662,Z1167,Z1167⟩,⟨(R (R Z2105 u42 42) u43 43),Z6604,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨Z3175,(R (R Z7544 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4869 u42 42) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1397 12),(R (R (R Z5850 u42 42) u60 60) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6808,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3317⟩,⟨⟨Z708,(R (R Z5187 u48 48) u120 120),Z708,Z708⟩,⟨(R (R Z1551 u86 86) u90 90),Z6078,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2574 113),Z7007,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4180 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z966,(R (R Z5538 u48 48) u90 90),Z966,Z966⟩,⟨Z1933,(R (R Z6386 u24 24) u88 88),Z1933,Z1933⟩,⟨(R (R Z2989 u42 42) u60 60),Z7292,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4644 u60 60),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1280,(R (R Z5734 u42 42) u48 48),Z1280,Z1280⟩,⟨Z2135,Z6716,Z2135,Z2135⟩,⟨Z3215,Z7604,Z3215,Z3215⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4898 u48 48) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1464,Z5947,Z1464,Z1464⟩,⟨(R Z2399 u102 102),Z6841,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3434⟩,⟨⟨(R u15 Z726 15),(R Z5240 u42 42),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1644,(R (R Z6116 u24 24) u88 88),Z1644,Z1644⟩,⟨(R u116 Z2688 116),(R (R Z7082 u24 24) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4372 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1010,(R (R (R Z5570 u42 42) u60 60) u90 90),Z1010,Z1010⟩,⟨Z2002,Z6460,Z2002,Z2002⟩,⟨Z3018,Z7442,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4704 u60 60),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R (R (R Z5799 u42 42) u102 102) u120 120),Z1299,Z1299⟩,⟨(R Z2188 u108 108),Z6748,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3233 63),Z7746,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5106 u90 90) u102 102),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1496,Z5992,Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6905,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3527⟩,⟨⟨(R u79 Z751 79),(R (R Z5282 u102 102) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z7129,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4454 u48 48),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1074 u86 86),(R Z5606 u60 60),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2034,Z6539,Z2034,Z2034⟩,⟨(R u116 Z3112 116),(R (R Z7514 u24 24) u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z392,Z4779,Z392,Z392⟩,⟨Z1369,(R Z5818 u42 42),Z1369,Z1369⟩,⟨Z2328,Z6780,Z2328,Z2328⟩,(R u127 Z3256 127)⟩,⟨⟨Z688,(R Z5157 u102 102),Z688,Z688⟩,⟨Z1513,Z6042,Z1513,Z1513⟩,⟨(R u113 Z2537 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3595⟩,⟨⟨(R u79 Z793 79),(R Z5309 u48 48),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z6207,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R Z7202 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R Z5510 u90 90),Z927,Z927⟩,⟨(R Z1918 u102 102),(R (R Z6360 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z7237,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4596 u42 42) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R Z5694 u43 43) u48 48),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2112,Z6623,Z2112,Z2112⟩,⟨Z3196,(R (R Z7551 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4874 u60 60) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1408 12),(R (R Z5854 u43 43) u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2378,Z6818,Z2378,Z2378⟩,Z3324⟩,⟨⟨Z712,(R Z5222 u90 90),Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6094,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7018,Z2594,Z2594⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4220 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R (R (R Z5552 u42 42) u90 90) u102 102),Z972,Z972⟩,⟨Z1937,(R (R Z6399 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2994,(R (R Z7313 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4662 u42 42) u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5739 u43 43) u48 48),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2170,Z6723,Z2170,Z2170⟩,⟨Z3219,Z7642,Z3219,Z3219⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z5064 u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1471,Z5960,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6849,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3455⟩,⟨⟨(R u15 Z735 15),Z5246,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,Z6124,Z1655,Z1655⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7088 u24 24) u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4388 u90 90) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1017 u88 88),(R (R Z5579 u60 60) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2013,Z6490,Z2013,Z2013⟩,⟨(R u127 Z3051 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4716 u48 48) u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R (R (R Z5803 u43 43) u48 48) u102 102),Z1303,Z1303⟩,⟨Z2235,Z6752,Z2235,Z2235⟩,⟨(R u63 Z3238 63),Z7768,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5114 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,Z5999,Z1501,Z1501⟩,⟨(R u113 Z2525 113),Z6909,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3538⟩,⟨⟨(R u79 Z757 79),(R Z5293 u42 42),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6172,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2753,Z7144,Z2753,Z2753⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4472,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1083 22),(R (R Z5621 u48 48) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u36 Z2042 36),Z6547,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3127 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z401,(R Z4813 u90 90),Z401,Z401⟩,⟨Z1376,(R (R Z5824 u43 43) u48 48),Z1376,Z1376⟩,⟨Z2339,Z6792,Z2339,Z2339⟩,(R u127 Z3260 127)⟩,⟨⟨Z692,(R (R Z5161 u48 48) u102 102),Z692,Z692⟩,⟨(R u22 Z1517 22),Z6050,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2546 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5424 u42 42) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1825 36),Z6227,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2847 127),(R (R Z7206 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R (R Z5518 u90 90) u120 120),Z948,Z948⟩,⟨Z1925,(R (R Z6367 u24 24) u88 88),Z1925,Z1925⟩,⟨(R u113 Z2953 113),Z7248,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4608 u48 48) u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1181,(R Z5720 u102 102),Z1181,Z1181⟩,⟨Z2121,Z6647,Z2121,Z2121⟩,⟨Z3201,Z7567,Z3201,Z3201⟩⟩,⟨⟨(R u12 Z471 12),(R Z4884 u42 42),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1429,(R (R (R Z5860 u43 43) u60 60) u120 120),Z1429,Z1429⟩,⟨Z2386,Z6827,Z2386,Z2386⟩,Z3392⟩,⟨⟨Z716,(R (R Z5228 u42 42) u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6100,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7040,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4248 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5558 u90 90) u102 102),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1941,Z6412,Z1941,Z1941⟩,⟨Z3005,(R (R Z7400 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z309 15),(R Z4676 u43 43),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,(R (R Z5789 u42 42) u102 102),Z1291,Z1291⟩,⟨Z2180,Z6733,Z2180,Z2180⟩,⟨Z3223,Z7688,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z556 79),(R Z5069 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5974 u24 24) u88 88),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6862,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3465⟩,⟨⟨(R u79 Z743 79),Z5263,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6135,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z7095,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4406 u48 48) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1032 22),(R (R (R Z5584 u60 60) u90 90) u120 120),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2024,Z6500,Z2024,Z2024⟩,⟨(R u127 Z3062 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4751,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1307,(R (R Z5808 u102 102) u120 120),Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z6756,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3247 63),Z7813,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5129 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1505 22),Z6023,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2529 113),Z6935,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3564⟩,⟨⟨(R u15 Z761 15),(R Z5297 u42 42),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1784,Z6186,Z1784,Z1784⟩,⟨(R u22 Z2773 22),(R (R Z7174 u24 24) u88 88),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4520 u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1093 22),(R (R Z5634 u42 42) u48 48),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2065,Z6566,Z2065,Z2065⟩,⟨(R u127 Z3152 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4822 u48 48) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1388,(R (R (R Z5839 u42 42) u43 43) u48 48),Z1388,Z1388⟩,⟨Z2345,(R (R Z6796 u24 24) u88 88),Z2345,Z2345⟩,(R u63 Z3268 63)⟩,⟨⟨Z696,(R Z5165 u42 42),Z696,Z696⟩,⟨Z1529,Z6063,Z1529,Z1529⟩,⟨(R u49 Z2550 49),Z6963,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5457 u42 42),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6279,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2855 u120 120),(R (R Z7211 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R Z4022 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5490 u42 42) u48 48),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1893,Z6323,Z1893,Z1893⟩,⟨(R (R Z2884 u24 24) u52 52),Z7217,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4540 u48 48),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5648 u48 48) u60 60),Z1129,Z1129⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6595,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3164 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4852 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R (R Z5847 u42 42) u48 48) u120 120),Z1394,Z1394⟩,⟨Z2358,(R (R Z6804 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3296 127)⟩,⟨⟨Z705,(R (R Z5176 u42 42) u60 60),Z705,Z705⟩,⟨(R (R Z1548 u86 86) u90 90),Z6072,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6994,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5531 u90 90),Z961,Z961⟩,⟨Z1930,(R (R Z6376 u24 24) u88 88),Z1930,Z1930⟩,⟨Z2965,Z7264,Z2965,Z2965⟩⟩,⟨⟨Z275,(R Z4628 u43 43),Z275,Z275⟩,⟨Z1260,(R Z5728 u48 48),Z1260,Z1260⟩,⟨Z2131,Z6712,Z2131,Z2131⟩,⟨Z3212,Z7588,Z3212,Z3212⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4894 u48 48),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5869 u48 48) u60 60) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2396 u102 102),Z6838,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3412⟩,⟨⟨Z721,(R Z5234 u90 90),Z721,Z721⟩,⟨Z1629,Z6111,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z7052,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4348 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5567 u42 42) u90 90),Z1004,Z1004⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R Z3015 u90 90),(R (R Z7409 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4694 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,(R (R (R Z5796 u42 42) u43 43) u102 102),Z1296,Z1296⟩,⟨(R Z2185 u108 108),Z6744,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3228,Z7740,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z579 12),(R Z5098 u48 48),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1493,Z5988,Z1493,Z1493⟩,⟨(R Z2503 u108 108),(R (R Z6887 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R Z5278 u42 42) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z7107,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4418 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1070 u86 86),(R Z5601 u42 42),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,Z6534,Z2030,Z2030⟩,⟨(R u116 Z3106 116),(R (R Z7510 u24 24) u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z383,(R Z4766 u60 60),Z383,Z383⟩,⟨Z1355,(R (R Z5813 u48 48) u102 102),Z1355,Z1355⟩,⟨Z2319,(R (R Z6765 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z660 79),(R Z5144 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z6035,Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R u79 Z787 79),Z5306,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),Z6199,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7192,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4042 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5499 u48 48),Z922,Z922⟩,⟨Z1911,(R (R Z6354 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z7227,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4552,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R (R Z5676 u48 48) u102 102),Z1168,Z1168⟩,⟨(R (R Z2107 u42 42) u43 43),Z6614,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,⟨Z3177,(R (R Z7546 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R Z4871 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1400 12),(R (R Z5851 u42 42) u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2371 u42 42) u48 48),Z6809,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,Z3318⟩,⟨⟨Z709,(R (R Z5188 u48 48) u60 60),Z709,Z709⟩,⟨(R (R Z1552 u86 86) u90 90),Z6079,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),Z7009,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,(R (R Z5539 u90 90) u120 120),Z967,Z967⟩,⟨Z1934,(R (R Z6388 u24 24) u88 88),Z1934,Z1934⟩,⟨(R Z2990 u42 42),(R (R Z7307 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4652 u42 42) u43 43),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z5735 u42 42) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2167,(R (R Z6717 u24 24) u88 88),Z2167,Z2167⟩,⟨Z3216,Z7617,Z3216,Z3216⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4899 u48 48) u60 60),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1465,Z5955,Z1465,Z1465⟩,⟨(R Z2400 u102 102),Z6844,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3437⟩,⟨⟨(R u15 Z728 15),(R Z5241 u43 43),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,Z6118,Z1645,Z1645⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z7083 u24 24) u88 88),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4374 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1011 116),(R (R Z5571 u42 42) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2004,Z6463,Z2004,Z2004⟩,⟨(R u127 Z3045 127),Z7451,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4710 u48 48) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R (R (R Z5800 u42 42) u60 60) u102 102),Z1300,Z1300⟩,⟨Z2229,Z6749,Z2229,Z2229⟩,⟨(R u63 Z3234 63),Z7750,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5108 u42 42) u90 90),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1497,Z5994,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6906,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3528⟩,⟨⟨(R u79 Z752 79),(R Z5284 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u42 42),Z6163,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),Z7133,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩⟩,⟨⟨⟨Z173,(R Z4460 u120 120),Z173,Z173⟩,⟨Z1075,Z5607,Z1075,Z1075⟩,⟨(R u36 Z2036 36),Z6540,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u116 Z3115 116),(R (R Z7515 u24 24) u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z394,(R Z4780 u48 48),Z394,Z394⟩,⟨Z1370,(R (R Z5819 u42 42) u48 48),Z1370,Z1370⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,(R u127 Z3257 127)⟩,⟨⟨Z689,(R (R Z5158 u42 42) u102 102),Z689,Z689⟩,⟨(R u22 Z1514 22),Z6043,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨(R u79 Z794 79),(R (R Z5310 u60 60) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6211,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u63 Z2815 63),(R (R Z7203 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z5512 u90 90) u102 102),Z934,Z934⟩,⟨(R Z1919 u102 102),(R (R Z6362 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z7241,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,(R (R Z4600 u43 43) u102 102),Z244,Z244⟩,⟨(R Z1177 u88 88),(R (R Z5703 u48 48) u60 60),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2113,Z6624,Z2113,Z2113⟩,⟨Z3198,(R (R Z7555 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4876 u42 42),Z455,Z455⟩,⟨(R u12 Z1411 12),(R (R (R Z5857 u43 43) u48 48) u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2380,Z6819,Z2380,Z2380⟩,Z3325⟩,⟨⟨Z713,(R Z5223 u90 90),Z713,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z7020,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R (R (R Z5555 u48 48) u90 90) u102 102),Z973,Z973⟩,⟨Z1938,Z6404,Z1938,Z1938⟩,⟨Z2997,(R (R Z7319 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z300,(R (R Z4664 u42 42) u120 120),Z300,Z300⟩,⟨Z1287,(R (R Z5747 u48 48) u120 120),Z1287,Z1287⟩,⟨Z2171,Z6727,Z2171,Z2171⟩,⟨Z3220,Z7643,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),(R Z5066 u42 42),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z5962,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6854,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3456⟩,⟨⟨(R u15 Z739 15),(R Z5254 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1656 u88 88),Z6128,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R Z7091 u24 24) u88 88),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4394 u42 42) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R (R Z5581 u48 48) u90 90) u120 120),Z1023,Z1023⟩,⟨Z2015,Z6492,Z2015,Z2015⟩,⟨(R u127 Z3056 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R (R Z4724 u60 60) u120 120),Z353,Z353⟩,⟨Z1304,(R (R (R Z5804 u43 43) u102 102) u120 120),Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z6753,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3239 63),Z7792,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5118 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1502 22),Z6003,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2526 113),Z6915,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3542⟩,⟨⟨Z758,(R (R Z5294 u42 42) u48 48),Z758,Z758⟩,⟨(R Z1762 u100 100),(R (R Z6178 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2767,Z7148,Z2767,Z2767⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4492 u43 43),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1084 22),(R (R Z5623 u60 60) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u36 Z2043 36),Z6555,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3128 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4817 u90 90) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1377,(R Z5828 u48 48),Z1377,Z1377⟩,⟨Z2342,(R (R Z6793 u24 24) u88 88),Z2342,Z2342⟩,(R u127 Z3261 127)⟩,⟨⟨Z693,(R (R Z5162 u102 102) u120 120),Z693,Z693⟩,⟨(R u22 Z1518 22),Z6052,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2547 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5429 u60 60) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6228,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u127 Z2849 127),(R (R Z7207 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,(R (R Z5519 u60 60) u90 90),Z949,Z949⟩,⟨Z1926,(R (R Z6370 u24 24) u88 88),Z1926,Z1926⟩,⟨(R u113 Z2955 113),Z7249,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R (R Z4612 u102 102) u120 120),Z262,Z262⟩,⟨Z1235,(R (R Z5721 u48 48) u102 102),Z1235,Z1235⟩,⟨Z2122,Z6648,Z2122,Z2122⟩,⟨Z3208,Z7568,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4885 u42 42) u48 48),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1438,(R (R Z5863 u48 48) u120 120),Z1438,Z1438⟩,⟨Z2387,Z6828,Z2387,Z2387⟩,Z3393⟩,⟨⟨Z717,(R (R Z5229 u43 43) u90 90),Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6103,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7041,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4252,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5562 u48 48) u90 90),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1942,Z6416,Z1942,Z1942⟩,⟨Z3008,(R (R Z7401 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4680 u43 43) u48 48),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1292,(R (R Z5790 u43 43) u102 102),Z1292,Z1292⟩,⟨Z2181,(R (R Z6734 u24 24) u88 88),Z2181,Z2181⟩,⟨Z3224,Z7716,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),(R Z5070 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R (R Z5975 u24 24) u88 88),Z1482,Z1482⟩,⟨Z2494,Z6879,Z2494,Z2494⟩,Z3467⟩,⟨⟨(R u79 Z744 79),(R Z5264 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z7096,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4410 u90 90) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z5585 u90 90) u120 120),Z1037,Z1037⟩,⟨Z2025,Z6503,Z2025,Z2025⟩,⟨(R u127 Z3063 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4757,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1308,(R (R Z5809 u60 60) u102 102),Z1308,Z1308⟩,⟨Z2241,Z6760,Z2241,Z2241⟩,⟨(R u127 Z3248 127),Z7828,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5131 u42 42),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,Z6026,Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6936,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5299 u43 43) u48 48),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1791 u43 43),Z6188,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7186,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨Z194,Z4524,Z194,Z194⟩,⟨(R u22 Z1094 22),(R (R Z5635 u42 42) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6568,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3153 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4823 u90 90) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R (R Z5840 u42 42) u43 43) u120 120),Z1389,Z1389⟩,⟨Z2347,(R (R Z6797 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3273 63)⟩,⟨⟨Z697,(R Z5168 u48 48),Z697,Z697⟩,⟨Z1530,Z6064,Z1530,Z1530⟩,⟨(R u49 Z2551 49),Z6975,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5460 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6287,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2880 u52 52),(R (R Z7213 u24 24) u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R Z4024 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27305 ok27305)
