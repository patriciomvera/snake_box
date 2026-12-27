import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s16904 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066027552796) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 15839518828) (lf 3825541157) (lf 3825541157)) (lf 1728595) (lf 9445859000902036996286)) (node (node (lf 13624500363) (lf 13825065004) (lf 13624500363) (lf 13624500363)) (node (lf 385069) (lf 8707628891700623392780) (lf 385069) (lf 385069)) (lf 1827035) (lf 3350935)) (node (node (lf 1677910023) (lf 105014366601224) (lf 1677910023) (lf 1677910023)) (node (lf 3825541145) (lf 8560136020396645777450) (lf 3825541145) (lf 3825541145)) (lf 66527500509225) (lf 10939924496)) (node (node (lf 1237135) (lf 1004418177033715754) (lf 1237135) (lf 1237135)) (lf 47834058006599) (lf 16712098005) (lf 684626315713904656))) (node (node (node (lf 1335443) (lf 837761893560320040) (lf 1335443) (lf 1335443)) (node (lf 127555698237606) (lf 11140382728) (lf 127555698237606) (lf 127555698237606)) (lf 14832804051) (lf 3252619)) (node (node (lf 5301723143) (lf 119854284357676) (lf 5301723143) (lf 5301723143)) (node (lf 63225610002451) (lf 8707628896098669903892) (lf 63225610002451) (lf 63225610002451)) (lf 106994141370981130044981282) (lf 3342667)) (node (node (lf 31337759285257) (lf 860285394758287372) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 8707746009480191049784) (lf 33539064487979) (lf 33539064487979)) (lf 7315742795) (lf 92369916395560)) (node (node (lf 10805813401) (lf 1004410481391730744) (lf 10805813401) (lf 10805813401)) (lf 57729259986953) (lf 2023543) (lf 109960827043856))) (node (node (node (lf 13221666949) (lf 11275206696) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 891820483057057800) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 51133398278219) (lf 3326229)) (node (node (lf 114358941237388) (lf 900819988549009462) (lf 114358941237388) (lf 114358941237388)) (node (lf 12685041829) (lf 101166076067876) (lf 12685041829) (lf 12685041829)) (lf 1876069) (lf 3375457)) (node (node (lf 10537361547) (lf 891817739512496148) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 108864805060676) (lf 8389107741) (lf 8389107741)) (lf 13429788191944845590572) (lf 13087146028)) (node (node (lf 10773348923201055662114) (lf 1004418178778546244) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1053962173398212802) (lf 16712130793) (lf 963853888912719896))) (node (node (node (lf 40133852274697) (lf 1008906378532012076) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234829) (lf 1062977062656868360) (lf 7315234829) (lf 7315234829)) (lf 53332555767837) (lf 3260711)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 127554355527716) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 3482023)) (node (node (lf 6936696433977169445004) (lf 945860936114782244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 127557308317776) (lf 680003) (lf 680003)) (lf 7584194641) (lf 13825761358)) (node (node (lf 96218610196615) (lf 1044946171204460618) (lf 96218610196615) (lf 96218610196615)) (lf 62128917192783) (lf 16980484285) (lf 9298140881439586730008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755300114546716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 846753699786227720) (lf 57727112224777) (lf 57727112224777)) (lf 133605092925651) (lf 8658034785)) (node (node (lf 9887652997285959254020) (lf 15033172012) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 385041) (lf 7231970430594467725324) (lf 385041) (lf 385041)) (lf 106390194929471084095471648) (lf 3506497)) (node (node (lf 10268893331) (lf 107764957872136) (lf 10268893331) (lf 10268893331)) (node (lf 12416639145) (lf 8707746001783609655338) (lf 12416639145) (lf 12416639145)) (lf 128108608430249) (lf 89619862257680)) (node (node (lf 1826959) (lf 1044940128319766570) (lf 1826959) (lf 1826959)) (lf 118210990497927) (lf 1990869) (lf 756683909751963664))) (node (node (node (lf 1409359877) (lf 954855485616783400) (lf 1409359877) (lf 1409359877)) (node (lf 32438747488267) (lf 11408850952) (lf 32438747488267) (lf 32438747488267)) (lf 14832804037) (lf 3178761)) (node (node (lf 13892722831) (lf 138546787516460) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 91270471270436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1876163) (lf 3539279)) (node (node (lf 101715094462613) (lf 909832137485139980) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010609527555859234970) (lf 7674728343549600366652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040960235) (lf 107214597963820)) (node (node (lf 15100813465) (lf 14966784056) (lf 15100813465) (lf 15100813465)) (lf 57729796874249) (lf 16712130803) (lf 9664593936))) (node (node (node (lf 2617319431) (lf 837765192095219756) (lf 2617319431) (lf 2617319431)) (node (lf 7315234859) (lf 936857579513495560) (lf 7315234859) (lf 7315234859)) (lf 121510733439179) (lf 3391773)) (node (node (lf 1204243) (lf 1008906379606097974) (lf 1204243) (lf 1204243)) (node (lf 1466533) (lf 7674692301558441803812) (lf 1466533) (lf 1466533)) (lf 7315693637) (lf 3514795)) (node (node (lf 1286173) (lf 14966489108) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 127556503011396) (lf 16980091037) (lf 16980091037)) (lf 16913375466) (lf 136352529055788)) (node (node (lf 11342749829) (lf 1044942878508122180) (lf 11342749829) (lf 11342749829)) (lf 8634058124478159274122) (lf 8389615675) (lf 783709905562746904))) (node (node (node (lf 79791760605869319544422404) (lf 900822184887795756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 6789140486433576091660) (lf 59927477723149) (lf 59927477723149)) (lf 123709890928797) (lf 3457325)) (node (node (lf 10182981044251920580612) (lf 138553095848026) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512781245968597014) (lf 8707709970787567370278) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 7047274535) (lf 3449251)) (node (node (lf 221199) (lf 1004423674189283364) (lf 221199) (lf 221199)) (lf 1728707) (lf 7986896979) (lf 14631067738)) (node (node (lf 8486322024707362447522) (lf 14966980688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 53331750363153) (lf 14093889000144529899614) (lf 7379454319987958022172)))) (node (node (node (node (lf 1335429) (lf 113260167282716) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 1044916484389896200) (lf 57728185999369) (lf 57728185999369)) (lf 8043744303020015894674) (lf 1056865)) (node (node (lf 702640716170477700) (lf 954876376337989676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 368657) (lf 8707709956493916209164) (lf 368657) (lf 368657)) (lf 9445746397716005126304) (lf 3195205)) (node (node (lf 12282159251) (lf 1564680) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 127554758180906) (lf 136901614297257) (lf 136901614297257)) (lf 136904835670185) (lf 10939990040)) (node (node (lf 2214830097) (lf 1004410480989077554) (lf 2214830097) (lf 2214830097)) (lf 8486466154191170060422) (lf 16711983317) (lf 9664036880))) (node (node (node (lf 2483134469) (lf 92366493286440) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 12348489736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1761367) (lf 3326217)) (node (node (lf 1187857) (lf 819750797209681966) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 7305676355290286866468) (lf 16308953267) (lf 16308953267)) (lf 1892547) (lf 3293523)) (node (node (lf 101165338640532) (lf 1044940126306500620) (lf 101165338640532) (lf 101165338640532)) (node (lf 9224227823600260169882) (lf 108864268189756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943819) (lf 548908)) (node (node (lf 352291) (lf 1004410481660166204) (lf 352291) (lf 352291)) (lf 1044949476249747652) (lf 16577880279) (lf 9297861658262689251352))) (node (node (node (lf 4765048839) (lf 1008901980485435436) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898317) (lf 1044946171204288520) (lf 33538124898317) (lf 33538124898317)) (lf 9224371956382669815962) (lf 3178789)) (node (node (lf 10134659219) (lf 13422690376) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 7674728330355460833316) (lf 12416491669) (lf 12416491669)) (lf 1908965) (lf 3178857)) (node (node (lf 51131384569869) (lf 860280998322323492) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 8707800060372300988486) (lf 1564847) (lf 1564847)) (lf 16040943823) (lf 12215148598)) (node (node (lf 30239724216359) (lf 13289119814) (lf 30239724216359) (lf 30239724216359)) (lf 100949364644900102929432590) (lf 16980599019) (lf 819738702581776408))) (node (node (node (lf 5033271307) (lf 1116994970222805036) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 7674584201973245181964) (lf 96218744414351) (lf 96218744414351)) (lf 9298167940976811344028) (lf 3277107)) (node (node (lf 10537312403) (lf 16912449648) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 6936804527508742930474) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638257831) (lf 3219847)) (node (node (lf 1319063) (lf 12819152934) (lf 1319063) (lf 1319063)) (lf 97926681115941660810297348) (lf 2023667) (lf 1008919577168183374)) (node (node (lf 1384489) (lf 1044950575089516626) (lf 1384489) (lf 1384489)) (lf 123709085573265) (lf 2056431) (lf 10469343260)))) (node (node (node (node (lf 1597575) (lf 10469900316) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 936838887815544840) (lf 128105521160357) (lf 128105521160357)) (lf 51132995625029) (lf 3162371)) (node (node (lf 85771571798148) (lf 116555749425196) (lf 85771571798148) (lf 85771571798148)) (node (lf 925737) (lf 129751768203276) (lf 925737) (lf 925737)) (lf 827427) (lf 3162439)) (node (node (lf 14429905047) (lf 860268902083624972) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 108863597101106) (lf 16711622809) (lf 16711622809)) (lf 9150634525732254580904) (lf 107213658357800)) (node (node (lf 6509830169) (lf 1044940128856637490) (lf 6509830169) (lf 6509830169)) (lf 57729259987013) (lf 2072805) (lf 1116971880478507024))) (node (node (node (lf 4630814725) (lf 7896026211044618059816) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 936852081955274760) (lf 837765199679471754) (lf 837765199679471754)) (lf 1108007568553951382) (lf 3326221)) (node (node (lf 114908697059469) (lf 1008901981559586862) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 6936804524210208047140) (lf 133603213631667) (lf 133603213631667)) (lf 1925283) (lf 3490135)) (node (node (lf 3959660571) (lf 1004396185324437524) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 127555966140476) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 117660831105068)) (node (node (lf 1400995) (lf 12819333180) (lf 1400995) (lf 1400995)) (lf 1663051) (lf 1693423836756623416) (lf 819738698689380376))) (node (node (node (lf 13355901063) (lf 12214255660) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 1062963868517138440) (lf 3020201997) (lf 3020201997)) (lf 53332555816989) (lf 3309861)) (node (node (lf 12013723795) (lf 1008916275210747976) (lf 12013723795) (lf 12013723795)) (node (lf 1548453) (lf 8707755005684329529380) (lf 1548453) (lf 1548453)) (lf 15906676933) (lf 3244397)) (node (node (lf 88521223348365) (lf 1004410480049553444) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 8560226109981379395658) (lf 1597507) (lf 1597507)) (lf 1076488969238724782) (lf 12483584058)) (node (node (lf 88859811120685952419553314) (lf 1004418179181199434) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 8781650092016033906830) (lf 68727732019261) (lf 123155503644696))) (node (node (node (lf 11476770955) (lf 1008916274136809516) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 6936723446222775697420) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778331) (lf 3506487)) (node (node (lf 14295441557) (lf 1564767) (lf 14295441557) (lf 14295441557)) (node (lf 3825655849) (lf 8707691958588081111082) (lf 3825655849) (lf 3825655849)) (lf 15503777959) (lf 3441023)) (node (node (lf 1269911) (lf 860288695306485802) (lf 1269911) (lf 1269911)) (lf 1026930679425286276) (lf 16577880275) (lf 123156241973344)) (node (node (lf 2751782921) (lf 14967079004) (lf 2751782921) (lf 2751782921)) (lf 114912791167120) (lf 2023647) (lf 6862972507520915324956))))) (node (node (node (node (node (lf 155653) (lf 819740901605031964) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 1062972122370768988) (lf 2751766537) (lf 2751766537)) (lf 50033618231379) (lf 8658067577)) (node (node (lf 1155085) (lf 14227767340) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 6936804511016068513804) (lf 3154485265) (lf 3154485265)) (lf 1827031) (lf 3375425)) (node (node (lf 3691192343) (lf 105015306240008) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 8707709972986590625834) (lf 8120639529) (lf 8120639529)) (lf 108807456308923179341512744) (lf 13087408144)) (node (node (lf 1564823) (lf 12819185706) (lf 1564823) (lf 1564823)) (lf 47834057990151) (lf 2040051) (lf 9150269686876188377104))) (node (node (node (lf 1597587) (lf 900812289283031080) (lf 1597587) (lf 1597587)) (node (lf 127555698237604) (lf 1062940778772611080) (lf 127555698237604) (lf 127555698237604)) (lf 121510330785941) (lf 3285391)) (node (node (lf 9731956875) (lf 123152819290156) (lf 9731956875) (lf 9731956875)) (node (lf 63225878437907) (lf 107762072190996) (lf 63225878437907) (lf 63225878437907)) (lf 1892581) (lf 3359055)) (node (node (lf 10330428900450345598996) (lf 860288693293219852) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232307) (lf 108863999754296) (lf 67624059232307) (lf 67624059232307)) (lf 7315742763) (lf 107213658914856)) (node (node (lf 10805813393) (lf 891817741928415288) (lf 10805813393) (lf 10805813393)) (lf 57729796874309) (lf 8121147479) (lf 900799097828081680))) (node (node (node (lf 13221798021) (lf 1008898683024703528) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 936856480001851400) (lf 3020251173) (lf 3020251173)) (lf 67626206978123) (lf 3375385)) (node (node (lf 936836693155233932) (lf 12214730806) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12685041813) (lf 8560118002699601379364) (lf 12685041813) (lf 12685041813)) (lf 7315726437) (lf 3408225)) (node (node (lf 12550643867) (lf 1004411578487455764) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 8560181070686570725444) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 138554371817700) (lf 136347495268387)) (node (node (lf 88255274378863047984037892) (lf 13154902084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 981897982089117834) (lf 17249018089) (lf 1008889885857513496))) (node (node (node (lf 40134926082057) (lf 100063074762796) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 81373255860236) (lf 33538124849165) (lf 33538124849165)) (lf 68725987057693) (lf 3162411)) (node (node (lf 15944596496403) (lf 14362214486) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 129753378816036) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 1004418176631062564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 129756331606096) (lf 1614019) (lf 1614019)) (lf 7584161873) (lf 14228414548)) (node (node (lf 127005338443943) (lf 1062960569982378058) (lf 127005338443943) (lf 127005338443943)) (lf 53331750412305) (lf 16980353213) (lf 9298167903037351002136)))) (node (node (node (node (lf 1106053) (lf 9150422815860589019164) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 9395339272) (lf 3825541129) (lf 3825541129)) (lf 133605361377491) (lf 1056889)) (node (node (lf 86321394720907) (lf 917548) (lf 86321394720907) (lf 86321394720907)) (node (lf 925743) (lf 7305757406889440149516) (lf 925743) (lf 925743)) (lf 12987084341976450596896) (lf 3522881)) (node (node (lf 10268893319) (lf 122608700391432) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 8707755008982864412714) (lf 12416639129) (lf 12416639129)) (lf 136904835899593) (lf 107212048302096)) (node (node (lf 8191210140627507527822) (lf 860288695843356722) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8486466157489772093634) (lf 16980582629) (lf 783705503087034384))) (node (node (node (lf 2483101701) (lf 963862685005742120) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1044928579017981960) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121510330671253) (lf 3211529)) (node (node (lf 11745222795) (lf 1135043453861691436) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 8707610890496253411364) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1876131) (lf 3162451)) (node (node (lf 828750302635278484) (lf 945860934504169484) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227824150620029098) (lf 107764756545596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846266603) (lf 109962102112300)) (node (node (lf 15100813457) (lf 1044940129259290680) (lf 15100813457) (lf 15100813457)) (lf 114912455614661) (lf 16712130791) (lf 6862891440528599253016))) (node (node (node (lf 4764803079) (lf 900815587817930796) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 13288128520) (lf 33538124898341) (lf 33538124898341)) (lf 138003542139083) (lf 3359007)) (node (node (lf 3422724115) (lf 1116992771199991862) (lf 3422724115) (lf 3422724115)) (node (lf 1466517) (lf 103365099356196) (lf 1466517) (lf 1466517)) (lf 7315693605) (lf 3539297)) (node (node (lf 33537050976269) (lf 1044940126843371540) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198940) (lf 129755526299716) (lf 138551150198940) (lf 138551150198940)) (lf 16913375460) (lf 13087653934)) (node (node (lf 15369314469) (lf 1062957277017636932) (lf 15369314469) (lf 15369314469)) (lf 1695823) (lf 8255332443) (lf 6863008534118911098904))) (node (node (node (lf 79791760605869320014209028) (lf 12482723884) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90673421238057828838834188) (lf 6936714439023520940044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 139103322218653) (lf 3162419)) (node (node (lf 10182981046450943836164) (lf 15033303136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 107763280150566) (lf 135801968320663) (lf 135801968320663)) (lf 6912794663) (lf 3506553)) (node (node (lf 188431) (lf 1044940127917113380) (lf 188431) (lf 188431)) (lf 1613893) (lf 7986896947) (lf 15033983072)) (node (node (lf 8486285992611741450374) (lf 1062972121565462608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62127843385361) (lf 2105583) (lf 8264898035527627112476)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 765702099425329160) (lf 101716168335525) (lf 101716168335525)) (lf 8929188018558074372242) (lf 17249050873)) (node (node (lf 79174300680324) (lf 1008919572671741996) (lf 79174300680324) (lf 79174300680324)) (node (lf 925741) (lf 107761535320076) (lf 925741) (lf 925741)) (lf 1153045214564843680) (lf 3227973)) (node (node (lf 14429642899) (lf 1826824) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 129753781469226) (lf 136901614297241) (lf 136901614297241)) (lf 1117020816129425608) (lf 13087473688)) (node (node (lf 270365) (lf 891817741525762098) (lf 270365) (lf 270365)) (lf 8486466157489704943750) (lf 2040037) (lf 927820693310373904))) (node (node (node (lf 4630618117) (lf 1116985074618040360) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 1044936275599491080) (lf 102816082649227) (lf 102816082649227)) (lf 12618104422856248672278) (lf 3178765)) (node (node (lf 1140957193) (lf 900815590502498350) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 7674611236765148987428) (lf 12550824083) (lf 12550824083)) (lf 1892515) (lf 3342675)) (node (node (lf 101165808427158) (lf 860277698713649172) (lf 101165808427158) (lf 101165808427158)) (node (lf 1548349) (lf 8707755018878469062716) (lf 1548349) (lf 1548349)) (lf 16846250187) (lf 1597484)) (node (node (lf 417827) (lf 891817742196850748) (lf 417827) (lf 417827)) (lf 114362699792580) (lf 16577650871) (lf 756688303235072024))) (node (node (node (lf 11208351879) (lf 95665028186156) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 1062960569982205960) (lf 59927477723179) (lf 59927477723179)) (lf 1810525) (lf 3195173)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (node (lf 1515685) (lf 107763145932836) (lf 1515685) (lf 1515685)) (lf 15638241477) (lf 3211625)) (node (node (lf 85837127663781805736280076) (lf 860285396368900132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499769) (lf 115462009143366) (lf 499769) (lf 499769)) (lf 16040943791) (lf 13087719478)) (node (node (lf 30239724199943) (lf 14966898758) (lf 30239724199943) (lf 30239724199943)) (lf 131405666967755) (lf 16980598971) (lf 9150404799263056248856))) (node (node (node (lf 5033517067) (lf 13422362668) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 90169349013516) (lf 131403384971431) (lf 131403384971431)) (lf 1135028616763703452) (lf 3309875)) (node (node (lf 10537345173) (lf 1008923971792142422) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 7231952432688632627242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911047) (lf 3416479)) (node (node (lf 1319055) (lf 14966636582) (lf 1319055) (lf 1319055)) (lf 11953940565910645915652) (lf 2056435) (lf 113260637323342)) (node (node (lf 2751782949) (lf 1062964973599031378) (lf 2751782949) (lf 2751782949)) (lf 123709085524113) (lf 2056415) (lf 927827290380140572)))) (node (node (node (node (lf 1204363) (lf 1008892085954936860) (lf 1204363) (lf 1204363)) (node (lf 101166412513444) (lf 11006148616) (lf 101166412513444) (lf 101166412513444)) (lf 51132995624981) (lf 3187075)) (node (node (lf 1171471) (lf 1117009263874179116) (lf 1171471) (lf 1171471)) (node (lf 925713) (lf 8707908114877520871436) (lf 925713) (lf 925713)) (lf 942183) (lf 3211591)) (node (node (lf 7896026202252887867526) (lf 860277698176778252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614182553) (lf 103366441533496) (lf 136901614182553) (lf 136901614182553)) (lf 1117020816129196200) (lf 11275624488)) (node (node (lf 270353) (lf 1062954527366152242) (lf 270353) (lf 270353)) (lf 40136939708425) (lf 2072789) (lf 95667175669776))) (node (node (node (lf 10000375941) (lf 9150404808059149271080) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 12616957960) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1108007568553853078) (lf 3178773)) (node (node (lf 114909770817677) (lf 1116988373153480750) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 7231952429390097743908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990851) (lf 3359067)) (node (node (lf 6107144219) (lf 860290892853379092) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 129754989428796) (lf 68723570860061) (lf 68723570860061)) (lf 68727060930605) (lf 123156241842220)) (node (node (lf 1466531) (lf 1004423675799896124) (lf 1466531) (lf 1466531)) (lf 50033081278475) (lf 1693419988264484920) (lf 900803493190008856))) (node (node (node (lf 13356032135) (lf 927841584031383596) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 14093533192) (lf 7315234853) (lf 7315234853)) (lf 68725718605909) (lf 3326245)) (node (node (lf 14161207443) (lf 123159127523406) (lf 14161207443) (lf 14161207443)) (node (lf 1548437) (lf 114360215797796) (lf 1548437) (lf 1548437)) (lf 15906676901) (lf 3342701)) (node (node (lf 103914386137229) (lf 891817740586237988) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 8707800062571324244042) (lf 565315) (lf 565315)) (lf 7584211049) (lf 102265521045562)) (node (node (lf 88859811084653856798556166) (lf 13557555274) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1712209) (lf 68726792364093) (lf 10201464856))) (node (node (node (lf 13624254603) (lf 109958679560236) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 6789167508031340363788) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778327) (lf 3522871)) (node (node (lf 14295474325) (lf 105012755791880) (lf 14295474325) (lf 14295474325)) (node (lf 3825655833) (lf 7231970447087142141994) (lf 3825655833) (lf 3825655833)) (lf 1908841) (lf 3506559)) (node (node (lf 1269903) (lf 882810541734133802) (lf 1269903) (lf 1269903)) (lf 8412670170696942895236) (lf 16846315731) (lf 123158389456992)) (node (node (lf 7046766631) (lf 15570821224) (lf 7046766631) (lf 7046766631)) (lf 123159329751184) (lf 2023615) (lf 95667980976156))))) (node (node (node (node (node (lf 90119) (lf 9297978754052024352796) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 1062977068226936936) (lf 7046766629) (lf 7046766629)) (lf 50033618214931) (lf 1056893)) (node (node (lf 80999653353768227677749252) (lf 14362001452) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583686701) (lf 101164465455116) (lf 7583686701) (lf 7583686701)) (lf 1827023) (lf 3440961)) (node (node (lf 5838675991) (lf 105015708942344) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 107763548586026) (lf 8120639513) (lf 8120639513)) (lf 108807751456828358694338600) (lf 927831143100301328)) (node (node (lf 1826967) (lf 14966669354) (lf 1826967) (lf 1826967)) (lf 98531217785703672605851654) (lf 16980533461) (lf 702640709660016656))) (node (node (node (lf 7158066364012550996100) (lf 11274649640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 828755793682972680) (lf 1400875) (lf 1400875)) (lf 14295916741) (lf 3293443)) (node (node (lf 9731956871) (lf 1117015860944044076) (lf 9731956871) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 108861583835156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1925349) (lf 3440975)) (node (node (lf 10330428900450345598984) (lf 882810539720867852) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 129754720993336) (lf 32439015923739) (lf 32439015923739)) (lf 8255266891) (lf 95668450738220)) (node (node (lf 15100813469) (lf 909832140437930040) (lf 15100813469) (lf 15100813469)) (lf 44535120437257) (lf 8121147447) (lf 113259361976336))) (node (node (node (lf 1105927) (lf 9150593959243499175976) (lf 1105927) (lf 1105927)) (node (lf 4094009387) (lf 13153894408) (lf 4094009387) (lf 4094009387)) (lf 51133398212635) (lf 3424537)) (node (node (lf 114359947894926) (lf 963870383332311094) (lf 114359947894926) (lf 114359947894926)) (node (lf 1548467) (lf 8707691955289546227748) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3440993)) (node (node (lf 12550627475) (lf 1004417076045676564) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 8560226106682844512324) (lf 12685107357) (lf 12685107357)) (lf 138554371817700) (lf 136350381572140)) (node (node (lf 10773348921001831055364) (lf 14966882372) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1053955576127045770) (lf 16712016057) (lf 83570400264216))) (node (node (node (lf 79790579942186610048679940) (lf 1116992771199516716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 8707529812508821061644) (lf 59927477723173) (lf 59927477723173)) (lf 123709890977949) (lf 3244331)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437233557518980268054) (lf 6936741474914936373286) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7986815079) (lf 3375481)) (node (node (lf 8117414157133615939732) (lf 12819136548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 8707908152260916215888) (lf 1630403) (lf 1630403)) (lf 111225898279995991999184976) (lf 14362632278)) (node (node (lf 127005875314855) (lf 1062972121162809418) (lf 127005875314855) (lf 127005875314855)) (lf 62127843434513) (lf 9445872513899808129212) (lf 1116976278525575192)))) (node (node (node (node (lf 1138821) (lf 900805694897848348) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 1062926485121237000) (lf 7046897705) (lf 7046897705)) (lf 133605092909203) (lf 8657969249)) (node (node (lf 86321394720901) (lf 16643981356) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583686673) (lf 103363488743436) (lf 7583686673) (lf 7583686673)) (lf 141302345474257) (lf 3547567)) (node (node (lf 12282175639) (lf 108864469516296) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 8560226092389193351210) (lf 16711622839) (lf 16711622839)) (lf 136904835899561) (lf 89620398571544)) (node (node (lf 1318945) (lf 1004406082942500914) (lf 1318945) (lf 1318945)) (lf 7896134315035445444742) (lf 16980582613) (lf 819734300642869264))) (node (node (node (lf 4630585349) (lf 981877083783659560) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 1062942977795899400) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 14832803989) (lf 3260681)) (node (node (lf 11745222791) (lf 100067235512366) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 6936741473815424745508) (lf 12550856883) (lf 12550856883)) (lf 1925351) (lf 3195219)) (node (node (lf 87971199107220) (lf 12818939916) (lf 87971199107220) (lf 87971199107220)) (node (lf 9224227824150620029082) (lf 8560172059089269456956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906726091) (lf 109964249595948)) (node (node (lf 303139) (lf 1062954527768805432) (lf 303139) (lf 303139)) (lf 128107132035271) (lf 16712130775) (lf 8043483061248158040088))) (node (node (node (lf 2617368583) (lf 11677319212) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 1044943972181000200) (lf 24741897609229) (lf 24741897609229)) (lf 9224371956933029675210) (lf 3490079)) (node (node (lf 5570207763) (lf 113263120072776) (lf 5570207763) (lf 5570207763)) (node (lf 12685090981) (lf 8560136017098110894116) (lf 12685090981) (lf 12685090981)) (lf 6778560549) (lf 3162467)) (node (node (lf 51129237020685) (lf 1062954525352886292) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 8707773038774536716358) (lf 1564859) (lf 1564859)) (lf 1957999) (lf 95668451278894)) (node (node (lf 1026913085091496068) (lf 1062972120760156228) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 44535523139655) (lf 8255135803) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 954865381221548076) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 7231862344203410636812) (lf 1433647) (lf 1433647)) (lf 1135030266232520916) (lf 3195187)) (node (node (lf 10182981046451145187332) (lf 138553498501216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 108862791794726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040927463) (lf 3539321)) (node (node (lf 10551960966120767406094) (lf 1062954526426628132) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 11953940565910847266882) (lf 8255332435) (lf 1597552)) (node (node (lf 8486322021408760414342) (lf 14094426194) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62128917192721) (lf 2105567) (lf 783712100156801052)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 828752495148040200) (lf 128104447402149) (lf 128104447402149)) (lf 8929206032956583854226) (lf 17249050849)) (node (node (lf 85771571798154) (lf 113257214492716) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583670289) (lf 8560172032700990390284) (lf 7583670289) (lf 7583670289)) (lf 843877) (lf 3293509)) (node (node (lf 12282159239) (lf 120959097602056) (lf 12282159239) (lf 12282159239)) (node (lf 12416524441) (lf 8707908131370195288106) (lf 12416524441) (lf 12416524441)) (lf 1117020816129425576) (lf 10940022812)) (node (node (lf 6509830173) (lf 12819251250) (lf 6509830173) (lf 6509830173)) (lf 1646665) (lf 2040021) (lf 1008885487811002384))) (node (node (node (lf 2483200005) (lf 1134999473395957800) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 1062950674377408520) (lf 129205167055019) (lf 129205167055019)) (lf 12618104422856248573974) (lf 3260685)) (node (node (lf 5435957261) (lf 11677859886) (lf 5435957261) (lf 5435957261)) (node (lf 16308986035) (lf 93469494558756) (lf 16308986035) (lf 16308986035)) (lf 1990891) (lf 3359063)) (node (node (lf 101165808427156) (lf 1004393986301149204) (lf 101165808427156) (lf 101165808427156)) (node (lf 4094124077) (lf 111063291478076) (lf 4094124077) (lf 4094124077)) (lf 16846250155) (lf 113260637044780)) (node (node (lf 1351843) (lf 1004413780195098684) (lf 1351843) (lf 1351843)) (lf 127556839325892) (lf 9150697582724241866934) (lf 6715371531134182948888))) (node (node (node (lf 13355835527) (lf 837769590141796396) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 13959299080) (lf 59926403964941) (lf 59926403964941)) (lf 53332555817045) (lf 3227941)) (node (node (lf 12013707411) (lf 954873079682203720) (lf 12013707411) (lf 12013707411)) (node (lf 1515669) (lf 8707745998485074772004) (lf 1515669) (lf 1515669)) (lf 15638241445) (lf 3309929)) (node (node (lf 86322065875085) (lf 1004400584444756004) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056829) (lf 127556637229126) (lf 1056829) (lf 1056829)) (lf 16040911023) (lf 100066497790006)) (node (node (lf 56628003266567) (lf 990900782491205702) (lf 56628003266567) (lf 56628003266567)) (lf 131405666967751) (lf 16846315707) (lf 7822320290746845429784))) (node (node (node (lf 9597722763) (lf 927851479636181036) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 8560027917512914272268) (lf 131403384971407) (lf 131403384971407)) (lf 1826911) (lf 3359031)) (node (node (lf 117108525703317) (lf 1117010363386036310) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 101166478721066) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911015) (lf 3359103)) (node (node (lf 1564833) (lf 860285396771553322) (lf 1564833) (lf 1564833)) (lf 117111478853765) (lf 1990867) (lf 117658683834454)) (node (node (lf 31338833174565) (lf 1062972121699680338) (lf 31338833174565) (lf 31338833174565)) (lf 123159329751240) (lf 2056383) (lf 85769423519772)))) (node (node (node (node (lf 1335435) (lf 783718697226567720) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468516) (lf 1044925280483049480) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 46734814781461) (lf 3195139)) (node (node (lf 5301739535) (lf 117655261069356) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 6936714443421567451156) (lf 1466419) (lf 1466419)) (lf 942187) (lf 3162443)) (node (node (lf 1253401) (lf 1004392886252634124) (lf 1253401) (lf 1253401)) (node (lf 1116994424628641944) (lf 8707709980683172020280) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1117020815994978472) (lf 927848736896958504)) (node (node (lf 6509830161) (lf 1062972119552196658) (lf 6509830161) (lf 6509830161)) (lf 57729796874311) (lf 1876181) (lf 783705507516235792))) (node (node (node (lf 11074117765) (lf 8265042157312772997160) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 1044938474622779400) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9076798001593970114710) (lf 3277077)) (node (node (lf 87970662170764) (lf 102266795671606) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416606373) (lf 7305739405685070168100) (lf 12416606373) (lf 12416606373)) (lf 1990819) (lf 3539291)) (node (node (lf 6107389979) (lf 882810540257738772) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 8707908141265799938108) (lf 4094009373) (lf 4094009373)) (lf 110016824881924623630630956) (lf 123158389325868)) (node (node (lf 1351717) (lf 1044940129527726140) (lf 1351717) (lf 1351717)) (lf 12175328513094792527882) (lf 13872528070710259417144) (lf 10200907800))) (node (node (node (lf 891803995751956615) (lf 954863182198259756) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4094009357) (lf 15570108424) (lf 4094009357) (lf 4094009357)) (lf 68725718605853) (lf 3162407)) (node (node (lf 14161240211) (lf 119860995244116) (lf 14161240211) (lf 14161240211)) (node (lf 1351829) (lf 8560226089090658467876) (lf 1351829) (lf 1351829)) (lf 1876165) (lf 3285391)) (node (node (lf 121506572181645) (lf 909832139095752740) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 127556905664586) (lf 581699) (lf 581699)) (lf 62129722695761) (lf 13423370312)) (node (node (lf 88859811120682653817520134) (lf 14966931530) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 62127843434569) (lf 17249050861) (lf 136349643374616))) (node (node (node (lf 11476787339) (lf 1117002666804314156) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 6936741460621285212172) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778319) (lf 3277113)) (node (node (lf 7822122132367603810436) (lf 105013292728328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639543) (lf 7674692304856976687146) (lf 8120639543) (lf 8120639543)) (lf 66528037642313) (lf 89619861700624)) (node (node (lf 1564827) (lf 1004410480452206634) (lf 1564827) (lf 1564827)) (lf 1026937276495052932) (lf 16309182643) (lf 684626311150501904)) (node (node (lf 31338833174537) (lf 15571083368) (lf 31338833174537) (lf 31338833174537)) (lf 1008921229322158224) (lf 1958111) (lf 783712104586002460))))) (node (node (node (node (node (lf 155659) (lf 7379535384781250838556) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 738667307118723080) (lf 57728185999397) (lf 57728185999397)) (lf 102158438020455122562727954) (lf 8658034801)) (node (node (lf 9887652990688889487364) (lf 14630469676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385065) (lf 8707691942095406694412) (lf 385065) (lf 385065)) (lf 12987084341976450695200) (lf 3473729)) (node (node (lf 5838921751) (lf 105015977410568) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 8560172049193664806954) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 136904835915945) (lf 1008895936393117712)) (node (node (lf 1564815) (lf 1004423674591936554) (lf 1564815) (lf 1564815)) (lf 98531217821732469624815622) (lf 2072819) (lf 756683905188560912))) (node (node (node (lf 1089541) (lf 927833887449907240) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 846770192460890120) (lf 32438747504683) (lf 32438747504683)) (lf 14295916693) (lf 3326211)) (node (node (lf 11745239183) (lf 136347495825452) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357227327522) (lf 129752305074196) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1990885) (lf 3490127)) (node (node (lf 10330428900450345582600) (lf 891817738975625228) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399583387) (lf 8707908139066776682552) (lf 103916399583387) (lf 103916399583387)) (lf 7181262891) (lf 100066497314860)) (node (node (lf 10805780625) (lf 12819300408) (lf 10805780625) (lf 10805780625)) (lf 57729259970569) (lf 7986667575) (lf 123154966773776))) (node (node (node (lf 1006706695) (lf 819750793317302316) (lf 1006706695) (lf 1006706695)) (node (lf 3020251149) (lf 1044942872669356040) (lf 3020251149) (lf 3020251149)) (lf 104576584825608357357961242) (lf 3490073)) (node (node (lf 114359947894924) (lf 981884781841825846) (lf 114359947894924) (lf 114359947894924)) (node (lf 12013838485) (lf 7231970443788607258660) (lf 12013838485) (lf 12013838485)) (lf 7047258149) (lf 3490145)) (node (node (lf 12550627467) (lf 12819005460) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 115461874925636) (lf 16980091067) (lf 16980091067)) (lf 15906717924) (lf 136347495456812)) (node (node (lf 10773348923200854310916) (lf 1004423676336767044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1053962173196812426) (lf 1153058410315186360) (lf 1116976278525018136))) (node (node (node (lf 79791760605864921497911300) (lf 1135007169977434156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 6272631652368769122316) (lf 59926403915789) (lf 59926403915789)) (lf 139103322218709) (lf 3260715)) (node (node (lf 10182728842672787832836) (lf 14630649946) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512781245968695318) (lf 8707628905994274553894) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7047274567) (lf 3424633)) (node (node (lf 8117414157133615939724) (lf 14966620196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 129756465823826) (lf 1663171) (lf 1663171)) (lf 1990771) (lf 14362894422)) (node (node (lf 6715398561535624495238) (lf 13960208464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 62128917192777) (lf 1056887) (lf 756690502258327580)))) (node (node (node (node (lf 1204357) (lf 9298059818845317169180) (lf 1204357) (lf 1204357)) (node (lf 7046766601) (lf 9932275720) (lf 7046766601) (lf 7046766601)) (lf 8929206034056162730178) (lf 1056881)) (node (node (lf 702640716170477700) (lf 16912449580) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 368681) (lf 8560136003903971360780) (lf 368681) (lf 368681)) (lf 1153045214564941984) (lf 3178821)) (node (node (lf 14429659287) (lf 111063492804616) (lf 14429659287) (lf 14429659287)) (node (lf 101717107875993) (lf 8707800044979138199594) (lf 101717107875993) (lf 101717107875993)) (lf 128108474212521) (lf 107212584615960)) (node (node (lf 2214830105) (lf 882810542271004722) (lf 2214830105) (lf 2214830105)) (lf 8486430125394151096454) (lf 2072825) (lf 900799095143497744))) (node (node (node (lf 1409392645) (lf 1008898681950535720) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 11945787400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295802005) (lf 3293449)) (node (node (lf 13892968591) (lf 7822239238048180518958) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 7231889378995314442276) (lf 12282388627) (lf 12282388627)) (lf 1990887) (lf 3277139)) (node (node (lf 828750302635278484) (lf 14966423564) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227824150619963546) (lf 8707746011679214305340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906726059) (lf 1335340)) (node (node (lf 319523) (lf 882810542942093372) (lf 319523) (lf 319523)) (lf 128107132035269) (lf 16712130743) (lf 8264843990133075312664))) (node (node (node (lf 2617434119) (lf 954858784151683116) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 13556596744) (lf 59926403964965) (lf 59926403964965)) (lf 9224371956933029609626) (lf 3522847)) (node (node (lf 5570453523) (lf 123158724870216) (lf 5570453523) (lf 5570453523)) (node (lf 1548473) (lf 8707709969688055742500) (lf 1548473) (lf 1548473)) (lf 15906709733) (lf 3309923)) (node (node (lf 51131384569877) (lf 1062972117538930708) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 8560226107782356140102) (lf 1564855) (lf 1564855)) (lf 7449731119) (lf 107214061568046)) (node (node (lf 1368103) (lf 945864786217418822) (lf 1368103) (lf 1368103)) (lf 100949364644900102929465358) (lf 16980599027) (lf 7822239225953552613400))) (node (node (node (lf 2885787659) (lf 102262098051116) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 7305649320498383061004) (lf 3154468903) (lf 3154468903)) (lf 1008927827197329564) (lf 3227955)) (node (node (lf 10268876947) (lf 16643981424) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 127554489745446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638257863) (lf 3187075)) (node (node (lf 1319067) (lf 1062972118612672548) (lf 1319067) (lf 1319067)) (lf 11953940559313576148996) (lf 7718199347) (lf 16644595832)) (node (node (lf 8486322024707295297670) (lf 14966997074) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912858284177) (lf 2105535) (lf 900805692213264412)))) (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 846766893925957640) (lf 128105521160359) (lf 128105521160359)) (lf 1744981) (lf 17249018081)) (node (node (lf 85771370446980) (lf 1117005965339246636) (lf 85771370446980) (lf 85771370446980)) (node (lf 335889) (lf 8707745985290935238668) (lf 335889) (lf 335889)) (lf 942181) (lf 3342661)) (node (node (lf 14429642887) (lf 127556167467016) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 107764085456946) (lf 16711622825) (lf 16711622825)) (lf 1049465172316979368) (lf 92369915838504)) (node (node (lf 270361) (lf 14966734898) (lf 270361) (lf 270361)) (lf 44535120453701) (lf 16980418773) (lf 79172353753104))) (node (node (node (lf 4630683653) (lf 783718701655769128) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715851) (lf 882808885621522440) (lf 129204361715851) (lf 129204361715851)) (lf 1108007568553951430) (lf 3293453)) (node (node (lf 5435957257) (lf 954858786031042606) (lf 5435957257) (lf 5435957257)) (node (lf 102816619585683) (lf 8707628904894762926116) (lf 102816619585683) (lf 102816619585683)) (lf 1925315) (lf 3424599)) (node (node (lf 1269787) (lf 860280997248581652) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 8560226102284798001212) (lf 4094124061) (lf 4094124061)) (lf 15772246187) (lf 113262784528428)) (node (node (lf 1368227) (lf 1004418178241675324) (lf 1368227) (lf 1368227)) (lf 127557309112516) (lf 2039929) (lf 9150341748868272947224))) (node (node (node (lf 11208417415) (lf 900819985864507436) (lf 11208417415) (lf 11208417415)) (node (lf 4094009381) (lf 1044949469739221000) (lf 4094009381) (lf 4094009381)) (lf 68725987057755) (lf 3260709)) (node (node (lf 14161191059) (lf 963880278936961096) (lf 14161191059) (lf 14161191059)) (node (lf 12684927125) (lf 108862657576996) (lf 12684927125) (lf 12684927125)) (lf 1941733) (lf 3342697)) (node (node (lf 121506572230797) (lf 882810541331480612) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441222253529727008) (lf 129755660517446) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16040714415) (lf 107214598438966)) (node (node (lf 56628540137479) (lf 1044943978019749958) (lf 56628540137479) (lf 56628540137479)) (lf 8781650092566125297806) (lf 2072701) (lf 900803495874592792))) (node (node (node (lf 10403029131) (lf 963880277192015916) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 8707601870102859120652) (lf 855780147877691534) (lf 855780147877691534)) (lf 794719) (lf 3424567)) (node (node (lf 10268876933) (lf 1117015860944175200) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 8560118005998136262698) (lf 1515577) (lf 1515577)) (lf 16577781959) (lf 3383707)) (node (node (lf 1826977) (lf 1004400584847409194) (lf 1826977) (lf 1826977)) (lf 954873085387358340) (lf 1990835) (lf 119857707090010)) (node (node (lf 22542605918217) (lf 14765514844) (lf 22542605918217) (lf 22542605918217)) (lf 1008921229322158224) (lf 2023663) (lf 1116978477548273692)))) (node (node (node (node (lf 1597579) (lf 819747494782402600) (lf 1597579) (lf 1597579)) (node (lf 127554691580068) (lf 1062939679260966920) (lf 127554691580068) (lf 127554691580068)) (lf 51132995510293) (lf 3219847)) (node (node (lf 5301723147) (lf 1117010363385823276) (lf 5301723147) (lf 5301723147)) (node (lf 32439284424723) (lf 90169885884436) (lf 32439284424723) (lf 32439284424723)) (lf 942115) (lf 3260747)) (node (node (lf 31338296188949) (lf 860280996711710732) (lf 31338296188949) (lf 31338296188949)) (node (lf 1531963) (lf 107764488110136) (lf 1531963) (lf 1531963)) (lf 1925227) (lf 963877533915988008)) (node (node (lf 794657) (lf 882810542673657912) (lf 794657) (lf 794657)) (lf 44535120453641) (lf 1135043461781422292) (lf 9150404794865009737744))) (node (node (node (lf 13221601413) (lf 900812291967615016) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 1062952873400696840) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1794139) (lf 3293461)) (node (node (lf 936836693155233932) (lf 7822257256844736544822) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515699) (lf 7674674287159932289060) (lf 1515699) (lf 1515699)) (lf 8929278100447367282850) (lf 3318163)) (node (node (lf 10537361555) (lf 1004410478975811604) (lf 10537361555) (lf 10537361555)) (node (lf 8389107757) (lf 7674737355146901635140) (lf 8389107757) (lf 8389107757)) (lf 13429734148749317144620) (lf 10939662380)) (node (node (lf 10773096719422698307588) (lf 1004413780731969604) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12175328519691862294538) (lf 1693423836756508728) (lf 927825091356885016))) (node (node (node (lf 40133852209157) (lf 963870381587218476) (lf 40133852209157) (lf 40133852209157)) (node (lf 7315365933) (lf 15838576648) (lf 7315365933) (lf 7315365933)) (lf 68725987057749) (lf 3211559)) (node (node (lf 14161436819) (lf 123159530176596) (lf 14161436819) (lf 14161436819)) (node (lf 846777896962130068) (lf 8707800041680603316260) (lf 846777896962130068) (lf 846777896962130068)) (lf 1876133) (lf 3441009)) (node (node (lf 121508719730829) (lf 1004413778584485924) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 8707908148962381332554) (lf 614467) (lf 614467)) (lf 7584194665) (lf 109964249923656)) (node (node (lf 100617059377319) (lf 1004423676739420234) (lf 100617059377319) (lf 100617059377319)) (lf 44535523123217) (lf 16980484317) (lf 8265123213309972791320))) (node (node (node (lf 11476885643) (lf 1135017065582231596) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 93467883945996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843423) (lf 3277117)) (node (node (lf 1237015) (lf 122605478772744) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 103365502009386) (lf 66524279136281) (lf 66524279136281)) (lf 66528037642281) (lf 107212047745040)) (node (node (lf 1826971) (lf 1004413778987139114) (lf 1826971) (lf 1826971)) (lf 1630279) (lf 16980582643) (lf 6715299469142098378768)) (node (node (lf 57727112241161) (lf 15839256684) (lf 57727112241161) (lf 57727112241161)) (lf 123159329702032) (lf 1958079) (lf 9297942725255005323292))))))
set_option maxRecDepth 524288 in
private def p16904 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a34345467b8d1a19ea0b6c6c902d91a0636486a68c8f1b2432340098d02002232dc6810cb518e634086388c631a04318461d8d7e187231bc6bf0c6d1ac635f86b08cd31b8433446b78dd21ada326c6f70c99189637b86248d771bdc35d46b58dee1ad2351c6f70d4519d637b86748cff1b7433f467d8dba19f2250c6ef094111ee377847a8d571bbc35545e98df617a2327c6f90bd1193637a85e889431b34250464b8d9e12820b6c64d02d9189e327816c8c4b192c0b640098c4e002230ec6250011186630e800888f71864004444788f2111a219c47b086510d623d843487a311f41e843bf86be0efa203c361080d2ffe23b848697f70d8c5ff4bf1833e2fc25f5c21517d52dae1b18b6a8fa70d8c3e94bcb89062f2a2e9c34d0ba52f761b48bdc8c27134c3094bc58a4e2f123d2c3670f492ebe1b38bae9723132c5c84ba9834a2ea25d8c36717612e9e1b18ba6970b0d8c5c2427986a209e213fc35104fd0f6624283d8847306e411c423d837208f211dc1b904750dee1b1837a86f30d8c1bc444d890211321bbc36306ed0df61b1837c87930d9c1e443c386ce0f0a1e0c36707810bbe1a782ee85e70d3c17942f5869e0bd2207c369081d0cc61a6833086570d341954329869a0ca20f6c1b703d907a60db81e883df06dc0f7423f837208fa208c3690821079e0db81e687230d941c8443d890610f221dc483087510e6241843885db0d3c17642f1869e0bc215dc1bb057509060dc824087270d941c9438f86ca0e3a1c5c36507150e361b2838c878b0d9c1e243c786ce0f1a20ac369082910de2418436891f11fc247445189021142227c481089d124623f849097e70d945fd431386262fca603c4db17652f6e1b48bda950306e45404b8b89062e2a5c7c34f171d1a6e01f869a94db01045364c058246191636286e90c8909ee0f381ed09ea09ea601cb7303da13c41da46b98d921ae233bc6e90ced30060d380c497ff13641be4bfd80b60ed25fdc05b09f20e4a5fcc0ad015600921b8c35b06e12fde00984a901312fd6258801903d52fce1a785af021a0bc25f8c4770c22121a5f7c467091d2fb6251809897d706d42788bb7001607b25f4c13d0b9a100c2234be7834e04aa245c47709152f961a7810d05d92f8e36286e78dd21b9a5f0c477032a118424347b586060c1417e87b4977f13c428a483b89c22efa320c35b006e03a432083708f6f20ec3db480b97c2202c19a87f697c30cf419b8870865b0d341964bdf82de05e4095483b86020bec41d47d380860df23dbc7d305f21eda5eec0d708292f6e2408483081d0aa60d982a88ba7174c196441386d2104a5ecc6d50c5f1afc3174a91836e13c40f4432f869a0cba540c537010208fa13ec35104f929f65408a7d04922a42540c25f048a2a02581c25d16052f5e262850497ab09e45e9c5550aa612fa5e8cbd116920e845a04bd1874e0e6c5aa4a63950a04845314bcf874e13141b84bcd91ce23c422b88ea9797043c21c4bc9869a15cc2bb8330978700cc5e14bc782de05e40964bc5836201cc1184bc389920dca34ac6bf0d292f060b78179026518fe35f863e8c831a5c3408640977f010c04c4b7389f22dca5dec60506ad2eee2658523036201bc5c8822f0cc61942309c4d5099e2b522e7c5cf0c261802335c365090a120c1c941cd8356073209ac073045d031e377866a8183031c0b980c0826304c40b88134977318ac3484bb789aa02625dac02d06dd2ece01e80988f4b01ec1e146f38906044c012813f03151b0e1f683e10f49192636186f30c91174608781328b9f17442e784be839b029c0624099836a073204ac095001a02620f5c1b703d52ec603d83c496e706dc5b94baf80f60f1a5d6c6890d8f1b243634bab807603440124ba988fe11a42474ba780820de20e2c4c703892e960d381329747019c378c6530c571bc4315453d8abe14f25d0c3f309252e7e0d6865103892e760d681c4973702c40494b998db21952321c6b50dee190a5cbc20903852e56102824303852e460d6803117211b8e047815502b2062a36cc6e30db12e4e10281c29723099c0e34b8f8b66046417846218c421b645c6c55f0a7d2e2e2d9811908712e260758b878cae18f636e863c8b8317042e18600970b00fc1bc4b83824a16f45c0c6470d921baa5bfc17302e209f42fb82f296fb040c2d282e916f716f433a86f70dc92de65bc825b04b228325bcca0704c2287a5bbc079011d124e23f849281a70d9c0694a758a421502069c53701020f12068c0d301a2062a32eca750cb92dd61a8827a8d3b0434185812a87af12141eb46998dde1a7230dc61b0d3129d637786d094db0d8c53646638dde198a357c10f0315188e31186ae8da7139c1c2461f8c3e1b4a34dc4d314e919c631186708cdb187c34d465f8cbe1bc43364a958de2197a53ac363075e0de2536c4dd085e0df213bc35104ed152e2a58a6d09a629d2337c6ef0cb9199633786e30cc9152e26a84e11529044e0898117004915262a584a50a91045608a811100490426085810900492dce02d81ec96e3096c12c824315012dbe571826114e52c0e13082471605236e2b18561164d233e1cc83a71495070e0d681c28f432dbc46d88cf07da1e8246dc3e707ba236a5b7c8eb0f520fa4468474b8e960a2c3b64b6d80a6015c0c54b6b807e0df25b4c19f06ad) (q (ReplayFast.packedGroup 6 0xd440f381e9002e314a06ac34d069e0a8c353895d1242035400b84e38aee0aea06ac921069e0d440f381ef03e2138c06a8957139627c448d81c0838b012c090806881ab0d341a7835103de12bc15d80d503ce07c40018baf12021f744ad89cf038a2502480c96d13e625340e2c039038a107460a47dd869a0d3c1a881ef095e0aec06a84e303ce07c4001890112c224cc20e803706e21f743484901807207145cf890092432ebc1a78351131e264c4a9899b007224840f381f1038a07c4273891a924324842568039069a0d4400a8241120625d41048b9f049e070a490c039069a0d3c1a881e903de07c400a8903173e070c127892093e3255c4e5898f04ca0b144d7495d917a263c15f82c5133e24361a989ae917b2ebc48746a7869a0d3c4e4896b140a266401c80030aee0aec16589f1057e0b14064894b135626f420e8265038e196431f80e90242245a151c2a313f5188603c824085470a8c45e89c313fe188401c8baf120207c4353890d0c360e644a8c68f06dd240601c8901175e096c0e186530c3e157c281890f87322742353cbaf069e0d440f381e9008a0054256890d121e0f141cc83cb0d4d188612d862092032ebc273890c8c43148401c81c70c42195245ec90105472ebc1a6834f06a22e9c0f8820903ce07a44ab895b12da011400a84ad09c600b41d3824112a20a844ae83c507961a9c30d868f0d910a86291835b03660d341a7807306de1a3c250847b05460a8445e4ba7989e259401589ff038a2e7e27383a1123524c61a68351123f14dc04082409237194c3eec61f0abe140a3cdc4dd0f351f3632881c08f3724444b885ef069e17ec3cd891b075e24c45368947123e171c4d381210f9a0bf43ee491f9262247c1098b9f12c9247e1a7835103ce247c005837c973f27ec5368947072a08242638029175e274402584e718a21b5c0e285030cb218bc14d806692372ebc1a6834f06a22e9c5c283790016003400780270086079c0f781f1095a12bc27882410576246c4fd89d112ca251c4c1899506ba012c0d684c700de032c4f3c47b173d1e6e0ba818706a203144f380b70f360a2c3d446b98d7210d2607cc0f0cf1314e25782ba9263060c0ba812d008224c41be4c51805207c4318865b00d204844d38213038a2592627cbaf13a124c60c1817501f204b2378c6f10385247e1a7891e925301a4316863d01d11dfe17e877e924308e44ba491f8b2a0c7248dc34d06a20904498892711f6246c48f83a100960f140e283cb0ca2186c353491f926224644938921125223ec48d891f06ba06cc065804b00e60714626c61d0cb12ebe1a78351173313e402d81ee96d712b400a81ee8ccb14b45d744cb8996071c5cc8a7481bf13742148b6a80070d341a780df0afa0aea000c001000608c433282aa988f0d341a88c4698970bec4324785817a0974059878498130d341a88c08989301bc0444c4780f208e25c3c03501d22e1c5ce4bdd8aea2f722e4c5c90c9931160dc81b704f1310e01a81be8b2f13745c245858b0a165c5e94c418a5e150a61fc10f0259028e05180a500492ffe23486170ded28ce2d3810705d11b2e365820f04062b0a365ca33040a285233dc48b187a19ec3654bab822a009415782f0832b01e40dc8baa82a701e404b413b832a04ec22c815317fd04fe17f813e987b0bfc08185a505d129a6130825b14d130ee43c87c31146218427e86e885cb19dc1724b6f96de096c12c8a989873046421e47b188ae1ec261bc199024930d62d185b890bf040c082885e827f040c61a40dd827e058206dc0dd01b6062a61ac609180706646014c338016005404b4c31869a050c0c54c2f81ea04b2610c1071841147603c852f0479146e28d84a30a3930b602481dc9847155c6114c2b84ee060417a4c29824a191c33c4c27823210ea612cbf904f9308e057827c9843169c17346a98c4e1aa260ec1df04f209dc2fb8c1c983f077c13e8c1d83020bca2f4c0af0bd1306e0e784fb0441306601f8bfa982f05ec0624c1597d20dc2248c615092119a630a86688de702343794141827e05040124c13839e0882322c10f0875049e2458645024d30463448c0f8d8e122a606c651038d302e2f8832e981314bc11d46af89061aba601c48b0c8a04925f7c27704fa154c11f4be98cb61a5a5eac1a7177606040954bcf8702169c08384349777069c05e4bb5821a0bc25d0c2b705d92e560b98181025912460d2846b09210e4627c839096ff099c5c88b990a811a1e0538b748cd311ac37b46498cd21a1a0a9c64902a512265d6848896fb01ec04b4b7783522e823dbc47b0d1d1ed60d5848e8df70fcc37cc1ab09251bde0d2848e8bd3155c5ba416d82da17a2047cb77011e02ac13b46e380761b8a13dc1b704f51bd60db8c028ddf0d445ea44878c12121a374c2ff16f91b8623f8bee8dbb11e45f446d3805a2f3a367c7b50f6d1b361338bba8d930d6c5da41358a4e04d235fc17516fd1a9e1ae86d2838b06b40e2468d898e2e52152c1b3054906fe0d681be845b06c41164231836208c2117c1b1045d122623b8488870f0d741c341dd835e07720ecc1af03b1076e0d781da877b0d7c1de41c1835a0702115c1b10455071e0d681c6855706cc15542a783660a9a1b7c35b06dd0db61ad836c86e70d6c1b9438586ba0e121e7c47d079d189e34686268d17) (ReplayFast.packedGroup 6 0x105c217842705420b7c4ee8527095e270422084ca895f149c262803306e61a3c34b86990cb612bc16e868d12c50b7e4be897f1302261c262803308820dcc34786ab05be0b2c4bb42a1884e10bc20b88fd120a0a844e089bf138e110429084cb895e1a7c31182df05962642150c9fd0542132c16e896889970d6c5e1826709950a861ad8bc30d261b6434b86390d1e1a6401989fd09860a844ee490d84ce0b744af42a180e2148425783bf0542099c484c2dd12c50a8603882a0920f176c1348a74920b27f44f28a0313ea273422084c500660dcc34786ab05be0b2c4ce48fd884e10bc20b89fd11fa0b744ac896912c6257c262803306e6240e220868f0d560b7c165895491fb27f420b842f084e23f44e28031098e0dcc265c4c7099523f601884c704c623f44d889bb136e26d422083730d1e1aac16f82cb131923f626b85e1188123ee24084850f4922fe373864e909f037c23f817702fe1204536884e8fc7178c23647e1817a0fda3efcbe30b791096212886c8a6f177c23f8481085a11b2265cbe9099502062408485010214dc1e4479b890212141e183c1001a12941be44638dce16f20f2c1e5097d11763cd845d0fbe118c3f0445d88b211743f146f18de201aa457c3a7074227144e9838d0716002c25183788823120c240841090db15d45ed484f82c211ba208c0d708211f7624084850a5b14b41e047b1836e06d410e439180b60e423d7c47708be121c3d6cbe30b71174e1a385d28f371eb43d887ae8d4f0c3c179465f80a2076a257c071095d1716277838e8937098c24d444d8802114c226855d8882237229fc52f0a8d126e0a58b89038d0ef62ae853e853f01c429083bc845b13a4616422987e20e3a113ca950c3107062d98c38800f033c1558227038d000600084970382194433180c7000d000615380010ce2195c0df4007854e0a9424e8007046107464e181d112ca133401c84170452196434a8372845313343cd41d183a2270a113c0c70ca107661138651173a125c24a82a90cbe0762113c66f018e126a0e8c22d12ca0a8c49681d1044e107c4a3422793ee057c1a685e3069507460e88c4712ea089c1678978844f03541a7835105c622bc140885c83a32654121822701aa0d341a8886d109e0a7c11484cd00720d6c0d781d103a6279a113c34d069e0d4445f88af044e21722cfc3730d2e196c0e342df819e0b7a271c4cd099700e40e342df8ade101a116c9b9125a259415189c305be265401c84cd0d4e195436c8651018e198c3ee822d0496311c49b422d845a24dc26584e3129a147c25284b50a822e342eb894b0b8a167a116c32111f608b4115849d000e0aaa47dc26f01a91f7601c84cd0d4e1944063866301aa032c3ee824b06420aac24e88bd84de08b23eecc47130519ce22084068937076424d82a885470a8c31fc2c912c90a8e15184cd13850a8e00180d50596270c01c8673054624ac48c80cd083a0afc49181f5173a196431f80e9024223ea3cdc0390d4f1a9c5ce42a38546006c00780928ce70b2c4a3879b1386035401c80b103ea2e7432c862f0ce624423e5c0c905451eae00d80968f370afc4d346d1899e144a353c1f301a919ce024812100c9138e1a683510c41132e1a683510a5e1882257c441077d0be61d484e70096140c03383e507090a86044845d14e9081e368850283cf139c28140ed8bb6132a06ac9710f3603540f380ed05b60d4c4dc40ed83ce270c1a783511522085c27881ef002e0054022800b03e208545d782a1128e00e42668b9d0cb218fc3178207095e03a407680cb02920a8c17c8902840f0a8c10384af82422442151c34d069e138a103c039099a2e7432c862f083e0a8c488820705f2057c16f42f9840e019405880908547275448a839b0fb90a861a78351152208544b24211805a0dc45dc8066840f01a4032839b0166249a0f3c34f06a22a4410b89a681ab1e6c4b881e701a907a6108802d0d2e1a44318861f00d20bfc5eb41e793f60a8c0f3820703ce084c0f882f9175e0d341a78351121e1eac3e5802d0d4e19cc4d1897903d2139c02580670162024c00a801b00f607bc4d284a3095a12bc15d898b0542151c4d64673975e243c3d581e704261f2c01681f10ce61f7409082dd05b20d4c49d46a78392079a0f4c9a31246012c35341e7869e0d440f3800b03d11f2e48282d906a6241a0f4c34f06a22fb40f447ab8f5600b401b82dd11f91eae318869706dd19ce16c835313650be61a6834f06a208ec5b5823885470a8c4e484c9140a0b4c17c8c0913110be615189c9175e275c48b839b005a125c4d5891703060d340ba834f05920b6416e8999137a252c09583210242032c3e582ab05f219cc31787dc8547060c1a6817502fa0d3c1a884c3098a272c484820703ce07a416e82a3180e005425682d305b224f4095898f124a0584120899f135e04840a5897b06421eaa103c213133e0b6448640d58f36035410384c7098a255a103c9c9099a25aa06ac9fb12e21e6c06a82070b1e1522103c9710f36081c45e89c2840f25c43cd80d5040e0c762cd8548840f25c43cd896501aa246c1a7835103e2081c10481e90546241425184af1212240c16a831d0b3e23f408e85df0196245420f86409237246c3cd89c292372594480c039173a196434a836e8fbb012c03446a78166019a151c34d069e))) (q (q (ReplayFast.packedGroup 6 0xf2403345978b32137c56785f1106a165c19c8821057e0cb230fc1a302c11876147888a87a70f4c5d84597906a0ce441081430b2d185606382aa8ba3083c50f45698be215a445482bf065a0d040a187f48b6316c412f825d14ed16c65358261159d157625284a30ab9167e0d180bc8b2f20d41a087e68adb1b942dc456991520ce4437455d84e607ac00a823c865717c4195832d04e601fc11e40078ade001a093c199024d0e262d883888ab71324483425180de0942237c03708dd126e018849a8a83180c3d741c5899a071229ec03306e514de2648a74890f11dc24345258c121ba2117c255045d147e015865a845b07fc11644f3821a1a9a0d4c1a90ba1139e30a86e083630d6c3694135836204d226cc61116d1109e2138bdc8977095c1218afc816b02d405b8a06893f133420f81c488eb1b2c100820d143908be0378523045d0e2625e84bb022600941c4843a88bb16cc613442f89a62e12173c5a505cd109610d84d50441100e03c807516e90fa60d08c2e878712c42548512877b13cc1c743b18bfe17dc241811708760e7602a818a87330e641f483e70f510e663d383eb11d50e5e26f820b0d950e0e0d180a503150dc61cc8371072e0e841c1437187320dc4521839d148d0e661d8839707320e0a1d8c37114810e661cb83a9167d0e0e1c18b44872f0e941d3839b169d0e0e1d4839f16850dc61b88a57073229221b8c3a3072e29321b6c4850152062a108c1970245071601c859e836701e411f40e183422f54046808b021204aa042c29305361e52040c44d06ba05dc0bf8481090a13ec1088425036624bc4f78085005e0384265816313f205340e2836d13ba02041e187dd130a01b450081b104aa022440b8811070618ca1b6c441102d071624188148367084401f84dd06fa084406f89f911f6277421289ef0882113420b842f129203342cb8395122600a40d984970986131c2038a0112ce1acc60382d30c6207c40e289a88367084422688fb13ba10944f7836d06ba030c1b8856d0a4a192c0d681b312ce0b244cb4371842210bc4a4844d01be27e447d89dd084a27bc22089130052012c2cb839506da1b5432c80cd082e030c23a8371080e1acc356820f0c6219b42828503038a0e1c2d186070b72156c45f4371884a27bc2b68569092e10bc4a480df13f2030c0c2817708ea165c1ca812d122600a410785050a06181c2ad864f0dce16e45ce812108ba259a1b6c211084a27bc2178949019a105c06f89f911f6277422686b106da127c2cb83950c5e00fc1ae8913009600a4107861d00ce01b45cd436d819a19ca108c44d06ba030c27d83b1138a1314108808505be25241b6840306e224bc4b38a0113de265c0d680390ade0ef42508950895f1e944ee43bd8a3e14841de89dc86e30844165894885f311fc24283fa842311341bf84fb076a271425783b1098a00dc1b886910c3e1a5c318868f0c3600dc25784c5089a244c107821105f227a2257c4d9082e12ba26cc4d9083a271226cc4cb082e21b44fc841b13dd117623f817702fe120416c859b02ca11721fbc47f090a0fda237c41d06e50f26337862886db252416f808513fa120420183c912c624743328a6d0a6e257c4ac8969098a1064481836c88db01e411e4445883215721e4c3c9129229b44e243c9879227f426389008807109c20843c9840a27f21e0c4d917090ef6240848500f60f221d8c39913890b7e16e894884a309440a8c15101110216042894882cf10844364085810a0b744b340c389d2139c226408582ce1f744fe869f0ca6187c32a86d9040a09642638167010211fc2428085088a24e44a785230abe0ef42818945072a0fd2042c9fd010a030c208869f0caa1b6432c869504b200c42638481090a1e6c1e0851f171a280c4fa89cd08320dca061c69f0caa1b6412c84c7090212141e0851f171a105c32c86950062131c1b9842f139902164fe80850856020c4fe869f0caa1b640c48259098e11fc0bb8481090a0f0c1e080150a3e12b433582df010627f40c4847f02ee121406183b10f422e344f540858d3e195436c86590c6e096401884c708fe120424283c308de11b41e0806d0292175c28f8085016202d41fd853d13d5059e4fe847f0902059c4a48403006214dc12c869f0cb218dc216854113ca11bc0388149011115064fe84c70062096434f89dd0a4201c421685408d3f00c426382591725149e27087d28807059c4a484030a6e149a153c0c7054d149e16e896e880725240b389fd085a149c484855f090612041308899113a100c450454188fe120432c86550c6e1b6404485410292175c238469389d201240ff81da8cb7131c5cb41e9874e07a2311c52f047d149e2118410899711fc24084290fc6213a222c483090a13a4273893517e6250a202c6a9079d0e0e202838308f5110e222844302d908460258399098a11fc24283f701620842226c483090a25cc5f989d2854301045fd416785422524536816713f10b7e05e83fa82cf0b7c2f98167089a12be43689ee889b1064226416790da020c2f9847f02ee05fc24089c108821134472845f08c223a440b81670bc2273444382dd04ce256216fc86d010627644ef89bf083212bc4f2847f02ee05fc24088dd11be115c22c88e105be204a257c86d13b2277c4df8419121a220a16fc5e102cd0a864a489f913fa) (ReplayFast.packedGroup 6 0x14172c2e514a10016327826d0056070c32886590cc618bc09a89e1000908ae287864f037a087c1398b1303e2143c327826d0aae06f410f82730762077c0e78223094a2ec418a83db0d9e193c2ab826d05ee0e54260854d0dbe1014015822b03862d7c3658650880b1304192ca5305cb04d433187cc8457193c136802b0a3e194432c86630c5e04d44f18005853604d4081879300ce065c0028047045610141e7832505ca1a921d8c66b0762143458743b18ac60ec4530466b894a13042b0865f8abe295c586802b03861944331813517622d62286c4a514b22d94015868d0ca2198c09a869e80c30184467829300c10fae58a8a2d074e2c221efc4eb0cbd066e33684fd16c1018626f80b5037a0fac3cb887b0512066c4298557112a0f7c0308223043613ec28681cf03be229c431860b0b4a0bf4374866b0f8a228c0d4889d16f628ca030c79710f6155c1fc80608fa71a041e840618aae2254030878d862a1f12030c3df00c229521f5c64f0aae0fe426f80b5037a0fac309c4d104450fae26f80b507d606f4268821e87d720740de86130cda13f432785570f1a0fac1ee87928f1b085c5b046cf85361e32309c64f0aae2074286821f03c20ef426e83708b6305ac21a4397817a0e5c060455d906e1b5441844d3962a134c584454b94be2d2c1cd8b568a172c2c1d08b1489bf0db405a824304b610940f98203145a1574511442586da0a4c420436d86da0a64445436d8aca20c211ec7890b6220c414b8796840f245c02d8557077902d63e98207016a128c11e836d084a24ac27d84d309aa143c5bc890307aa09cc47d88b30736152c409436d847a1e2441b836d034e06ac26f84d51206157435f86130a161b3a309ca691589142e41b85570a160fd226fc78906da069c41b84df1206157435f87dc847b03043c4879d084a09cc0e58902816b1f4c10384a50946249c212892b09a6135428780b507aa08f4459846d124508f626a890c816b143c26a84d3094a23f405a823d0c261e7211ec1f10982128c2ab81e104e60e3c48288d3123a0e94025823c9257072c111479d85261e72493c20712330a4c48c47dd92321f742c986ce924b015c0f64799834e1e62491c90511a60e6c48e4907920e092457b8a25074e2bca483cb27146a0e9c59049039206241a2a5c2610a95248614088b491a7234c56a491d9562092456c48b9852622e247dca6f04c22b623c4c2930f11184e26984a5018211b448288fb1166184c1d288d384922aba459c293116514ee29d88d29237286c56d83a515a5184e3098a1f074a2b7a41bc293106d2456149891491670a044594919851e210241bc28f050220da48bc05b03d52456147883e80d72ee4035490f943607e4554490d84e6242205ac0b7016a09cc482490995c6092455a4907956e091c53b477d81261a4e055877c8cbb13a4349865d0a0502d605a80b708da241650f82491425240e130824914cd23f656f88fb04c209cc2368a7091f72b7c1248ab2919f0a443d448bf94ba233c52248b985221e8a450c28111711e7614882810f391e26148828f0f110f2601483c890db2f4452e43278aae0c9a3f1c1a30f330fd4062447587f20dc21cbc1ab07e9081e10384df0f321f4c1cb446386ae118c3424397894617dc1cb82230436143428784d3114e21ec23a830505fa1f144318bb5021a077c161885302560a240d3879688eb285455d87e3074a0f5455f4397906213441cb847483f72b840fd8aa8909f02a41f780c4909b0bdc18b8309062a229c43187c50c1616940cb83570d0a19dc3738c3d039e087c27d85bc906b0fcc35847e395761f8c50a43b1816e1e42193c3bd0716005405683b117de0c9c13b43d587aa016c1c748258532208a40ec29b0f1d1e6626f84d10f31205e50d8ad307362b5a409c81315a9205643e828b05fa212c0ef88569027086c50f839b074a2b6456f83d500b61712408c30510f91f9e145884c8fc70e6c55e47df85fa1ee23eecac50abe2b0a3cdc8270f36208a3e9c2cf040d1ac60d584a50946073435847af87e607323ccc79915c11e6e1c0882a8f33157c5714795832e1aa23c5c2990f651e1e14c881e8efb01e413b46e1980a122a36fc29b0ef91b56145829910391b4e0cf86a88d97198c09a436d86da1ace0c080bc8d63031405485588d5b2fc45d684d88d53184460884d88d4f2f64033469f97622d6a348c28b109519ce14c88328cdb0a6c3cc464f85160a6c3c54207840e193a335c7df0915199608c81df05e513ce0ef84f286db129425185ff0b2e02f41b680a70ab1196e14d87908c9f137c2688ae08ba316942de423d805a08f22d8c29b05321e1a2b2c299104908f60338bb90d91087630385a50aca16f437386de841b029c13b4207894a13ec10385d10abe193c12f824909be16c455c8aad00f2083411e8273043a2102327c55f09f6137c11184df0c9e13ec36588308c9f137c27d820d044620c22e8c4df15c5081e27d84a5040e1744327825f0492196c2d88aad00f208f4139821e8cb7072c1034653814e068c062464f8abe222a30ec079012515b633a856c8ba3081c0e58ae28b2f05bc0bd80bc840f081c2af861d1081081e26f85d109be2b3c25284c10b2e16c41228ab70aba01e4555823d09d209b426e8ad5143e0e9c349864b0cde0a54103464b805a0e9c1e4c0490d26)) (q (ReplayFast.packedGroup 6 0x10ea15cc5530232081c0e086190afa0ccc5c782f70d51081e2a985550aae17dc103838f041a0bd400a82b9047d05a611e85eb02d20c0c5bb882510f50c0e11e8169034e081405380050aca1d0443d883111462f4c60080bd07b60e2444e83030b06229a181c19f0c220c0c28743898bfe17dc5e586af187e103403b803b071105a611e85eb02d2130437d887a898308f40b485eb0df620920b4c1690982001411e82050e8216245e944c182d200143c585590532155c41788270ad2183c1f08581098110062b08409075a100421c44c1832e20cc26086c50dce190a2acc2990f1605a42ab8005105e209c2b4860f07c2156441585cd0b0620ca2e6c197060a143e26086c508bb1b9c61a4447833203946028be08817160c5e9416991160a6400285690b0605a2200c171018905a6418882f0aae209c1f088290f66065c14386c10d761a8c36286e70c1e00142b485530a9a17dc33983050a1e0ccc3218c35105611745c5811906fe10042be840b07a20bd441681690656115422385cd1041190e3d98305103e18ae2d285b88c3317dc08c81c1080215f420582f5105a0cac22a88210b9a04f42234613872a20cc3cd850116a9182621b87388bcf168c35a86e50b7916fe0e0836908122f4a280c4fd0a0220c2272c4e50a1508160dc81b7041907ee0fd820503e62bba2ddc5bf0bce16ea2cec6ff0dfa12fa2b4c7170e322f4a2b0c409086d157600285468ab310245c545418dd60e0408386b88a3f1004228450d8a1a2422287c3050f291436121825b1625142e50d820514b913961018ae089bf2dc448144d38d0a0d5a260c609091512263498bee87930f24370421d89fa087209fc1030c0e04fc61b85630c8e1bac2e8448785221e0223ac30505f6232a092c25704ba29ca082c10505ca190c092443585fa17421eec3dd110110ae054885110f2155c1ee889281530f9c054400589ae0012172c10505c90ef626783b681c7038c033862b0c310ec6308848909b10e1e304828886ef11d445c42e58702168c21a4289833219ea143c60d091508ae6078a3283cf2f4445f41c389fa14320b5c79d0c9e0a2209ac55d106e1b5414388528203286456883a715b902d614987d6804f0a4c14087c8800b02d4013825b037a137c002850f043e090c09a82731625001609a80b509be0014013825b048604042ab80b103e206f426084d1043e073c0f0827304560ef458a816b00562c2c02586a703cd05ae2518a2d162a0e841d88b0b07aa2c3a09ac0b5004e0964121825b153212942368b12824f034408d41018526009a022c3f10df1009e26f80b5037a009c2878223008a1e3401384df016a06f42878223062e009c00284df106a01144518199016a06f4287821f039e088c453830910c630f42ce867911321b1c2cc848708be22a2022c00509be009c28784c1016a07c4058839505ca02d40de84df004e143c1118317032e0a2c05a81bd000a137c013850f04460bdc10f81cf106a011409a8101114a21440ef866b10c104060de850f043e088c0cb860f05ee073c1ca81f1098215340938c030612122c01a816b0206041408086c503862194423859d0b321b9c328855710ba219c30d83250a820e1c27285be808b02d401580050162137c0f88027072a13040e186590c5e019c02580470c1e0a2c0de850f043e073c41a854d008a2294428855703be224c4308c3d0dd219e42b187d2808b02d401580050162137c0f88027072a13040e186590c5e019c0258047008a065c30781bd0a1e087c0e782230946153418481ef0aae0c94197c3e111010c9624586c50d8219dc35183d10ad2225a172c2e514ba157c52f42e580561bc209ac5610ac62982030c5a502062e0a013c88b026a009c1ed80050fce155c0538061072d04d605a81bd0c26137a013c00509be02d406086b1026a009c0de8612826b04d41ee83e71126155c1458850826b21e4054c3e110ea155c3484061816a137c002802789a20bdc14581bd043e02c40f884a50982128c03080bb07aa0f4c013846d10960cbc2af80a905ca28aa054c4c10269009e25283d309460f540e784c10bd6155c13980a90abe009c09ac02b038619443318b11026a2d72013ca2b14a204d433186510386009c01c8035148e28441bb83f50856123a054c4a507a6130426980a9064a08aa269c4a507a60cbe2608a5f0056070c3288663065e04d4285432f96be0e845a640a98056070c32886590cc618bc033804b161604d45a640618162129425185f10d6201842ac846d10a202a4062816f03461fb40cf86a906660cdc197884880c306f410f81f1094a13042ab81e104e60ef432f8b6514b22d44015851f0742012c5d1400589be02d4002806109a606f42878b71043e09cc3ce44d3816a0014269888a85131e5c14488528cd730f40818c2885e704641794569987a216a286c6070dd1134e0de8b6f0cb5101614d879287630ea41d284d2845728b41398a22800b08ac467800484570a4c002c4df00c202d40de80050f2e0a244298557045602541fd850f0cd2088c42683330ad108ae26e850f076d00160de850f043e0e540f884c10c9e09cc115855f000a28ac01581c30cb21a5436484dd160d0016115855f03e2143c327826d0aae06f410f82730762077c0e78223094a2ec418a83db0d9e193c2ab826d05ee0e54260854d0dbe) (ReplayFast.packedGroup 6 0x181c3f880e50152216408182b1170208420b4c0470cb604fe3d78872823b050c2e940e38bce0b92042c30904e9011e0308005008e038c08e80848247029c2ab8798823b04742aa85530b0605a208ec395014e155c08e87990f8504764528555072a144c054811d0c1e0e5461d81cf04420b4c10f40e3824609b4023839508560184002813f0332155c0cd819f050e1b1435b82050aa615540718583060212fc5e7873881c717dc2c180e2833715541ca85570bee154c102819b014e0c5c103827583be09d20ccc5f7000a155c2aa8553008e09b41ca842b0246081409f8199050e1b1435b8061055a160c18084bf179e0da41b28608855b029c2fb82ad040a102a156c01f0e52077c1888bef055a0bba09fc123014e18341368047072a10ac03085550aae00140cf82870d8a1b9c09f82b905621e643e342b9872a144c05380a9040f1e643dc419b862612fc2798728827f09b402383950856067c14386c50dce1adc0918205014e18342a985550aae001409f8207026e066c08182b10fc61fdc223858911350ac627e8434840f00142aa8047072a144c05480608337067c14386c50dce04dc43284fd0b7504fe1808303097e0b9427e843506d20d9439c81c10e51048e00285550aa6027c2c18557008e00142aa839507fa09b421585130335045e18a82208153077c09f4047808e2222033c1df00cd011e0308557000a011c0548123014e081c0d380c5022e0fd2103c5530aaa160c1894123903a1b7c08bc31b0a0102a602380a9022e081c091428981f204c2103c0a70aae0f6c1f08c010f7d048e091819f050e1b14306888d0dce169417e85b8824717dc00285570aaa154c03081170246067c14386c50dce183403088590bee13cc0ef87c70f82168c10382f704eb0ac417742078bee13cc3e381df0b7a13ec09fc3090441048e102860d06020c0c18984bf07c213cc39c8729033e0bf42d38324822f01842ab85f70cda101436f84f30d9e16941f0860d033e0bf419240a9808e154c2aa855704da00142fb80a9014e0814071811708560f8408787be822f011c05480a700c2155c00281170f321eea08bc5f70aaa154c10280e3014e183408787c7033e0a1c36286e7022e0bdc17e86650f71045e05385f70aaa154c10280e3021e1f1c08b862b0f71045e2fb81df05e9043e0d383891775038e18984bf021e0da41b2843c8153154c2aa80050bee1b7c15c809f85361672031c439086e045c1c7404780c2011c002809f040a154c2aa80630e5a160c25f40a186d20d9421b409f80c22074031c3170a01011e0cc860d0aae09d409b806310be011c1ed856307c2101444b885b014e174406286eb0dda068c36386470d161fcc5f88123029e1362023c06304ea217c09b81990c1a11dc03081f10aa615542ab80050a9a0a1c37086c50d8219dc050889f10ca0c0c14d86d30b4e30842b380470c9a032c19186150c51018e13a8063013e18340308555000a215c054851310fa304c144409f8aae018413a809f014e018c09b811d0c1a154c2aa80050bee038c1ed856307c2031444b885b0602068c20681030fe6073c22382210802224209bc3051895038e2ab806104ea027c10280a700c6154c2aa80050bee02843a483030da6038c106821b027e07241198113040d038e199832a8143066414386c50dce018413a80630c1a21641448c1b0869027e33686cf05fe143a031c557065e09b42ab806103e209d417b850f0162066430682870d8a1b9c03188970142216a031c55700c207c413a82f70a1e0014031820d03320a1c36080a70162183423b85530aaa17c407187470e86219418186a902060ccc3708c03005204fc15a832d026e050c312809f0fed04fe40581b30b3d038e136855700c207c413a82f70a1e066414386c50dce02c430688590143040c09f82890792174204fc0a1013e038a031c199050e1b1433b82f70c1a154c2aa86a90666018c181832b865621c419c85871155018e0cc86a90666073c08e855300c630f419588550672161c433432b856a0caa287c1990c1a19b420286cf0b4a0f84192c7ad050d0bd618482f284eb01840ef80050bee0bd460e82ef037209d415882ad17a6007c5f742f586120182033c11905ea2e2c0dd83690afa12fa023c19910be300c370802900ce011c0258049064914062f585f7098314442e3440d8c0e0f843df86e910b50c4e386870f097d0c0e3a28749097d0c0639a8737097d05a639d873d097d018e0318bd30e4e0a2438640638e1e0a24394406191160a642aa8169072a155c11e806100c6055c1c580050a2e1e6c2064157834e029c2aa85570bfe17ac2fb86af0c8a123c1c780bd001600540ab809680c70a64031410585620bc2031c26d02d20e54215806300c2155c4178827033e0414180882b050e1b1435b8bcf0f0e15dc18943018bee0ae608782078aea10e2082c82f033e183c2ab882704da05a41ca842b00c6018400285550a2e08f4102854d0ce6140414386c50d821adc37386a30d7610d43c3810d040e04142df879b10560f442d185b0820b20bc0cf83950aae20a415c861280c7001414c856880c300140b4823d040a15943a08bd30b061f144188301032e018c2ab8895114e14043058105113a0c0c030886286070e54102874106062f4a206c553000a2d542af854716ad0c0e2fb8119040e)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc00486970d420dcc237836f077e0a7c20b89ed072a10fc1e58017047512ee1a78351115912e61a6834a8967135c2a3448b885213741be44798346059223bc4750fc911960ba8183025902162ea8084841b029c1068b7503161554492407f847201f403f44638e261c4401242a9819e0aa2093c127031511863f3888a88bb06e426f872e888712cc255851485db12e4255854284ff06e413f4227855e0bb20edc22703b510f60e9847a88732a9c5a5841d16cd01ee021807a850f1644143438b89de0e2a20cc04106f90f5e18c813086f3093c271407b89c20de203ac07500f60f5a154c56f05510a9e20c81c483d313a4024868f03d219bc616400183ea0b8c0df80010ca2127415343b1833e0ec2219c05b08650046008801d012510de5b681ee886713e41c7442b8af615e4300442389e207b2207c5730ae21802206c9a9134e062a205c5ab0b5212fa204c319062a146a00bc4ad096a105400b838e880b13841bd427f836e09fa200c8b90f1e0a6c43d43dd8e561cb401243d5899a10740668b8687a706b40fb8049189a06fa06bc15d01ad0f2623c8442878b220444483e1111507960f287f08753133448043a3814e02f21d0c4c70742012c1914389821e2e921a2c1a7021e04b21a1c823067a1fa219cc58f00c10cde27184cd00723052199c1ff0c950c9e0fb832681af00ec21180d6865f003c3d5432b865628f451b83a314710cae19583a9074e2ca2195cb2d074a2cda193c04906450c9654f812115810c8e0158ba3173901ae364802d00d50c6e090802686270484550430986120cf419b886886131fbc19a880685e706d40e48024826f04dc3ef87c683cb0cdc19e886a820b04143fa83351011041619e833710dd038e18480e302320bcc08281e486230d941b183b28607149c1da430188ca1bda0eec05103b90bfe5c2811685df067c24542e58b4a0bf409d427584ea0c143bf42758f060bec3cf40918022007404841a98bb60d0a0ccc5630a4905a6307835681fb166c2c3840e81af035c07e413b8c16118a091c2fd0fa1045e59c8b2b074e28ea087c1710d6503fe0b8816881cb14c41e240a980ee01d40c5405580aa0e3a030c04705260a3c0308840814b02f4053813480ff01fc0c5406180c20c5402380a50f3a0014098809f05ba0b92052c5eb00c2011c00285f7034e03fc5bb80a904ea0a4c140831502ae06a40728221044607241bd80a50aa609cc2a3810f11de0c5411081cf0f620a4c305811711821d7c17e8a3303320ba433a880d06661a0c0c98356822f0a4c48382fd1185043e14988d711ea231417e8906814b0c5411181c904421ec43a781ef033200540528097177503fe0308047000a17dc14982ff09e6029c102812301fe1dec47b88c917a6182c17e810f11e6066440d8193067a117426940ff80c20bfc0238293024623bc18a819f0c22029c60083db000a154c2a385f709e6011c149848b0d8a1b9c07f875705fa10d417784fb04e6045a07fc19f0c22029c60083db09161b1435b8047000a154c5dd8547062a0b940e483d3010608142fb84f30526069c2ff85f10bfa2f4c0cc810f012e01dc03c818b01fe0bbc17e83531006231409d85a30866147c46342ef85de1b4a17fc04705260184450821d008e0a4c14088bb0e9e1d3403088b105fa06640ab87fd116e0cf423086ac836310740d842078212081c01242e5843609cc28640e589da039215ac155012d0186023828100c105be0b78c16803700ec04b801b01f90ac625d8ac9048a2aca033c17b0661018617288b500c20b943ed406185ca00140338061040a161c3b68bd280cf01840238005056a0ac42c38bd280c30b944778005008e0b94147884111e20c1430581970aa615542fb833f177a1a143738061186a1694461806711c50bd6002809e85d30ba4177c25f048a2be2174caf104922c72173cb0314f90b96149804685732f4c02382930ed90ad614982910e110ac614982910e150ab6149828f0e450a760dc81b7037630aa143c581097d09d6086830f176a04ac1638222843b04341878ba484231394107850a840f03bc095419b840628820ccc31501e60382023c047111505a60c080c482af0c54144411d8a521512023c0470fcd039627a822081c706dc0dd82ee815313b4289409f8a52151a042c2b50659018630185b8808f222c0308047000a154c10285550b061ccc25f4061808e154c2aa80050b06027a023c555000a011c32d87af0a260184446808510e613f43de87af014e15542ab8bbb02ae2e141c5886c810b17ac2aa87af0a2606ac102813f175213f430385550aae17ac2fb88810e661fc41828bd30b0a038c447888506821024249843716720f541934061911a0184023865b010a02a430387af0aae17dc3de888109e6055c42c88850b4a150415840a9800a0184023865b010a181c2aa87af0a2617dc3dd84f302ae045c42b8877039e20542d281070ada0ba2042c6070aaa001403080470cb61ebc28985570a9a039404283dd1102065c182847d0152216410e85a502060ac437286ed0cea193434582e706ae0a7419185d910d6047444740858f5e0814408872d17a60214334887e810b155c43a847d0c0e17c42a685f7010a215c2d281030b721b9433a85c905ce21a414e8143068a0cb2072c00500c2011c32d87af0aaa144c0b48883060a) (ReplayFast.packedGroup 6 0x79c00c84b106d2296c517805103da07c410b8a3106a60bec51d83d505b6283a028c36914b6033c2b78367149e0d9452581ad096e0d6409b8a21173a0144328847b0cde031c039807107be0aac5148a0b04da0c7c310416d82a20b841b2836303ce05740b6821917ed05b61b2816d07362c6459182e315d905b65178a3105c628820aec019096208540f6415186c60d940a8839b02ba205c16082bd14760d4c518415d857e0b2c0a8839b146208041b48a5b141e0bec1ea415186ca0d8c0f380a1095212c41b48a4b16a60b2440b8203027a145c10b8b2306a60bec59883d505862a9209ec36506c6079c05084a9096206f428b83c3062e086a01cc02d0072286a09bc90f03e6066a050c0a105320a3c3a040a186221db4050876b07e604dc38140a18eda0d941b183b5029e144427d831107b6008c00c801f002618343b780a102a21b1437385bd086a0c143a58753027a118a0a8c60d05dd02862d085a301421d9a0a7c2ad0e31052e27581dc827b043418781df17ca1afc09582c7043504de14a8732825f155c1b28367015e0f6208fc17902e20592076c1a1186103ae053823c81cb135c06540df88561052069c5290a561802065cbd3097e14bc5ba40b38a5214bc343408995960964546406f984603940374087846e154c343406f81a609e2036c57f0b1612fa003c0070659013e27b85ad072500ce2978032809b100c04940358806025a019c623047601f413e403195b6158c570402f8c2e16b42e34017814e09f2007c52f036500260868924800f14cc22583c68007077c13e4001800e265400082cb128d000600389950c7e001c4ca800313da00044fb841b001e26e40a780cd01aa060c0c3817502fa00d4075863d0cae0afc20681f50012310a007c007058a2652000c007132a00044e1834d069e15dc15d800f0915001e00b896505ba001c4dc80d5035e17d41a685ef02ea05f41a78351128e032c02689f702ca053c0198983123e302462389db13fe1794496835f00e209a42ed802f006220143ff843d0c6500ce06a834d06a200ca026c0011386037c4a380071372061c0ba817d125a05840a58785122100ce190826f0ff100c60388150802f001c4dc800113860d341a88009002e260c604891f188e08e44ff89db125a003401880ed091627da00bc0071372002406a834d06a20c84137884880130994125804d13fd001e16d82d912ca001c496800913fe30244c1824d0e62001c49682d912ca00244ff8c09130609340378947019600d406a83d312210026003892d05b225941a6835104ce005c4c18239001a002200bc2d912ca001c49680d504de1b32003c001138600fc16c800700130b3c4b28001138603540c181870bde05d40be834f0bf6103409782e303ea04dc26e881f0b2a171c288837a800f311c4c182d904862592000c001000e26e40c1818702ea05f416983530819001e16c800192ca00244ff80010072005c4ca82db128e032c604898301aa060c0c3817502fa07cc13781d905c60b3c206400192ca005c4ca8039099a00244ff834d06a226e40008263009e071c32c86370066098c0e38651018e198c03783210462001c5e2849d13da276c15585750842112406484148003259400b8995137200244ff803906d603540c1818702ea05f41a8892d03a214744c183210496000416a840c809f27dc4b28039099a17d40be8263038e0a9c24f865913da251c31b842704a2113c4988982809b30244c14033930614bc120806d010e02cc4884017800627b41b582a3099a0b2c4a387cb083a0b1424d89b880130dac00489950592000c15182cb12ca27b44a38267083a0712004c0091306005c33386710066259416c89b9064203540c1818702ea05f416e82d3128e103406582e3054900ce00b86630ca200241bc8982802f00244c1801712ca00cc16c89b88067148c06a8253064222f200bc017010600244c184c906d606f401c824f03a2071c32b867f006605240ad815d137227dc19081a8806700244c1824f099200e40e386550db2005c041836b037a074401d80330a6e2df44ed4033849e0b6c4dc83210bb6001c5e289f713da276c2248426802f00244c1892d009a259412a80330992035400b8c0c809b24b401980091306013416c89b902960b744a3404d84aa03546248633002f198c137822e801313241a6817502fa0d4448f89db001226e40278017188e24b40268160809f00cc623892c802f00244dc8351069a247c4ed84c9002e311c496804d809a0b744b2404d80e209a42908b9116fe194432c86990c6e0efc044843f0676109c00389ec802f00244dc8351069a247c4ed89470196311c290892d04d201c40a580890c6618d431c86990c7a1b6c1df80eb0a6e156c21f84170bae11cc4fb400986a20d3448f89db09920d6c06a81af069e311c496803300e20b6c4a380cb001212e42f189f7029a107c3fd88010a7a074c3db400986a20d3448f89db01aa311c49682db128e002447c8183030e05d40be8149059e103417184bb002e099c16c8964802f0b8c065807100661484264835b035e022431986350c72031c34c84a108f618f436d82a5077e0a7c2e5856b009e01340738537027a153c08f860502d9002616d89470196311c49680d509d6274400481d703aa12ea004c351069a247c4ed807100661484264835b01aa)) (q (ReplayFast.packedGroup 6 0x58a021c913090612141ca8043115e27f2021c395033a05f401b818713a500de0c4847f02ee121434d87e080530b4c0c4818502ee05fc206803701f627e40b382d3030a05dc2fc82dd059204ac1788997122625244f7814d0052010c1ca8069138a107403782e30f9d01a601b852680870b4c03489fd029a03ec4fc816713de25240bb8185025600dc0be80430322271420e87d4806f244c1698189030a05dc0bf840d01f627e40b389ef00d227f407d89f908520674216803705a6105c040804903fa25240a680cd1251020616980fb13f210b4214803700d227f40ce819b082e01be1b08481090a25240a6844d019a190402580e90932125c24a84c90c76280430d86ab08f614b41c2814f07762772034c2d305be01bc0cd82d305be01bc07d89f900d2132c4d0406985a60b7c03781ad032a03ec4fc816700d2149c4e04069810207fc16f812102e200a4034862d0c7a03ec4fc847f0902033407380c30292130c23885df140106b61ca80431389030e090808103fe05c401480c300d218a4318866f0dae08b417e8504832b0b4c16f806f01f606544fc406f810203ec4fc8167122606240c2817702fe10344f7806f036106a60428072833b0e540be81918322274a0cdc0fb13f210a44e241958996242a01bc195006e00b447f4195927e00a4485414d831206140bb817f02990646489839b1389061e489839f13d105f624184850715058e3d083fd13d1053620689130242252207ec3cd13b903ee23f80fb11120a4c47540fb81f6120422c818681f703f40be816301f611fc240814d11ca23b422d88de82c705f407e84530be617b42408485069203ec2f284110a5a0a844e289ef088a27720a6c14d08be1154474414d91c2115c46e40fd88a605dc0bf80fd02c605340bec7f1052620620a6c0fd1292053449740fd890211fc0c880fd179a05f4149888882fb11fc240819101fa2f34240829302f903f6241848101f906460c88481090a12ba0c8c9ef090211040c3c8e70526221a0bec88708ae223a0bac4b5094e151a0b8c049009611320b6c9d3075627120b0c5930b0601ca028c01100a20a34141873e82bb026c096405980b20e720a8c1a102f20584045808d0135053e06684068297297c5a583a516c5050601d813d80ee0ad2065c4f1036e13442e185c1081e14d403940138026032a072c01301c901b6009806c8273004c612413780260a1a097c0130de5045600981408227004c20540e38026038a088c01305e50426009820681c3004c07040a38026028a083c0131755033e0098194818f004c37740a18026173a04ec0130229026e00981088123004c089402580260092039c013097d01be0fe81e880cf184417740658222089a021c043080900e6009826d00222fe2015c2090741007600e80218502004200ec01105161cfa008c02b002200841028039003a0f8c38440218056008410280518e120a4c37e402180220144015806505360c7c00e8721004202740ce81b5036e06e462282770bee15342f8817b03020a743aa806705ee086a033c61109b20ec434484530d020f441e7837f077210ec22787750eee169c08383c880cb00ac14d81bb036e06e462282770be2019c3ad401d803a1dca008c01100561de4102829b0e0d0146015820505320a5c3844039802200ac00e805100721c1a028c011005600741f683e50ee100e61f0870480431cfc19a875a803b02bc2ab827e802300ac1028c450bd6007437b81b508d60bb4008845c803b00ac0db801d00de00ac62281b7037209dc0b985eb091e00ac1028c45036e308c0dc8277013605cc2fb829d007205ec2f881810bd6114c0dd81b9066206d40db84930ec21c543ac87010ea20fe423e8139032200843b2843b075a07ec10f871a804306ec0dc83310eb21d8c25e80210862041c209862708a21af436e8768807317ac2478091036a119c176845c80571c94149874c80470cb4194853508d9007e30b84c08007029c0014019821e04ca009c013014212a4258851306c60d94050801880270d8c0508365002600660f3875c8027006400984a906c6007c5698317163e0d4c595802304b6090c12c8b4b160a2a4c00783471881008e00c81f106c6004c522802b037e19643178651018e0d945a0804b06d22d1c011806505361d02011c12105f62a8c15482c3162d007e00c83630026086458f835305b22caa00cc3630026291405084a90962053c101820f041607e45698b49163e2bac0ae830d0a31004e01c80a10046006400f801307ba0a4c3af403986ca01441cd803906c6079c05084a90962145c10c8b2306a60b645984051807201440f88bf680a30d94525803906c6079c1b48051042a05745fa81c1025e1c7c1c0871c80a300e40288365149628840a5866106ca0d8c0f384a9014212c428b8219146219c41b48a5b055228bc1a982c1147500e601c836306ca04f440b403986c60d940f380a1095212c401c82170a2d00e61b18365102e133401c805106d201cc52d8a3104022e7432880c7055228bc1a982c5147501ce1b18365102e133401c805103ce02841cd820316462e741e186570b6e19f4183812106a62a9416d8b3080a30b841b2836303ce0064258836902da205c028839b04062d4c09e81ed042e2c8c1a982fb16620f5416d8aa480a30d8c1b2816d102e133401c815105c2) (ReplayFast.packedGroup 6 0x4241fd80cd09ce007c027830281cf07840ef81e3001e07240e58213009a002c00e8547096a14bc009809f02e602ac08480cd0b2a149c1db40e581ca0442061c0c304be0974543409f813e091412e8a7a81cb188c035c14500d50366149848681a7048455340cd82460a5413a404d801e002c0b5803d003a02cc026400b801e002c10a891881872a0c1308b1c816f2bfc1238a8c8017002c0a6409f9506091c578402b8b66046405481068017002c007802b00de0246546807f84c22cea02bc00f00de01fc1308a8f00ae282203fca3f167a015e107842480872cec1308a8f1506157c3ed82fb118500ae05381cf01aa007401e802b007a007405986530069002e007825f04ba010c26a821517d613c404c8bb3001607ac5df806f061a0d4c5434043801e015c021807f04be097441b810f141a084c16e825f04ba2a1c5328be7063501fe021805704ba091400784db0a8e14bc41b821306a629ea029c0f1014602f2021c057106e010c05d80b900ae097c12281cf01aa003c10980b7013e022c029817902aa050c5ef807f0186009a029c00f007a097c12281cf01aa007402580530122026c04e811b004e036c061ca2d06260ba204fc00f007a30cc08d809e816f010c02b800f017602e401e801d09b615242a384ad016e022c06181150b36149c5fe40c3839e0354025809d019d02de007803d09b6151c2568549039e0354619809703de02a417585dd01a5015e007825f0086015c12e806f1531015e05381cf01aa007401e802b817600c40f080b308061a1c04b80e7022a0594245802a806300f405381cf01aa2ecc25184a5000a100c3438097047e00c402b80c28057073c06a801d01661a1c01583b481670014044406f89b6058a021c043001e0edc41d821300de027e1a982e880df003c060803d02de03fc03781cf01aa01e408d80cd012d0256149812280df0304007801d0ca60edc270806f0d0e02260308583057101ae11a806a80df003c01e815280d700740e581a8808703041db831d183100c60f68115013a012a003c351014e078405f81df04e601e400e809700860454097804b02ca0e4406c83d9000e2a02007c0e500d602240a6806f0d2602cc0078031099e01bc0a68147013e09e2037c08900de01ac0a682f508060474007c54907fe0fe40498095034a11ac2f480af0076047c061800e80df00c40358089078205240a6801d00de0bd4343891b0801020e19f833d101d00c60358089078214e40418149029a0bd40188a1715922b3419580b7041e158c3d1883f014e1a1c0e680c50446089446c818d05ee09ac308864906ad00c60358089078205242a48031012a12442008399020100c604482f5029a100c063808d00d60f040a4891b006205c2063c0930ca6025a035c14915960494035814d003a02cc0ba823d043e133c2a3852f018d02ce05380b3022504960a4812480d701ac0b640e78176039a035c149024a0534035811d816612ca035c06b01cb05240928aca80d7022404a806b029a00742a482f502ea08f420181e3012600ec08e827101c904762f48b7507f605ec0b9846b02c901ae044814d003a01ac01f80930806001403082b90b020df2035c11d029201ac12f8adf143e02dc040c2930f5101ae04480950292285c0a68351011204745678249155a09c40408a9d159202dc1ca8ac7099201ac55c83b7042e1e2208ec089023a14bc0a682f50806053c1de8546823b02240a682f508060ac4049814d01120bd45ba817302f617a40a4803b1596091450980b7012a15243d486c302ca11ac3d3406d800a0184294806d023905c619e880c80df133c297806e82db05245654159805a0a5419940e78076039c09e80528293096c12b81491675020603c808102b2015c05f406f80de15120b3c29311a901be1a8827309e201ba089c55d04f901be289811300dd0526093814882c702cc2a3414f807e024a0a6c293124100b602484e9041e00b4262865d0a060a0c35341498486095c57f4147899e14fa08dc46d00f212b408d8238824f14bc259412584be2b8a08dc01d004a07bc0a282b700450226092808880bb0d3c0d1808d011602e404e805d022a012a06cc0d90235048e23a812308ed018e2d6806281fb0ce41a5406b8242082c035406787ce019a021c1a3014e010c05e40fb869e0434025403981de03dc01c40ed8466051c6058b7480a7015c029804a81d314ec46840e7817602fa065c325143500a601480ca81a700a406940df8052037a06dc029024d01fe014807e81a300a410640a9805202a2067c029086d03360148382818700a461840bf8052033a050c02901b5020601486e280df00a405040698052034202cc0290c01012e014818a808700a4046808b013606841a880a7031603b408a81e1091100de0148059071d00ae02d803d00f206e430e8097017602e41f7812f17e500a601b802b0052271407d84cb13f100a602189130052259c1b583b306fe11340fb83a880570be401b89130052259c058804b138a05b41d7802b13f9012e0588043122600a44b384cd064e11340258080806f010c489802912ce01a44fe817d13a6012c0378037138a13341fb80b10103080c191406f88fe12144f487a113d200a44b38913008601a44fe817d13a606240bb80bf090212143d280fd119901a623f848502e2082426383230162))) (q (q (ReplayFast.packedGroup 6 0x13c4067401b843a069c5d28bc10436060c067400f800e003c00d801f001a2dbc05382151846005c1cb851100c1007e00d8b6f004e006e006801f0a2205340538007003606ac30b87b5008a057c1978c33006200b405a8317000e00340af832f186600c4283851106a2086c01581df007604f406d80d700c5006e006801f0a2205341a8801b07ea17a461185570051006e006801f0a2210bc283814d0042194c1978c330062008c05a83170ca600ac01d801b018e021c09b4031842a1a4c088401f829a018400b81df001a085c10a8095003d00b6006842f000e00c43da80450b8a057c619402b8196096c0694027800e0b34013802d005500c640b825b0a95008e011891a805b0b5c016803104c22a9a01cc08b025d00de0548096806300b4090826114bd00360068918805b298c505402b950a0984592400d801a0b64003402384b6052a00fcb2504b62b02007c5e10a91003611182cf000d002e0cc8386800f00e4003800f003e13545d9800b0a2e13c4006401f801e001c00f802d1076008c07380530055008e007800b000e008c611883b1766128c002802b006e09f2011c01f001e001c41d800b003a245411e832b00ae02ec018401f803e308c016800f000e20ec005802b0046079c5d984a3000a015413e401f800e002c48a823d014e097c1a8802d001e001c41d801d0046079c01e8bb3003e016c5b984a500f206cc04e8025028a012c05d814a8073001c41b402d800e00b441b403780aa079a016c00f000e01bc11e402b800e002c48a402384be097454b8a0d074e2a6a00fc01f048a097c1f54007806e05ac00780070432008c02180c305ce00dc10a81c9003a00e4072802d0046003c0038215008600740e48219006e0b9c0618039009a01fc0d780e70092002c2008c2304da07c413e813902e601f40568055019201ac084802b150203641ae84eb00be076c5468071166900e625684ed0a0e03b413e80cd02e6060401c812a809b003c00382190046010c1a980c2808700dc0b58037001e001c10a81c90ef900de0a6800f000e0854019c01d0166005a016c55302c100ae59982611515008e00780070016072c2a38549095a163c36840078046001c048802304be001c0274023800e00b405b8007048a00b4026401f820a040401b83a700c9001e00f8007001e072c00582fe800f00ac12f8245000e003c0e481cb0016007c0198b8504420af41f580790472008c0a180968067007c122800700160f0428e8a2916220e9c582402b800e1e7400f800f0426001c0e481cb0016007401981cf01aa2e1405d802b03cd00ce007801f000e002c019807b06e100ce10981cb17320e44219805b171e16cc071855100ea0abc088402b97320e4402d802a803f001c00588b2800f003c003801d0396022400b8080800f003c005807b0066001c00f80e70016010c2008053806e098454783a71511010e0198007001e007c173827103be084c5dd8042806f2cf41d38b2e803f002c007807b0016003c019800705ce09c40f181e1003e097c12e8a0d153600dc54b83a7080100de54d8a0d017a068c18483a700f62a5a003c00f003a072c04484030392001c3438092800f003c00e81cb0112100c0e48093001e07240f0801d0396022401981e308060444138801f006a0454078823f0a6a12d41a8800b0346014c5c28007006e163c02c81e701d101660f0801d022a09c40f183510016068c23c8007014200dc3f1843908d2079c0b3405383c2007408a82710806077c0f183510ca6068c0978479000e16d43f1848d00b100ce00e800f039602240e48033003a003c036800b005a1a1c2f4843300f6002c1bb402d801e072c29f400b8016014c41b400b801e002c029802d001b1e2400e80a704fa001415c8099001a2fbc2cb8084805b014c007883b180e00f45db8bb3094a002c02e846d005901961248b0080bb0014075827c80a7023c005800f003a072402e80af0a220184032816b0346014c06e4065803a027c078813880bb003c0e4800b0232044c057851100c2041c04780ab001600740708017004e01941d6805d02362c6a032c08f020e02ac00e80e1015e002c2888061002e009c0d18113001e072406280a300ca046c0558b1a82370a4c23a4113801e0724005811302331df40b5411384be0914057851100c202ac005801706a62bd428e8b24820f0b7400740dd8b2e187a04fc01d04fa04e40b980dc805b002c1ca8107013e0414080802d1602092459e4107848a097c5738b15145a00b4584408f8016003c05782190a121444083816b011e0396030827d015a09e403e8173001e00740e481090222039403280cd0185041e057800b0a22018400b814c820b28fc1248a2682032bec1248b2e81a7297c0698b2481db09f409c818100fa2e8411f40e7947e0984504408f807a023a016c159050a00b2057c00b044202ae169800e81030a44040409f95ca0924574407f94f20984574402380f2008c11c404d84ba29fa019c27d027205ec13c804d00660acc2e9406d8aaa01b2009c2930209002e007800b002608543c4404d89b63102009c01300161e22009c013001605aa009c04d0026027c03f804d00262a3404fc25f009f097454c401f81da01ac088401383c2077c0f1800f0426013400580e7001e07240e5801d02ea151c2a480130a5e05cc05580af013e) (ReplayFast.packedGroup 5 0xfc40078001110221cc30b8bff06022c8c011838100c6221200dc0430012077c00640038012007400380030f5e19a400d802b80860024002888b0f7a2234439800d09fa073c0ef86e910b1000e00e800700860024013800300170024002802711161ef442c8889111a002c00b4007800e0072012c0050f22049c00c4021834600e200ec00500a9006e307860511e100660228008802b16bc60f4011833e065c3ec400f87e608a2006c027002e00260028460800f0024003808b011a069c079801d02b9002600380f30689001e00e80090182003401d80ef000d003600481a70019002600080110012010c09881a7026600ec0868bc1002a003c0138034802b002416e813080230e24004c015034e00240088129008200dc05e40118012005418a81a7025a2f1c09a826d002204340d38bbb005600fc0264009801200545ca80b9083212ac00d40158032102401880b900320c540d3803d002a0fc46198021034e30fc1c681e7000a084441140158062069c01281290029009618a8019006200f417b83db034e30fc096810d07ae00cc1c88211004a079c1a1403d834e06d4168803d02ba01e40234031862a069c0524019862a006418c84430616006c61984230065008609481410095006e0d3805280330c541da830b16e600ca007c00f0445005601d80368013002407a83e9009e00c2004c0f900420a2400e8049034e0c54004803d01320b440ae84a3002a07b4019400980120c5400c804918661bd40194019862a01440048417063210242cd803316e6079c00d80050031014607c804f859e04c2024c0f90689006608b804900a1002600c803f001213840ab80988013010c00c81a7001204cc07f869b044500660d38019001303e400440258da620f442287eb108613f40124009809e0c540d3812d068a2e1425180090065013e18a81a7025a042c5ca8bc701f611940278375034e04b40dc815d00f2043a009c01303c9015632d888a80a7043c09680ef01ee014a005c1cf0015014e0518bba80a32b3419b8b2c8037020c00d404f84f600ca026c079013500ce01981348093208c43e84ff10f5011e0138687026901160138686808700141b64031803a0542016c20500a100ae1a880d0804f0014023402583260b9409d85a31071008e05080de8043069c34e401f911e0d04369401b90fe0d043f74005800a0202007c01f043500160028918801b03fc096400781463002002c00f062a003c1c4800f062a008400781a7000e008c01d815b05ae086c0e780d5001a078405380bf00d21a1c0128005057203f403b8bc8801b003c003800d00460b5c10d84f10035008e098800e803f)) (q (ReplayFast.packedGroup 3 0xa40174011800a001c005c7bd004e010c004888d003a222c00b81cf03be216400581c3027d003e18b8042801b00440218009003a003400c81e306aa004c00787af062e00aa009c005001200b43f88013068208d444785870b3201ca008c009000a0074001888b0fe2183c1a0888f0b1e002c3d7802a80070074003801b0006003e0008011034600240538043005a001444587bd1112003442c860d039e078417d800f10e6213c1d183c5004208ac442400f80020bec0d18009014e00b400280670d8a0e8c33b802114662212001c01d0006006c0218009014e001c00287af004e1ef4006885903c2078c17d81cd0346) (ReplayFast.packedGroup 2 0x7000a002c0078027008600240088015000a001c3de88590206004401380430012000c00e888b001a1fc405880170d0e063c01281cf0c1e0bec0b486850d1219dc3638a33110a00044448067088e21cc44185110b1a236c00f40018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16904 : (runProg 6 (evenMask 217) (s16904,get4 s16904 0) p16904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s16904 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5118 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z981 24),(R (R Z6684 u44 44) u108 108),(R u24 Z981 24),(R u24 Z981 24)⟩,Z2083,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z6944,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,(R u127 (R u79 Z2443 79) 127),Z3613⟩,⟨⟨(R u15 Z517 15),(R Z5962 u68 68),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1411 32),Z7441,(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2667,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u79 Z751 79),Z6328,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1770,(R u122 Z2994 122),(R Z4748 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5196 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z6774 u44 44) u68 68) u108 108),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,(R u122 Z2168 122),Z3322⟩,⟨⟨(R u15 Z318 15),(R (R Z5409 u86 86) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1251,Z7080,Z1251,Z1251⟩,(R u49 Z2524 49),Z3670⟩,⟨⟨Z579,Z6050,Z579,Z579⟩,⟨Z1452,Z7650,Z1452,Z1452⟩,(R u49 Z2706 49),(R Z4242 u120 120)⟩,⟨⟨(R u79 Z785 79),Z6456,(R u79 Z785 79),(R u79 Z785 79)⟩,Z1828,Z3018,(R (R Z4859 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5282 u38 38) u102 102) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z6839 u68 68),Z1075,Z1075⟩,Z2300,Z3420⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z5614 u120 120),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1319 90),(R (R Z7233 u44 44) u108 108),(R u90 Z1319 90),(R u90 Z1319 90)⟩,Z2541,Z3758⟩,⟨⟨(R u79 Z646 79),Z6134,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),(R (R Z7736 u44 44) u108 108),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R Z2778 u38 38),(R (R Z4304 u86 86) u120 120)⟩,⟨⟨(R Z886 u26 26),Z6548,(R Z886 u26 26),(R Z886 u26 26)⟩,(R Z1918 u102 102),(R u122 Z3099 122),(R Z4946 u86 86)⟩⟩,⟨⟨⟨Z159,(R Z5348 u86 86),Z159,Z159⟩,⟨(R u24 Z1092 24),(R Z6881 u68 68),(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2361,Z3503⟩,⟨⟨Z459,(R (R Z5801 u38 38) u102 102),Z459,Z459⟩,⟨Z1341,(R (R Z7284 u44 44) u108 108),Z1341,Z1341⟩,(R u113 Z2577 113),Z3830⟩,⟨⟨Z718,Z6210,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7824 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u24 Z2875 24),(R (R Z4590 u38 38) u102 102)⟩,⟨⟨Z949,Z6619,Z949,Z949⟩,Z2038,(R u122 Z3221 122),Z5050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5135 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R Z6720 u68 68),Z986,Z986⟩,Z2112,(R u63 Z3270 63)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z6982,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,Z2478,Z3618⟩,⟨⟨(R u79 Z539 79),(R Z5990 u68 68),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1422 90),Z7451,(R u90 Z1422 90),(R u90 Z1422 90)⟩,Z2683,(R Z4038 u120 120)⟩,⟨⟨(R u79 Z755 79),Z6338,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1800,(R u122 (R u90 Z3001 90) 122),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5201 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R (R (R Z6788 u44 44) u68 68) u108 108),Z1037,Z1037⟩,(R u122 Z2179 122),Z3351⟩,⟨⟨(R u79 Z335 79),(R (R Z5416 u86 86) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R (R Z7183 u44 44) u108 108),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2528 113),Z3688⟩,⟨⟨Z594,Z6070,Z594,Z594⟩,⟨Z1494,Z7690,Z1494,Z1494⟩,(R u113 Z2727 113),(R Z4264 u86 86)⟩,⟨⟨(R u79 Z791 79),(R (R Z6476 u44 44) u108 108),(R u79 Z791 79),(R u79 Z791 79)⟩,Z1837,(R u127 Z3045 127),(R (R (R Z4873 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5315 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1080 24),(R Z6849 u68 68),(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2326,Z3452⟩,⟨⟨Z406,(R Z5647 u120 120),Z406,Z406⟩,⟨(R u122 (R u90 Z1323 90) 122),Z7241,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,(R u49 Z2547 49),Z3763⟩,⟨⟨Z671,(R (R Z6152 u44 44) u108 108),Z671,Z671⟩,⟨(R u90 Z1545 90),(R (R Z7760 u44 44) u108 108),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4308 u86 86)⟩,⟨⟨(R u90 Z904 90),Z6558,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1923,(R u63 Z3128 63),(R Z4963 u120 120)⟩⟩,⟨⟨⟨Z165,(R Z5353 u86 86),Z165,Z165⟩,⟨Z1096,Z6905,Z1096,Z1096⟩,Z2387,Z3531⟩,⟨⟨(R Z483 u26 26),(R (R Z5810 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1366 u31 31),Z7351,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u49 Z2598 49),Z3861⟩,⟨⟨(R u15 Z732 15),Z6220,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2926 49),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨Z965,(R (R Z6636 u44 44) u108 108),Z965,Z965⟩,Z2048,(R u63 (R Z3247 u31 31) 63),Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5157 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z6745 u68 68),Z990,Z990⟩,Z2131,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R Z295 u102 102),(R Z5390 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z6990,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,Z2504,Z3633⟩,⟨⟨(R u79 Z550 79),(R (R (R Z6010 u44 44) u68 68) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,(R (R Z7480 u44 44) u108 108),Z1429,Z1429⟩,Z2693,(R (R Z4086 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),Z6412,(R u15 Z760 15),(R u15 Z760 15)⟩,Z1815,(R u122 Z3005 122),(R (R (R Z4790 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5205 u86 86) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,(R (R (R Z6824 u44 44) u68 68) u108 108),Z1048,Z1048⟩,Z2189,Z3359⟩,⟨⟨Z353,(R Z5440 u120 120),Z353,Z353⟩,⟨(R u90 Z1265 90),Z7193,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2532 113),Z3704⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z6090,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1499,(R (R Z7700 u44 44) u108 108),Z1499,Z1499⟩,(R u113 Z2738 113),(R (R (R Z4279 u38 38) u86 86) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6496,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z1865 u108 108),(R u127 Z3056 127),Z4920⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5323 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1084,(R Z6860 u68 68),Z1084,Z1084⟩,Z2347,Z3488⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5758 u38 38) u102 102) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1328 90),Z7250,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u122 (R u113 Z2569 113) 122),Z3793⟩,⟨⟨Z691,Z6174,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7780,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2846 127),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨Z922,(R (R Z6582 u44 44) u108 108),Z922,Z922⟩,Z2002,(R u127 Z3152 127),(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5361 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z6910,Z1167,Z1167⟩,Z2397,Z3559⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1390,Z7423,Z1390,Z1390⟩,(R u113 Z2624 113),Z3868⟩,⟨⟨(R u79 Z743 79),(R (R Z6274 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,Z1736,(R u122 (R u113 Z2940 113) 122),Z4634⟩,⟨⟨Z970,Z6662,Z970,Z970⟩,Z2065,(R u127 Z3254 127),(R (R (R Z5079 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1011,(R Z6757 u68 68),Z1011,Z1011⟩,Z2141,Z3317⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5400 u86 86) u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z7029 u44 44) u108 108),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,(R u49 Z2513 49),Z3642⟩,⟨⟨(R u79 Z557 79),Z6030,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1436 90),(R (R Z7600 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2697,(R Z4192 u86 86)⟩,⟨⟨(R u15 Z765 15),Z6438,(R u15 Z765 15),(R u15 Z765 15)⟩,Z1821,(R u122 (R u90 Z3009 90) 122),(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5241,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R Z6832 u68 68),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2238 u108 108),Z3380⟩,⟨⟨Z383,(R Z5503 u120 120),Z383,Z383⟩,⟨Z1274,Z7227,Z1274,Z1274⟩,(R u113 Z2536 113),Z3722⟩,⟨⟨(R u15 Z621 15),Z6112,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1504 32),(R (R Z7724 u44 44) u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2753,(R Z4292 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6514 u44 44) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1871,(R (R Z3094 u44 44) u58 58),(R Z4939 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1088 24),(R Z6867 u68 68),(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2352,Z3495⟩,⟨⟨(R u65 Z446 65),(R Z5783 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z7263,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,(R u113 Z2573 113),Z3813⟩,⟨⟨Z708,Z6196,Z708,Z708⟩,⟨Z1659,Z7800,Z1659,Z1659⟩,(R Z2855 u120 120),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z939,Z6608,Z939,Z939⟩,Z2029,Z3186,(R (R Z5025 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5378 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z6921,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3578⟩,⟨⟨(R u90 Z501 90),(R (R Z5935 u44 44) u108 108),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u32 Z1399 32),Z7432,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u113 Z2636 113),Z3883⟩,⟨⟨(R u79 Z747 79),Z6302,(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z1761 u102 102),(R u113 Z2952 113),(R Z4710 u120 120)⟩,⟨⟨(R u24 Z976 24),(R (R Z6676 u44 44) u108 108),(R u24 Z976 24),(R u24 Z976 24)⟩,(R (R Z2079 u102 102) u120 120),(R u127 Z3258 127),Z5090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5124 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z982 24),Z6696,(R u24 Z982 24),(R u24 Z982 24)⟩,Z2084,(R u63 Z3265 63)⟩,⟨⟨Z247,(R (R (R Z5383 u38 38) u86 86) u102 102),Z247,Z247⟩,⟨(R u24 Z1185 24),Z6971,(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3614⟩,⟨⟨(R u15 Z518 15),(R Z5978 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1412 32),Z7442,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2670,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z752 79),(R (R Z6330 u44 44) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1783,(R u122 (R u90 Z2995 90) 122),Z4749⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5198 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z6777 u68 68),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,Z2169,Z3324⟩,⟨⟨(R u79 Z328 79),(R (R Z5412 u86 86) u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1254,(R (R Z7132 u44 44) u108 108),Z1254,Z1254⟩,(R u113 Z2525 113),Z3680⟩,⟨⟨(R Z588 u44 44),Z6054,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1454,(R (R Z7655 u44 44) u108 108),Z1454,Z1454⟩,(R u49 Z2707 49),(R Z4244 u120 120)⟩,⟨⟨(R u79 Z786 79),Z6458,(R u79 Z786 79),(R u79 Z786 79)⟩,Z1830,(R u63 Z3024 63),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5307 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1077 24),(R Z6841 u68 68),(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2303,Z3432⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5622 u38 38) u102 102) u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1320 90),Z7235,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2542 49),Z3759⟩,⟨⟨(R u79 Z647 79),Z6136,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),Z7738,(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R (R Z2800 u102 102) u120 120),(R Z4305 u86 86)⟩,⟨⟨Z887,(R (R Z6550 u44 44) u108 108),Z887,Z887⟩,(R Z1919 u102 102),(R u122 Z3108 122),(R Z4948 u86 86)⟩⟩,⟨⟨⟨Z161,(R (R Z5349 u86 86) u120 120),Z161,Z161⟩,⟨Z1093,(R (R Z6896 u44 44) u108 108),Z1093,Z1093⟩,Z2364,Z3517⟩,⟨⟨Z460,(R (R (R Z5804 u38 38) u102 102) u120 120),Z460,Z460⟩,⟨Z1343,(R (R Z7285 u44 44) u108 108),Z1343,Z1343⟩,Z2594,Z3854⟩,⟨⟨Z719,Z6212,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7825 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u24 Z2878 24),(R (R Z4594 u38 38) u102 102)⟩,⟨⟨Z950,Z6623,Z950,Z950⟩,Z2039,(R u122 Z3222 122),Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5136,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z987 24),(R (R (R Z6726 u44 44) u68 68) u108 108),(R u24 Z987 24),(R u24 Z987 24)⟩,Z2121,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z275,(R (R (R (R Z5387 u38 38) u86 86) u102 102) u120 120),Z275,Z275⟩,⟨(R u32 (R u24 Z1191 24) 32),Z6983,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,(R Z2479 u44 44),Z3619⟩,⟨⟨(R u79 Z543 79),(R Z5992 u68 68),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1423 90),Z7459,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2687,(R Z4040 u120 120)⟩,⟨⟨(R u79 Z757 79),Z6402,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1812,(R u122 Z3002 122),(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5202 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z6790 u68 68),Z1044,Z1044⟩,Z2180,Z3352⟩,⟨⟨(R u79 Z340 79),(R Z5417 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z7186,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2529 113),Z3697⟩,⟨⟨(R Z612 u68 68),Z6078,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1495,(R (R Z7692 u44 44) u108 108),Z1495,Z1495⟩,(R u113 Z2731 113),(R Z4274 u86 86)⟩,⟨⟨(R u79 Z793 79),Z6482,(R u79 Z793 79),(R u79 Z793 79)⟩,Z1845,(R u127 Z3049 127),Z4909⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5317 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1081,(R (R (R Z6851 u44 44) u68 68) u108 108),Z1081,Z1081⟩,Z2329,Z3460⟩,⟨⟨(R u1 Z414 1),(R Z5650 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z7243 u44 44) u108 108),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,(R u49 Z2548 49),Z3764⟩,⟨⟨Z688,Z6158,Z688,Z688⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z7761 u44 44) u108 108),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u90 Z905 90),Z6562,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1977,(R u63 Z3136 63),Z4979⟩⟩,⟨⟨⟨Z167,(R (R (R Z5354 u38 38) u86 86) u102 102),Z167,Z167⟩,⟨Z1101,Z6906,Z1101,Z1101⟩,Z2390,Z3553⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1387,(R (R Z7357 u44 44) u108 108),Z1387,Z1387⟩,(R u49 Z2610 49),Z3863⟩,⟨⟨(R u15 Z735 15),Z6222,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1712,(R u49 Z2927 49),(R (R Z4608 u38 38) u102 102)⟩,⟨⟨Z966,Z6648,Z966,Z966⟩,Z2049,(R u127 Z3250 127),Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5158 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z6749 u68 68),Z998,Z998⟩,Z2133,(R u127 Z3291 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5393 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z6996 u44 44) u108 108),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,(R Z2505 u108 108),Z3635⟩,⟨⟨(R u79 Z551 79),(R (R (R Z6012 u44 44) u68 68) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,(R (R Z7481 u44 44) u108 108),Z1430,Z1430⟩,(R Z2694 u120 120),(R (R Z4088 u38 38) u102 102)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z6414,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,Z1817,(R u122 (R u90 Z3006 90) 122),(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5206 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z6826 u68 68),Z1063,Z1063⟩,(R Z2212 u44 44),Z3372⟩,⟨⟨(R u24 Z365 24),(R Z5470 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1267 90),Z7195,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2533 113),Z3706⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z6102,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1500,Z7703,Z1500,Z1500⟩,(R u113 Z2743 113),(R (R (R Z4280 u38 38) u86 86) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6498,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R Z1866 u68 68) u108 108),(R u127 Z3063 127),(R Z4921 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5324 u86 86) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,(R Z6861 u68 68),Z1085,Z1085⟩,Z2348,Z3489⟩,⟨⟨(R u65 Z437 65),(R (R Z5760 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R (R Z7252 u44 44) u108 108),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,(R u113 Z2570 113),Z3794⟩,⟨⟨Z695,Z6182,Z695,Z695⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z7782 u44 44) u108 108),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,(R u127 Z2847 127),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨Z934,(R (R Z6584 u44 44) u108 108),Z934,Z934⟩,Z2006,(R u127 Z3154 127),Z4989⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R (R Z6912 u44 44) u108 108),Z1168,Z1168⟩,(R Z2399 u102 102),Z3560⟩,⟨⟨(R u90 Z497 90),(R Z5857 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1392,Z7424,Z1392,Z1392⟩,(R u113 Z2632 113),Z3875⟩,⟨⟨(R u79 Z744 79),(R (R Z6276 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z1737 u38 38),(R u122 (R u113 Z2943 113) 122),(R Z4638 u120 120)⟩,⟨⟨(R u24 Z971 24),Z6666,(R u24 Z971 24),(R u24 Z971 24)⟩,Z2074,(R u127 Z3255 127),(R Z5080 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5187 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R (R Z6759 u44 44) u68 68) u108 108),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,Z2143,Z3318⟩,⟨⟨Z300,(R Z5401 u86 86),Z300,Z300⟩,⟨(R u32 (R u24 Z1202 24) 32),Z7034,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,(R u49 Z2515 49),Z3644⟩,⟨⟨Z562,Z6034,Z562,Z562⟩,⟨Z1440,(R (R Z7638 u44 44) u108 108),Z1440,Z1440⟩,(R Z2698 u120 120),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6442,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z1822,(R u122 (R u90 Z3010 90) 122),(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5245,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z6834 u44 44) u68 68) u108 108),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R Z2240 u108 108),Z3412⟩,⟨⟨Z394,(R Z5506 u120 120),Z394,Z394⟩,⟨Z1287,Z7228,Z1287,Z1287⟩,(R u113 Z2537 113),Z3733⟩,⟨⟨(R u15 Z622 15),Z6126,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z7725 u44 44) u108 108),Z1510,Z1510⟩,Z2768,(R Z4298 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6520,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z1886,(R (R Z3095 u44 44) u58 58),(R Z4942 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5344 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1089 24),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2354,Z3496⟩,⟨⟨(R u65 Z447 65),(R (R Z5792 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z7273 u44 44) u108 108),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,(R u113 Z2574 113),Z3817⟩,⟨⟨Z714,Z6198,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7801,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u24 Z2866 24),(R Z4502 u120 120)⟩,⟨⟨Z940,(R (R Z6610 u44 44) u108 108),Z940,Z940⟩,Z2030,Z3197,(R (R (R Z5026 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5379 u86 86) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z6934,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3579⟩,⟨⟨(R u90 Z504 90),(R Z5954 u68 68),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u32 Z1400 32),Z7434,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2647,Z3885⟩,⟨⟨(R u79 Z748 79),Z6310,(R u79 Z748 79),(R u79 Z748 79)⟩,Z1762,(R u113 Z2955 113),(R Z4712 u120 120)⟩,⟨⟨(R u24 Z977 24),(R (R Z6678 u44 44) u108 108),(R u24 Z977 24),(R u24 Z977 24)⟩,(R (R Z2080 u102 102) u120 120),(R u127 Z3259 127),(R (R Z5093 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5126,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z983 24),Z6702,(R u24 Z983 24),(R u24 Z983 24)⟩,Z2096,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z268,(R (R (R Z5384 u38 38) u86 86) u102 102),Z268,Z268⟩,⟨(R u24 Z1186 24),(R (R Z6977 u44 44) u108 108),(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3616⟩,⟨⟨(R u15 Z519 15),(R Z5982 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1413 32),(R (R Z7448 u44 44) u108 108),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2671,Z4018⟩,⟨⟨(R u79 Z753 79),(R (R Z6332 u44 44) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1788,(R u122 Z2997 122),(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z6781 u68 68),Z1023,Z1023⟩,(R u122 Z2170 122),Z3325⟩,⟨⟨(R u79 Z331 79),(R Z5413 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),(R (R Z7140 u44 44) u108 108),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2526 113),Z3683⟩,⟨⟨(R Z590 u44 44),Z6062,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1464,(R (R Z7680 u44 44) u108 108),Z1464,Z1464⟩,(R u49 Z2717 49),(R Z4254 u86 86)⟩,⟨⟨(R u79 Z788 79),Z6462,(R u79 Z788 79),(R u79 Z788 79)⟩,Z1831,(R u63 Z3025 63),(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,Z5308,Z88,Z88⟩,⟨(R u24 Z1078 24),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u24 Z1078 24),(R u24 Z1078 24)⟩,Z2304,Z3434⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z5640 u120 120),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z7236,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,(R u49 Z2544 49),Z3760⟩,⟨⟨(R u79 Z656 79),Z6144,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),Z7751,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R (R Z2801 u86 86) u120 120),(R Z4306 u86 86)⟩,⟨⟨(R Z888 u26 26),(R (R Z6552 u44 44) u108 108),(R Z888 u26 26),(R Z888 u26 26)⟩,(R Z1920 u102 102),(R u122 Z3112 122),(R (R Z4949 u86 86) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z5350 u86 86),Z162,Z162⟩,⟨Z1094,Z6899,Z1094,Z1094⟩,Z2378,Z3521⟩,⟨⟨Z472,(R (R Z5807 u38 38) u102 102),Z472,Z472⟩,⟨(R Z1362 u31 31),Z7296,(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R u49 Z2596 49),Z3858⟩,⟨⟨Z720,(R (R Z6214 u44 44) u108 108),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7830,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2880,(R (R Z4598 u38 38) u102 102)⟩,⟨⟨Z952,Z6624,Z952,Z952⟩,Z2040,Z3227,(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5154 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z988 24),(R Z6729 u68 68),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2125,(R u63 Z3272 63)⟩,⟨⟨Z284,(R (R (R Z5388 u38 38) u86 86) u102 102),Z284,Z284⟩,⟨(R u24 Z1192 24),(R (R Z6987 u44 44) u108 108),(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2494,Z3620⟩,⟨⟨(R u79 Z544 79),(R Z5994 u68 68),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1424 90),Z7471,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2688,(R Z4058 u86 86)⟩,⟨⟨Z758,Z6408,Z758,Z758⟩,Z1813,(R u122 Z3003 122),(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5203 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1045,(R Z6791 u68 68),Z1045,Z1045⟩,(R u122 Z2181 122),Z3355⟩,⟨⟨(R u79 Z343 79),(R (R Z5434 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z7191,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2530 113),Z3699⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z6082 u44 44) u108 108),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1496,Z7694,Z1496,Z1496⟩,(R u113 Z2732 113),(R Z4276 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6486,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z1850,(R u127 Z3050 127),Z4916⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1082,(R Z6853 u68 68),Z1082,Z1082⟩,Z2342,Z3465⟩,⟨⟨(R u1 Z415 1),(R (R Z5753 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1325 90),Z7245,(R u90 Z1325 90),(R u90 Z1325 90)⟩,(R u49 Z2551 49),Z3765⟩,⟨⟨Z689,Z6162,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7774,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2806,(R Z4358 u120 120)⟩,⟨⟨(R Z913 u86 86),Z6564,(R Z913 u86 86),(R Z913 u86 86)⟩,Z1978,(R u63 Z3140 63),(R (R Z4982 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5356 u86 86),Z194,Z194⟩,⟨Z1129,Z6907,Z1129,Z1129⟩,(R Z2395 u102 102),Z3555⟩,⟨⟨(R Z485 u26 26),(R (R Z5813 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1388,(R (R Z7365 u44 44) u108 108),Z1388,Z1388⟩,(R u113 Z2621 113),Z3864⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6226,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R Z1733 u38 38),(R u49 Z2929 49),(R (R (R Z4612 u38 38) u102 102) u120 120)⟩,⟨⟨Z967,(R (R Z6654 u44 44) u108 108),Z967,Z967⟩,Z2050,(R u127 Z3251 127),(R Z5073 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5159 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R Z6752 u68 68),Z1000,Z1000⟩,Z2134,(R u127 Z3293 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5394 u86 86) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1198 24),Z6998,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u49 Z2509 49),Z3639⟩,⟨⟨(R u79 Z555 79),(R Z6014 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1434 90),Z7486,(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R Z2695 u120 120),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u15 Z762 15),(R (R Z6430 u44 44) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,Z1818,(R u122 (R u90 Z3007 90) 122),(R Z4795 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5207 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z6827 u68 68),Z1064,Z1064⟩,(R Z2214 u44 44),Z3376⟩,⟨⟨(R u24 Z369 24),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1268 90),(R (R Z7197 u44 44) u108 108),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2534 113),Z3716⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z6108,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u32 Z1502 32),(R (R Z7707 u44 44) u108 108),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u113 Z2744 113),(R Z4282 u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6504,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R (R Z1868 u68 68) u108 108),Z3068,Z4924⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5340 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,(R (R (R Z6864 u44 44) u68 68) u108 108),Z1086,Z1086⟩,Z2349,Z3491⟩,⟨⟨(R u65 Z440 65),(R Z5771 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z7255,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,(R u113 Z2571 113),Z3799⟩,⟨⟨Z702,Z6184,Z702,Z702⟩,⟨(R u32 (R u24 Z1621 24) 32),(R (R Z7788 u44 44) u108 108),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,(R u127 Z2850 127),(R Z4458 u120 120)⟩,⟨⟨Z936,Z6586,Z936,Z936⟩,Z2009,(R u127 Z3163 127),Z5014⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5374 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z6914,Z1171,Z1171⟩,Z2401,Z3572⟩,⟨⟨Z498,(R Z5860 u120 120),Z498,Z498⟩,⟨Z1393,(R (R Z7429 u44 44) u108 108),Z1393,Z1393⟩,(R u113 Z2633 113),Z3880⟩,⟨⟨(R u79 Z745 79),Z6298,(R u79 Z745 79),(R u79 Z745 79)⟩,Z1753,(R u122 (R u113 Z2946 113) 122),(R Z4682 u120 120)⟩,⟨⟨Z972,Z6668,Z972,Z972⟩,(R (R Z2077 u102 102) u120 120),(R u127 Z3256 127),(R (R Z5085 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5193 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1018 u88 88),(R Z6761 u68 68),(R Z1018 u88 88),(R Z1018 u88 88)⟩,Z2145,Z3319⟩,⟨⟨(R u15 Z309 15),(R (R Z5405 u86 86) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z7042,Z1235,Z1235⟩,(R u49 Z2518 49),Z3661⟩,⟨⟨Z565,Z6036,Z565,Z565⟩,⟨(R Z1445 u96 96),Z7641,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R Z2699 u120 120),Z4224⟩,⟨⟨(R u15 Z767 15),Z6444,(R u15 Z767 15),(R u15 Z767 15)⟩,Z1824,(R u122 (R u90 Z3011 90) 122),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5273,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R Z6836 u68 68),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2241,Z3417⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5589 u38 38) u102 102),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1316 90),Z7229,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u113 Z2538 113),Z3741⟩,⟨⟨(R u15 Z634 15),Z6130,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1514 32),Z7730,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2775,(R Z4300 u86 86)⟩,⟨⟨Z864,Z6522,Z864,Z864⟩,(R Z1894 u38 38),(R Z3096 u44 44),(R (R (R Z4943 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5345 u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1090 24),(R (R (R Z6875 u44 44) u68 68) u108 108),(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2358,Z3498⟩,⟨⟨(R u65 Z450 65),(R (R Z5797 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z7275,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,(R u122 (R u113 Z2575 113) 122),Z3823⟩,⟨⟨Z715,Z6202,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7809 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2871,(R (R Z4556 u38 38) u102 102)⟩,⟨⟨Z941,(R (R Z6612 u44 44) u108 108),Z941,Z941⟩,Z2036,(R u122 Z3214 122),(R (R Z5027 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5380 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z6935,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3585⟩,⟨⟨Z507,(R Z5958 u68 68),Z507,Z507⟩,⟨(R u32 Z1401 32),Z7437,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2664,(R Z3986 u86 86)⟩,⟨⟨(R u79 Z749 79),Z6312,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z1763 u102 102),(R u113 Z2958 113),(R Z4735 u86 86)⟩,⟨⟨Z978,(R (R Z6680 u44 44) u108 108),Z978,Z978⟩,(R Z2081 u120 120),(R u127 Z3260 127),(R Z5099 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5128,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,(R Z6714 u68 68),Z985,Z985⟩,Z2108,(R u63 Z3269 63)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z6980,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,(R Z2477 u44 44),Z3617⟩,⟨⟨(R u15 Z531 15),(R Z5986 u68 68),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1418 u26 26),Z7450,(R Z1418 u26 26),(R Z1418 u26 26)⟩,Z2682,Z4034⟩,⟨⟨(R u79 Z754 79),Z6336,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1789,(R u122 (R u90 Z2998 90) 122),(R Z4768 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z5200 u86 86),Z35,Z35⟩,⟨Z1025,(R Z6782 u68 68),Z1025,Z1025⟩,(R u122 Z2172 122),Z3327⟩,⟨⟨(R u79 Z334 79),(R (R Z5415 u86 86) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1257 u26 26),(R (R Z7165 u44 44) u108 108),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u113 Z2527 113),Z3686⟩,⟨⟨(R Z591 u44 44),Z6066,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1481,Z7685,Z1481,Z1481⟩,(R u49 Z2719 49),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z789 79),(R (R Z6474 u44 44) u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,Z1834,(R u63 Z3037 63),(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5314 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1079 24),(R Z6845 u68 68),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2318,Z3437⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z5644 u120 120),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1322 90),Z7238,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u49 Z2545 49),Z3762⟩,⟨⟨(R u79 Z658 79),(R (R Z6150 u44 44) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),(R (R Z7754 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z4307 u86 86)⟩,⟨⟨(R Z889 u26 26),Z6556,(R Z889 u26 26),(R Z889 u26 26)⟩,(R Z1922 u102 102),(R Z3122 u108 108),(R Z4950 u86 86)⟩⟩,⟨⟨⟨Z164,(R Z5351 u86 86),Z164,Z164⟩,⟨Z1095,Z6902,Z1095,Z1095⟩,Z2386,Z3522⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5808 u38 38) u102 102) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1364 u31 31),Z7305,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2597 49),Z3860⟩,⟨⟨Z721,(R (R Z6216 u44 44) u108 108),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7835 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2912,(R (R Z4600 u38 38) u102 102)⟩,⟨⟨Z964,(R (R Z6634 u44 44) u108 108),Z964,Z964⟩,Z2047,(R u63 Z3233 63),(R Z5057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5156,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z989 24),(R (R (R Z6743 u44 44) u68 68) u108 108),(R u24 Z989 24),(R u24 Z989 24)⟩,Z2130,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5389 u38 38) u86 86) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z6989,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,(R Z2503 u108 108),Z3632⟩,⟨⟨(R u79 Z545 79),(R Z5998 u68 68),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1428,Z7472,Z1428,Z1428⟩,Z2689,(R Z4060 u86 86)⟩,⟨⟨(R u15 Z759 15),Z6410,(R u15 Z759 15),(R u15 Z759 15)⟩,Z1814,(R u122 (R u90 Z3004 90) 122),(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5204 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R (R Z6813 u44 44) u68 68) u108 108),Z1046,Z1046⟩,(R u122 Z2182 122),Z3357⟩,⟨⟨(R u79 Z346 79),Z5436,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),Z7192,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2531 113),Z3703⟩,⟨⟨(R Z614 u108 108),(R (R Z6084 u44 44) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1497,Z7695,Z1497,Z1497⟩,(R u113 Z2733 113),(R (R (R Z4278 u38 38) u86 86) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6494,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z1856,(R u127 Z3051 127),Z4917⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5320 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1083,(R (R (R Z6858 u44 44) u68 68) u108 108),Z1083,Z1083⟩,Z2345,Z3467⟩,⟨⟨(R u1 Z426 1),(R (R Z5757 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z7246,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,(R u113 Z2568 113),Z3773⟩,⟨⟨Z690,Z6164,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7779,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2826 63),(R Z4360 u120 120)⟩,⟨⟨Z917,Z6578,Z917,Z917⟩,Z2001,(R u127 Z3151 127),Z4984⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5360 u86 86) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),Z6908,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R Z2396 u102 102),Z3557⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1389,(R (R Z7389 u44 44) u108 108),Z1389,Z1389⟩,(R u113 Z2623 113),Z3866⟩,⟨⟨(R u79 Z742 79),Z6228,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z1735 u38 38),(R u49 Z2932 49),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨Z969,(R (R Z6656 u44 44) u108 108),Z969,Z969⟩,Z2063,(R u127 Z3252 127),(R Z5078 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5160 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z6753 u68 68),Z1005,Z1005⟩,Z2136,(R u127 Z3296 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5395 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z6999,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,(R u49 Z2511 49),Z3641⟩,⟨⟨(R u79 Z556 79),(R Z6018 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1435 90),(R (R Z7592 u44 44) u108 108),(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R Z2696 u120 120),(R Z4190 u86 86)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z6432 u44 44) u108 108),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z1819,(R u122 Z3008 122),(R (R Z4796 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5219 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z6829 u68 68),Z1065,Z1065⟩,(R Z2236 u108 108),Z3378⟩,⟨⟨(R u24 Z372 24),(R Z5491 u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1273,Z7200,Z1273,Z1273⟩,(R u113 Z2535 113),Z3719⟩,⟨⟨Z618,Z6110,Z618,Z618⟩,⟨(R u32 Z1503 32),Z7715,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2745 113),(R Z4284 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6512,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z1870 u68 68) u108 108),Z3071,Z4935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5342 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1087 24),(R Z6866 u68 68),(R u24 Z1087 24),(R u24 Z1087 24)⟩,Z2351,Z3493⟩,⟨⟨(R u65 Z441 65),(R Z5776 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1331 90),(R (R Z7260 u44 44) u108 108),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u122 (R u113 Z2572 113) 122),Z3800⟩,⟨⟨Z706,Z6194,Z706,Z706⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z7789 u44 44) u108 108),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u127 Z2852 127),(R Z4460 u120 120)⟩,⟨⟨Z937,Z6590,Z937,Z937⟩,Z2027,Z3177,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5376 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z6915,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3575⟩,⟨⟨(R u90 Z499 90),(R Z5869 u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1394,Z7431,Z1394,Z1394⟩,(R u113 Z2634 113),Z3881⟩,⟨⟨(R u79 Z746 79),Z6300,(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z1760 u102 102),(R u122 (R u113 Z2947 113) 122),(R Z4698 u120 120)⟩,⟨⟨Z973,(R (R Z6674 u44 44) u108 108),Z973,Z973⟩,(R Z2078 u102 102),(R u127 Z3257 127),(R Z5086 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5195 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z6762 u68 68),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,Z2154,Z3320⟩,⟨⟨(R u15 Z315 15),(R Z5406 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1247,(R (R Z7048 u44 44) u108 108),Z1247,Z1247⟩,(R u49 Z2522 49),Z3666⟩,⟨⟨Z577,Z6042,Z577,Z577⟩,⟨Z1447,(R (R Z7647 u44 44) u108 108),Z1447,Z1447⟩,Z2700,Z4232⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6454,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z1825,(R u122 Z3012 122),Z4836⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5274 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R Z6837 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2295,Z3418⟩,⟨⟨(R Z401 u68 68),Z5591,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z7231,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,(R u113 Z2540 113),Z3756⟩,⟨⟨(R u79 Z645 79),Z6132,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1515 32),Z7734,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R Z2776 u38 38),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R Z885 u26 26),Z6540,(R Z885 u26 26),(R Z885 u26 26)⟩,(R Z1896 u38 38),(R (R Z3097 u44 44) u58 58),(R Z4944 u86 86)⟩⟩,⟨⟨⟨Z156,(R Z5346 u86 86),Z156,Z156⟩,⟨(R u24 Z1091 24),(R (R (R Z6876 u44 44) u68 68) u108 108),(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2360,Z3500⟩,⟨⟨(R u65 Z452 65),(R (R Z5798 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1335 90),Z7276,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u122 (R u113 Z2576 113) 122),Z3828⟩,⟨⟨Z717,Z6204,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7815,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u24 Z2872 24),(R Z4580 u120 120)⟩,⟨⟨Z948,Z6616,Z948,Z948⟩,Z2037,(R u122 Z3220 122),Z5047⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5381 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R (R Z6941 u44 44) u108 108),Z1181,Z1181⟩,(R u127 (R u79 Z2437 79) 127),Z3602⟩,⟨⟨Z512,(R Z5960 u68 68),Z512,Z512⟩,⟨Z1404,(R (R Z7439 u44 44) u108 108),Z1404,Z1404⟩,Z2665,(R Z3988 u86 86)⟩,⟨⟨(R u79 Z750 79),Z6320,(R u79 Z750 79),(R u79 Z750 79)⟩,Z1765,(R u122 Z2992 122),Z4738⟩,⟨⟨Z980,(R (R Z6682 u44 44) u108 108),Z980,Z980⟩,(R (R Z2082 u102 102) u120 120),(R u127 Z3261 127),Z5101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16904 ok16904)
