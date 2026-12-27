import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 118758262308900) (lf 57349)) (node (lf 51131384569869) (lf 15033983072) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 116561118134336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 122610043551804) (lf 1925315) (lf 1925315))) (node (node (lf 9739988966106397196292) (lf 3408193) (lf 120952453627960) (lf 9739988966106397196292)) (node (lf 15101075617) (lf 1135030264486920288) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998018190) (lf 9298113889528636407886) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1639378441600868452) (lf 122610043732050) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13892706443) (lf 3211625) (lf 129749620686916) (lf 13892706443)) (node (lf 11476983951) (lf 7895909108658213191704) (lf 11476983951) (lf 11476983951)) (node (lf 12618104422856248573974) (lf 666609717040283660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 1062968268442927112) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 10939990040) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023577) (lf 119857237147676) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861204) (lf 122610043355172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 846758100785922068) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597575) (lf 3522841) (lf 846767993437749286) (lf 1597575)) (node (lf 121508719730837) (lf 963877534855512118) (lf 121508719730837) (lf 121508719730837)) (node (lf 1769670) (lf 131955623329876) (lf 1769670) (lf 1769670)) (node (lf 15906676901) (lf 122610311200836) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268844169) (lf 3162443) (lf 120960775323704) (lf 10268844169)) (node (lf 11342749829) (lf 7822122127965194256400) (lf 11342749829) (lf 11342749829)) (node (lf 50033618214931) (lf 8855419056655101018196) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194343) (lf 14496464959) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 3277173) (lf 8117513259410799607882) (lf 79724123619464)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 119311441764505) (lf 122610043158540) (lf 119311441764505) (lf 119311441764505)) (node (lf 2039929) (lf 76971183112204) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 878294296783290396) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 9150566931048665137180) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 1004423674323501094) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 909808496374530068) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 91267250585638) (lf 4630683653)) (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 138555109113976) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 108858631249990) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3195219) (lf 945859283626115132) (lf 11476787339)) (node (lf 2751782949) (lf 131951059927056) (lf 2751782949) (lf 2751782949)) (node (lf 8043744303020015894674) (lf 9298276025712291807322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969261) (lf 8117197971152999383048) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161207443) (lf 3359103) (lf 118761349611602) (lf 14161207443)) (node (lf 12685041813) (lf 8855301930079440338968) (lf 12685041813) (lf 12685041813)) (node (lf 9150593986187843240088) (lf 1004411578487455764) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389615707) (lf 990868890010124300) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307280490633) (lf 1134996726765027356) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107357) (lf 7084369471799921393704) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695248) (lf 122607492333618) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034785) (lf 1062930883168501780) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764917767) (lf 3227955) (lf 945853783786258482) (lf 4764917767)) (node (lf 6509830173) (lf 1080980466318344227) (lf 6509830173) (lf 6509830173)) (node (lf 15839494284) (lf 9298276008120105762874) (lf 15839494284) (lf 15839494284)) (node (lf 16040960235) (lf 111058459639871) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 3244381) (lf 111058459639876) (lf 10537246859)) (node (lf 7046897705) (lf 9150539902853831098384) (lf 7046897705) (lf 7046897705)) (node (lf 12544200348022960848916) (lf 74773166587912) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7718199347) (lf 118756383064072) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187332) (lf 10939924496) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 9298122867041077215256) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 122605479559188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 747678907372978196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 13087752250) (lf 10537361555) (lf 10537361555)) (node (lf 17181450428) (lf 113261912113206) (lf 17181450428) (lf 17181450428)) (node (lf 942183) (lf 6375997496) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 990882084149461028) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548869) (lf 3195149) (lf 90167738761252) (lf 548869)) (node (lf 85837127663780156267462668) (lf 16107724912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504854511682) (lf 131954281152576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8929278100447367282850) (lf 122608163913788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061028098951421956) (lf 3547567) (lf 108857020432440) (lf 9740061028098951421956)) (node (lf 352291) (lf 1135043453861691459) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 9150548944137946316878) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 122609640210514) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187857) (lf 3342697) (lf 909835984165224518) (lf 1187857)) (node (lf 15973302438) (lf 9150287705672744402968) (lf 15973302438) (lf 15973302438)) (node (lf 135804250415303) (lf 1004393985764278284) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 6936642381429482881036) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910023) (lf 878307490654584856) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487963) (lf 138548935098396) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218715) (lf 122606553202724) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 909808493555908628) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335443) (lf 3490077) (lf 91264834273318) (lf 1335443)) (node (lf 8117414157133615939732) (lf 1116999922186387510) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14497136776) (lf 131955757547606) (lf 14497136776) (lf 14497136776)) (node (lf 7047274567) (lf 129757338239044) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3293515) (lf 120953259130936) (lf 1138699)) (node (lf 56628540137479) (lf 7600815242275805528080) (lf 56628540137479) (lf 56628540137479)) (node (lf 102158438020456222074355730) (lf 9298167936022699835476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1958123) (lf 1062970465587028060) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3408249) (lf 990902976481296458) (lf 1204243)) (node (lf 12550856883) (lf 131951596797976) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 1062926485121916940) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 76972793724940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 878301993364799516) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450858) (lf 9298275991627431346204) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353181) (lf 1004406082405629994) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 81370840432660) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 1062942977796014122) (lf 11074084997)) (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 13282196222757368004648) (lf 108859436556358) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 3424597) (lf 1062952873401057340) (lf 13624500363)) (node (lf 2751782921) (lf 7600878292670588829712) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 122606552866852) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 738665109437841416) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 129756868477032) (lf 7748434236364146507923)) (node (lf 12617924772) (lf 8043708241229526974488) (lf 12617924772) (lf 12617924772)) (node (lf 67626206978075) (lf 122605479264276) (lf 67626206978075) (lf 67626206978075)) (node (lf 8255135803) (lf 990910674673303564) (lf 8255135803) (lf 8255135803))) (node (node (lf 972865490711134356) (lf 11274838056) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16980123837) (lf 8855301938875533361192) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450596896) (lf 122607492530226) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657838145) (lf 747687703466000420) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 118759202127922) (lf 11208302727)) (node (lf 4362346513) (lf 1008923975214694486) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806791) (lf 9150512907644345892928) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 122609640030288) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 3408225) (lf 6979977284) (lf 10537246853)) (node (lf 92919873962120) (lf 8265123208911926280208) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510330785941) (lf 909801897895477256) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 74774575775752) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 878304191582781456) (lf 10537312403) (lf 10537312403)) (node (lf 135252212596902) (lf 9298140881439586730008) (lf 135252212596902) (lf 135252212596902)) (node (lf 9224371956382669815962) (lf 122606552809508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558077) (lf 846758097833099284) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 942147) (lf 14496292920) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 846766896878944292) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 118758262505508) (lf 77978150488493595035746308)) (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430101703) (lf 117661569302606) (lf 14430101703) (lf 14430101703)) (node (lf 7047258181) (lf 122609103093828) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 3260741) (lf 14496170040) (lf 10268778631)) (node (lf 1400995) (lf 7084234350616960499728) (lf 1400995) (lf 1400995)) (node (lf 1513271052884099088) (lf 9298140911126400680014) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135039063399416036) (lf 115456506323026) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140957193) (lf 3309933) (lf 8117513257211776352326) (lf 1140957193)) (node (lf 4362412049) (lf 7084306412609045069848) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571270) (lf 122604942295052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 738667309266403340) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 963877532842246168) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949019) (lf 8043708243428550230044) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353243) (lf 1004400584578973734) (lf 16980353243) (lf 16980353243)) (node (lf 1139548160517701820) (lf 990873288056537108) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3490079) (lf 91267250192422) (lf 872488965)) (node (lf 270363) (lf 954870335869190202) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 1004413780866187334) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3490127) (lf 129750157590584) (lf 2885804043)) (node (lf 11342766215) (lf 100065222246416) (lf 11342766215) (lf 11342766215)) (node (lf 133605361361107) (lf 9150566962934502342742) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 129749620686943) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3539321) (lf 115456506216528) (lf 5570207763)) (node (lf 16308986035) (lf 7600878297068635340824) (lf 16308986035) (lf 16308986035)) (node (lf 123709622493337) (lf 1004393986301149204) (lf 123709622493337) (lf 123709622493337)) (node (lf 13872528070710125199416) (lf 972880883000770572) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598996) (lf 954852741669879836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 113260972589096) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 1004413778987139114) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 8117513229723985657876) (lf 1958111) (lf 1958111)))) (node (node (node (lf 738671712145571973) (lf 3309867) (lf 8117513241818613563434) (lf 738671712145571973)) (node (lf 1237135) (lf 1080977167783411747) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 8855392018564662329398) (lf 14832722061) (lf 14832722061)) (node (lf 7449976939) (lf 1004418179181199434) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 3490135) (lf 118760543928388) (lf 15944059559941)) (node (lf 57727112241161) (lf 9150449830861283524624) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 14966128703) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663541484) (lf 747672311913824264) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496389) (lf 107212852977692) (lf 129750157590632) (lf 15944596496389)) (node (lf 12617810068) (lf 7896161310237346398232) (lf 12617810068) (lf 12617810068)) (node (lf 104575551798932480008470554) (lf 122610043224084) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 738671706507608084) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 954870334661230632) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 9150512894450206359592) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 1062972119552196658) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050817) (lf 801730898994544676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 118759872757816) (lf 11208417415)) (node (lf 10805813393) (lf 1135024766928781398) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556239) (lf 9150593972437638709312) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 122610311200848) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3514795) (lf 990907372917112900) (lf 5301739535)) (node (lf 11342741640) (lf 9150593946049359642640) (lf 11342741640) (lf 11342741640)) (node (lf 118761551708308) (lf 118756383383560) (lf 118761551708308) (lf 118761551708308)) (node (lf 66528306159701) (lf 945830694042075144) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537345173) (lf 963877532305375248) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558569) (lf 92369446043676) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 1004411579561197604) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 118757188370452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 14228414548) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 6980100152) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 90166933356580) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 90167738957860) (lf 1335429)) (node (lf 103914654638221) (lf 878304194132918326) (lf 103914654638221) (lf 103914654638221)) (node (lf 14430036103) (lf 136353267253326) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 122609640030276) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3211591) (lf 118761349333048) (lf 92919001325701)) (node (lf 1315106069458231330) (lf 9150269686876188377104) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 47834460741651) (lf 8043744303011894837332) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211023) (lf 14496366687) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3482023) (lf 945866977925791818) (lf 79724190736521)) (node (lf 167130062716944) (lf 100065759117336) (lf 167130062716944) (lf 167130062716944)) (node (lf 9076798001593970114710) (lf 76972189941772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 738667311682322444) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 1008913529116033048) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 8265096193911231774748) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218709) (lf 122606687125542) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 7748524305053594992660) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 91267250389030) (lf 1409392645)) (node (lf 221199) (lf 1008913531397734458) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 136354475212896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108016365720617126) (lf 118760544133190) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9597722763) (lf 3244369) (lf 909830486607085628) (lf 9597722763)) (node (lf 12282290311) (lf 116557896908816) (lf 12282290311) (lf 12282290311)) (node (lf 120410953375891) (lf 9298167937122211463254) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584211049) (lf 129757338304620) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403094675) (lf 3391869) (lf 120954064437328) (lf 10403094675)) (node (lf 133602945163411) (lf 9150404799263056248856) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711950553) (lf 1004406080929234964) (lf 16711950553) (lf 16711950553)) (node (lf 16712122584) (lf 118756651597836) (lf 16712122584) (lf 16712122584))) (node (node (lf 119307280507029) (lf 981891931620196380) (lf 119307280507029) (lf 119307280507029)) (node (lf 68723839311901) (lf 123156577386536) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 118757188763668) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 118759201636402) (lf 2617319431)) (node (lf 1318945) (lf 963886881576763476) (lf 1318945) (lf 1318945)) (node (lf 14765605004) (lf 9150593966940080570422) (lf 14765605004) (lf 14765605004)) (node (lf 7449960491) (lf 111057654505546) (lf 7449960491) (lf 7449960491))) (node (node (lf 1206980094170578948) (lf 3440987) (lf 945866977925742660) (lf 1206980094170578948)) (node (lf 31338833158153) (lf 7896161305839299887120) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995510293) (lf 1004392885984198664) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255348851) (lf 891787497708126216) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980732527781374738436) (lf 116561319460899) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 9150539907251877609496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 122605479460884) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 738671709728833556) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 12214255651) (lf 6107144219) (lf 6107144219)) (node (lf 4362575929) (lf 9150666016837537234984) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909216) (lf 122608163455032) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952545) (lf 909817289648832548) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3522875) (lf 108856349327416) (lf 1122313)) (node (lf 12953329817) (lf 1135026965952036954) (lf 12953329817) (lf 12953329817)) (node (lf 100949364644900102929432590) (lf 8043735292514105196622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 129757338239056) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3228003) (lf 14496366660) (lf 9731956871)) (node (lf 12550758539) (lf 6862891440528599253016) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 74773770788872) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389332) (lf 1062924286098538504) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295441557) (lf 1080953530431176720) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136297) (lf 105563585773596) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 122606553006116) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 81371645542420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 14362894422) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221260487139394) (lf 131953878499386) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990887) (lf 14966227000) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 891802893152731172) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 990882084149657636) (lf 90117)) (node (lf 85837127537679366701088780) (lf 16107044899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1004423675799896124) (lf 1990851) (lf 1990851))) (node (node (lf 9740061023700435124228) (lf 3440961) (lf 6979878968) (lf 9740061023700435124228)) (node (lf 8265006124671490523280) (lf 1117024657037197347) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 990907373118521426) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171591) (lf 3228009) (lf 7785480260) (lf 1171591)) (node (lf 16040419495) (lf 8043483061248158040088) (lf 16040419495) (lf 16040419495)) (node (lf 119311441748167) (lf 1004384090159480844) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1062924286098735112) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279021593) (lf 123155772080156) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839366271999406669852) (lf 990882084351082532) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 8707709960891962720276) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3244315) (lf 91264028966950) (lf 1204363)) (node (lf 121508719730829) (lf 981891933365026870) (lf 121508719730829) (lf 121508719730829)) (node (lf 14497136776) (lf 136353669906516) (lf 14497136776) (lf 14497136776)) (node (lf 15839568036) (lf 6980100164) (lf 15839568036) (lf 15839568036))) (node (node (lf 11342585993) (lf 3195211) (lf 14496366648) (lf 11342585993)) (node (lf 15369314469) (lf 8855139796094808195088) (lf 15369314469) (lf 15369314469)) (node (lf 102158438020456222141603906) (lf 9150566961834990714964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 14967046260) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 3309941) (lf 945866980207509578) (lf 87970662170764)) (node (lf 63225878470707) (lf 117657945423896) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101272279) (lf 990868890211549196) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393833) (lf 945832893065134092) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 10940022812) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 9298140883638609985564) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353237) (lf 122606687420454) (lf 16980353237) (lf 16980353237)) (node (lf 2105583) (lf 945837291111841812) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 1062940779310055462) (lf 4630814725)) (node (lf 1319067) (lf 1135014320964337722) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 8855274924974350483510) (lf 13893197963) (lf 13893197963)) (node (lf 13282196226605860044900) (lf 122608834904134) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3227987) (lf 118759873118268) (lf 13624270987)) (node (lf 22542605918217) (lf 136349106503696) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 9150666047623862812768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194641) (lf 666607515399782408) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013756563) (lf 3383707) (lf 990907374527807570) (lf 12013756563)) (node (lf 12013838485) (lf 9150449835259330035736) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 909808494965243924) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 76972793921548) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307817394313) (lf 1135014318951071772) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980091067) (lf 9150404808059149271080) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738600452128) (lf 122607492431922) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034753) (lf 81371645935636) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 118759201833010) (lf 4765048839)) (node (lf 2214797329) (lf 1080980471888609364) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 7822347334334842257472) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 111058459811914) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3277149) (lf 115454224498756) (lf 86321394720901)) (node (lf 7046766601) (lf 9298113855443775946768) (lf 7046766601) (lf 7046766601)) (node (lf 12544308438262509879316) (lf 122604673859592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 990866690986672136) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 9664225296) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 8265123213309972791320) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1004393987374891044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 747678908983590932) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361547) (lf 12885426211) (lf 10537361547) (lf 10537361547)) (node (lf 140750441906336) (lf 116560447045686) (lf 140750441906336) (lf 140750441906336)) (node (lf 942187) (lf 14965932088) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 90166933258276) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 90119) (lf 3244301) (lf 972892979239469092) (lf 90119)) (node (lf 85837127663781805736230924) (lf 16643981347) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 136352327729216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 108858027065412) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3178821) (lf 118760543928376) (lf 92918464454791)) (node (lf 417827) (lf 5756068777307456864272) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 9298122896727891165262) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 1062964968028889170) (lf 16175177957) (lf 16175177957))) (node (node (lf 9346855575561) (lf 3178861) (lf 945864778902536262) (lf 9346855575561)) (node (lf 15973302414) (lf 9297861658262689251352) (lf 15973302414) (lf 15973302414)) (node (lf 119311441649815) (lf 122604942196748) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 666609715228344332) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 927848735823216664) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 8855256896282189807644) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853205) (lf 1062972118612672548) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609606910140) (lf 81369229721620) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597587) (lf 3522845) (lf 118758396330022) (lf 1597587)) (node (lf 8117414157133615939724) (lf 1135014320695902262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1769608) (lf 136353804124246) (lf 1769608) (lf 1769608)) (node (lf 7047274535) (lf 7785406532) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3359055) (lf 120954064437304) (lf 1006739467)) (node (lf 10847144912192706764834) (lf 8264898028930557345808) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 120410953392339) (lf 9150666041026793046100) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 1062972122370768988) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3424633) (lf 118761349333072) (lf 1543675923)) (node (lf 12282388627) (lf 136349643374616) (lf 12282388627) (lf 12282388627)) (node (lf 14564384921) (lf 76973599350796) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710259515496) (lf 1062926485121597452) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 837759151358033948) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486450842) (lf 100066832859176) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 93464864260138) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056415) (lf 1062930883168305172) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 846770195413827626) (lf 10000375941)) (node (lf 1269911) (lf 981897981551394894) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 8855301946572114755638) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196226605860044840) (lf 122608835002438) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 1062952873937961020) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 9150404794865009737744) (lf 7046766631) (lf 7046766631)) (node (lf 51132995625029) (lf 122606687084582) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541484) (lf 738665111048454152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 3506559) (lf 14496465000) (lf 1220629)) (node (lf 12617924756) (lf 8265069170114444247064) (lf 12617924756) (lf 12617924756)) (node (lf 67626072694859) (lf 945837291984273428) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 118756651892748) (lf 16980599027) (lf 16980599027))) (node (node (lf 972861642219094152) (lf 13087604776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472861) (lf 9150449844055423057960) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474265) (lf 1004418177570586674) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050873) (lf 972868789983297572) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 1062947375842918450) (lf 13355786375)) (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 44535523106831) (lf 9150539929242110165056) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250187) (lf 14496292944) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3440993) (lf 129749620490308) (lf 702640716170477700)) (node (lf 11342758052) (lf 8855419019271705673744) (lf 11342758052) (lf 11342758052)) (node (lf 121510599237781) (lf 74773166686216) (lf 121510599237781) (lf 121510599237781)) (node (lf 16309182643) (lf 846751502105542664) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 927831143100301328) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252212596886) (lf 9150593950447406153752) (lf 135252212596886) (lf 135252212596886)) (node (lf 1810525) (lf 90166329376804) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 81368424316948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 13825761358) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 14967046200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 8707709969688055742500) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1062968270321975332) (lf 1106053)) (node (lf 88521223348365) (lf 16912769148) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 119860592590926) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 6375997508) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520455) (lf 3293509) (lf 120952453726264) (lf 11342520455)) (node (lf 1466531) (lf 7822104113566684741648) (lf 1466531) (lf 1466531)) (node (lf 12396716473473078771728) (lf 9150593980134220103758) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 122609640308818) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3285391) (lf 945864781184254022) (lf 44531361882121)) (node (lf 7583834153) (lf 8043537104443686584344) (lf 7583834153) (lf 7583834153)) (node (lf 8191327264458147414166) (lf 891789698409218060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 7305649320498383061004) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 981874339165716504) (lf 5838921751) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 8265069172313467502620) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 91263693422630) (lf 14832853149) (lf 14832853149)) (node (lf 1153060608667254972) (lf 81370840334356) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 846767996390572070) (lf 1409359877)) (node (lf 270359) (lf 963877535123947578) (lf 270359) (lf 270359)) (node (lf 58829174300683) (lf 136354072559706) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781959) (lf 122608834707526) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 3539279) (lf 103361072889916) (lf 5033287691)) (node (lf 15503532199) (lf 102264245534736) (lf 15503532199) (lf 15503532199)) (node (lf 120410819158163) (lf 9298140915524447191126) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 129757338239080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 3187075) (lf 14496366672) (lf 3422773267)) (node (lf 16308920467) (lf 8043600154838469885976) (lf 16308920467) (lf 16308920467)) (node (lf 16711885013) (lf 1004396185324437524) (lf 16711885013) (lf 16711885013)) (node (lf 140754200477912) (lf 846753702739410956) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10330428900450345598984) (lf 954870333855924252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 116559507521576) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 93464864358442) (lf 778327) (lf 778327)) (node (lf 1153058960071049438) (lf 945837292588253204) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1105927) (lf 3326251) (lf 118758665158698) (lf 1105927)) (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 8265105215404137693238) (lf 15906463885) (lf 15906463885)) (node (lf 7315742795) (lf 118760812568650) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887580933094851559428) (lf 3539287) (lf 990900775847247940) (lf 9887580933094851559428)) (node (lf 3825541157) (lf 7896134284241535614992) (lf 3825541157) (lf 3825541157)) (node (lf 46734814781461) (lf 630578720997998600) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181843694) (lf 765686707202113544) (lf 17181843694) (lf 17181843694))) (node (node (lf 46731190542357) (lf 107213658325027) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8043735262827291246616) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 990873288258060308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 6936714443421567451156) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 963877533915988008) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 9150539916047970631720) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 97864320278578) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249018097) (lf 846766893926121508) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 103361072824376) (lf 13355901063)) (node (lf 12953329821) (lf 1008926176385433690) (lf 12953329821) (lf 12953329821)) (node (lf 61028197523471) (lf 9150666030031676768320) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930667) (lf 6980100176) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723147) (lf 3539297) (lf 115455700910148) (lf 5301723147)) (node (lf 1400875) (lf 9298167898639304491024) (lf 1400875) (lf 1400875)) (node (lf 120960574963860) (lf 122610043125768) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727597867109) (lf 118756383260680) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108525703317) (lf 981891930814890000) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 9150341751067296202780) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 909817291058266148) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 990873288056438804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 14227767363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 113262180548666) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 14966128696) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 90167738662948) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1062939679798427684) (lf 1597573)) (node (lf 121508719763613) (lf 878307492667850806) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564549) (lf 14496292932) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778629) (lf 3227975) (lf 990907372917112888) (lf 10268778629)) (node (lf 10773348921001831055364) (lf 9297843639466133225488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026200147) (lf 8265105231896812109908) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449960527) (lf 14967046248) (lf 7449960527) (lf 7449960527))) (node (node (lf 88520417976457) (lf 3178869) (lf 118760812445770) (lf 88520417976457)) (node (lf 167133284139048) (lf 102264782405656) (lf 167133284139048) (lf 167133284139048)) (node (lf 123709622509781) (lf 945832893937762316) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 747674507715854348) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 1080971123154092056) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 9298113862040845713436) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890928797) (lf 1004411579695415334) (lf 123709890928797) (lf 123709890928797)) (node (lf 974943) (lf 891794097865015316) (lf 974943) (lf 974943)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 118758396723238) (lf 2483134469)) (node (lf 778267) (lf 1080966176089964602) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 138553498501216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642343) (lf 122610043633734) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3260753) (lf 118759872921660) (lf 10403029131)) (node (lf 15503646887) (lf 117657408552976) (lf 15503646887) (lf 15503646887)) (node (lf 133605092909203) (lf 9150666042126304673878) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186217) (lf 630578718380752904) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3416479) (lf 7785480272) (lf 12013707411)) (node (lf 133603213598867) (lf 7600923333064909127704) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101272217) (lf 81370236354580) (lf 15101272217) (lf 15101272217)) (node (lf 140754200477912) (lf 76972793823244) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 119307280507017) (lf 1008913529384468508) (lf 119307280507017) (lf 119307280507017)) (node (lf 1423205656265465914) (lf 131952670539816) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827031) (lf 122606955855914) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 118757188861972) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 97863514652722) (lf 4764803079)) (node (lf 2214830105) (lf 981901280086278228) (lf 2214830105) (lf 2214830105)) (node (lf 15839346828) (lf 9150666024534118629430) (lf 15839346828) (lf 15839346828)) (node (lf 8255266891) (lf 122609103339594) (lf 8255266891) (lf 8255266891))) (node (node (lf 1206980094371930116) (lf 3490139) (lf 118760812396612) (lf 1206980094371930116)) (node (lf 57728185999397) (lf 8043735258429244735504) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045589) (lf 1004393985495842824) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 909801896486043656) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046451145187346) (lf 123158389325859) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 8043744270026546003992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1062930883168428052) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 738671710534139924) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 12215148598) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 9298275998224501112872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 14965833784) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 90165322645540) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13745036271623) (lf 3178813) (lf 5369266232) (lf 13745036271623)) (node (lf 15100813465) (lf 1080987066810892384) (lf 15100813465) (lf 15100813465)) (node (lf 131405532717255) (lf 8265096221399022469198) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639371844329750628) (lf 7785406544) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1187983) (lf 3309923) (lf 14496464964) (lf 1187983)) (node (lf 15772115115) (lf 7084252369413516525592) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672326) (lf 122604674154504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724918087124272316500) (lf 945830696323792904) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312389) (lf 1135014318145765392) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 113260167282716) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 945846088077295652) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 846758098370002964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537050976269) (lf 14631067738) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459212463387459588) (lf 136351925076026) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892547) (lf 122608163520572) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 909817290051633188) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 90166933454884) (lf 155653)) (node (lf 85837127663781805736280084) (lf 16107462768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 119859653066816) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 122608163815484) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098481635332) (lf 3506497) (lf 129749620391992) (lf 9740061028098481635332)) (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 8265105228598277226574) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 1004423677276291154) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706439) (lf 3260777) (lf 129750157590596) (lf 13892706439)) (node (lf 16040419471) (lf 8264843990133075312664) (lf 16040419471) (lf 16040419471)) (node (lf 135804250415315) (lf 738667311078342668) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 878301993096364056) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 131951865233436) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 1004423674189283364) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224653501) (lf 846758101591228436) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3375389) (lf 891803990382542886) (lf 1335435)) (node (lf 6936696433977169445004) (lf 1008913531129298998) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1622152) (lf 138552693194836) (lf 1622152) (lf 1622152)) (node (lf 1892455) (lf 14966128708) (lf 1892455) (lf 1892455))) (node (node (lf 11342651529) (lf 3244363) (lf 129756868476984) (lf 11342651529)) (node (lf 1026913085091496068) (lf 92368640737296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102158438002440724053245970) (lf 9298140914424935563348) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974511) (lf 120953259155548) (lf 1974511) (lf 1974511))) (node (node (lf 87970662170760) (lf 3252619) (lf 118760812642378) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 119856968712216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136904298930391) (lf 76972794044428) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393785) (lf 118756651499532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429905047) (lf 13087506460) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 9150593952646429409308) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832803997) (lf 122606687518758) (lf 14832803997) (lf 14832803997)) (node (lf 2105567) (lf 118757188567060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 118758664765482) (lf 9463472261)) (node (lf 1319063) (lf 1116999922857476160) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 7600923349557583544374) (lf 15772377291) (lf 15772377291)) (node (lf 108807751488355205487820840) (lf 1062958370959122502) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3277139) (lf 118759873216572) (lf 11476885643)) (node (lf 57727112241189) (lf 138548129792016) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 9298240000213807661152) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8657969257) (lf 6936642379230459625480) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161240211) (lf 3408255) (lf 120960775422044) (lf 14161240211)) (node (lf 12684927125) (lf 7822347312344609701912) (lf 12684927125) (lf 12684927125)) (node (lf 51133398278219) (lf 1004413777510744084) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 1062926485121794060) (lf 8255332443) (lf 8255332443))) (node (node (lf 720660063086346376) (lf 11274616867) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100906021021) (lf 7600923341861002149928) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 1004411580500721714) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1062930883705405460) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 97863514849330) (lf 9597689991)) (node (lf 4362346521) (lf 1135023667417153620) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 7896134310629814681664) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 122609103437898) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940485) (lf 3318163) (lf 14496170052) (lf 9731940485)) (node (lf 57728185999369) (lf 8265105194513416765456) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510599237843) (lf 891787499385962504) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880243) (lf 74773770469384) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 13087408144) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 8855419023669752184856) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1004396186398179364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727731888189) (lf 747678909788897300) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12550643867) (lf 12886237248) (lf 12550643867) (lf 12550643867)) (node (lf 140750441906336) (lf 117659958689846) (lf 140750441906336) (lf 140750441906336)) (node (lf 876611) (lf 122609640030264) (lf 876611) (lf 876611)) (node (lf 3195139) (lf 1062939679261130788) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 945846088681275428) (lf 155655)) (node (lf 86322065875085) (lf 16644333688) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 138551351017536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 122608834625604) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3195205) (lf 118760812396600) (lf 9731907719)) (node (lf 1351843) (lf 83572547584016) (lf 1351843) (lf 1351843)) (node (lf 1513271053890756686) (lf 8265123242996786741326) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980517101) (lf 1062972121699680338) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 3195245) (lf 108859436433478) (lf 1140973581)) (node (lf 15973269646) (lf 92369177608216) (lf 15973269646) (lf 15973269646)) (node (lf 118211661586583) (lf 1004406080392364044) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 972858892767887372) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 954870333587488792) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 8265006121918684200988) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766869) (lf 90167738884132) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606779068) (lf 945837291111743508) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 91266444886054) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 927848738104918074) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 14966227012) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3440975) (lf 129749620686904) (lf 2885787659)) (node (lf 10847144904496058220550) (lf 8855193839290336739344) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 133605092925651) (lf 8265123247394833252438) (lf 133605092925651) (lf 133605092925651)) (node (lf 1958119) (lf 122610311397468) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 3449251) (lf 990907372917112912) (lf 1812111379)) (node (lf 16308953267) (lf 138548666662936) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043033) (lf 122604942688268) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872528070710259515448) (lf 76973599031308) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759285257) (lf 878304192388087836) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003273486385306) (lf 102265856147496) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1826911) (lf 122606955561002) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 81371645739028) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 93463857627178) (lf 11074117765)) (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 9150449851752004452406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860028456) (lf 111057050402890) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155085) (lf 3408215) (lf 108857020432452) (lf 1155085)) (node (lf 31338833174537) (lf 7822284257551779889168) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045651) (lf 122608834625599) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663541484) (lf 738665112659066888) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496403) (lf 3539327) (lf 129756868542572) (lf 15944596496403)) (node (lf 11946721428) (lf 9150512885654113337368) (lf 11946721428) (lf 11946721428)) (node (lf 67626072629275) (lf 1004418175557320724) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599019) (lf 118756651991052) (lf 16980599019) (lf 16980599019))) (node (node (lf 972865490711134344) (lf 878301994170105896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091037) (lf 8265069178910537269288) (lf 16980091037) (lf 16980091037)) (node (lf 123709890961569) (lf 1004423675128807474) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050865) (lf 747687705076613156) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 103358656905272) (lf 11208351879)) (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 8043744292016778559552) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 14967046224) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3473761) (lf 7785283652) (lf 1171471)) (node (lf 92919873962120) (lf 9298140877041540218896) (lf 92919873962120) (lf 92919873962120)) (node (lf 120960776315090) (lf 122604673957896) (lf 120960776315090) (lf 120960776315090)) (node (lf 1126035163082014898) (lf 8707709954294892953608) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14295408787) (lf 927848735286345744) (lf 14295408787) (lf 14295408787)) (node (lf 135252212498582) (lf 9298167903037351002136) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332555817045) (lf 122606552907812) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 81369229623316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 13826023502) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 122610311200824) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 846766897684250660) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 118758262603812) (lf 1138821)) (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (node (lf 13893165191) (lf 123159127523406) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 14965932100) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3342661) (lf 6979977272) (lf 92918464454789)) (node (lf 1351717) (lf 8043465042451602014224) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 9298167932724164952142) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 120960775348316) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957261) (lf 3441009) (lf 118760544305222) (lf 5435957261)) (node (lf 7583637521) (lf 8264898033328603856920) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061571222) (lf 1004411577950584844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 738667310071709708) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 981891931351760920) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 7896161312436369653788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 91265840906278) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 81371645640724) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 91266444984358) (lf 2483101701)) (node (lf 778273) (lf 981886984287633466) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 138553095848026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 945864779774967878) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033385995) (lf 3178833) (lf 103361878196284) (lf 5033385995)) (node (lf 100616656707719) (lf 105562780467216) (lf 100616656707719) (lf 100616656707719)) (node (lf 133604958691475) (lf 8855446079352376918102) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584211053) (lf 7785480287) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570453523) (lf 3219847) (lf 129756868477008) (lf 5570453523)) (node (lf 102816619585683) (lf 8264961083723387158552) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564368537) (lf 1004400583371014164) (lf 14564368537) (lf 14564368537)) (node (lf 17181909238) (lf 891789696731480076) (lf 17181909238) (lf 17181909238))) (node (node (lf 10330428900450345582600) (lf 963877533110681628) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 117659019165736) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1004418177033715754) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 945837293393559572) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 118758665257002) (lf 1006706695)) (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 15906611341) (lf 8855401025763917086774) (lf 15906611341) (lf 15906611341)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206973497100812292) (lf 3359067) (lf 108859436351556) (lf 1206973497100812292)) (node (lf 2751766537) (lf 8855364976076177129488) (lf 2751766537) (lf 2751766537)) (node (lf 64327135158293) (lf 1004379691844468744) (lf 64327135158293) (lf 64327135158293)) (node (lf 17181843692) (lf 846751500763332616) (lf 17181843692) (lf 17181843692))) (node (node (lf 46730922074117) (lf 107214597963811) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772796967) (lf 8265096191712208519192) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004423673115541524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 738671707312914452) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 1008913530189774888) (lf 1946378251) (lf 1946378251)) (node (lf 516151) (lf 8855446054063609479208) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 122607492825138) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018081) (lf 90164517339172) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 1062952873400696888) (lf 13356032135)) (node (lf 15100813469) (lf 1080983770423492698) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929465414) (lf 9298239982621621616704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 14966128720) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723143) (lf 3162467) (lf 115456506216516) (lf 5301723143)) (node (lf 1342130965958639626) (lf 9150666003643397701648) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 120960776315028) (lf 990866691188293640) (lf 120960776315028) (lf 120960776315028)) (node (lf 68727597867093) (lf 990866690986868744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 100066027552796) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 1004413778584485924) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 81370840236052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 116560715481146) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 129749620613176) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 891802891542118436) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 765703199876530214) (lf 1138823)) (node (lf 103914386137229) (lf 927848737836482614) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 119860995244116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 14967046212) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342520453) (lf 3260743) (lf 115455700910136) (lf 11342520453)) (node (lf 10773348921001831055364) (lf 85771570872336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033483997203) (lf 8855401042256591503444) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449927759) (lf 129756868477023) (lf 7449927759) (lf 7449927759))) (node (node (lf 720655664502898824) (lf 3195253) (lf 111058459689034) (lf 720655664502898824)) (node (lf 167133283942416) (lf 105563317338136) (lf 167133283942416) (lf 167133283942416)) (node (lf 14564384981) (lf 1004418175020449804) (lf 14564384981) (lf 14564384981)) (node (lf 16577650871) (lf 846753699786588172) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1116999920173121560) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 8043744272225569259548) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 1004418176765280294) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 7748542319452104507412) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 118758396821542) (lf 4630618117)) (node (lf 188431) (lf 1080971125435793466) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 136355548954736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 990900776048754758) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3293521) (lf 103361072988220) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 119856431841296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361344659) (lf 9150593986731289870426) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129722695761) (lf 6936606350433440595976) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 3506557) (lf 129750157590608) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 8043645190834743672856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136904298930329) (lf 122605479165972) (lf 136904298930329) (lf 136904298930329)) (node (lf 17181909208) (lf 7748542315054057996300) (lf 17181909208) (lf 17181909208))) (node (node (lf 88520954912905) (lf 1080971123422527516) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559227) (lf 136350717116456) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 1062972119015325738) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 990873288862040084) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 1062947375842525234) (lf 2617368583)) (node (lf 2214830097) (lf 1008922875703066708) (lf 2214830097) (lf 2214830097)) (node (lf 129757137682572) (lf 9298239977124063477814) (lf 129757137682572) (lf 129757137682572)) (node (lf 8255266859) (lf 1062960569982378058) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720907) (lf 3539291) (lf 990902974870536260) (lf 86321394720907)) (node (lf 57727112224777) (lf 8265096187314162008080) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135043605) (lf 1004400582565707784) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 74772159856648) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 136352529055779) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 8265105198911463276568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1062972117538930708) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 747678905762365460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 12214362166) (lf 6107389979) (lf 6107389979)) (node (lf 141300197728417) (lf 102266795671606) (lf 141300197728417) (lf 141300197728417)) (node (lf 876645) (lf 122608834625592) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 945846087204667428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 115454224400440) (lf 13745036271621)) (node (lf 12953329809) (lf 1080987068958376032) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998051014) (lf 8855392031758801862734) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1639378441600868458) (lf 14966227024) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892722831) (lf 3342691) (lf 120953259130948) (lf 13892722831)) (node (lf 129205167022219) (lf 7600761203478323494936) (lf 129205167022219) (lf 129205167022219)) (node (lf 12617996332616565440534) (lf 74774576095240) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724936101522781798484) (lf 990910674404868104) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670533) (lf 878287699444989976) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953443865) (lf 116558702215196) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 1004418176631062564) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 7305757411287486660628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 14631329882) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 138550948364346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892515) (lf 103360469008444) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 909817291662245924) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 1062939679261327396) (lf 286725)) (node (lf 85837127663781805736280076) (lf 16107044931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 123158187999296) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 1062972120223285308) (lf 1597603) (lf 1597603))) (node (node (lf 9740061028098951421958) (lf 3522881) (lf 7785185336) (lf 9740061028098951421958)) (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 8855401038958056620110) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484331) (lf 115455701016658) (lf 16980484331) (lf 16980484331))) (node (node (lf 1695887) (lf 3309929) (lf 7748542346939895201862) (lf 1695887)) (node (lf 11409866894) (lf 8855139800492854706200) (lf 11409866894) (lf 11409866894)) (node (lf 119311441748119) (lf 1004392886252634124) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 666609714423037964) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910035) (lf 878304192119652376) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 136349911810076) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 90166933577764) (lf 15101305051) (lf 15101305051)) (node (lf 139104127525053) (lf 891794094777991188) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3391773) (lf 909818389160460326) (lf 1597579)) (node (lf 8117288054694580748428) (lf 1080971125167358006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14497136776) (lf 123159664394326) (lf 14497136776) (lf 14497136776)) (node (lf 7449944167) (lf 129749620613188) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 3260747) (lf 14496464952) (lf 6198790635083801870468)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 9150593983432754987092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 122610311299164) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662154376) (lf 3375481) (lf 118760812740682) (lf 87970662154376)) (node (lf 11289920815357025861650) (lf 123155503644696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709622509721) (lf 122604942589964) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926621122665) (lf 990868890009927692) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7896026202252887867526) (lf 819744752848519196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846779546229620890) (lf 9298167905236374257692) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053717661) (lf 122606955462698) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 990873288056635412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 93465468141610) (lf 10000343173)) (node (lf 1319055) (lf 954876383787122766) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 7822284278442500816950) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960349040680) (lf 108859436351551) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 3293523) (lf 990895279094595644) (lf 13624369291)) (node (lf 3825541159) (lf 7084369458605781860368) (lf 3825541159) (lf 3825541159)) (node (lf 8929206034056095482002) (lf 9298276029010826690656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584161873) (lf 666607519426314248) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161436819) (lf 3441023) (lf 120960775520348) (lf 14161436819)) (node (lf 103366039732372) (lf 7896134288639582126104) (lf 103366039732372) (lf 103366039732372)) (node (lf 51133398278171) (lf 81370236452884) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266907) (lf 945832895347048460) (lf 8255266907) (lf 8255266907))) (node (node (lf 7969714099905612644488) (lf 11275624488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559197) (lf 8265006128515753967656) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 97862910869554) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969217) (lf 747687701855387684) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3326259) (lf 118759202029618) (lf 10134560903)) (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806795) (lf 8265069192104676802624) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726059) (lf 115455096930384) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537279629) (lf 3375457) (lf 120952453726276) (lf 10537279629)) (node (lf 92919941079177) (lf 8855401004873196158992) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530389) (lf 1004411577682149384) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 1062924286098341896) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108257235091) (lf 878301992559493136) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617260679318) (lf 9150566928849641881624) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956933029609626) (lf 1004400584444756004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 6936741465019331723284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 12885450816) (lf 14698127515) (lf 14698127515)) (node (lf 17181450400) (lf 119858981978166) (lf 17181450400) (lf 17181450400)) (node (lf 876579) (lf 14496030776) (lf 876579) (lf 876579)) (node (lf 3219847) (lf 90167738564644) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 990910676283916324) (lf 155659)) (node (lf 103914386186389) (lf 16643981379) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504384708614) (lf 116562057658446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 111057050353732) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3227973) (lf 111058459639864) (lf 92919001325703)) (node (lf 1368227) (lf 6715299469142098378768) (lf 1368227) (lf 1368227)) (node (lf 1513262256791076880) (lf 9150566958536455831630) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484325) (lf 115456506216511) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973577) (lf 3244397) (lf 972892981521170502) (lf 1140973577)) (node (lf 130853293572238) (lf 6715371531134182948888) (lf 130853293572238) (lf 130853293572238)) (node (lf 135804116066455) (lf 76972189843468) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 738667308461096972) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 963859940656201752) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 8855301932278463594524) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733455517) (lf 122606553301028) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513899808129212) (lf 118757188468756) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3440927) (lf 1062940778772758566) (lf 1089541)) (node (lf 8117414157133615890572) (lf 954865386523361338) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 909835982755938374) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3457359) (lf 7785480248) (lf 5033271307)) (node (lf 12282306727) (lf 9150341744470226436112) (lf 12282306727) (lf 12282306727)) (node (lf 118211795902611) (lf 8855419057754612645974) (lf 118211795902611) (lf 118211795902611)) (node (lf 1958095) (lf 129749620686911) (lf 1958095) (lf 1958095))) (node (node (lf 3422724115) (lf 3506553) (lf 115455700910160) (lf 3422724115)) (node (lf 12550824083) (lf 7084369463003828371480) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 1004392886789505044) (lf 15101272277) (lf 15101272277)) (node (lf 13872528070710259417144) (lf 846753701128798220) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 927848736091652124) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126002723126591642) (lf 105564391079976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 1004411579963850794) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 972892978165727252) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 118758664962090) (lf 11074183301)) (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 9150512902146787754038) (lf 15906611403) (lf 15906611403)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3424599) (lf 945864778902454340) (lf 15944059559947)) (node (lf 57728185999399) (lf 8265006115321614434320) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995624981) (lf 14965932095) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175186156) (lf 747672308692598792) (lf 16175186156) (lf 16175186156))) (node (node (lf 46730922074131) (lf 107212047671312) (lf 120954064535644) (lf 46730922074131)) (node (lf 103366039732372) (lf 9298086838244058185752) (lf 103366039732372) (lf 103366039732372)) (node (lf 104576584825608357357961290) (lf 118757188689940) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 1062926485658894348) (lf 16980599003) (lf 16980599003))) (node (node (lf 972865490711117960) (lf 878307491728326696) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1135012671898730652) (lf 8855364989270316662824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345474209) (lf 122607492726834) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050849) (lf 765702103586127908) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 945859281344233528) (lf 13355835527)) (node (lf 10805813401) (lf 1117010368419266646) (lf 10805813401) (lf 10805813401)) (node (lf 43435743043599) (lf 8265123235300205346880) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 120952655151184) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3490145) (lf 118761349333060) (lf 1140973575)) (node (lf 11342758024) (lf 8855446040869469945872) (lf 11342758024) (lf 11342758024)) (node (lf 990910679573217428) (lf 1004418174752014344) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727597867123) (lf 74772159954952) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657349) (lf 954870333050617872) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 9150666008041444212760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057755) (lf 891802892548751396) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 945837291111645204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 14227767331) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 6979838008) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 90165322743844) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 1062939679261524004) (lf 1204357)) (node (lf 121506840682645) (lf 837769597188259894) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503909063) (lf 131955220676686) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 115455096930372) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907717) (lf 3162439) (lf 129749620490296) (lf 9731907717)) (node (lf 1315073083908046852) (lf 8264825971336519286800) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 122610312216668) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957257) (lf 3457393) (lf 990900777458040902) (lf 5435957257)) (node (lf 7583834129) (lf 9150341748868272947224) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061472918) (lf 909804096918732812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 972867688861040652) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 1008895936929988632) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 8043735265026314502172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305045) (lf 122606687027238) (lf 15101305045) (lf 15101305045)) (node (lf 1056863) (lf 891794095449096212) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 91266445082662) (lf 4630585349)) (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 131956428636256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3211601) (lf 909830485801779260) (lf 5033517067)) (node (lf 127005875314855) (lf 113259361976336) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 9150593984532266614870) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856913489) (lf 14966227048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 3375485) (lf 14496464976) (lf 10134659219)) (node (lf 133603213631667) (lf 8855256894083166552088) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762026649) (lf 122605479067668) (lf 136903762026649) (lf 136903762026649)) (node (lf 140754200477912) (lf 76971183210508) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84122774184073) (lf 981874339434151964) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 119858042454056) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 122610043404330) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 990910675210174484) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 97861098733618) (lf 1543577607)) (node (lf 999887088542466190) (lf 1135020368882270286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15839494346) (lf 8265123229802647207990) (lf 15839494346) (lf 15839494346)) (node (lf 7449960523) (lf 1004423676739420234) (lf 7449960523) (lf 7449960523))) (node (node (lf 1206980094371930122) (lf 3391835) (lf 111056043720772) (lf 1206980094371930122)) (node (lf 7046766629) (lf 9150512881256066826256) (lf 7046766629) (lf 7046766629)) (node (lf 64327672045637) (lf 1004384089891045384) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 74771354550280) (lf 1990771) (lf 1990771))) (node (node (lf 10182728842672787832836) (lf 107214866432035) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93694038668630720082395158) (lf 8855392002071987912728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 81370840555540) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 738671708118220820) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1116999921246863400) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 103360468844600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 891802890870915108) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 103361878130744) (lf 7305658333200028598407)) (node (lf 10805780625) (lf 1117012567442522202) (lf 10805780625) (lf 10805780625)) (node (lf 100949364644900102929465358) (lf 7896161339924160348238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 129749620613200) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3195235) (lf 120960775323716) (lf 9731956875)) (node (lf 10994736881380117200906) (lf 85772107743256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 1004423672310235144) (lf 1761367) (lf 1761367)) (node (lf 66528306045013) (lf 74773770665992) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 117108257235077) (lf 1008913528579162128) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 102265050841116) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 90166329475108) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 1062930883168108564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 14362632278) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 123157785346106) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 129757338239032) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 8117459195324550135844) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 801731996895559718) (lf 1204359)) (node (lf 121506572181645) (lf 954870335600754742) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564253833) (lf 123159530176596) (lf 14564253833) (lf 14564253833)) (node (lf 6778560549) (lf 120952655151172) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 3293511) (lf 115456506216504) (lf 92919001391241)) (node (lf 1315106069256880132) (lf 7084252365015470014480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026216531) (lf 8265123246295321624660) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 129757339123820) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3228021) (lf 972892981789605962) (lf 720655664502898824)) (node (lf 1369155863667081232) (lf 113259898847256) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 136903762043093) (lf 118756651819020) (lf 136903762043093) (lf 136903762043093)) (node (lf 9150697582724241866934) (lf 76970377805836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 8265123215508996046876) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 122610043371558) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 972888580119150612) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 1062940778773151782) (lf 2483200005)) (node (lf 778263) (lf 1116999922454822970) (lf 778263) (lf 778263)) (node (lf 14698537163) (lf 138554572243056) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 1004423676470984774) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3162451) (lf 1062952873400860732) (lf 13624254603)) (node (lf 1384489) (lf 123154966773776) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 9298167939321234718810) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584194665) (lf 972854494452875272) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 3539325) (lf 990910679370924114) (lf 12013723795)) (node (lf 12685041829) (lf 8265006119719660945432) (lf 12685041829) (lf 12685041829)) (node (lf 16711884953) (lf 891794096455729172) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 118756651696140) (lf 2056315) (lf 2056315))) (node (node (lf 119307817394325) (lf 1116999920441557020) (lf 119307817394325) (lf 119307817394325)) (node (lf 139101174472891) (lf 138549740404776) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 122606955954218) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 990873289667346452) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 97861904138290) (lf 4764852231)) (node (lf 4362346525) (lf 1008922877850550356) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 8265123232001670463546) (lf 129757137682572) (lf 129757137682572)) (node (lf 7181262891) (lf 1062972121162809418) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3178845) (lf 1062960569982206020) (lf 9731940491)) (node (lf 3825541129) (lf 8855391997673941401616) (lf 3825541129) (lf 3825541129)) (node (lf 12544308438262509879364) (lf 122604673761288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255332403) (lf 945830694041878536) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046450943836164) (lf 878287698908119056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 8855401009271242670104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 81371645861908) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 6936723450620822208532) (lf 2072701) (lf 2072701))) (node (node (lf 85232590957988797898440714) (lf 13087719478) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953551008) (lf 105565330604086) (lf 12953551008) (lf 12953551008)) (node (lf 876647) (lf 122609103093816) (lf 876647) (lf 876647)) (node (lf 9482761497348356702400) (lf 118758262112292) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 14496071736) (lf 22541666230281)) (node (lf 15100813457) (lf 1117015865977405536) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 9150539936938691559502) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1639378441399517284) (lf 118761349439570) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171595) (lf 3178857) (lf 120954064437316) (lf 1171595)) (node (lf 1053944578863022218) (lf 7822122132363240767512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 122604674252808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 118756383457288) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 878294296514854936) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023593) (lf 117658213859356) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 118758262431780) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 846758099175309332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569877) (lf 15033720928) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 113262583201856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 122608163618876) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 945846087204864036) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p36270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af43f5890f0cf5150e10c90a70fde1b6c84c85e90bc602a4011860b0be617c43fb91b31116224c3f187f3114220f421d8543098a13a47b880411bd218848d08fde9bd3429c3f786dd20b2178c85286230c1619fc3b691d09bcf17cc2f884c909a246ea3f7c7ef214a231630590a7043241fc3fb88930fe620f42f2c6211fbe0a148e485e48fdf0864853860b20fe1fdc44787eb0fde243c84680c9208a204e32a91b08fef0fac1fe83f9007a132479280bb23591fbe329821923aa3f7c83f90a70c16424435e91b30cee1db483887f70fc61fbc21047f7a0fe0fac853888b0ff223123f7d0a70c16194c35e821923aa3f7c83f91b30cee1db4838876b21420fac0548023003a17cc2f885ed1bce37a43f0885d114222fc47a843b0872150c231841d23ae131426484e907f23dc4447889100821fac3f7880b10260cfc82c828b025e0c9c8df81dd0fed475e27b907f07d6426426884a5026a04c482c83431ee146ce1f580a90046182c2f985f11216243c3f187eb1142223c21d83f90a86132426891b2a3ab19c48e9c2950c45473e2f591b5921624cc47a4219843241fa8bdc76b09b61bf2845c11521210a661428298912f0b5c7ef4679850a46d210cc2191fbe010c1f58285214e182c33c80471ee2225c3fc467984323f7c02182850cf2429c30585f50be600b4845889791261fcc41e85e585ae0a7214fc285053d086633c85f50be60124016907f214e182c10c8f25007a179444b908b87d61fe42008f7109a204f484c48978c4242942fa85f3009200b409490a70c1617bc445888f0fc61fac42e890f112e0cfc82c828b0dba0c9c1c282ff208a240632a867a912f188485290a720e21f9e3b6867c8bcb188435f90a4843319e42fa85f3009200b431090a5043241c435f8621214a429c3b6907f0c16179433e907f07d60124853860b121a243c3f387eb1202223c44b87f9014e05947b845e5a14a1db41f58deb0232046c8be8f71008217948e742199bd6012433c85f50be600b410c8f7120fe0fac31090a5214e182c3fc888f0d7e1fac48785e50cf5225e15f82e71097191c315902a8433086410e917d023203aa33cc8970cf241c4425907f008223161a28f709097225c33c90710bea17bc6f58fdf00763c944259045118a0bfa425c8971fbe01a481582c523924294143806b211618a4029884b22f5472631091c88cf3225c33c91c99fbe010c83f4679912e01a4815806700ca004c8538deb0c4241fc852803d00823c947b88679238f03ac106821304ad19e608482cb0cf123160338065002608641cf8256912f471c034902b20fe47247ef806b211618a41f680530c160ff444587e3112e1034231860b0c4242941fe888f0fd6243c14390a70be617bc8e985e30ca6423422688c520e21db435f867c918b22443f78621214a182c1a288c4a3a7182c1fe888b0fc623d431090a50bd6473c36e876d20b2474619f9070a39f0ff433f91cd911e472e492890e8433086408d80eaa39301a481582870c160b1414e51c780d6422c029801f20fe20f43f98893106a1f8c44b862907da429c30585f30be2103c1ff84f7099213442619098918b23147b851c58d7e191a8d0c2d70535231646284db09aa42842ab9098918b231449091a10dfa1dac85045e58ca6423426e85e50bc611443fc90a111221dac8e1c7ef12421bf28dfc463214e19c4190828b0c1617d42f985ed0dba188c2f586290c56422c8158075083a46fc15e91c18e3a06941b551bf85ce3b848dec11101a946ee84c8557098946e64508933111546de3f5890f236146d601d829ea367131484c51b18d7e19ea8d7c8a1126620d28d6c3eb0ff23dc401180151bd60fe41fe84d7007a00dc8508f251dc2087c05c8183235706f40db82568ff3186c02084dd08011fde0af815d0022096c0c48207104a209c3fc87f7105a206c1208055036546a626a813102bd469e30e829ea34b1c740d28514a347098412085c5105a250c47351a18a86155c84c83f10db604c4253519f907646764898812a33722844998806a333063438181b30e5e465e40f88f1125d46561238245061a1eb41b651938cce182401382fea3231a94186518f87aa062c382835d0e5e21a44a18926a31b1d3c2b246d5817a03aa340c5b70bb119f634085dd0cf91b3e36787a30da9240e30787fd10061f9c3f9891d120e215e37d85e10c9119e635f860d0eda0c7442b88590fce1fac48689030cf2177c323517d827204dc12b4841a2fa21028c5c6af08fd1e4e2de86af09051e463c8879f0f254626039802ca30f06640e251858b7a11fa44fc8e5113d460e49988a0a3031f8c44b517f800e000431582aca2fb24cc47f4849926621228bdc0070006195417a51798eda19fa8bbc19b04ad45d63f788c48013002400091738c5210328b8c64911331f9c48048638fde218a42fc7e71131210e421893510bd45be33f88a11266242a425c84b055945b649a8842a2d7188488048a98fe622a2425c843126a212a8b4c7bf0e59459e499884090c32184426c9251099459631586488347067c0d1802ca2c706840ce802c832f065c0ca802ca2c301d415e515f8b7210fc23f409584e60f92045c08b012a00b28aec6c70d8642b28adc245049608aa8acc247049a08aa14dc2850535455e36186c7219145563d2806d00e2095a8a9c26d07b5) (ReplayFast.packedGroup 6 0x25243ce4941929a1e7247ec9450f3923ee4a5879c91f3251c3ce48f792821e722f5c8f90bd523d647b85ea906723d42f5483191fa17aa417c8fb0bd509064188240905b20cc1204823905e09023fac82d0481077e41181de80231fd400847f18fe200423f6c7ed00211fa63f480108fcb1f9400847e18fc200421c9c3d307250e561e98394872f0f4c1cb45538b62154a27dc5b309f513fe2d984fe89fb16cc27e45018b66140223ac5b508e911e62da8478886f0fbc21b443b87de10ea21ac3ef0869129e1f884a6a54716bc2e245c18b5e17022e1c5af0b8549c61369270a4d30b9c934518d8b7246322ecc5b70bb131361738c4ca4230a049085235851e48d2904c5bb241149261489248a47f0fdc91f51f184d647c2902c65f240947de13e91f6a3c71bac8f147f987d61fe2487c275121d379e1e98de6881f0fb420750598b724162241c5bd090515862dc8560889b0fd4226447d8b7a11f2240c5bd090112fe1fb84be857b0a3c15e42ff85220bfa263c3f7098d13061fb84c08a3316ec28c45178b76145a28ac5bb0a290cf6149833c883b0fcc20e44c587ee1312288c5bb0a21144e2dd85128bab16dc2ea52a18d46457a2b4c5b90ad115962dc85648ac716e42b145678b72159a2e9c5b70ba517462db85d08baf16dc2eb527b87e649ea919c62123b1486e1fb92328c0f0a4490d40218c0e00821e5c273079546962dd91a4a53f1a94369529d808a029a94dc91b0df54a660d8929791d62076496881c8c630af4318830aa52b01041ff529382be4a468fe83fea51f04c45e148d191e22342435c92d10d54a3607d928b84ee0492944c6fb250f0ffc942c89312454a0e0978bc2a5032054491527f8c6a1cd293ec6830d121822213c069084d49ee03a8637083949e614987510e960cf293bc10301fe00b21ffc3eb07fd49d6389927383320daa938c5af0f921712937c7c90af6054c59791d124cd49b693684d509a23e3a936cfaf09ba43ba261c3f7098549ae07d9190a4d30a3402492350bda0a92933c25f076649960eb8204a4c7135487852618f8216cc350849711aa235c4a1893b11ce23342e2823309fd497e3e0857b165e4976130925b91e60814415c88910551a860ee8749092e154a2e4c5af0b911a7e350869f0c1149660cc8366a4af16bc3e085c50e562f06475892b925a24aa597c5af04c215ec2e24b0f965e2f045888375161d2f061c0837b17812cbe1c1837906fe2cba4e7d25712fe0e044e7525787060dfc4c4525580d2011c0535253864a4946093888aa49f3efc87f84d3228549363d087a70f112f0e1f5804102ba47f41ff44c38dd6130a59ccbc31671492e9238b86a16b358474984d31c593e167c290c109a642d2261c1470985275e4eb8a4506fa2672924c3f50cde1822923cc0b07662fea010c5fb00420af2922c5b70a7609ec3e785d4a487090c12581c4989b012403480a690a7195405685eb05ea23f443e8852978731341be8373178531365e5837718992d0e124825303892ce659c8b1706e22d0a920d22f04de092c114523f827a131291ed231246948ee00f80a6a47316ec2db8540a46f0cf401682f903da0eb291ac069057948ce2dc85bb097d48c631a86310f650c961458324a45f09bc0e2522d87ee04f4261522b8ea20eaa914c3f70985489e314805b0c920214912c90710072394401522384ee073286ad0d521c21194876522184f20f8e1e483e2a43f1d441d6521d83ca08aa90dc66f01920bfa90cc27307bd485e3088648a1bf195432f90dea42b0c24909c6ad0d5218221fdc3eb07f517663ec85d8a4231f741f3520f8c220ffa906c115022e3aea905c7b90eed48260cd8514a40f00f42005205851202dc17b44018c2e1002449c8e51125480e121824b039920564728814a4030e0c37d51ff87d607f43fc88a123fb225440bc87d102d458631b9160a3f71f742eb51f98fba0a041f251f781f6048a1e5c3cb23eb1f441f251f38f7a0f6a8f8c5af0f8a122c2e351ef84fa0f928f6c3eb0c2e0ff22a1c0ad0a8545e630a9178a3d7186432a8289015a19e417a8849106947a63a687cb0f65479e1f985bd0b7610728f2c27f2369073e3ee81ce90bb02dc17a412792662172090c127048e04820e7c5b7050217620e5c1cb048a073a8f1c147098d0d6e1ea835aa3c300dc1fe808123bf1fbc44651dd806e0ff28edc3f300de041c20e4339805a458c19c836aa3b3013415251d78b76068c01681e104ad47562d785c70406474647488279276209a8e4c279237f066c0e6474d8e9a1d2c30451bb84fa46d607d8124854b0a341525161851e45828d9c7d707cd46b63a785950f1d462e0ec8554a11b16f4083918a88ff0fcc186847f00ea107282cc75309621592822c88511df23c44774de9809645f40164de78e9207741ca490f8b6e166c2ea422f8a661cca116c22d048608ba462c5eb236a19fa450c4dd025e057a14ec6130539103e3168063081d1ff614d87f781061fce41b87ef926a1ff23f5c6a50da1086610c90a2884f01d4213473d8ea21eca39cc73d0f421ce210cc21908551f8e4658943103117a616e829a8bcb1dac33f45438062044c06a4219a0fe429c3f785e90c16086485084d707f2223c44987eb0fe6243c41e85e51bd1086685387ef0bd2178c10c80230c16150c8468de7212223141fc90a5111e)) (q (ReplayFast.packedGroup 6 0x7749e6c871072d4f2e0f2922aa5eb168c3a7843f25be4b3c2b08457049a12c434392f50f250ae608182b906194f2602280eaa78f12ac28a520f8b5e063490785c8a75f1abc9d753c58e821de29ccd39904094f0e23b93c1915e23b20b5c1e102d6089a9dfc57904ce4eda9dec1a50a2d4eee0cd8516a7730c545de53b7a5464ac43bb494190de2502978c7bb25e14ed693b830ca7670fdc1fa8562a76314d40e453af820e0c329d6c1e504514eae385835aa753423430392bca47b111c0f78566839b48f40e681cb02ee065a91ec08f0132065c91e802ca74f10fc9d153a583261c2c8fd53a38f3e1e8c9d0c567049a46129cfc3e7273b1e843d19388a73720ac1035399905221da49fc1d70e8624fc10353978c220ff29cac04b0da94e4e02580eaa7230f4c43887f5072a0614190836aa71f09342b3538d913223d29c3c2af06120c1c3d69386a7171ad49595389855e0c349c3c25106d94af608392bca70b0ff49c1c0d52703203c44a537f912a0ff23f8c7f110a14df6324937b913222329bcc07926b94dde116915904564ddc08f533384ea4cca9bbc047011a4d7a9bac04700ca00b29b9c065014d4dc695892a2a6df093409252df8e9e4b7a0dac26102a606d4597536d919e23aa9b5c41509014da646b88e88a9f125c2a7536790522212989d31307fd4d9603c8424a6c7232c47385c8866b0ae419a802ca6c301a401651d78fb647ba3f6c0dd01c7038c8eb41878312061c19288630fd94cd60eb9334a6bf07840f1802ca6bb0a9c177535b83d2095a99ac3b726694d660c581b2a6af09f48fa53558b9206d694b81b4a6a71e843d3878ea6a31f3c3a8878ea69f1c543d9534d8eaa0eac372c6e50f654d2e13987db07c94d263249347913220da9a2c7a306194d0e44288ef0b914d063ac83aca67f075c1d98206a67b0edc983533b8afa1eec2e353398f520eb299bc1d7266b1d0c1cb53338fb2175a8bbc5bb22ed4cc63ec92a6a65f1f6c369532d92422202995c16f02c600b2977c7cf25dd4ca63ee91fea64f167c13a8934a64b03b411c92d2a647172494b81b282fb03a40be8226a5671f1495991f0a6432264486531f8f9e1674963531d860e0c3435482fea63701e409253198d1a1b3a98bc61f262b010c1fc829b262720fc44a531184a20712987c3db258a06ca986c75b0ad14c2e05191baa6131c2c0c98500a60f1d0c0eb857d0f76098447388e910e2209c4908397040e1de48b980ad0caa19ec485930590920bd2981c09f04ee0472980c12710660c94384869711ed0cee3aa81e906760eba49fc779105720ac49f52ff8146048297ec1dd0e920e5a97dc1dd0aa94be60cc836ca5ef028494552f588261822979c6930da14bc695985c6a5df09d42d085d6a5db16742eb52eb83ce159a974c24d023d4b9e0ec857725cb1d042aa52e3883e0492970c0c908b14b7e21f8566a59b098496652dd887e423296dc0e702454a9e13a92a6a5b307c43ad8566a5af054c10252d590422372969c39705e60c2a968c0fb06154b3e3478788a59b47c4965d1d1040d4b2607d92bea5871f2496152c784fe175a962c81f11094b0e1be8888a58307643a084970aa54afe352830aa57b1abc18552bba2ea224294dc8bf25354ae63a08552a56f248447e52b5a5464ace3bc92b1924223a2957c53b255b09ec34052ab8a5e1a02954c0e7044d4a9e2cf85d6a54b0ff4930c893105d48f60b381c8a46f23dc473520f8fea239a033c27307cd0196032806704ad47fe13c83e6a3f7090447d51f38d4612028f0c04501d6477600e80a6a3ab186c94451c78822145a8d3c7411231468e3dd91938afa4a8a8c7c0412511462e3528308a2f721e447951738eee18543bc5153852648da59cc04b238d214e1448852961f16bc8d14631851e18c24ebc70324c1273e147923c929b09848ea494b87d647822e2c7c10b8925261489192928f18548bd45e58c2a17924a2c37b231d1a862d886a0928700dc907493b939e275a49ccb0f167124d62db91fa92670f448f9440187d61002496c3eb23b9249602091fe90bb197c42e49198b62462a478c3ed22e5239601f91a6853b0a1414e48a18082228246dc61323410a5e142829685ef0a2417b42f585120bd221ec3ef0879171e2d785c688130fb4204435d87aa0d72155c28705550ab614382ac88730fbc21c435f87aa0d7a1acc3d506b10d5e1ea8356864f0a2c193488987a2454a1edc3d107b50ff61f583fc87f30fac1fc44a587e21292205c3ed081510361f6840c89470fc425144a987e212a22a8c5b10aa115562d8855488ef16d423b454f8b62153a416c8891059221e444888690f3222443c486f911221ba410c889104109064788240905323c441448b191e222c243ec8f111b5207e478881e802321f4008485b90fa216a41fc87d107d203e43e880e900b21f4402486790fa219a3f8c8e50fe122f647288bc901b239440648c791ca231a48bc919122d22be48c88ae919324b446448cf925a233a490c93b1271235e49d88d690e724ec43948f7928623da3fac9430fe923564a188d49197250c46548ab928622aa438c94310e121a64a188689227244c49048e39226238a0efc92503bd238649288e09173249445c48a5924a229242cc92510b1202e492880a916f24d445b4833926620ca3f0c9330fc122fe49988be8f3b) (q (ReplayFast.packedGroup 6 0x538a65ac2550b7609242de84850916538c5694ae584aa16dc2dd82490b7a321465a848915ca538e050811e995f39d42dd85bd195e3a9c22a84511d66389472d861729d612142458ad30142538c21254eb8b7616f4643848708ca2b9c72180a129c749ec67d8da3129701644a54caf995e16ec2b68e9b29c614d464e54e38b7616f4242853518ed32be2db85bb0b7216f46568caf090a320aa13c7b10f4a1b4a5afc7b10f4a1b4c2de85bb168e16dc5ae8b5f1a43121473a4cd599aa34829f4c13d098d459648989049a2b1ac43484d0d8b7616e4a744cd59a4e509c68687ab0f4a092412787af1a2a010c01b80411a0e335468181c10686342c1f28d2d0e6a0eac394923927d2492a68acd2729c6184468594eb07fe223444c8d1522c953ae3d287af099253aca76c735247153aea758d03099216ec2dc81651a5a130468ec4d11a3953ae26e8d2ca9d304f426054e7902e057aa72c3f723c5509ea1394e385c2342aa13d4270c220ff4446889922ca342c68ac7291a59342668a927b1a11509e02180411a0e0d1468151658c2216ec2de94571a2a49ec8b28d088b431f3c2d09426a9c32e6c5cbc56f172d537e3ad81f10759529630b94a4a9bb1b7c3a18326a9b70a3c14682eaa9b316bc2bc86f50b8a2f043964b0b878648aa581cb0316162c1239ec7cd0e79535e1fc94d5a6f6191a8e2c2e323894ba612192e8a9a70e1417f54d180c60ab2a67c0ad2609231e4638864a99b473ca3954cb8e9e1582a64d3470535531e05780d4a98b18ac02c82aca98302bca6054c38c52016c20654c18ca610e28b6d16d0fc952fe40b815ca7f31c749fc54bd883a01ac215516f815e194c8b78438a977155c91f54138086504aa5cc7c307b6219c39654b78c3a1b7414d8325024e20d2a5ac7f510fd52ce09a86e1094d52c60078326a95f187c02183fc90cf221c4984831864e219c418528787722ff2058d2870df9017614380b100ba0042a56c6550cfd52ae2a284a6a947528c488867ea9531cd4394924aa94f06b45e154a587fe473433d545f8086517aa51c8930ff1528639486faa5ab4b540d945e58caa1792a4fc6bd0c8d489604192250c8d52763638646a93718a432354998c1a18a435e93218c8e4c8433d54978d8e2b0256ac6d302461b1c08a8ad4a92b0dcc5585493913e20baa48d1c31139523e1bd838117bd523609d833ca91706349f99489a32e06c2a43c9130df5521626e9282a903010ca40829aa907016c0425481906e2264a2b547f80b606b4042547d815a0352a3dc8d111f50a7601a829ca8f3195441953498c264d2414e54778c3a0a6a547ca8f06ea2a428cfc12f233d51d610e878ca8bb045406a429f8086187c14f53138c3e010ca2e429fa6260a7a204c629081151ce35e867aa8bb517414f5471876e2fc2a37c86d103e06c2a36c83d101a0362a35c1470dd60cf2625cc7306f6312aa34c1ad1655519e605837317d9519636e812f28ca0c944328127102a246c0ae83810df551961ba837328c9480636e812f28ce0c944328127102a246c900815ca8cf0ddc1bc946582ba4a0437d54638c1a46c2a30c0ad01b1517e14d945d907a516e44983fca33f05748cf829ca8b305748cf829aa8af18a490b54558a0648b2a29c6e1026a1292a28c6dd0df5513e1e9874311ed5136434887ea8970a441478308a89312ec28c54478fb647fa374c7d30d991b9637486e4a88b1d0c3bc54438fb24b1aa20c247230950fe0cd81c6a78709ac07893c30b9150f60738271045550ee13c83de8fe700d416c861d010a1fcc14d543980b200dc04291df07f550de29a842aa313095c9f69188a86b100c212543383e21d6c2b253b78f764edaa18c7d50e6d50be07b80f9005950b613d92ed8f9e4bb2a15c1d728531d0c1ca4935850224d2a13c2750ba9509613f8680a2ab1e8c8aa830ca8471c2c0c9835ca84309f48d953e3876e2fe2010c27d01f600849f1541f8afa081aa0ec18d0e0613faa0dc7a1281d50662428b1ea82f1b2448b879ca82b15f449f54138c3e0ffa49fc3b7127d5046a0882e305aa3f8aa08cee505ae3b22a06c5c9280a21be43788f2804309f407d91f7017a5034181829100420ae41f383df0f420ef417f860101ca503e8b1802d06560daaa06c30d0f460f941de931c80434c2c8fb80bd052203ec13e940d07ca1e7c3d1830d004246ec0228069246a00b42fb82ff03d20cbc1d5540da61647dc05e80fb077a4c7417f85f7246a46ea6f4c0bd052237a2a05c5770aea32a2a04c26103b215c4965d2cb25454fbe1bd93eea80f2faca02c37b0316500e382835ca79b075c1db8743279950069ff8c350ae22e229ffc56f0afa2e029fec3d30e861a6447b53fb85a60b8480853f9834a1462585c56f16154fde3a092f0a7eb099c0d953f38e061cb29f8c18b031a2f929f7c18b27c94fb60a2814104ad4fae0c693e4a7d305fc11253e7a4e606641a081c8a7cb1f04991c26726454f8e18593e18f460f9a9abc3c926ad4f7e0f283c104494f760f28256a6d70414351936aa7b707941d653d983ce11142b34cc38f3e1b4a64bc32f24552bc6073812095af2b5c6618af5090e325a56bcad7091612246494ad795e2121456b53d78d5e041c24053d3a7a630f29eac0e902f608b29d5c19327554f4e61c848b15854df69be83fca7a3028c09253cf8e92) (ReplayFast.packedGroup 6 0x13742688b151ab12d462de85b918f216dc64f87b10f4a39d43658b5095372a6c0ab85351d352d768e18890962704bc0ae4a9b9536349c75985bb0b722c4c7448d0d098235640948eb708aa3a9c26d8c871c492d462428ca096272a6c6938eb308aa3a9c74d81591cb615145ca81591cb609542db82490b7216f464f8c791cea11942438e4325c62b6a572cae502b92a6e75b8b131d4e2a6c5ae8d0d1d121b6c0ab85b70b72389401e861b09a20ffc44889130dfa1d7c5a84b5d953605e40ab4a9b9d6e16ec2dc8d5900722d745b283f723c6373c712812f15352d9675b8d5916ba00e4744813116ca05725aec4dd1c492d260bc8d0c962705642b58b07819a11620acc5bb0b7216f40ac8e89160e3564686813d09ce131c2fc85ff089a00748f38420960f2c1c69385bb0b720fd40ac8e8923c6373c5898eb3089e389475389251d6d2c4e7128b071a4e00e42dd85b907ea056474491e31b9e04bc2de83eb169211340118b1309812d261f58b071a4e00e42dd85b907ea056474491e31b9e04bc2ff921b162713245af9206960f16ec2dc83f502b23a248f18dcf025e114c75984511d4e389426c8617178505660ac8d2708a63acc2288ea71c4a185c2658b07251e3562583c1591a4e3a6c2288ea71c4a132c22987a502ae1eac29a87891d6605c4488876b1d6d24462db85b9173632942b88ca882b3055c0ac8d5902e2055c0ac8d59160e3acc5a489111d4e2c4c0bc8ad90b722d741a28e0496bb1dc41008b9b092e2e8a589c1591ab22c1c4888b490f561e943c7c3450f1d24460ab81591ab22c1c7598b551b7619541f88b5d04422c4c3af8eb70c2a19fc712891109a2224c9034b138b6e16e458985aa96bb3acc5aa8dbb0caa38145b68b5d0992389475b9207239a45e25b6c7ab0f4a1e2a5a4cb491b112d762db85b916a12d265838eb316aa36ec056865516924c144034b558b7216f45a9c0c90cde11325a4c03b02b23564a3e8b4919f6044c73a4b4982ae070474d4b078b7216f4332844f1cea11347128ea7015200f426583fb13272254407945c82b304c401c89931d66113c7128ea709a607f40ac8ae5a33a22441fd49939326389401c813107e2134c8fe920693273adc0fe8ea703ea125426a8993160e38924c9c14b02ae16dc2dc875f0b5614d4278415793263a6c0ab84c909d613946ac8c9d1c492a6e5af87f8952b007407541579d362b6412a82490b72055c7448a9b1a4e2b9472d8b551c86107c73a811f19f6044c54a849715252b9656c81571d122d244c987b10f4a16dc2dc844f1cea1b2c5a9849715ca2d8a5aacad902ae3a245a484651ce92d262dc85bd1692125c5a24a9b82ae3a242db85b913262a6c3af85ab043e2d7471284d31ab1055e6868d5902ae349c5aa8b5c82af16e42dd84c11a1a356475b81290b6e264c54d875f0b5607d401c815716cb467444887f91c492d764c987b10f4a115473a86cb16a52c566868e8895cb12145b24a9b95361ec43d28b151ab22b9473a86cb16a62d56a788e2496a716dc2de8b55168a12145ab4b4f81e603d43f04ae5962a35645728eb6967b244c37c4ae593262b9474d4b3392561cba58ac99315ff2bfc589c4eb1d352bfe3d285b70b761ebc39a8b5c9537264c57f84551536389469385a3007a343475b8e890c361b6c058c4d101612bfe57f8d5895cb13242728e251d12010430d81310db62b92583c5bb0b72010430d87f9112a224440b891302ba1bf409481310dae131c7444aff932611547128d271536168c2d4878729e238140fd8afe9537264c73a845504aa16dc12485bd169e2db4243812315351dd6996877495fb16ec2dc94e495f30b0ca1c4ae582ba265e94086fc93273a9c3d587a50f5e16e46f9873515ca1e243c683cd0792265c4c98b670ae22c224c9cea71be61e943d7873515ca1eac3c4878d079a0f244cb83c31d6e334412985b90f821c9457c899513262cf41ba837f166632d45894af98ce216b42de857115fa2be43a4868d16a62c1a4cbc7ab04a61e942db87af1332265c5b58b3f06ea0dfc59a8b15196b4b3c3438b6986d60db41968b61856e18225a9c699090a505a572cea70b6e16e458187a50f5e1cd475b8df304a616ec5a98ae516da26645b585730ede2d54702817f078e13cc59f91e306ea0dac59a4b539d4e16dc2dc8b030f4a1ebc39a8eb71be6094c2dd8b63132a2da45b385790ede2d4c702817f078e13cc59e91e306ea0dac5994b0396062d845b1857d16d12d862b8857716d92d762a08e9a96032c94572c56f16592b662db85bb0b722b945ad8b5d15b23a9c2b8856f16022d843d587a5079a1e3256ccad9195f13247128e9b09d613946ac8c9d9d123adc0988c878c362f0a5afd4bf11292b9656c817904a609249d84ad995b22b947538b5f1a1a3a245cac4cb1c492d7e6ac84d91c492b965af8ad91c4a53c46ac87b10f4a16dc2dc8ae50d961a345a8c1710b552b9673a85b70b762b946578c2695cb16ec2de8ae5196a321ca75848715cd2b662dd8b51193a3a9c2dd85b9193216dc64d8571172a09541248e7515b2039ca714c9d8b7616dc64d85bd18ee53d46908c9ca9eb16ec2db8c9b0f6209543d282491cea1b2c56c845529c553ce34686cca3fb47f40ac4ad98b7616f463b848715b153c626e8eb6a9df020406987ff90161ffaa75c2550492)))) (q (q (ReplayFast.packedGroup 6 0x3a7a409c6551ac519f601d80110c26252c2dc85bd086220f440688930cfa199422683fd0152517470a467d802210c441c91cb0c26252c5aa867d1a66204c6ae467d96aa1ec43d286cd002210c441c91cb107a203401d8613132619f46de8d8928f919f62db85b90d7e46c433e8c37186219542b78db895bf38a44098dac93271ec43d286cd002210c441e88930076184c5cd8993099213ac1ff8e1c932710c441e88930076184c56f494b960e252c6ac89929b13045473c4d599ab200ec0088613173610c441e8893284e2b7e1fe8adf1c31356600884c909d600ec3098e1d07fe225441f84309327252c3d28249132600f46b6834507ca35647164adf819a09541248e1502461b1c56f4d639066348636d8e2c95bf04542dd85b915bd264e4c98cfb819a116a650c3451c0d264e583894b1a421e9412489931ada0d141f28d5893272e6c008860f0f56093c4c9834506860eac6c48cfb1b3e0ffc44588951122049c40789131942358c06a4d89815232746c44d63822a39a46ff8dc90db6358a6d0c135064d264e008860f173635f46ba84d1015e0ffc4c98d789b3f00443078b9b019a095412484d11ca233bc74083fd0382107c0918e691116313471b91811b3a056623281589b1302bc0568db09ac71bf409a83b7064d35661a28dfb00221e943d787351bb60f643948c0a9a4334847324d419b1e349e1a28e089a4338b405780110c2239f44c983fc99f71844088938499a3125c6184cb58c5618a433c467f8b6e16e444a888f101e19fa657c3fb111919fe8e580d90cfe32a60fa875f0b552b9e315805905a20ab256fcadf15d6125c5734ca78e0a23da651ce930e523792650c0d928c202a40578db1193b199c17f4b9b89d234325cac62b0c522b566b1927b1ae1252e6a2894b1a9211946a480cd00221ec412a87a5049216f456a494b9a7a35040088b950c2200f41fe888d11322d942de85bb24f634c416586490e42354420f92391a92335c0d4811312952e5601e80110c2213241ff8d410b7a16ec93d8d31111a22645b28d49059652725b2c5bb0b7a18ac3148d3116bf49ec6a04b3d9d461ca46f54b158e52377a57fc7a50f5e1cd254dc41f1c96119473e49198b7616f4315862911bb366493d8e0c91b316ec2de8d9f24f638ea43cc03d0c2216dc2dc85e10c5618a433c887909ae13b41ff8ca3194e22442b78b3c90f300f468684c9251119e62dd85bd1b4a49ec72546598b7616e49f446578b7616f431586290bcf368493d8e3e8aab203c9bf44718cce1a42218c6130cf10fee44c864283f30feca73889482b3018c316840c82af52d41ed40118022389202ec4c12436007c2fc91e680233adc00884c91629004675b80110082356474d8b491d121b6c01e8d27000a186c0ab81a90f4a1ebc39a843b1d4e0fe44458891117e244c25385451cb6114c0ac8eb280233adc30d83ff1122244c02e86db0df6055c75b805d0862052c24a81f903521c8474d9239002213ca059cbc10e5d00462b581570db6186c1ff888b117e04c42528e9b0e0606344488913112a20fc40b9183024e0fac66885ad23521bf412d81d90e821edc238872f035a0e0c1bd838119f60a6c192841f1b12373c73a8e430022396c2aa8b5508a221f46dd8d2711f61964a6740118f4a16dc12485bd08ca00445878c67067e0f92008c0b300be10e42f3801088e30764497892710fa090447b8919016611c432b843888633adc02e86db03f2186c1ff88911226225440781570352356443c87210dfa10c454d8ea690f33adc02e86db23a910c62dc85bd0a8a15dc3b58e5b1d66114c332844d1a4e02a406c405d83f23adc30d83ff1122244c4458127112a055c66885bb0b5a16e474483f723c6373c02e8d5916923a6a02ec6dd102e186c1f588a1025e1bf437d825b03b2537419383250aee154c1db818b11b223744358879105a501402e933683f33adc30d83ff1122244c44a88171116049c1f5815719a216ec2dc84311d120fdc8f18dcf05161b7457f8ea71d362d246ac88a1025e1bec12d81f9064a2d7c2be86fc96bf16dc2dd85ad0b7216f46568c8d032650745a78b51919e208a5a4c4e71a192bfe75b88911226225440b861b15fe1d7c5a484e51d352d262dd85b907ee478c6e785b71a1a16ac6ac81f511412bfe75b85bb0b720fdc8f18dcf0dba1bf2218ceb70c360ffc44588bf0db6129c0988d5908623a9c0ab81a915fd2a6e74d843b89d648e2218ceb70c360ffc44588bf0db6129c0988d592966373c44889130dfa1dbc1a08e0482b31dac37e415782b2396c54d86531c4a10c475381571d1215142658b491d6e1b6c253800f000a10ec8dc84009693194c4619175114a224421d80030801055e2188ea7153638942dd85b907ee478c6e781571ab2010426c812f16be10020abcb4902ad10c6657843095b317bc17f44a180d6479a218ca9b1c4a185c33887b10f4a16ec2dc8e750d962d945a8843109423a2468684c11ab204a45e144a19536389430b8ad90942127c5ca8cfb173631f644583f897372a6c712861702b2396c32983ef0b7616f48c1843908ca390c93d806b1b46479c143862510652e5654d8e250c2e056472d865307de16ec2de8037125a222c8c1843908ca390c93d8da3050e2db602c87e088632d9454d81591cb616f421886c318f92d967128eb7162b) (ReplayFast.packedGroup 6 0x1ca42a084c912322c1e021928895df16ec2de8ddd24f6365a575c2dd05392a6e2dd85bd1a112a262dd85bd17292176144885c950731e42bc8c9091eb23d4008894b8c26517a47ac2d70021215e1fd801116ca34bc3098d3d00860ff444688991a92204e30982d7293919de2dc85bd017e113232bc61300860ff444a883f23410fee3c78d610f1e215c008860f16ca204c32b87b10f4a114422a8d451a7a35743658d4907de194c35e894b11ea19dc1fd494b8b7616f41438a511a6211945af46778bd620bc8e588930cee1bd41fc48578b7616e436d86dd1a9a539469a46458df64594322478f9026195c22a80110cae204c42b8b9b12961e3c7468eb909a21b6c1fc889112262c1a4c9d27b05dd1e3e00888130cae215c4a587b10f4a1b2c228821f17361ebc39a8a830f1e2a244c987a50f5e1cd4409804d002216dc2dd85bd167a108421594bd0bda2b5c05182a4951339a436d8e7c950716ec2de862513262986a5e842093271eac3d285b70b7213ac2d583450f151e3e1f5878f1bf239f473286bd0ca6264c67f8a6111ea2264321843b167929862de8a8314a22a6c59e499385ca24b49bd949e8f1f1afc1f58b9b0f1e13446518e511506190c329938c8f1f0fac1fc888b111a22643218b3d0e5213ac6ef8a610f1d252e3d887a50d961144008885717361ebc71489191bb638647088e150d7a0fc432987351c5a1ca436d8a83106623fc32148578c1a3562409c5e50ee11e3e32988328877070421d477199aa344233ec2890c1a51e232bc7ab0f4a195c33e878f0cfa195c40988571d723ab43b88d2690af215c3b5876f1941215e755876d068a380a409c6570f621e9436680110f5e1cd461f86bf1d7237dc3948c408cfb355432b8d5d1ac21dac3d587a50f12357400887b10f4a1b3435f8c3e8caf179432b8d0308a648cc6a282bf0cfa204c6b080110f561e94124824f0f5e0cfc1148d39075a34dc1f294a8902700446b0860f1a66197c14483ef16ca34d436e88f5113234dc39486488df304d437088308cfb188437c8667017a0bfc3d887a5078619f237cc6670f561e943c6929f0d21195e31087b10f561e941a286570cce1e3433ec6d30d21195e409834500221e943d783eb0c22335433e84532466001c00283430e6a1be472b8db90cae380c7568dcd0cbe1b741c388308df3184442b8b3d1692328c26583f9111622fc37c87290db652ac6ef4857857e0d1412787ab075a0a5442b8d411b7e37541c38bfa90af184426b83f911222234489889910ad204e1a2824f0f560eb400887a50f5e36b47108dfb068638b439a878d1b86376c3b783870e52318233ec34500224e5c66a888b112222342299233117e244c44c8343057e19f432b8ded1d5a1ca490b467d8c2219f459e8b490df2328c26b87290db61bf43b78dd88df339947498dd50a8a132ca59467d8c22485ca2b85e10c5619e426b92888bcb00442dc85bd12962d5433e85e5089e199422680a910262a2437c8d651b7236b41a29397132636a2544c0cd00221ec412a87a50b6e092412785b9007a35b47108e1502461b4c1a281150d8e2bac577822b0ae22a8a37cc5b90b7a199422680a9089e004437c8d791ce238541a293971bfe264e44a880f13251be6227801115121be49cb4adf890e306a544c0cd0492093c6b68e21068a37ec1158201022a033412a824902462a724c9c20101b1204e6998d491a7a184401e83fd0df32254407867f822a51f22f2c94b16aa00444c9860d0df22d9469982890caa35442f2867f099213946a68d611a7a0fc46d8467f96aa34cc3068d3d007a19fa2f2c6f912962d5469989931aaa35842f28d3c8df3264c33e894b0df200445aa8d650caa18346b6803d07fa223c8e594731af11be6008894b1326204c5cd8b550df22b7c65a8db515123a0265acb550db63a8c5448dbe95bf2e6c6908e188df32e6c3068b550df236b448c8e19051219541f894cd1c291be65aa8adf1b461be256fc3eb17361834144865515123a0475184d1240e222c419862b0c522362544c03d0c1a13ac33fc3fd0caa02b401e867e8df318346db84eb0df236fa43cd37b242d1be65cd8db507d616dc2dc84d1240e224448986f90ebe1db42d582211b51204e008860d16aa36244098db91b5a0fac6db8b491b6a132c90388911226231436d8878918b2d546df48798ed61be2409c01116aa204c36b86591b3e358a409c8131b12004430687ab0f4a1ebc3c48733118a2a2443c8656951336ec74b48c58caa0a2430689191c4238b43b58a891189204e14480110c1a2d545a48d9f196a36f470c83f11026242c56f4dbd80222d246cf8cb50c1a3ab46dd8e930dc20d0c6ea4cb5996a00426ddc03d07d6195414485eb10662314405888b28c215fc9034d9f8caa0a243068d9f07d6179432b8e8509a236c636d9261240d367e32a82890c1a386448c8db11c413626008860d16aa36245a48d9f1b5a386448c8e211c5a0a2432a8db187e21dac36d88c49b3f2d546cf8da39b7e1ca46d34d9f8caa02b401e860d07fa4c144454d8996aa36246db8e1d1d2e17961f584d70bca47349034d8980222d546b1c60d1c5a36fc01e83fd0caa46dc44749938022264c6acc60f1d71264e4c9803d1c51264e4c98010960f2c1c37d49939aba38a44c98e8d1d721b6c2689289160f1ca46fb49939692)) (q (ReplayFast.packedGroup 6 0x5f271fc5a3259d38de2ba92c08b8b16bc2e24e318f8225126b2c1a11ac9389638a94489c130edca154e0789ce5152702c59327b1380e130933a9bff164496f4dfb87d6481a4a1c3eb1285239614288e491131f24444478f82961e3a6f9c0fd23e537b63e892209bbf090c12681229bbb18444964dd98d7e2eea6e7d41105a60b847664dcd815a195417a4dc58c360ffa28bc6050c06068c01684190a2d36fe2b692709b7b09c49bb4dbb888604043c94db98e3a4ef26d8c57d2565367e2c78d9e9b5f1c141ad4da9817a369605c830a9b47171c9e084789b3f12ac6cec1e70ac9366e13a85d29b331eb43d486ed0d3d365e1258245044d36462d285930989362603782569acb0ad41b64d6385be50426aecd5d1ac3045c08a8ebe9abb3bcc0888f3e9ab3135c26e8fbc9aab18ac1564d4d84ca06c24c8c5712545263e4c789910c11351612f826904ca2a2a461c8e111851a9e35386089a83161c21f93a70bae090c12385670f52461269cc0f109121a6423c4d35817a0bfa699c7a30f521e22698c7cb0e65349e3eb91fe9a4309fc0914d1d8ea20ca41e183ab04960d9a684c5330e71339e0e8824d25a5336e60f86f5187133560ec8cca999b09841024ccb84c2081a65ac25f267d328e18b8abe994303c45a7880701a931861ba837316d52d7e68e8d1096931f049f948c5918a399256ac6dd06492a6e3e0826726c6507246cd4e117312196465892690771f04a0448358f62095418645e98ad613ca219c83b052a052c2dd85b9086638b426a8e1907ee478c1a64433907600fc30984c902960a7448185b70b7616e42de84dd216a369475183f723c6130490d8dd50252008c00f85f90dae17fc2268e6510ca0c941a982bd057e520439085410866029467f44338c260a141f6805b0bd220d48c087e1106610cca614865a8b6219241dc83b11b235b426e8d8e91b313240a582530b761ebc2dc88d91b3238641fb91e30982486c70e836b003e17e454482e705792366264814b04a616ec3d785b909ba42d46d28ea307ee478c90d8a8906d617e4684483b89a61354716472786d60f9449c43ef806651fa14ec29d0c1e19e214ec8dd11b213241f78c61053a1c9c1fd883b15362f0a46cc29d0e4e0fbc1fd88d902962a263d285b70b761ebc5a189198e6a150241dc1ad15dd01762dd85b900b91c9e2dd85bd15a90a761f78c610f4a1ebc14a861305ba0a7448c86790e4e20ec6518aef0e6a0bc43948bd290771b6c01a8a9b09aa0a6ca2c883b0352244c46c86fb0e4248e2393c3ef18c200d430985e909920a7448c83f107de318441e88931286237214ec6790b7616e41fb91e315120fbc630803512062d2414e84c90982486c00f85f923ce328214ec3ef18c20b7414e883b122600d454d94b7106e226441a81270dba184c5af89030b5a1bec37e919f0e4e1c8ca0294dd10d623e435c86469693215c5a488d891bb16ec2de88dc9947215c2dd85bd0992343448c8ca324f619e42688e0c9947215c2648d0d123219e42688d98953704c40978a9b12321bac5444a9b8b7616e40948131098e24622fec9031025128610e939287df12842fd86790bfa0fbc20f88d88bfb16ec2dc86db0dba24648f18a8887df32d46b882851b3601a433c860f094217f42fd85f90bee240c6658ca30bca215c54d80470cb219dc48c8e3107e220cc32f8daf017a00b4094813b07de2a22651ccb5194635c2665c8350c1e0b5c14d80431c1932d66cd84a10bda252e1738049054912862508cb515122bf448c8aef129635c41fd86790e52383436d86110082134c944494b8942383457782db129532d62508d9b00d21ec412a82530f5e0c841b582bd196a0c2a1f7cb551c620fbc05e8127051620cc193864f29a532d66cd82e7069a0d240a585e5153602f410e80a32791328e01f8903194338cc5cac61305ae53244094a898b7616f45444b6580820ffc4458127025e0c94a028bc296bf16ec2de8ccd24f6332a481c6290c56240c46c4a899b8a49ec6c849198b7616f46ce927b1c6d240e315862915de2d9463082e5172a2bf42ed86250cf2240c1fd885715122d7c01a81a9053620f441d880312263284673891909a238da481c62b0c522bbc33c87290f4a1ebc39a8b6518c20b942db85bb029600cc0d68b430a82132466d800d120602125b2cb9515fa18ac3148aef0bb6178420f8e37196a2d946518cd50cf21ca4944891899cf176c2f094a099ab134c48c4cb583822d7a651c04112312e56315862915de189412987af06d6328c5b28cd51b362e5401f8033151234246734b958c5618a45778ca316ca33546cd82530f5e0dac3128b95151232d4684c2e7246932d66518b650c5218ac5778cd51b8a04bc6308cb519b706b4314862b0bb61784264815d102a248ca508678996b328c65a87a50f5e53b266ac62b0bb618942dd85b90b7a49ec8f3841f1b22336c00f812f035a24645e184d3099213046ce4b958c5618a457782db172932d612987af06d618a431586251686107c6cd80a52469328e12987af06d618ac3148aef0bb618940a5878f15120b6c5af81a90382318401a829b107a200c6508d9b010a014c17882bc9943479c029808498c316ec2de8ce724f6336a5cac5db053620f444989190bb60ff25afc14b0f1e2a24315862915de176c2f087a50b6e16ec3d786790e6a) (q (ReplayFast.packedGroup 6 0x2f7c3df8914871f0e3c7f690168d930e7c17f438f8d7e432a1c6c6c9071a0e3c1d887a30f5a0ef41e483c70e6a48441f38bf9187e2e1461e8c3704b21edc9839192871f0e343b4838f0d92273c6044ca784ca4cda4e7c3b10f461eb41518345067e2eec39a8c3d0f86273c8578df121063dd482d84dd1842329c1ed888904ca097c61b8b29170a14c44874ca780821374610812f0dba1f0c1e8860b0f521e8c349887f07fe38fc4458c3f024e1d846538324871b1da41c786c926861e8c1f38279048a09649b192110f5a1cd41d882a3068a0cfc1de83c91bea0dac360838d1bde4dde546831516190e3633985ef0c161a4c85790831eea416c1c686ef07d601043fc828b025e0c0c17f888b205a02a409388330fc20aa41924def86f60e0c5d5438d9bde42bc6f890831eea416c1c69046a6870e3c3b486c90f5a1e8c39a82a3067e4cb49a19201259e49cc8b5837906ea2eba9a1c6c321294b3e5868313163948061c08383175d45ae5ef8313175541ae138827f1705417694c85c8a0932c7418b8a8c9beb4ee45614769871e1b2435f82a30ed12d9615382af280d1da63d687a30e6a30f45dd82e105c61da456080fb16ca4bdc5944b658f5a1e8c39a8c3d17760b84171876915824d8c60487c305960ec413283db11062074435940517d60cfc1b5818503651da63d1831118121abc90883e7182e30dc13c82730f82121c5948b8522aa4f940a98219031a3084362c51d18510e3e36487a30f5a0e3c39a90ad0d8a30f43b489cf86fe0e0c60491ff16511b163d687a30e6a45448b5860b054642b43d186c526c60d1419f8fc120d6010426e920128ca2eba362c7a30f5a3f941f3824504f242b41a2833f1f8241ac1b5804109ba480432ecbab177a0dec586463d95720c5c600438f8d921b144e7934301461e8c4e7936318121eb439a8c3d0f860f445018a070c161a4c5dd82cb05c24b3c31e8345067e37d484290b106063ddc82e90490dba2d94097865d071e20c24e7d34305461ea43d887a30f5a2eec967833f139e49cc62653438ed20b841718ee6a08b49c48228888a66f1f249a188888d8b1b243d187ad0e6a1b149b182a3266d4d8e13e83e6a66f1b1c99b932d98160c4c5de46c5a65a0a8c36253618e5245329aacc0b267f0c5c56146c58f5a1e8c39a87230d8a1b1c3498fe5154a48441f38bb904b2172435788e91762248474d842d08be15ac99dc3b1077a0f245d69445177d4cb63d687a30e6a1c8c36282a326594cde84b872922794cb60668fe5077a0f241e3921107ce2eb45df8b7117720964a0a53058e9248da980c02301d54b7e2d18788a5a73034392c31715891c8e18a864115851b263d187230d920f843928fed18123fa41ec8fe2a58305e41a840b3816617228f7c1a5055e0db27f5c2af25f11c963d183e10f521eb43c587350e4a302461f8c3d1fd60f643b690ae9fd741cc1bf876985462eea392c7a31fd61e8c3b483e10eda42bc1ec87249fd70a8c7f551b78b522e1283ac31515392cce382872e81b71c1459940d781b6000c06b4fed8d864012757c0371d5d3fae5df86c1062647bc6064fe7890e305a7f2cfe5156a0c4c5524fe5862a0c5c5d74eaf81062f068ef892c922f2f042e448a183ca0eaa3b4c6c321791b065df831515890e3609786dd0caa0a2436086c309ba01041f5876b0ec21fe44458895024e4c04419881715aa0c9c47388250e1222840ae838d0b8e23ec0c582070482043455f47259812303436190bd0eda44ea364c7232192405c15187a307c21ea43c590ad07b21eb43d1873522a23abc7588693181230346058baf0ed21d8c39286f5070645243ce8c01163a245c29886af0d92301c2428bfe922b1c14364872f125624526ebc0fb060d23b647689170d911c8e7f286bf0f460f8460487a90d261eb43c58735187e30f439183d90df21db41dc8fe7170a0a8c9ed8bbb06060b2c81847238d7e1c8c5dd82a31fda1ca47e947238f7a0f4435f82e105c60c446eb90771daa2b043918761014223dc594887f04ca24ca7f2c7a307c241d47f58fe507b23024865c6c7200d41d615187ad0f461cd43d4878b07c241d486591b725824b3e16582e1205d4b065d78bbb07b21b1c84b51b78f5a1e8c39a90750f521e2c2f98303075a07b40f491b705c20b8c773804926c1432e37c90cb0c820c4c60550cb975e2efc1da8baca0eb432c83a872905c22ef294ac27102494a3e1388224a513063499151b7977e4a245d6824303ca0f948db5289876a0edc5d7809516e12d9636e84dd00824754391894116c945fe315864711fe241c8b3889322fe0ff2940c127064d488608a8ac0a41f1b740978326a40f53541fe51fd8c56191a8f1c271023947160978ad4a36f2efc5b883b9175d46c61888c088df330fc5fc86f9076a025460451a18f520c0c1d4519f953a2acc1db8ac48df32e149f18c3e88ff476c23f43f187e21be28bcc61126f9459630894a6a2ab099c9aa4cc38f52330a85ac267241d0cd614983348673180c19c45178e2a145a7dec60f29413b36306949e9d7f00f41fe4eb78f6e5362759c60d28e53ab630691c49d5715bc9fb4ea7807e467a74dc48727853a5e30894809d130984a0f4e858f764efa4c8c261132133562b88cd49cf300fc14d4e758c224a5272dc03d07fd395e2b8940a9c87040c8aa417d8b4a) (ReplayFast.packedGroup 6 0x2b02a26c315289a2afca78c485156d513618a8641289a2afaa71c7a326c604caa50d1d12545332e8e88ccaa7834f0469c489f913e18b24a0c18b0f7e4fbc9fa86c7103e24bc59947ed87aa1c2c4a094228267528409994f11fca1fb40508b288fdb53c47f280fb071a1e8ca7187a30f5a1cd43f652db986e30843e481b5170a491e13892da8fdb53eca788fe529421abc07d8133071a01e43498bbb182e30dc61e837d0f92491c6148219011a01e43f652478f9216d413283d1031a1c0ca0393f528b6206447b8763248d1fb628e87ed184206d45c254fb82663022a7cc7bb0af24a8aa7ac38106e6316aa78c13329420e343108c0901462b043578c1701e216d413480a5165201e43d187ad29e230dc9538b8529ea1da461e54f587a20e04a6a8beb0316501c0d983b107720ecc40c8c3f17f221a43fa8daf03a20c8491554f18d5e305c3d187ad090e53c439a8c3ca9e34fbca6a8beaa9d71f8c0d954d98afa0ee482241338f461eb409994d929e204cca508fe501424b3c13286af06262ec43e380fb29d653d45dc54eb826653ac7f254f581424b3c900808d00f21a4c24293e529924fbc11e818d11ce45ac5da88ab08f2100c6dc851d0fda2ecc0da8b70a9e304cc7f280fb0d5e5284a78838c8fdb09c43f68122a9e31e8c3d68bff01424b3ca6c94d3975e190433887a30d26534ca76c4852899534ea718c06a89b099c47641338f461eb4a6994ed02661da49aa4133826653b4a6994a100f20e3431087a3013a0294a2692a729e253d4a0f54f78b2e1742a7ad04903160c5c54e82650f521e8ca0381b307620ecc1dc881915664b4c434878d1b5e16641908b0b069e07a40c154f18c425352099d4d30f461eb409987698a721cca099d4a1014a53b43578079071a1884338860b0d2641248e98ab526aa5134078848904c65354099941e8dbf17442cb863c82671c140c583d50f7e16d44f389e30ed206cc31d881910d222ac3fa88f71b5e11dc1c881330cb61b7c418544d8c42513417554eda9a653ae1c687a301f6538e6908455258d534ea50838d0c421e8c3d694d30d5e474ca758ca30e6a1214052904900f2538c9aa54eb814a412403c87a30f5a301ca75873526a953ae55a848b29c74fbca0f94d5855e0baaa69c0a3294352847f291e50f461eb439a94d5186e52845dd94d31fca03ec1c687a9187a0dfca7154e786522c2aa71c121024a090c1388b850d1e11542298c3f0ace0ee49ff9044a9a753546044ecba9a60b8c16b8ecaa9ab52847f291e529aa5284357831317623f9407d87ef177153860c58dae8fdf1214136831302121e8c34987ad2516049421292cf04e2100c5b894c911d6239c40e88ab08f208f407a80f30fde536639a932c8fdf27144e4920127ca35340a887e5829a020c3f787e4a9ab1eb43d1873529423f948f294a1265a2ebc32086af17fe0e343108c07090a534e80282d51ded53463e094cca99f1c0c2804929924224a2a66c267281953263e285c8a97f062c0d854b78f8a1702a59c5890acd52ae29885990ba952a693d8424a48f1a3c61f47ed8bea17cc3f6521f848609dc13894ab295230e45c393430762487c92354ab964e2bdc9a183b10766487c58d54a984e2090c12c94a920d62fa4a02886910fe0f6c1d883b3243e2fdaa54d3430b920ec4475921f10d650145ba83b317b9529e6038b1d04ce2c746038bdf17fe302c3e28485281952861c6949f8c420bc2a40c04307fd51fe8be81a6a8fb03948b154558e0a0dec39748ed8f8a23b42e4438d8bea0e32780c5c911d6239c43588ab08f2515460c4eff9dfe1afc78054798286095aa39d1970365519624293eea8c31d8447b545d9006020aa2dc7c128b306cc8cb872ca8af06941b65455a80a2f82398c6f50e61474e5ff8317156d0e368e9838ca89b0abca0f904906f6273c9aa54498dea4b4a316c62d29a150ae19083db284f0ec41d5541f97be0c5c558541784be0ee4499488191ae2202a0ac1b518014f162428bb8a73709c4091530783b24e6c9e24231806a01643fe420b87320d32104c2090462082a85fd0bf22ae42f285fc6bf0d8e42fa966cb8507620ef41e48bf9187e4c1c70152b3846e08128f5c3b11fca0ef41e48bbb20ea2a948d88bb9175a1b042be8e0303ae1d0c47392cd256621c48f59334a81721ac6d754098afa380c8e8820aa3632a942448bb0a0eb41d45b84fe59fca2eec8d88ac0a3b749ec8ed8306a80f1f0c98753f7867e0daa9f4caad15522aae2428aaaa7c70a8c1785097a2ba425c35f90949d9f01c415e42c985923b941658ece85930b8c164902ca4a3494456a530f84ca4c3a9edc0631aa94f661118456a78716443c453bf8ebe1bf29dec1f1075d477e8ef8088a027404435f901290830b8c3158ae71082191a71fc7c304ca38fa433c3db10ce1cba3f4c7051d6d077e0ef87e8a7731fec04153b18d7e43aa7e0c1d924bd3eae7e08faaa26b44cc35f91349f273e4c6ac8fc29f831b1c3618fc09f573eac35f8fa8871b0e3431153a78e0a062c8fd538d8f4650929c2cf1502223b2a9bfc7c104ce172254ac01315294df655f831517714dee5d983151571227e423889f081d4bde07d92f6a68709b499b50cb951a2c6c5968af7164e36c63a18db09c7f5014a2683da9be30dd458c49cf8f461eb439a491586e60ddc5d747699816))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc38194b727e61cbc47b88010c1e1d8c8e14db984ce054c94c8b2e8df34c6c96d4239939e08e2214c7a30f5a1cda11cc2390d4a02547f295150f521e8c6dc8a091652308461e8c3718121f0c900826708522fac3828ad71d6e220c4758c3f258636fc9388b2f076230c42b58b85235a16542298dbc885302543528b29187a48040318fe52a2a28249098c09186e308435680fb0d5e1ea43d684290df24b8c8db832d24f61074039836ea36f1a943d887ad034a095c0e891a5092a1bac25b836f186236fc2b688e7208a23541d8855323421d245fc46f9848609c45c2926f0af62fe48228337284d10a63528b29186e025461e920100c63f94a8a8a092426302461080fb0df21504214807925b5225e44b90a28df31a943d487a30f5a06949fc86eb096e0dbc618856d208a0ec48d086f917f21e3493791b69b73018c3528239012a3f94a8a86af259e0c4c99689e9180e2ffc60087bf2402484c1338485299223ac4958ad72a2e45ac601832d238108e64e782388fdf091409242398d4a2eec5dc86af176212145d98b0d012a2ebc13294c911ce235445588eb125621ac3e3806315921a4c3d6932d2402329c1d8951d0fde545c5da8db9234a069420184950dd612dc23c836f176e08e48d0856d0aa61d245d65517831a2a6c9f984d520b91fbe04a8bb90d4a2eec5d787c717662c343578bb1090a0994a6488eb10d64cb4a8e8ca70762018c47388d515923f9407d85412a2e107c3f7551d961a2ebc65383b1240209945d5818b20ba36bca8dc14b2a330c841a555178f5a06949fc84950dd612dc1b78bb7234215b45d6874903ba154aa8ac291051e375a608c2670f8a1b1c2428c1923323042a78c51d29e152de13392cd11d6233c40e8703031a14049f281b1080e00cc041409580420252a06c4ff2756125419086eca6fb5324a5b8b2f04ce15e457b83cb165902569be8094a7d7452c16b9014a6fb1e8c8ff5377895a482299dc539039d02569088094a363148c0e74723877a2eb204ac7a30f5a025411780950d4a4df4a8b872292c325944b086089593271c4e592128e471a949bb86a90d5a1abc03187232676168c699472384ce46c46fa92cd11d624ac3e0838315924fac18a872315764dee381872e959337d413391b1259a23ac3e0838315ae14749bd831515914dee4b289612a322ac299dc6a526ee099c35791b11bea4b3447388ab0f8216bc35486ad00c61e8c34987ad138e2eec5d88aa513962efc69c860908061b045da8703289e2eb4398c3bd07c11b0628e84ad0a210256a8a86a526fa4dec3d187ad012a1cec352937704ce1abc8d887a31bea1f0496688eb11d224ac490873126760e0c3608c29187e1bd49f9533b9bea1f045dd8bb5177e1c0c2bc86f50e561afc99d83e08e63099c35786a5236237d496688eb12561f0435486ad00c61a4ca06838315ae1b045f58ac1182e30fc6dc80f10af2100c6d14095939e1a949bb937d26f6099c35791b10d521ab403187a30a8237d43e092cd11d624aca0683830d822b0461f807f1d0a06d41d8809517091b0636087230e61503613391b1259a239c45587c109ee271c5dd8bb1154a272c69c86090806227ca068bab27f21bac8e053eb958230a403f93ea959328145048ac92a331824a78c4ad234946c6a7d91b1062a53c29bbd3771651545e35286a900c61a44a8ac7a32a270f241f0537da6fa30da6facdf5187954461e4878c9b9f358c6e7537ba6f630822ecc27b0bb1543e29f873aaa1b0ed43a1950b8dea1ddaa84c5910acd176629d85d89997332c2e15507a08a2ee2a82c569049614628b6c267031645b2415c82b040954060c6930ea6e34dc4a224ca78702329aa7ec7bb264553b61d58bf6a06f0ee45c14fc99f9240daa71c7a30f5a2ecc1178bbca06f401416090369f930b5c1658fc8a89b125c8984e8584ce3adc37a87991d094bae0a982088b2b1654975492992521cb29a5d4890e594b363e085c8a4b7308c5fd857b03ae496c2e151eba3a2170a8b6d2990b85432e34586ce9b630ca48e0406380c61b3c3458062871b0f1c9a541339f860b5c7ad40638f4604cc8ff838d00c62ca21c6c1330f4647fc09987a326c6018c099838d0ce21e8c1f0921107620ef41e483c7219527160c984fe80c704cc9088063186e018c09994e313892b5e0c5881d125606cc1718b3295932b045f594fb187a2eec4e4c07f27dd271635787a307c20f1ca7d92cc80c70e344e794e30ce21a4c35791eb00c6272415f89c5155330e41bd8be8938b188430594fd138927266fa944d1771018e8f586af29c604cc1c686210ce21e8c03183e107620ef41e483c713920bc41758079054e2aa424586c715ae12147188ac895532aa49f78ac317f631046d88b8695532ac45f78bdd1b622dd24e4cdef1be9018e8f586af29c60e3431086710d26018c2458ad7090a51345548ac92a022502031d1eb0d5e538c1c686210ce2182c3498063057e271683d945f1fb5018e6fa944d1762099c3e285c911ce22ac2d78aa5138a27245d58e9b01e234e41ea818b28ca53343fa862d00c6417403e812d016a45b28f5c6af29c604cc1c686210ce21e8c34994d5139e0f846fa83c7289a47ac5dc8bb1090a53b4a81cfdb0e524022a80c07905e10bb603c82eca4bb49742e354ff891653c2a7ec6c72106517c7f154fb9fce) (ReplayFast.packedGroup 6 0x53343828b331b5e2a6c9f995170a0223dc31f93db025e1b6c422891310c6537437e40f38d261abc04a82bf0a92336c27b823d01ea06a405180f30d8e121460c935d0f3903d6a47946681e7099ca6488eb10d61a4c3578095057e152466d84f7047a028c07d87c50d521ab403180f318162fb44f6934303160ec482e814b06ae375c07a833106950d5e1d882a72a320d5a079c267299223ac495886b11ce1a4c3578095057e152466d84f7047a028ca8a80fb02121f1435486ad00c60c6423a89df17c2182448a80f31bad11d69ae94cc847b4d54a0f837b08e903d69258d3523c503ce133933707620f4446a88ab021216bc3d489d913ba08f482e93e5006636f419883ab03a207943fa8b7501ea03cc3f24dbd97ba34d41d9811d04e22dd211ec7a90f461a4c3d6823d030a08dc23c84030d8214645f18495096e2f9c2b685530e822fbc4a0c78b0f1a1154090431983521f1418c8bdf294e21544a08b3322ce531248ac267266e0ec418182a701f606a448a94051b7a2f741da8bef243e04926dec331234111d613387c50b5e4d548e9941f0e0a519424283d503165324a66905d11d6239c143889f00b200cc49588ab11ee34e423a808316661cb436c865b12c61fec31f863b1065336e04a82af00c61eb49c3836905220c1419683292426009c98e4a0d8dae545c6de48b385260fdc3758608915f054c6074549939e1524357809514021e8c8ff88b3164e30545f48c3927e222bc3df870507aa16d43d191ff164e1a4c078826307c20f1c1e483bd170630ec5fb874303ae47ea459c5490d5e02544598a010f4647fc34985af0f8a28346158b2b18322fb40c6826707aa1c2c2e488eb11ce233c47b84ff092a336c9b18ac299b716bc3d4869301e23a6c3fa842d0a9a07442b48c32941b00845064ac984ce4fc4991905d0066020c02a805b00b23c02506c7c50a921abc04a88b314021e8c8ff8a0d0b5e1ea43498b1f16322a3459183d503261c1413580f10b923a6c47588e7085a233c47b87f509fe15340e884950ad22c92506c7c50a921abc04a88b314021e8c1f083e70486284413385c911de16bc3d4869317c22f945588a9b0e063a6c24a842d0ad22f9c2a588fb07a60ef45ee4a01a73e27ae15791948a9315243d187ad0e7714a439d45498a921eb404a86af11661e8c8ff806313d62cac61c8a01095a147428a824507cd28061338c2307c20f9c1d88273077a2e1c0a9925a8a931abc04a88b30e421522459c8b3182a122445748b3890a122c9858ab68f3b1efc2428b1f128a2f822a4c0950f5a47bc3d191ff0d5e28042a48b27182a2fa4554879d115f4c2c55f479d8e0a062c1ea85b50f7e1ea434980f104c634e445688b3115e21ac416879d1b5e07441c8832117ee0ef41d545499402018c04a89eb0f5a47bc357930b0b5e1efc3d191ff0d261eb456484ad0a3a14540c2824b141a2c7c58c8a8d07aa1c1413580f11a72368c45988af0ad620b43ce90590a922c92564c7bf141a2c7c5908a8d27824df2506c7bf04ce172447388ab141a2846a66937927dd28365588d3917c128063df8063012a27ac3d691ef09ee1e8c8ff82bf0806227c5008b2717d22aa43608705280a21a4493872d19b6544c61d4a0189ee025415f889f0806018c4f587ad0d82100c3df87ad012a47bc3d191ff07c20f9c1d88259048a09cc2e4851911ce125425b88d514022c8457b8b250af607642a9874107922cb2500d4cd17c62dd45f381531f8127ae3d691ef09ee1e8c8ff82bf0d521ab435789ff13d61f144f68981090a2454133889f259a239c4558d39261625824c0c981130618224f6ca0d142218224f5c9eb13da18224ffc9ff1402182248ac9152426276ca668980922b260ca6689de90430cb41b5423986ea2cca04ac6a5012a3f9497b82388ecb1c2c0c987a90f5a233c435940c8a2f0cb493944298f5a14ac9049177287e12ec05d804b0a2d08e635280951fca1e8c11c827f08522ca45dd8c09284a09941be85390a5e148c2eb91e5187a308461480790f86063438181b31032207c465892f09fe4fcc24b86f51862162461f44298d4a02547f2823901f61abc3d192cf284a14e4297852323ca4cb403c920108520c4c5ff94d3212d10a604a92010f7e2ebc5d98bb504ca0634381919903661b1c40c881f119624bc27f93f309a241ea11cc6a5012a1abc3d187ad047224545948c17177630dc60485b508522fac3b2822f18791d963e4837d07a2099c3d487a30d261c1456b888311d623e49619271076215ac3b2878d187d10a604a86a500c63f94a8a8a09242653c461484290d4a2ca40c6809518121f245dd837d04ce018c7f295151412484c3d487ad187a1c0c19686ed092a507446988cb1042249c0d982e30e5d245611c80950d5e1e8c3d692cf159245ac48a8dbf0626301c5ff87c5090a46b41178c0aa35b099c9668ad711d536fe26486af175e2ee45d887c7090a36fc39094e28fdf1fbc28a4dbf975e09945de92cd11d621aca8e4ac9812a4b3c11c86a51fca5454357806315920c4c4f48c0717fe484c13387c5090a53c460194c911d624ac6df8429181536fe900864126f52b2604a92cf047213243528fe502121abc0318693175e2ee45d88ac90f8e121436b94f1176a36fc5de84298a6610a26dfcbaf04ca0f449008ca71b7b4b34475892b11ce)) (q (ReplayFast.packedGroup 6 0x1eb41318155080e30a40c680b506b630fc5f585a107aa2e143b2882303b217442c38c30880f1a94079815504c6077c3578c1701e2018c5028a092426025415f87a30d261eb427b893117d6062c2038117039e1a042e88c0904ea1674a0386df970a0ee461f440783161c1436f88ad187e16845c281530362206443488ab080d22b63db86f50e591b7e4978927116221a4203c479113e0d720efc6a501e614ec59485390d4a03cc61e8063140a282490980950f521e8c3d682630a4630a40aa80b5187e0d6c5f5921118121f0c3b286de816b063413180630d4a03cc5028a09242602543db86f5016a4fcc08b947282ab0e049088c08816b1bd43db8703031a098c35786a5182e03c42da8a0714061a4c4a28beb07aa0dec3b2948b115a208c47c812d02a6055423c8477016a1d043a1840703bd25163d6835a8a5b14b459446ad80c6025407989cf0d5924562bd81530b864a5c0d746ad8d4a2b0461b826b0d5e53ec6108c1701e2281450492130f461a4c3d68c3d0f82172447588e7115611e420186ad122a2ca48ff8feb277630245f58c2906ea1d9248ac6af0d4a305ca7d8ac101e21a4c61e826b0f82172447388ab08f223ac49587ad122a30a4a8b837b06b62faa48acc3d0f8253ec15f84f712622fac44f94cc8d5b1abc3528c17186e53ec56080f10d2630f413587c10b92239c455847911d621ac5028a0924261e8c3d686ad165247fc7f58c0917d60dd43b2852b18511ab62018c3d057e06a45b2854109ee227ca028beb034a24549fc45498b3e4b1a079c9cf01e508f68cb8d4c81e70254079823d07e3028c8f2423d81e61e8c11e9211255e412211ec0f30f460fc41eb831726aa152455d896107ae1eb404a80630d5a1aa411e818d07021f1c132835b283e0c5c07986a50f521e8c9538a9d02a625146a68691103a1b7e2ce88830f1a0ec41ed454987e20f5c9aa80f30f46148c36f83d70f5a025403186ad0d5208f407985231262507c0c583810f4615224a2c18b070209943e383d70f521e8c0a98d4d103a220c1ed83b107721e2c969454984ca0c5c1eb92a70ba22a742ce815325a635341dc92c512650fc607987a3128a25842a489450f5a025403186ad0d5208f49aa8c0306b6507c07a8ab513c61abc8e980f30f461a4c1f88153254e2de21f8c3d50e060634078826309121efc2da81b12916206437b88691156232c47b87f51b5e34e423b941d0cb60e4420283f092c3250431e4945a42203ca4a0c52f29ed152607986af0a4615240e791d309122ad22a4c0f30a461e8c2a493550dbe03cc3d185d1226e1674a244931855e06948d289158dd60dba2a4d1b101e50d6e157894081e7273c07980950a92301c65180a301f60d6c9458b2686b702542a480f3180e328c1ad86af0717028c4c9842486b703cc61c80950a92301c65180a301f61f1c03186ad0d5227fc3d487ad0f3a2fa41c586c7024a048412180df0e0a062c1c08265128a08e4153892712624c74434888728560d6a1c5c1a901e602542a48c071946028c07d80630d5a1aa44ff87ad07160494090824504e241ac28a84ad0976307c0a98fa51087012c0c1438b81e6147460f8c390f5a018c35686a9012a27fc2a48c0719461e745f4870503160e0413280a301f61f1c1e886af182a16d43d48693024a0484121906b02a6353440c881d10d223dc441835b13ca0f6c1c583b129d91f9642183268f3b028c15781a51bae0dbc19b8d35024103ce4e780f28a5b1e8c3d6950e88eb0abc17743578336027c296922281e703cc2a4835708ea1e7407d80950d5e1214051928b163d1e7603186ad0d52025423a879d0fca245413694c911d603ec04a80a312c24a2c59549e586420cc41af8d35054e375a4b0c3750eca4a2c591491588ea03ec04a80a3122a4a2c58c4941865a0da248ac2af01460bba3f2c09508ea03ec3b18b1c8f3b03ec4c0876384ee027c0924475812a1aa435686af00c61eb49aa91d3209208f47f5941f0e0a121423a831704da0dd455d94c90a9b1d94475447587aa12143e285af0f521a4c55a8c0304d603c474d8193299210b447588e7119e23dc3fa84ff03a2153424a856918090d5e0798549012a1aa435686af00c61eb41ab80fb2a2a11d43b1848508522c7a3b1c54901e60d5c04a80630f5a1ab4354951508ea03ec3e28429163a2cac13694c911d6239c495876306ea47bc58c476387a203ec3d686ad0d52545423a84291656028c2d787a90f461a4c9a183b10f3a2c6438288f70e5a1d8c4a08b2c8f3b1eb48f74429814609dc214930288eb2604304819b07ee0fcc28c4357812a4124052852b085503ce4e780f286334d74a11423d92c20c5c4f289e90c1103ce13387c50a921abc66d80f501e64fc411e86c7090a30445ff91d318322f8403c80fb16660494497893104e223bc40f888716f649c40d881ff111108f60798cdb27e2152407a82670f8a16bc04a82bf0d521ab435780630d26532482e88eb11ce21ac11e8c0b18562fb44f683d1062e4d0c38593ab0dae2b2447b812f07164a043fd423d81e6099ca6488eb1256336c9f887c50a9203d49918095057e1aa435686af00c61a4c11e81092a2a2b2418c87fb07a24d0c8b38357299a2b9c599435784ce277c5f08be5141a182211ec267299223ac495886b119e239c3e280f520ba16bca0f823d07aa) (q (ReplayFast.packedGroup 6 0x3141d1814303e54f06303845891c31604470888ea6df4dbc5dd53bb8082010c7ab539f8c420a929c6c3c923ad4df63e381dea6f34fe42a041df82a6077a9bbcbaf177a0dd45d55371975e2c341c08bbca6df4f145d8535d975e4d0c5dc5355966a30229a5c3c923e94cde30d90188fef0b543fb531da2c210927b7cf6b1ef213447b7531b86fe0de45ef53078262134c5e1530586a24b4c1a446198c26186430f9100a13f139c83542c385861374269909e8587421c26a907c84630b0c11853038a321502971c04b09d241aa96dc6db0df94b5e8dc8438a59f125c0a98fa2a3bf07c45854b3186ea2cc28e9c92d006e477a8d0c04109ba47525c6c6eb23a52c165828b8c9f8303d458e4ccb84c2332a6f8c28d054200b2622c37b1889318607a8df116551be61bd86f8971b3f045c64b35a59e2e12522c2a30c4526766308a4507022cd24a2c94513393e467d884d11f2133360ec85711999314e3818c52928b46841c0894486b31c141ac52d38276060a967c3b317f12da606f947c96c308bc5b441a5845e0694a2b882116c1108e1f98422960b3f04132825f16094b363a181d7105720ac3bc517b9c0645ec99a4c59910e2222522cc6118b12676522899ca58f0ccc1a649178f82245c5a452c5814a0bba961c24b04a2032c0cb52b78b1a1e22959c6f50af24eda790cf2102223b72956c18d28e64fca18ec17f06394a062bf92d6a3271edc8c9525b902e2422920c6c70d864542917c7a90f4616643c64a9f84ca096c54f5223a122487e89b87292265480613685c8a3df14748d240b38f821c0c05951d3828e13128e1c171245d328e47b87610e552b2e1948ca307552b1e382837510cd2a6630f945e951f2a64547838106f62b1a54ccad115320dcc5654da38f76368a8dfc2430bad3bce20a80769d373bcc74d90909c631b1c7184da18dba36828dbc7a90f5a54128d8c3b9260d332e0eb8ccaa34325141ba8984948b29141b98a28a32f15f49b85195865a0d228bbc7c707b544d6173836ca0eb1f0c1ed506b827a060a781c50308493be6317841c9def3bdc36386bf1df13bde77b86c31e052d0607e879290cf1f0c43347fd806a1ff259bcb3706ea2d02625d4f518951fde01a87f7052d3fae89a86c70d86452262ac7030e0a31527e0c26d04c2099c57d4f019aca503a74dc1ad1f4911e61228478971b2cfc12d8b8c9b7f0984a044c538e0a314a6dec0bb0172095a458c197116200b26d7c52b237d34e61378171248208a404c808f03c2078c016828d05260d1a699c1931435336e1948b0b1947092c1b54c2b8046060a608c24326dd280e1bd8a028a9b09142a64b6587021d8a564c5af260a26424c4c1f11311286e2b881d9161d28461fb943314f128362be94a11d11281e381818d140b52243974a038f6e096c0a989e58dea1be24c9c741256d26262c59058872709840eb94c922f60e4a4b0c04d0da922861e08331114125164c4837b143525066d7886d10d223bc40f89270b8a06c426d872c926341d45c2490f814a50da458c16503891fbe147828d05d11e7625b86ec83bf096c0ef83da8ecb09142eb476382a609941dc857f1266077e4418885103a20a40ef46f983161c149a546c1848a1452355c5a90d551ab68ec82a500920482355c68d1a651a9ea6c8b7c8b43502c411416b81ce169409081231bbe05ac1138047285d153612881228a5b1f0450844ad84860f9223cc251024910a694b92a2880f099c75b438b8cc21a421abc1e507820ca41d5431d8b4a08b2117c28f05260da20efd2b3036103ce2d98e370e82235c47e40b58d561a9a04ac063012a03cc05a81df0d5e0e2c35280fb140a282490984ad0f5a028c28e87ee83bf025407980b500c6077c1f886a50a5a1a94a108c09186e1f24610822f185203ec5028a0924261eb40c6835b17d60dcc6dc8b8504e21be2117c6a52842302461080fb0f5a0d5c8f78b2917d6062c1b9822f0a4a4e32117d42118120d5c5948c370f9236e45c2827127a1077e35280f3012a0afc05a8109063a215409380fb00c6077c1178763165108be3528c3d184230a4203818d0d5e1a9460b85b5140a282490987a90f461a4c13387c108522fac1bd822f0eca36e461f88eb170a4a8c1e6856b0f1910a63528a051412251490941df816a03ec03186a501e628145049213012a077c2148b2883bf1a940798c21012a02d40318a051412484c35487ad03be101e1f88c36845f062c38283d5115a24bc493881f10d223dc0d88daf029e53720efcc3d0f8203ec051879d17d6062c1bd8db9252a2e1205ac6af0d4a03cc60b85b500c628145049213012a1e8c3d68ac101e202d40ef8b2923fe3fac6048beb07a209a41178c29032611e461e8375080e30dc13d85310baa52ac4878585187e2e1461883b912660764a5a4407958209a4a7d840688f31e8c3d685370e6d101e3e483750a9a1722117c52126ed077e35281df186e1e8c4a041df8f461eb411786a50d5e53ec5608263140a282490987ad187a4b3447581df18520d6c5f5837b0ec9077e35786a5182e53ec56080f10d26098c61e92cd11ce22ac23c8403140a282490987ad0d8102d635280f31582308435680b50f5a077ca1840b583be1a9407987a3016a4ab4594415586620eaa05ac6a501e630f40ef86af182e03c42da8063140a282490980950f46) (ReplayFast.packedGroup 6 0x460447f88128c1716d42d786bd1186123470b88b511764604471840911ca382c26d8d3b1c0e386a254c0050be2182c25486231ade39640208eb109ae0fe44458dd3117e54b2758c5f10c163aa46a98d7b116a22dc74a9181111a10241fc8e3d09a2381c7414e599ade17c43058e4107fa374e445888d230222dc2048d7b1d523a2c72284d71d3a140c6ab8d8d8b6a16cc22b8d83887e29165228c769af716d42d78d8c9adf188430585b50b5e39246944d578b6216cc2d78d25097d34a6a5783f909ae360a692c52f195929162da85b30b5e14bc6424623895200142f8860b0b6a16bc6928623007a39041fe888b111a46048c188b7081217d424686bd1a5218846bd8d6f1ae629146bf4d299d16391472e8e9d148b155c28184e5097d188e002860b0c461344a96917511220fe2311c0050952349431184551489341644d9181114a222c21b800307f9291600284a91a4a188c2b585f10b6a16cc2d78d290812291426e87f9111a22dc24686bd1d163a74722850309ca12fc2c38c9a948b17c430585b50b5e29141fc888d116e3412694c60b0b6a16c42d7889b230222e4452888b091a0ff435e8003086e54ba522c5f10b6a16bc5228d05891a1af47458d5b1d3a381c7224a458be2182c2da85b1116a22dc8c1888d07fa000c21b8a45257611447278e071c5d188e2f8860b0b6a16bc68286211a521af424688b5116e460444684090ff20fe426886229a4b12a436380088beb16d42d88dd28953001425485f4948b11446a146239a3634046898e071a3d17d63058cf90bea3a9426b811729c117d630580371c823a1c2f885592976355c26e952b09ca3a622acc5b50b62155c72c892d1116460c6af84371d6202bc22a8d24895300142f8860b0b5a12a42fa86710c460124a9884c909ae13742688e991d4a355c74381c1247e41ac2ac8a45042e4dcaa98c5b50b5e361c1fc552b8b6a16c42d985af18f23264a71cc9f0822148c21054bb89d248fa95dc4c909ae3a5473f94bb1ca5361e44688b70d861232472c5b10b5e538a2facd87295e222c8c08895107e16d42d988e51aae17d4029806b081517d630580431c823a1c09e8047295e2244471888b230617d42f985b50b6216b42d792bb005a3a9405484371cb2031c06184d70b0646ac74c81f5213d4aee2fa85f30be216d42d8804709d204f491f802d0aae02a421b8e589c83134495d4d879d6218846c344a9821212a4029806b0b6a16cc2d7848f116a4604205c40b1c8112a6084860b0b6a16bca9584a907f94aee1ff92bb2a5954be7548d2908a23972a96c5b10b661b6c25154e18b6a16bc24794e107f154ae020803d005e17d42f985ad1a4a355c08d811922fa037c01648c38b6216cc36d84cd2a56230c251552b8b6216bc3b584cd0b0154a605f802c9d2302f401644018b6216cc26886db1d221002a71c76b0b0134fe26b84dd1c7a34fc75ac1c125c53a4695d84a29c5702e405f91849abf16d42d88653086900160028e2a881316d42d98408800b00146af80410b6a16bc75a86111cc70ff4724c88d1a5722dc6954dd3815e10da6c6c6bd091900160028e2a9a571b1c2464cfd827a00b2254d4e1091d00160028d8d0c3e16d42d794af0012223445b848f062a517a004c5b50b5e538a002c5b50b6216cc2d7828d009e54ac6958eb50c2254a467e86c7091a22d445b9181230622fc44683fd0006001400484371c92398c1f9806b017e00b409e813b1d22374c37084a8aa5700f42da85af022a123c45b888d272e3ad2a94c5b50b5e045c24788b7111a377475a55278fa20f82a92d4c926da14022e3c7c50b8d1686096812b025e1682a91c7130f65548637f87ad06ba0a9c186551f8d4a0582a8ec27b0ba5544e1e68790aa1f1f6c94f44af87ee12bc93b54ed8d4a4644a768308a733075c9cc9334aa0b0c2418594fb82060af2a7ac01d01fe0af48c846e38dce1b8c3d9485988620b5c41c8859063553b607f82fea9c752bc24694e19172223aa69c7410ae61dcaa67c16902f649daa66c3ab02921d6c3aa84bea98f0ee46664deb9bd6095aa62c15303621f8c27f54c18e1e1c3430454b78fae019aa59c7d324fa1c3439a54aba132429c268907e8e6716642e8451f8e22147c39951c78e2210448e382510901466ea63919b2981529e3ec86d2a4b7496c0af54a1831a533a698c7a70a5234c2044c7c50111522e20893d6811309ac24585c8810f02240008086a657199422641e38c661eca0b1c16f02c649dc12b81e3265540b6a25802d24ee01a41864bcb97962abc18b8bd885830b04169902c861f0a3c18754898ae6125c8a1547d87ea18042f9869108ad51ce55c8c01062e3082a33c59f1b3551962cf82750a76174a2fbc5ed0bee1a42a2bc5730dea493aa24c6630d2150fe2d18790a8631ea43cf86d0a857052c933453d84f614f43ea868082c31f4c369415b82c200140ad4c758f8a1eec63a5033858e0b8481954278c2e3afa4ebc56d13ad4b8e10f92e2953f098c54f54258e9e52caa0fc7d12a25208638b882086b71c5c1ad540d86f65382a05c27b2955145e38b851691431d5445045958e9e1652a04c71d28ad38960cf8e249c0b1d5c70253cb878a4f2a8c4c3f3231132860558ca090630a2c41841878316061a9f2c78706a14f6e2a6836ca7a301249cf53c594da29d424b8a628747)))) (q (q (ReplayFast.packedGroup 6 0x1e6c11f87970dea32cca1692ef16b62e740a98381047a1cba11dc5b10b5e16cc29c8cac801300142d885b30b5e002411d8cad0b2e167464c8cb30dea14e4658423b8b6a16cc2d78587087e32120a2cc7719121bd46454029883e33e47118e87006e186c72040098052148c2958445081208ec22880050c36000c2da85b10b6616bc5b1800900f224b4974888b15d223048c0807b081500262d885af088a2d8c204823b0496000c0028235047e1e5c00484e5028a327c26284dd035e207c4978529197a51544108c568013111400484090476031c226824d0496146a204c4450b6a16c42d78245048e173464684090a37146c46084808a371eb423d8518881311142da85b10b5e173464682470a060254240423b888a10242728b8d0ad600142d88235047e16bc2918c9f09ba14ac2948b63197a1bd465f85a916162e7c62f823b03620dec8e08c56847716c411d82350b5e206c413820524ce0ec48fa8c6e8813182c2228003000a102427585b10b5e146a305c0050c36114430584d12a5a45d444887f907fe00f4680460b888a00142d885af1a96137428e851b8a46327a247c5b50b6216bc646851b18f1111600180050052155c2da85af0b0e10fc2c58c7b0813134474340298006388a00cc0190052060a037c0151855002622280050b6a16c42d78441191a146c292859d18f2323c37a8c908007102403780050006002435e860f0b6a16bc24688b7117a2434483841f19c23ab42ef867a886b0afc1524409800a000c00486bd0b6a16bc7058409113622e4246406f800a000c70d80098d7a183c6bd80090c4622d445b9181111a10243fc83f923da24b426b84d1005e00f46698d6f07ea02fc0378d7f1c72353c67884351cfd01be1fc84d109ae24b4037848f08a23a0a247c0bf07ea0fe426b892d0ff211446948d5319ea10d6146813d00d600b2037c4d11c6a34fc6724003800a183c0018e271d3a10d426b84dd09a23aa46ad8e8b091e140c7228409230201bc4458e5d07fa00f495d448f827a13242d985af0982155c2c3859108b632e4971853f0dea32da21ac60f1c4e3a742d985af07f2222c8c088bf081254b47228e8b0a06047c6c6858709ca326a08fc5b10b6616bc6928c988007000c22a8d1f023e387c2298e0f000a16d42d888a5091e193c2ff84350c163ac4451448f9a3e000c08f800508aa387c45284cd1c2e136c69d813d0992114c70784a30b6a16bc6418dab087a228c42f88b70812123c2468e0b02121ac430585030d221b9c2608595247a4e4a452c0031a3e047c22984550946229470f8e0f0b6a16c42d78c831b5610f445388a311c622dc2c0848d0ebe3452452c4531c1e16d42d885af0c9e34ac21a4493809a03aa08fc45308aa001430784a30b6a16c42d7811f07f253844458895112222340849181117e20fc47188b7081254b424686b1092639547178e4f0b06160428181f50ebe1a44a2485ff083e355c674923d15d603ac0268d728927398c002411f89ae398c72a406f8b6a16c468240039a3e001430785b50b6201bc22c849311762b4c08f840911364604452888b07fa000c01e84371a2d2b4e002860f09a22b4c2da85af0806140c68786b1091a22dc44683fd125a00f46694d0f800a183c2688ad31cc6001426e84c9094635ac6a18691027a16442604ad39a36360c727449380de347c24988bb9a1e383c2fa88a310be22dc9b98ce1083e3962249c0050c1e374c1fc411f9a26360c717406f9a3e001430785b50b5e01bc08f8e4907f1047e0028d1f00de113c2da85b10b6616bc6878e1f0926382c20f8ce126e622d445d88bf11c654b42c18e1703fa140c69d84e72a5610fc63b406f889e348c70f84cd1c2e136c69d813d1a1e13242da85b30b5e045424788b52302102470585031c0e13042fc843f083e2b4c642827f023e01bc20e4d238c1e135c691803d07fa222c4469181116e10249cd841f1c79347e0028e5328c6113c68f8e1b09ae3a52a31c60f28c5394e2298e1b1cc6394a68fc0050c1e386c68f811529c1518e70d8d1f1b06394a9cdcd2319ea4dce2da85af26e5320e2da85b10b6616bc69a92d9211a320c2918c8ca6e7044c24752bb885a54ba731c60f0b6a16bc73185b50b6216bc00184371a5734ac4514dd38b6a16bc7244d83807a17d48dc83fc9ad713742688d6a99a7344c669841f1a3d35be68b8e551c9e33a47298eb51a8535ae2ff86651c9e38bc7298e071a85124e204889b117216d42d786c7022a124a21ec5b50b6202dc32f843c918316d42d885b30b5e32b42088c8c913b03749cd46238b6a16bc6af848d116e228a254c01f0305128e25184a90c4622742278e0e913b18846b58dd31c45188e2548e1b1c4616d42d78e270d7a123445a91810812382c45e8907116e2434a3185df1d5a107c67044a38952388c25484a30009182e26684db1c2e381c69d44a39c36387c2da85b10b6616bc3058e170db613342518d2b1181182e70f8623257617c42da85b30c16102470585031b06355a305c5f10c16389c2298d0f0b6216bc44e88e30b0607f46b78d3aa57717c470f860b1c4e18846b58dd31c1d3ac642f8e598812382a6e9c5b50b6216bc363848d116a22f48c18907086a177c40946238be2387c3058e270c4235ac26d8d3b1c0e382c31486229adf17c47038e0b0c5218846b586238812) (ReplayFast.packedGroup 6 0x186c36e8fb900821374097948507fe0dec92941bda0220d1486141b7802210d420f806b07e60ec41ec8ce5008e0d24146844b036e0b1c81d86371966458418191c124f611fc9d480c9005a503c09c8ad2836f0d241468721036e02842518bc9037a1b3c919854c837b2f2449c86cf06ce18844a541b7883e44cc023801100d60fcc053943b02ca06dc0de8aa7005a36f45c5c1151e95112e1d88349051a33940238435083e01ac1f982e7054602545c5836706d209448b186330e2e112a674c7a10f5a1b4a672c3b106952e2e1ec83b120760d545c54c43883e310c87c4ce1a9b6271a621c41f188641fa17bc38729620bda62ecc9d01820c32621c41f0e5243ea5c5cbdf2a4e0f841ef92190f3e1f6c1218b8b0756310c1db8c5c8897143c304844b230920e6410860885330a6441c88372396226440985df1d65334e6d4902c99730b4c54c4cb785ce45822eec115007a02b406a8807101e212444a82f50bba0ff2659d161257a470493d4435883e3fac65b8cb31962188490f8435083e32dc6588cb31fd61b1c87c8cb91e9648cc22a80a505ce451481d8cd32186452c26b8ce106f60d54833834309ea2c82670c76f0c36135c1fc888b1122459c48986fd0bc20aaa65cc41f21f204549cf80a501460b9c81d8cb919a70d1419f914b1f72419c3fc812f06aa494265cd0c307b22a3455a837b07c20f7c55887a1048a44d2659ccb7009232c665982d3196132de84886c7214532ce80086c7202132c665686c7153243e2656ca9921c92166010950f07ae32b49fd8cb120023cfc42c913299632ab408a8f3915323c5a656cf25214621647ef4c9b84f24f9ca1d4c95831a53aca504c938d463be2648c0fb0619323e37a90ae9917199c69a4c898f9a1faa642c1991d9d056e948815a90f321e46ee4c838aae2e3263dc41104792336466927a98f30abc1864c7783ae0edc1034ad586e64d62154c4d71cb50a1e09382870dba04bc41987e105522b52637c5bb269d31b63e694f298d703ec92347098dca0cf2368c0fb1a421f64a2184550da11c1e438857d0e86075c99a83b7289e51148b98e890e0e1c24429450f8a1e10721cdc39b0679319e0668cb496df312c5b74c65808e33f2630c3d5031620b262fc24b0755315e38b832d06dd30ae3e08d32859b0b34168872e97a71f6c1f041558eaa05525cec3bf07c92d8e1e3921896b70b0c7b74b4b971a4fe25a3c49728392b4e3d383aa94d351fc12b4a5d88b24cac2304a45971a0d2244dc89b1f81281630f861321051556308933681af155406b490d86fa31ca46bcb5917a60df463547538ea64342187c291061d23368d2916091831f6435287b2917b0674a3c88bb8e260daa45cc32b06cd22d69af8224914b14ec0e5c0a50395036601c81fb01b1228e1b98b2891370f5c630485f84ca09a454b467787f24a147de45e78bce33dc42f8d850f62095444d88a308c2217c6c291d90bde19dc22b48a38f62217c6c285e719ee012412a939f11370b9c18645e790be36141fd80330bce004473882e3022e020c40288951bba388242fd3131c411e6e9c1892c8bcf16ec2de805900b6179a3cbd2d7295d1d4e88a84d1221d1cce36d84a68dcf1f6c36646238afa09849db460b8ae61a822c4c8d71199156613092ca8a3716248c6400583de0012262c0452a5112c61e0822c828b05142a044a384fa0f7a222c27f0ba5051620881450901106e28e8420881710fc9d041eb83e21d6c1d5400583d600b2001c003000a3a62204d36707b5047e3e7859d0ba100263e78732800b16d42d885af0012047c002908d191908fe23e87930f5a05161288518800b0014004908c805311f43c987a9271d0016014811f000a16d42d985af190a051464a86f5081108d60f8930c828b047c0148009000616442d785b50b2a2e4c3a785b3190a159c121852b0b6616bc2da8c851696054c2948c93046a0e049a58c668053047c00485b50b6616bc014823f028a321463d8c9509561634a654145847e00a408f80090b6616bc0a28a6b14d2326c65c858d27464bd21f1c5910ac105162518009023e051211fc11f0012128c2d885b30b5e05146564029823e00242518029028b16d42d885af0a3a31ec52e8c9f14be104411f91b7096e02d2014c11f0012000c25180050b6a16c42d985af14d632b46428a69193614cc65b86f3028a1ea405a84b1005215a41268792828b16cc2d7811f193629a42da8c850b6232b453580090006128c002918508fa093420980290836363425885670cc6182208fc5390a46000c00285b10b6614ec0a28cb1023e2d6c37a8cb325de1f3c5ce8153046a0e04636828107c505162978523001200142058d410b6a16cc0a2440b8f9e102a20dc003000a107c0148e230ab233e2205c589237e509211fc47d230a140c20d824d0ad208ee3a987570c1100262da85b30b5e08ec21f823f190a002429c8c88801300240018ea5047610fc2d9823f0b6a16bc642893518ca001452285b30b5e16d464286f509b6322ca168b47070208d2204c529192508fe11d843f0012000c00285231d4a16d42d7851d081231ea11dc0090476148c20542358f3608d411f87971409102e00480031d4a16c42d7823b000a147464f840989ae388a11ec0fd090108ee2d985b10b5e32b449a8c6d0006001411d8cb1023e16c42d785b3195a)) (q (ReplayFast.packedGroup 6 0x235e37a93ea90b301e420f847f24aa216435286d30f6a543c3e6800f16562b0c5c58cb127f6235c0a98b729963340468983111a3531d619483ce90b311fc7f2841f10b12e2e7d281151e1924363cf86ec88ff0fcc035828f0c6e479c04b80a322c203ec44e8c43083e11fc13e936323ee1e8c22992d1211a2e2c466489da6be09c412b812301ba458a23fc0fb1886107c23f827f0ba61154091447f9886028c9e880fb22c2025c050806b051e107c20183f300f2347c23f889d20d601bc09d81370272003ca0788cd234a22ec59587a10f5a4ea43698b0b18ea32c44864c75960a31d223fcd1f0146458404b828f1886107c03583f31a0a0254968847f0192181c2298c65066a1d446ef83ab0f0e13b223fc0a322c2341404a8c431a2a01ac31b91e7051e343c23f4d059a3e310c0518d1522c201ac31b91e7051e107c04a92d11a0a1b4c34885f11a4a423423f88cd2382143438e87b3278e34aa692c41f00d60fcc064844f18ca13b2682c0a3012e02549689161051e0fcc3d08d050192181c8b1833506d5341620f806b1886028c39c87df012a34548b0863723ce0a3c682847e9a3f310c05193d11a2a03ec8b0809700d618dc8f3828f083e0fcc68f8d2909e213d404a92d11716091469987a11a4a0daa699c6e30b16113c23f91c10e3a1ecc695c3a50eb934a604a8d291a561ecc38e8cfd08fd34ae3bf84f49a531e0c27a4d1f80d6107c621809701464f4468f91610c6e479c14783f3012a4b44694802d193a07a4a734d29a2c218dc17c80c9018a4ea423f88cd23822e343a793e50acd347e8b0828f07e602549688d1f23824694692c147005a0be4691c3cf06a1347e968863723ce0fcc93d847f2752032419a834c9a372de4a0a8b1c9a2f155c2d54cfd889e13d263acd011a2631d41898c2919fa2ca263acb79163a300463a81b49a2b198433392d09a272e0c6038b2718761d8c60f4d0f8d1e10d2682c68b086934065dc8baf16e253645df4cfd992a30f244ec02d113a060a5eacac11fce30da5e7cbcf090e2f5267cc48727dd33de2e985d119eb091c3d1830a99e30e3c9898c7299cb091c1854cb7871e186630c945f18e731cc36393b098e743a43619100804b00948084c51a6c245225e5c16503912bd620f8738921b24345ec444188821072568cad11795058e137816303912b4657a831506262b4257acaf5062231ca623cc0b267e30f2621c00f083e1b3c39c8feb18791f8e0c681b30fc613f25c5d3ed1716048a46dc895107e236a5e4c61107f1204e409934708612e2e148806b07e601147484ad3971644ca4a5c33f20b506de81f82c7036d0d4e20f83529097242c759435386a640ec170902a86a70b1c16590a2858319fc1a982c11f9913169c084c486a70b1c1a9406380c60e2a33fc2e106a5131601e867e8897186ca42443587e6105ca788608801f310c00784350136029420f90a30896086416582d72056252c7ef444b883e08641528354886b003c621841f086a025c0518219054a112a21ac00f188610d420f806b098a012462680a7057e212a262c00f1886107c1aa84c5086a107c03582bf014e3f940228858898b1b3c26293d1098a003c6218435083e0afc173884b95a62f24851884b120e224c1fe803d0082429c26884d71ee23c9484c92e321412f2656983f9111a226442590a295a7186c30890ae90731b7419346c18c2245fa262c00f1886107c56986c1098a003c621841f00d620e41a9835490730fcc14791610d4a4a7c6d4941a8d831314367800f188610d420f90cb0d0a20e43608ad3857e0d52360c06b014e1534360483986a62a647878fe31f8e00f4407c6110c56481a360c3f3051e18dc41c9160898b003c621841f0092112e44b835595323f7a1a9c2c11f8e0b2c7f142c185ae0b020dec7d9253d06de85682cb205d03663d086c0801f310c65c800e804b1ca480a400f801e107c3949015001e1ca420f8025036e0f641708c430c2210d47dd834301b2184433886cf037a191c484885b063506f6315903d05ce2eea0dbd0151f760d148624025801e1ca420f8025202a1ca420f81b7067e43120dbcc4300821ca41708611086a107c834812f036e47b406cc0d9229906de20f888b111a049c44c86470bc218ac192903d06a632da06cc41f20d20b84310894b207a18ac1aa864711fe459c1554025801e0b846218435083e01ac1f983b107b200940db80d9008a0a3401681bd0252052c3948611028e45042698bc306f6112a0dec14b069506de621800f083e06da06bc611022a035a0dbc0410e52184490f81b71e990366020814b0c22107c800834701b23c5c0dbc11503f6035a06cc2930082184420f806b07e601140168129028e402c26983ff1116225444688bf102e22640af864703fe1784315900f094a3f2c27b927b08a24232012cc430082003c3948611083e01ac1f980a9004600941fe888b112a212440780d91e9a131405e912710ba4152007cc43086a107c03583f3036e0a4c8088049067e0d0c8a590c31f72186c1ec804109ba0ffc44588951092203c007837b089600b4054841f00d60fcc06c8f4b098a06f4892444b828e0cac2788c4717a631420dec0a9017a06f2007c04107fe222c4248bc302b6003c09481fb005a3d2c05f80bd224a06f6829865f05e906de20f90671886107c0db81bd2296) (q (ReplayFast.packedGroup 6 0xfdca6c838114ee08d42c58a3f285613ca096c57d0f76098495188e91242239c46a83e90e8207648d3812d029a05444df89e907a20ee4a6c8a0d0ef20e044ae81db194204348cd49bf87ae38d24b3c3f307ee28749fc8a4892a30fcc1fb89668c4f180c2f986010bf627b20edc261254623cc2d783f307ee2c3c630818d14de28a2096c7bb0afa098495188e9104e531c71a405587ee0154096897c80ab0fdc02a812d137d01561338a150f7616fc2d783f307ea0fdc02a8819103a232c475937f254615ac279817f1c3e383c11a93b30ac200a44d6824b0f4e26bca27851908d252844da4055942a0fcc1fb805527f2076c09683f3136a06349b293f483b70e0471e89e880ab01541bd8e391289015613387bb07ee076c279856b254623ac4958055068e16944d441db829605fc0d8818b1351015613387bb10d601540ed818b0e0a5154a0281b10e5a0b4402c8033235220448b38d5483b70fdc4d4812d82fe1694279405590d6233c03c842304ce507402a81b103163dba02ac0790846099c3dd85af09920fdc0a5803309e615ac95188e711e60154096815f1022049c0ed8fb903ba3dbc382940d10721cb20edc3e907ea0fdc11a858f135a25444d481db16da501202ac8d50ad600cc26483f507ee4ae47dc82350b1e26b470f89a9289e1cbca068c61280a189c097805505a20ab40af8815108d3ee603c84230a3a299a7d7c23514853e961f983f7031a062c7414f9f8f820fcc1fb872d16923dc63828e829edf147451049cd87e60fdc4e993f91399387e1f983f70e061c1470f4f3f87620f9279cc3cb13d113be0bc84ee9e2f097c3e391b09e1b26ec65a8a38870f1b841c34ef987a238d2759c6991d6336145274ead862e38d2754ca6d23ae25c2752ca33046a299a6b7c25f03b208122eac3f70baa35bc26784d921dd17561fa83f71f1e13bc7cf8faf1f6e151426585d4870f04d41c3832710c248125aecb5d07f13a761d88e9c8bab0fd41fb8a5b1c2e4ecc6ad856114ca090c3cf85d51c15286e3dd8a1a9d3b0f64a1d89e89d331eec5064e95812a4b42748c7d707c1317e194836906ce1e9c62f4c6798ce27a2745c3f507ee436c268911e97832f040424e87a4da43ec7dd84d3228129be9fc8a6e9d0728ac9fc8a709ce30fd47388a150d1a39fe2d484569ce3009c00d83f501d6116c3468a149cb3009c00d83f5090e393c52b868d08ae396422d4e6387c6009c2d480e714b939761f983f5168139662d480ea9c831a341fa8e408a4f167c6ab419b8336149a72ac3f30841394e2be82610f7638dc9b492a29c9f0fcc1fa8d6a9c6b38d401089e88da31a943684e1b9c1e386c4e14e49a6ae27a2722c0a3084939062d184569c6b27a471a8e3d96c6269271ccb63135138d64f48e2f1c6932c613c819919620daa293c3f307ee149c2894e35aa1e38d24cac995046a261a71ac1f5004e006c07585f30c021a441fa845a9c5f507c4f44e27944a4fe45354e2387620f824b3c96727f225c2710c7c10b812a16435940494ff388453f87c5150938863df87c114f9386e70d8a8094ab121c2458a549c3f26a49fc89b49c3715c453c4e1787ea0fdca654e0f9c1e15dc2be8a729c1f26ec2b789b89c17382c2bf857d14bd382e4d9857913751fee3f087fb0109381e0bf84f29ba703ac22d4dab87e60fdc0cd852b0a2536361db944487c70fd41fb874f07c5361635783f307ea11f26bfc24b048a08a26bdc3f71ae744fc87b84d1228d35be1fb913f21ee134c7db4d6b8d4611f26adc1e7276534fe1f983f501e234fa6abd33128f9354e1f983f7031606346a04d4f820e1e4a6a5c26f02e208a26a1c3291175350650f93f914b134fe3c98a469a771c4c1b58245236534ce0f08169045134ae3818381283a21943964d2984e60f1c114486f84ce464c437940c9a4b4dc46804d1fa2c24eba673c3b50e86339a105c20b06a1346e13793dc9a272de41888a9c9a1f343c80682e11fb9343e16b82d3213934161da92b299fb168c2794cb3a9ce4ea23bfc7830efe1eca621d0e5226e13747d24b8b84c215c492e4af58a424822331c57d04c24bc2330d4b522ed15762ae84f2801f2bd400743538cc2198c3d9434783160dec9fa400f868e0d4c0078bbc95a33f9446bc095192121662d58a5c88ff0c049ad8c9c868f2e2c8b0828f00d60fcc1a3809b15a20d8ca07434788fe107c1a3950f001e1ce46fa434790b21a9436987cd08fe495462683471a46107c42c806b08fe029c0228c4d068e2e2c62188d7193a4afc126824702f9326e8228abe91af1a9436987d90fa61ac446b485988fe3f921a3c06b08fe45841948ad1014e011492a8c4d1886107c6d88cb3068e49ec18183bd078242347f28cfd0d621b4c3e987d910b12b465c5916108fe0a3c20f806b07e6026c64d9275001e503c6748ad0971701ac31b91e722c211fc1478c43083e0fcc00a80ff014e32149e8800f02c61ce464d8ad117160be495f4c9b993609e4658c7a107cd2e2e07f8ad10d4a1b4c3e692bf079e03148d5835095a7484c30486670615235e569950f079630f46108bbb11ae30fa569c09522c23f94369879f15a649ec1ab93a895a702547f286d30f9a10445c58ac315a632c45de4b8b97162b4c6588bb9177e2ecc5d886f5090e44da658c31105ae2ffc603848720012e2e5528ab9158a) (ReplayFast.packedGroup 6 0xe5c3a183d307e628fc5398a250b6207742e092e5104a29f47278a4f10fa11b4233910c90fb1edc3a183d311ee24dca868a66904b28fc3db8eb311f224ac6d588ad06f626622e0ca3f0dea1edc3a183d311aa21f449b88fb2a1a1ddc75989e907622f4c53e4233872e1d2431382330b8229ac51f8a73144a182e46585890c1517061cb88ed0467189c3a487b7000e0c9452f8a5b14b2287c6c281dd148e08cc4428e35076a20921cbc6270e921edc3a1800707e60fdc9fc891b064a297c52d8a5903ba3614523823310ee221471a83b511120dfc1cb89d105e64e1a119c8ef11a221f495185c125ca08cc232850092370fcc1fb93f9143a189c3a487b70e860f4c1fa86f5123629ac51f8a730c16125c43e9123222623ec2368eb3149e393c53e491b87e60fdc9fc88ed93f2189c4eb89fc90c309b43e083812a2d20961ba88888fbb17141338dab133d1d2606d8a148907036c2418a14893b14ec72a448383ea001c1fa83f7090615ac70585770afe296c9d9856104861e7c2eb44838906126e00389f489070edc313874303ea001c06d83850056006c1fb86f50c46120c0c18f85079e48444ff448381b6189c24183b70dea0fdc7c287430c4607d41c2849b07ae0f3a24dc1f50be6009c300801b07ea27a4a23869113fe1f749b18dd289071d0c31387b7076e1bd43bb893d1052052c9338e3481b70f8c06d43258c4e001c1f983f71235036e06d82f587ea1674241845881b727f406d862705ea28fc34687490b621f341c283d307ea115c22d856b0b52033424d87c31e1a0c94412449b87ea1a3422b85a908b6009c00d89e9271a03aa17ac00713ea1a341fa8e7f0ada189c34687490b621f341e982f51c3e38d43e0927111ce0c9697988f685eb15b434681dd0e92189c1fa808311ce23a443888d5104e4bec2a9849d093638d41d99267196a379c822839709a602bc1ba90df05ea218419240db941227f406d89fe9197125c4e240db94fe189c0038ead119639744768699148e275c2b68e3512ce0dd493888eb0d72036a476c00711da27d248dc7030e0a3502476ca7f1d5a232c48d84851cba1d242d883d30c4e275c2b685c111ce23dc3828e631c3e23b432089cd12770fcc72248ed84c21704474882707ea23b4338935718ce116a48dce5d07a6189c0038a4713ae259c3828ac91cc626ba465c7490b620f4c313800707e60fd41fb896f13ae15b44b889510e0a232c47b88e71c42121411f896c91971a64411cd8512d9200e6c28a468b3311942cc42038d1a0fd467d82028e8f0fdc87184dd2261169e7d684d11f1516661f98f9b09a23e1a2a3c3f307ea0fdc7ce8fa308ca3e62277c4dd1e7a087c7ce449f8336060a241c02700364bbc98f80ea800f001c313405584ce4172003c00700aa14742d183f709d9001e00389f888e718a49304007800e14d402a83f70b4613ba235c7cf2815001e00386030be618042fd898081071f044c840078b4e01545b683f7031a001c4dc825b01062064473846b09e6052c70b446b96da15ac2cc85c514e5020e02a8b6d0b4e001c4dc88cb0106108e6c28a4a810750745b683f70846020c53944238ebe13242358e0f084511ae5b684851c8229d2211c7c104b6063482e891701660534399860f117e246c96d40838b3214bc276400780aa06342d387030b660fcc1fa846b000e020c5878e2f07a21f0c1c09407036632541d88819103a21a421187cf0b3248bc3c6873f0ea223e424f87f501da11cc2418a2d076626ba24fc1d91941108e4dd8ef912ee07643bc87f48107001c23580551046151c0c687030b661d7c26487c304ca06cca2c8c952332206440e860f1196507424f92db123618a41e883e91b0a395404188330e8e23e434d852f149d020e297895a800f11ac38185b300aa1d7c26483e91276206440f88cb125e5074a50849f00b6108c08488230a8e0f443e1872d0e5e0b8c307862918c21bf448d8923123a200c44c80832936001c34c88330e8e23ea211c8cb283a127ca50807908461c0c3af84c91c6a1f0c1c0872d0e5e0b8c30786fd123a2264a4d83170a5e25da49dc055031a38d41fb83811a9a052c67e45479c920152235c055031a169c1f989bd1cba11ac2a3842490470e04724454780f2028c9fa9357127511ae13387c1031a16cc40c881d119623aca0e94a10b8a4dfc4c885471df226bc23588229c0f4a5c2e249bd8b4e015413387c1031a381c0a589bd20ba0e0471a49bd9c4e257c2458e411379389e13387c1031a2644475881d1c2f06c4707c3811c5d381e1fb8cfc9aab23ac43588e712be3be465087f501e236144d74ca183a207744d68b0b29ce0c84a0689a898c3183ca4888f096db163470b40098a5e00222d3c0550b4e0fdc7034b0f84b6098c4af4a7787e60fdc3818f7094df180c2f986010bf60fcc1fb87030e0a263c9fc898483b703ec63c40559caa14d402a81db13fd299e1c689e893ff180c2f986010bf627fa51fc3f307ee1c0c3828e2694530f049d64a1d8b6616c45334a0d9c6a0ee41c09365280d26561c094168ef303c475841db8a5e3952096c3f507ee265202ac983142a015409681db13d21de44fe49ed877a0ca41a5495d876e49923bcc57d0f76098495188e9104e0fd41fb858b09e64ecc2b0814b03a2090c3cf8f3f0409076e2be87bb04c24a8c474882707ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119424f85ab046a28e45168e4f1682256a24fc627093e00a41f9846707ee444c20784652282034c111819b0a760fdc01580070036060c7da80410b7e189c3db83f322261194747856b01b6161c2a2874109de154c46a893729a6361c8f645459372054c09644ef8f6e000c1f983f503b21d044d7897d1c3e26d423e941d0d2651ea24fc3f308ce0fdc889840f08ca101a233c0d30c4e1bd41fb83f501b6290c11a8007044616ac01484dd09a2103c015801b07e6101c23285470b821d4a203cd8514ad088e0698029081e189c01383f307ea0fdc1118465080e127c23386f509a2137452b8fb108b22d049c9446781a600a4203849f07ee119c8a1449f81b6001c1fa83f71c36382c7d744678052034c207822308ca101c06d862707ea0fdc6c28a2d046a127a203c0070056006c1fb840708ce132c6bd85c1249d119e015801b07ee450c8a084d90b823ed2203c0070056006c1fb84d709a213746bd85c11f61088e1f983f70446135c268911084470fcc1fb840681a7034c6ab8222880f444c26591168447034c20382231ab6103c31383f307ea0fdc2778ef914e6116422b857328ae522410e8671228629ac233823f093d13be06984070446356c207862707e60fdc2bc9117228611944c8849f934a125c525440787ea1164073849e8447034c06d86270dea260452140d38052036c313856b0b3e034c37a84d109ba290c54081e50782088c4cf826f02e2151c1128a5701ce25ea111ca7707e60fdc1338fa50b8a23ac40e88cf036213fc1bd8e8281a7167c014840f000e189c1f983f507ee15148a0911308ca13bc069854109ee08fc4b38a57149e101c4c540d38082052c1f983f7222611940fa85f30c020fd45ad82231e8e116c057811501a6202445b86910d621242111c3f704463a7486044ef80520fcc1fb854522263a3c8a081f50b26167c2b5840f07ea3ed410f8f4708b602bc01e867109de06a40e08efb0226016ca7745458b26167c014840f0c4e134c2a28993092e21f22a2c59f0ad60fcc1fa84651c8e3e6c10f822108b619c44fe846788ce000c2a584970a8a29dc5408a710f8248dc3ee454580060fcc1fb87b729a624f449b88ef11ee1c1451f8487090a49c44a889e923ae3aa49fc8a26805300a42a285930a8a00a4207862707e60fdc4de86f514f2167c5408599219e119452b8e5d12f7393c4bd848b150d166637a856b07e60fd41fb84d5092e29c411f891b0b32295a4dec3f721ea00a42a283f507e643544c984970c4e167c43ec87d1c9e269243ec627000e21f44d2ca5712ce292452784071b56262a43ec3f307ea0fdc72e823f12e221f45354993800e0fcc1fa83f71496167c72e8e4f047e29cc4b9887d89164f122a2c029081e0fcc1fa83f71ab621f44c090ff21aa43d42a28a4b1323393ca3e498183ca189c37a83c1287a127e6ab897b28fa39645404029881e189c1f983f507ee127c014887d13021bd44e18a110aea43c4869849708ca29c411f8a5693030fdc87f90f50a8a26e42bf8a1090fb036c3138a43146e1bd42b990fe8053036c31383f307ea0fdc11a8029148628b437a90d4893f001c06d86270056006c1fa83f7093e43d487786f51486270c11a85ab0a76060c4cf81531f19127e00380db07e60fd41fb849f21aa21f42d58235145a28e44b6ce5d1c9e256e4b4848b147921f6003849f21f60fd41f990d501b6189c015801b0b0e066c4ad8497137214ec0c1887d0259256e87d8603005617cc30085fb003626d429d8183131e21f60a98f9483370fcc1fa83f709ee08fc0cd896714ae26bc501898a893f103c00380db0c4e00ac00d83f307ea0fdc37a84d5148608d453c85ab092e29c411f819b14ae060c2cc440f800e036c313802b00360fd41fb840f21b2438437a84cd09aa290c43e8f89046a29e424b8a711236127c2d5491b87e60fdc9fc8a2b0b3e05c4540899f0fba099c7d2837b2531103e1fa83f71236103c89184cb10fa164c1fb83f5081e448c265887d1236167c1fa840f12360fdc89184cb10fa134c7d082212172087c1f991091cc2449c22d867109de3a7484744ef8006189c00383f307ea0fdc2a093f9047e13bc3db896d147e29cc4ad8a4e92db189c3db896d130a288c13394d3256217124b6c6270f6e000c06d8705080e262c096895b88d2264ca6944078e0a101a277ca81133e28ac3e082670df1103e48d80070c4e0fcc1fa83f70dea1bdc26b8e8b09a2137443e91071f3a167c277817115023afc4cf8541111613dc9fc87dd230228ac475840f1509246e003802b00360fd41fb891b12da135c74584d109ba21f44ad8f9c92db246c003802b00360fd41fb9123224e132c269887d1f42256e2e085aa9237001c06d86270056006c1f983f507ee08d452186f52246449c2698fa111f3060c476c1c1084913be1fa83f709a213ba43ec3f507ee437489084d122511d261fa83f721ae134488c45c18a76060a241c70506ea1cb21e2c1e5078a352a1cbc3f307ee28cc9fc8a1884671e9c3c640db81b608cc2938396846708cc1cbc483134908ce3a48007072e356c2e08a5f14e615cc11945c1800e27d4313887d0e91101e1bd8406872f15ac3138749000e164c1cb88ed14be287c2e08e3491db15ac2c986270e9208cc43ece35104b1d0c1368d048b830ed41ba904484671d2431386f50466) (ReplayFast.packedGroup 6 0x9c0148627025a063c49d897f0c824c644cd418f800e04b44c686270f82009c0148e5d1cc625f459788eb1256098411183e301a600ac00d818314de0fcc1fb92570e5e49b42a0935727f22512096c02707e6020e0508424804f00a41f1822301b6189c013860107e60fd41fb80830b52126c0c78957147228dc4b4898703360bfc3e0856d04d636ac890911121e241442e28a330cbe23ac4738703119e235427f82370aa61d1409684dd02e23ec20c7c029010616a44c183c50051020e01483e30446001c04180d314b626cc2b88a5e81a7034c2b6857b1371034e4dd857514e5020e01483e30446189c069808304063be451f899912ee26ec5398779031e076412e85b103222894465819316a1064601480db044628e416189e912ee064418889d48323088c01480db032228e2101c7c10b8a2cbc135895e8107088c313800714b626cc0418a5e81a700a41f182230c4e001c069819b04060bd477c8a5b12de26cc4c68a5f064a30ac50f82c313d20c440c889d0858709e4161432581da34fa17ac20301a600a41f1849713f90b0e3e88b9c84070b0c0038603005617cc30085fb00360fcc1fb8202858736ac4fc419b80520f8c06d8007146228dc4c384971b5628ca069c0db01a62782096c92b1192189c1f4819a81a7001c301802b0be618042fd801b07e60fdc09680d30407263c0c193f9040508fe1df952684072614003898d0c4e0fdc1928b5a81a7189c111812d031e23a4413802901b6001c1fb8dab12e2296406989b504d607646f689e90622274c0c88a2106ea0b0c18b820314d906461578d1c831f063c4cc412d91d6233c11186270e0613fc0c9812d032228920cdc72b09c6137c314861100824a920c8c0290ea2006c1e183291a3a336c1a487a10f160abc9cf412d80520f8c3af80db0322066c0968ded13d239c418b8a74832308fc17a88eb119e189c38184ff046e239c46a8551081e137437b87c10322064c27d84f71256088c00383f31caa1504203872f11da1012203c6270e52088c00383f70a82101c0e08fb2880f00a431383f71bda27a41bf84071de200dc5e0440788ca208c01483f307ea122c2038e4f0f26289c12694e6880f00a43af8406881f189c46483f709c2052c20290f2880f39c452a440587ee1ca45ad42f591ce235447588cf0c4e1c0c27f82370aa61d1400383f712de0bd4871848b090e298c7278a4685eb00a43af861b16b908fe47388d511d6233c313870309fe08dc2a987450aa2196c3e084fb1256001c1f4872b0c5208fc4ac82f50c22103a17ac3f721e908fe313870311d624ac3e088cf09f61cac31488e711aa13fc11b85530e8a154432d8193119200a41f484e309be010430883fd111620cc4aa894f1c6a347418882af12a5088e17a802883370fd41fb8973046a25a2069c3f507ee3a92014c0d3005227fa0c7cdab14d5034e72a85230a76088a014c5bf080a101c71a83f307ee189c01480d3047e15e471088eb1256063c06d88ad0702066c3a0812d1caa43b4898842509a607047d6419b8c4e38d411f802901a615e471088eb125622b41bf87c1031e1cac1e888e91242239c0cd85b50ee623dc30686990d361a74990440787e60fdc9fc80db0c4e001c37f87031466395419492730a811016313802901a608fc2bc8e2111d624ac4ef8705115a0c961ba8e34847f063c313802901a60fdc1fa80db148608d453c856d1c4223ac4958f9f07e608fc51593f9289a29c211fc37b06ea267c4f483bd2875063e31387c10b7e066c2da80d30052036c1f983f507ee1bd437b86f1148629dc11a8a790ada388447588ef119e1d24217818f14560f544658a71047e13442a590cd08da23ea11fc3f707ea036c52182350336034c01480070c4e44b43a385ab1236151a0c7c3f707ea290c11a8a7907d20fcc9fc832914e2125c88584ff20c210140c788308337066c0698029000e036c31383f507ee0c948769131226e132c26991390b4e101c3db823f145a293c11a8e21149616ac474821f1242116c33894d2847f001c1f983f507ee1e4c23e823f049a09443d485410ad207048e185aa880f0fcc1fa83f71486295c11a823f14f2125c538432581a6189c37a84068337034c31383250a4e066a192c49d0447034c01480db0c4e001c015801b07ea0fdc11186f5148629c44cf82350a4e29e40c192cf1385088e0698029000e00ac00d83f721da44c426984cb0b4e44e42cf818281a7001c401800714ca034c1fa80290446435c11180290c4e001c53283f707ea036c518823514b6297c2b78e2111ce1d042d887b7064a3be447b869d0d3625641f4842300520fd488e4223800e297c313802914ca0fdc1fa80db146208d452d856f1c4216c43db88e70e820c9477c88f70d3a1a6c1f9846d04464434313800712b20fa4211c6f30dde103e4198c7c84470fcc8664029800e00a44fa40d38a4e26cc003862707e612744c68d53141900a6313840f0052034c1118467093e13bc2c3854508ca066c24e84230056001c00d81830c0617cc06d86270c0217ec24b8a71146626d44c78b65140627a44f68a208a8b134c003802b00360fcc1fb87530b823e6a277c029093e134c233822301a6103c00380db0056006c1f983f507ee16ac11a8a3912da28b4232875311f23e6a24fc4670446034c207800701b60fcc1fa83f72226)) (q (ReplayFast.packedGroup 6 0x25fe2db85b90b7a2e4c2b68b9092f725ec7348d0d1cfa25f626d885692f7133473e49718ee22df42dc89710ae230723fdc7710b6e16e43fd8b9717311fee2db85b90afa15dc64f405780ae1fea4bcc61b160d25de36b86db0dba486c6e5496b89ae38623b8c7710b6e25ac4bc89770ae60f3461d497792ee25e64b587710b720f344b9496b8b7230744b58c25079a1dc24b5c5b70ade307a3b8c5b90ee225ac4b98975984a15bc60e49738af215b461a496b92d616dc2dd85b9184e30bc24b8c1e92d725ac2b58249049e08a46868e6892d71dc42b58249049e08a4686943d0b6e25ac4b98975183d25de2db85b9185d25d670c84d71d2525ce3b8824f0ad650f44b5896f12e316dc60f496f899a25b62658e2c92d716f44b5856d0ade32042438ae292d716e42de8969090e2a0a4b4cadb0af22bb23b8c56b0492093c3b8822892cf05fc694496580b20a723b8c7ab0f4a052c2f294750ee1257e0c680548cb313d432c84ec92b7183c3098d8e92b31b6c36e8e1912af2bf46e147e58b6e1f3c3a881e28a031c2c9d583e50a021b843f2862c8abb156c2ae42ed880a062c15382ed08450d6ea6a82af06b60a84151819d0ef2232a1f2c70b13890bd617a8acb06d61e7c1f249558d0a1a2c30449538d0e1a3c43e4951a536514a30fc13109a61292058c61f008602c24a7c74f278522062bb8880928b1bd40a98ec69237164c0f3891a9283164c070844708b124f60398d8892771f44a8849378ee6089a48dc27125510416082802c922b09ac95948fb875e0c0412b48f981ce4a3a440c1d925722204a0b464d89122aaa000c001001a0572325d4930819129e09884a68c5f50cc228823480371d042b788f711ce006a2edc61b231d0efe32685db0c95078e31781e282c70efc06d4007800e058a476c00715a52276003889c9197001c9da48c9800e319211dc007047500160038004916b001c45a48c1800e40b2071c00701c522e6003935e9163001ca59487d800e5302432c007299d217e0038b689063001c9614823800e2d820d2c007034920260038df09007001c78047ed800e22c23eec0071a7102d600380b482d7001c0b547d5800e36623cac007285d1df6003940e8ef7001c6f44779800e484a19ac00706691dce0039374839b001c0e64769800e49f234fc0070d3d1d4e00391528e9b001c90a4749800e47a23a3c0070e991d160039162832f001c0cb41a3800e068a045c007011500b6003802c8c13001c304472f800e025c66981228e5706343e493228def169423046f18aca297224ec26109391a861308e9888db1f04236469d8e9e4ada34dc529238d1a4e03c8d628673181419c465b8f924802287c6330a1d189e3528c788737050c1cd460b8e9e5422154c61b0551155630f85548c0709b442f46018b6e23020cec19d1171000e0018d468bf7000c70945f3800633aa2eac0031ce517060018e6e8b4f000c6e34599800637822c4c0031b6515460018d768a97000c68c4547800639da2a2c0031c99149e0018e6689ff000c73d44ef800639aa271c00701e649da270c3d5274d137e1bb8ad6895b0edc966449f84c2497224ec7bb232d126e12d891488db0dec8d641878516061a233c25b250110a62d987ec88470e04a0343398e2e0ce2207c25b2325101e0828ef2880b0dcc71f42398f8608e21fbd2bd23b50fd607e918487e7000c6fe43e5848a0f921f4c18d0f760e0c381945b27ea1dbc21443e385260a3c92c43c585260a341a440f381e63382187c307048e4f82079c28f0522462c187951501e60f8c1e28979090e294a1f1c28f051a3f22079d51501e629ec18a8974878b03cc18783e3078a25d21f1c0f3061e122c2448a4c878b12144b5430f820e1abc18740f3a8961e8c953944b051e0a4418382470f4603cc2eb43bf8b121a82079d44b051e0a448c58307048e1eb411783bf052609343d483af0f461a4c34092ed0b0e148c4fb80f3134e26ac4db89b1078a2702079c3e3146a285c5178a3b14820f5438587b901e50f8e4fd8a1313b627c41e2c70b0c150efe3d192aa872f1df43ca877a864b09848c942f58f4e1e841de84ad075508fe3e08b3284674dec43294a0844718ac30982c50c91066e2ba857f0af632fa003c9bf13d2001c18b8965062624ec4e54007800e547c50441918a7e10820c7c7d7025b1c4c39a40db8e16232a069c4651ff9020e3e5873480571f5c1f0833f1a7500a63d4878c804f1c4c3ea876880371eec95140078c4e009c06d8007070204b2003c3f707ea036c11a818f004e020c13386270f8216bc0d482230052001c015801b07e606440c189b31c3e26e406985c511d62074435892b0e5e1cb4936854127f226a40c59405068e3554168893b1341064600389f501b600a49e58321004e020c313819101b600a43a8835713bd064613387c10e0a062c4a040db831e009c04182670c4e06a4111802901b6001c1f983f7146226b40c883e30b5228dc2b685c511d620740cd81b1029617542a083cd1afe1464101c7a10465066e01380290c4e0e0479c418f8c4e020c3e080270052036c003818f14622cbc1f188eb146e233c0c88db906f62d1c1cb4191804e036c0c5818d072d063e3138027025a0e0424d862701061f0401383f326ca06d2096c029047e27a2041c22313fd009e11183f3004e04b40418998825b) (q (ReplayFast.packedGroup 6 0x194c23287b10f4a16f400886cb12061af4528882f0c9622a400584388103385402e8e1d083e17a4716895902b6179c5aa844f1b5a38a432a8011120619f4425405d80ba0204169823119c62a6402e42dd92ee4682118c08100ba0b6454c8e1500ba020416c8a991c5a1874118815b0bce044c16e84551a2108c63fe823100b6237216ec08100ba0b6454c8e15006a38b430e829b107a203417282dd00210b96688854308b50176008805d19b2020417289031ada1fcc43c454396aa36b42a18e148c934c1c7348afd1cfa112c6e4464582b611442f342dd9206056c2f38ce305ba2bac41b88991d9a115471443ef906e2264a4d40b183b22e2a042c15b0bce35f45cd8d2e81030924129808119be01746b48255049e37ac6ed814b00220b7498b84c91511020602e8d6919be056c2f3825504a616dc2dd8249049e34dc6f584eb010a15040d48ddb1bf2056c2f38b9b1bca1b6c27580350b6e16e42688dc501622be444a875f15de20142d5805b043e204404040858e4200d4008890305ba4d2202ec24f04aa0214129824900ba37941f78dea80bb0174042815b0bce09541298249049e13946f543ef810a37e436d805d19be13240ad85e709d6376c69b89710c3647546e28131111622445e19167117e244c30f86fd0f6e10942018aef15ce08ca042c6590c8a1c9c02e864907de19dc264801107f60b940428b17100a1ca444a89431c591c9e32481ad07f519661f786770f4a1ebc39b87270cb21eaa393c7af0f4a1cdc32483ef0cee094c3d282490f5e0f9c49c82df06d62c4419f896e8cb3094c3d282490f5e0d0c1a287268c9333fc1f7805d0992056c2f382550f4a16dc12485bd19e61394275897119c633bc66b861b02621b6c1f38bc30c920494676838307022a9c5e3848717891916299805c87df0174264815b0bce00441fd83ef167a1ca4272865887df0fec3d787a50e6a19dca34801112060afc02e84c919fe183c1f78cdd0dba19143638cec87df004467f860f12060afc02e84c906420fbc36d8fbd22e2247232cccff1c5a3a4c098916480bb094c2db85bb0492196457f878f038a15046a887ab1d4633cc01980110c1e2cf4172922716b238ec26a805d1d0119663d285b70b761ebc32c89190cef1e3c5a1465984aa094c124824f1bd5193e0aa86088c93338c8ea8cfe8c8f16942a045e987d60fb470643ef8b7616e466e94e519dd056e0ad878f00221dc4264895b0bd2139c32383ef1ada35f46c786db0ced0fbe323815b0bd21dc4273878f0022256c48184c905b64c547168e190e521b6c1f786488c8f056c3b8878f0022256c26487fb1ad117a60ad8011167a1e3c32c43ef82b61e3c008895b0ee2132448389051126244c1fc8fbd1c59056e32783ef0bd2215c32381ad0082056a327c3ef0bd2215c32381ad1002338a2f4c5e915fa0d32323c7710992215c0088ddb1cea223444c88911226225441f888b008218441f5890312ae191c35885e91bf2249457e8dc105161b74a3b894710661bf46b48df70c9e1d7c151869092af0afc492c7710992215c0088ddb1cea224448985e91bf22bf46e089250dba342c4a38df724660d321f7c01107de184c3b884c90ad6259416d897902963a9c279931512ad25e642b801107de259416d87af0f4a1cd43098771099216dc2dc93151c5a1ca40bc817f16122d9c2b88b6a92cb00441f786130ee213243fdcddb1bf2010ca408895107e0b5ca3b467995fa37021f7c3ef0cf2338c4008d6d0cf31fec02083fb002218443b884c90cf20fe23fdc3ef0ff6056e1fd878f0ee215ac27984f50a6a20040ad8cde9003094c3d787710f1e15ac2798afd06d649a441a47fb802218443b884c90cf20ffa3f9c7291b1d19e66b4888d113200444818d8f0e520b8490b43ef87de0fec3f98d6d006e19e23f9c7fb006a19e440080590fe5200646e805b0fe71fcc716467980221fec17289030ee213244a188792872225439486788ff71dc41f783fb002213246ed8d69128600dc16e8af9112a1fec57746798cf21fee402948287df052c2f48afd00221dc426483ef1bb63704308928287df1dc40a585e915fa00cc03c8011099202144008805233a225458987fa810b0b94019808507de2592408cd0b0226378a36bc7f91116049c097897882b72bf43b884c90b6e16ec2dc8811025204bc2638cdd1baa1b5c0d6861b0ff2056c44881f512264efc581481192fa25ec3b884c91022222c0ae87f9035a33fa4bec771099233746ea81ad190d25ee0938771099225ec4bcc6dd12f247124bdc771099233fc0d68ae492f3186c3fc8c8711220deca43497192e2010401b8cd692e334f40198ce292df0f6470047ab84aa094c124824f0f5507e602081f88cb315ac3b886590dae13247518e1d12f236024b6c16d0059244636d86dd122235f22f4c5e90ee125ae2dd85b91ba25394746491195fa359a3fdccdd1bba370a3d5cdeb19e606b46a847718ee215ac3d587a50b7616e42de878912de4cac01184c112e21fec4b68e928ff713344b547718ee225ec3fd891092f716dc2dc819b12f615b42b98ba692f716e42db819b174615e45cf496f8ee225c44bd897d12de25fc2ba898092fb3994266897c930316dc2dc85bd172215ec646496f88ca25bc4c0497d9ca234344be49819302135c4be8d0d1c312606749805d1c95) (ReplayFast.packedGroup 6 0x5342408c7810f0a0212406c2e30cf120161bd8b3e9003091c12884f903891aa6354877911420bfa3fed07121861ca486247fb932e057a3f9c7d30f6721f439a47b1837206fc04047af87be0f8412393448f570eb43ac864e8eff1dfc797478f8c561e3a3d2c73b0f4e020a075c7510e7502ee05d80ea8f2f1b54184478f8d8e19e2374c9cf0dd11dfe08a81111dd51dee1e2824d048e219411247738c4211c23b8c53f0e711d260ad86908e7b094c1b183530c111cee3e5878a8e6f0bec327c3c50546193a399c01f11811c9e126824704511c263d3879f0e691be629f871e80e302f403893928dcb010433c46e3848e34ca038c0bd03f2084c03882488dc3069c040415b90fa056a356c197086519f631486798c22481a091c27d024519de02c862b244919ae45c80808aa704ec01644fda1961ab227dc8eb11ce233c46a84fb09fa1e6411b85528bcf08ec2f34659956a2ac41ba8ac28c97068c28c46498f2a032c0164645a8d60d3214bd46d052d190e6258b3716dd187e6348373189d17f682c844c8bcf19ac2264387a256418c82790bb070e446a2f2c1790695176e11d85668b7b3c3c7f081fd1ea1158e22385628b7707b42dcc1e9005900c601891bc8b6f091c98845ad833202022a1d4df171913e60b2817509c50bd619483bd05e913c617c81ed26720c2a1cbc6f50afe0e5a252c4a509e23ed426b8f8c89e3132c2668f94894b3e447df4491820e47ca246c0c5010111fe3a183b70c4511be388873a8003000447d444b800224f20f1c00103c510ee0008936886f000423f435380020d4a219c0011a351036000877e800f00040034409800222721fdc00114d10b96000870885bb000445e42db800236f2167c0010dc50a76000952284af00048d5425580021cf2129c0010dc9093e0009188849300043bd423180021dca111c00126990196000806483f3000459c416b800248c20adc0010e910566000917c810b00043d940818002095a030c27102d5017e3db950a80bb054c37c401184be0ecc2049266801b0e64185400180021794000815b0bce00340088d0317362d7c69640118c8a132400082dd01020fac02e815b0bce004442b83fb0c22087c22a805f108604ec0308d75010a362c6b38d810dc2107c1188d7080c323d4040405f8002215c040801107f6017412a82530492093c0e08d8115320b6c6f5400d80be0044006808105ba010c4818b94801b0204006861100210036322800105ba020402e815b0bce004442b83fb1aea0fe444588912302460c4898061053a11946c7800d0df61c8421d8d8080c3020416e800107f60fe444591810c8a35d402e815900c1017e0008d0300be1e3c683405f853e0202006c5e30bc210e4005840c800311bc040804102b6179c0089397111e472c0008b55089e003416780810c220b746d3805f1bed0036000815b0bce113c21682dd010201040089397111e472c308800d1d72231402fc6bd1201003600884330002056c2f3844f16aa02040209397111e472c308846f00be003417281f90c823a7c4808db680bf02040208011272e224448987291f7a1b6c0fc400d8002056c2f3844f16aa02040208011272e223c8e5846f001a07e402f81a9089619e46f241f982b6179c000844f05ba02040208011272e223444c86111206190c2ed86bd0dba25aa02fc0810c22056c2f387210c8248e42728db512023a32006c001085a02040208011272e22444898895102e222c45f861100ba01e402f400185ba02040208011272e223444c8611120600340008e5f0d7a190c58a8e6480bf04c436d91a90e664b6c983861f04b64b9c0c692d480030044237805d00be000414e82c500c335c420f8d808003003402f806105ba02040208011272e223445b8895102e222c8c0890308de0afc02e815908ca20d4219840d092201a4000845b021206a494e406185ba02040208011272e223444c888b2302240c23786bd0c82362c111829d0866119475c840d0bb6002c2f1879680bf0b74040804100224e5c44688b7112a205c4459181120611bc02e86c705960a7441a843308ca10342488001021206a4626400d88de0afc02e84f127a21294008846f0596332416e8081008200449cb888d116e2244489888b23064604308890308de0a7421984651b1e1034488800b001a018402f91a10dfa10dc0fc864114361232278c46f057e150c6ba84a580220b740408041272e223444c85fc88df0204020846f272e0042237c88d11320b74040801112061844a4e42dd85ba39b2172c08109a2184473a88951122205c48982e485bb02040ad85e708de1c8429984a51cd22e6c57e8e7d05ba3522252ce7d08de1c8404084d10db646848ea83fb008635e2237c08100ba0044308841f1c66333c03c815b0bce16dc2dd85ad0876352402086490352150426484e507fe39f4734888b112a224436d8131230222fc40b8913094a1ccc0af8fbd25b613e40ec825b0366206446a87f525ce017c23788f085cb020426e80410296056c2f385b70b7212548d492db09e232a2040c15b0bce020422a8d111c2a004448182e50b7a204c6b645e989162f322dec0810a874f4402e42e580ba1ec412a80a3014a0b946b68c4d06190b960ad85e70102115468880111206204c70a40819c2a38b44ac8e1d00ba107c2f48e0d0102384471486150463)))) (q (q (ReplayFast.packedGroup 6 0x4954466807901e606cc2a08519081e0ec41d682250cf21912207c897138a2444a8341b3912e15ac20d85a5160a17f433c93f10366207447592a3081d19e633c835092230c4464d490398022ecc1888ab88bcf113c2f386f091f31a7c31c48cd802a477244bc9d126e1201687b90fb09b63e3a3f7c45b089a1df62c5846087370d341cd8350845f0dac11787448eeb264c1478366898b133c49290f487f3137426283f88ed3107c466470f85ae4252374c99d1009050e0a180808db33b8c17190a889fb003c21043a7a0420b2c8394277865e0e9a0c2c7bd0eea24ca07cd24f123a498c25240778346140c03b409f830a13f404f87ef04ee03e20c2c185138e13f413b80a101f11b4634487cd0ed21d1c6374693a9b61c3c37444fda632543c0c286d124d631aca8f84fd055e349227ec1850da2547c635950f11363404367926b056603eca8a90cb11da33a466182b10da21a9496480a325fe0bc46d48c8b085620241988902881f13f4207435586aa41fa324c7cd051e266a312c911010917f62fe8b26893b0edc24e45fd963a2cb4a6c8af689fb27b4603418589fa4a340c244fd8142061698c8095030911a62a085ab09724fe21f4c5fd0c11061615f81850d9e0484919951f265e2744a08436f9bbe023413889c111f201842c9923f26f210820c2c09706de03cc674818505760fa2211c9c5208a272a1b7c0f319861b3c0c2809706de4b2468a899f08460cd464582bf25921b3c0c28cc3012e34544cf8335193a008c30380f3011a03ec2048ce9219623b49e88459065a0d4437684e9030510a64ed8b1c8847025c04680fb08124b249978ce9079e0be43be440f980e2c9ca808c2686df1b3c04b808d19d20614865836f0236046406f89ba86df15346ef8c5713420dbc30489490656199432443e986da26ac2a64185aa3e02540c294a7265e1b4c6038b1d17be302c3da87cd04ce303426f8c6b11d6103c5bc4185a6321b441b88c6b057e0f5ca8f89df160a27e493591611be60a9c35292c90d9e330c27e8d150d26504491a80970c4a267c44b8995099214740c2829f13b627dc4f48fd51fae4ab41f489ad17de306c36c842908d23f6a0c2d0450ad60afc27e94112592025c349929f24d61a941eb86b1053e3f4c7f18fd5079e0e644d982f912a223040c28141084650cc580429f85ae0a7c841499587ae2c144ef837113ae15044e690452546276c47588f309be221c5ba899517dd27362b589cd247a159425c88c093f3547c63589ed13f10dc61be8371163127e65938c3917d21014153926a93ef2e1c1dc8c4093eb0ecc94349d793ae308a4f8d3f1036127b681b8c3a93d32dfc1dc8c2c93c305a40bd802c93bf1f0c3de8c4093b72cb41dc8af693af302c5958b870ec631024eac17502ca00b24e9d31b18160dc45f6491ba38236c49fc8341079e246c5c649d193a2302c1be8b2a93a30dfc1c18b1c935322e44d448b1975e2c341b98baa8e1f22c43878082939b4ffc4b98c24939730ec5938c39183e2d945c149c5980e302c58e8c0d1d0a30024e1c573185d0b4630782d0866b0eac17c8334886b107c31b923524f623343048435096e16aa4e0c3c5045608b402388b88c8f4cc432349bf8496032c3a249bd91720fea4ddc745005a02040a1836e93731eec95a49b78a6610aa4dac15903051b8603286e09367184465783f8920b010478247198e3224124d8c5670ad2139491449af917207a41e749ad8aaa2d724d5cda90e8920e62b68ba28cf30f3c19483ae858b010c31582c50cf119de431883885a30b4433b49a98b760f3a4d3c0c7000a11324d2c66d01092686194836e933f031417f81e90d4a23024cdc2b70d061a243a38964933333a41b544a180de12824cbc3bd1939264e38b836a93231c5c939498f831651bca0246c9818a1b224c6c4dd190d262e06282fe81f34a2c07c80f70fda16da4c3c7c10f6e33123acc3af0eaa1d623f6c1750fd9261638e8802918f415c8438da1118e514a4c1c755075d260683d872921d925fe2d58507046925f61a9869081c70374071497b8eb64ef24bcc33f075e07b40f488088dcb18a437249778d1e1a1c38b41a7803a069a4b8c443230925be28e84f492d73d2c3948f4c92d3091c27c918692cb1c5c042439f8f4e0e741b540638bee018ca82400181e60e6417c839f0e8a0002399c01d0e65256e389808290fb1a9407987d310fa02124acc117068d0c9619284df11d5255e9b6941c92a31f4c3d0806901e6025c210802d069a251e464816d2605250e07982bb0a2e255249ecfdb1fae11947ec4937814a2002492c4d90949247625284dd249d24661a282f08e67004c399491198de1c64304490795422b3456e94d915c5241620b8638900b31244028c7092071bb447dc4b50976150247ac507010123c64b4856d0ade2b8a46ec2671521231616784f28eb31d6430448bd8a3a10aa043c111010d1e7611d879c8b9b3c0c2a0421b8436173414148b7a7ae2d4a454cd1708b5227644e84d909b6421a44ed08109ba42aa449c4d71ee521e667283e690af137426d90f690973dcc85584d521351c5e38d87170c1120f69e788e6906f1b744a846ad81e60c0417c86ac906b3174184482f8cce182240cc00d0699069e01181a68c8b2324322474981e6199c1818748902f03cc3c286870d1e0b3c30448139c62) (ReplayFast.packedGroup 6 0xfa408c811b011a0924300400187d2023400081b4851f37bc1bb8bec836b00bc08c811b008a03cc20d80bd005a037c04a81b5069900061f4802f008a046407980210236027c04a8ad106161cbc6d4885f01be08bc21b80010695050e0209292827f068c28a841f0a31037e09f814280031c6c38e87ad0f4e1e841f4802f01be046408d808d008a0a3c1b2802d01024b4400089af0c0e423498f92df098b150453043e9805e0fa44668045101512968c88fe481f303e425284db0989106e20d8dd68a9332b480044a39f26128c2a4464783fa035a091c0fd024519162ab84c08b2743b454c90088ab70b8416990048a9b1c3c7ed44d38c9a2ae2258c0430dc1128e7c98d5909b2453a204c7cb0f190a7e19491de836b49a464840f79a3e4f5a04bc095081900be04b8b632422507c14f802f051a01240da84a30246377c2a68645067e0d1407b80fd09a506d60178049102100be04b8b632422507c14f802f00f233c45dd8b29186e30fc5c282c10f76158c230845b11ce10b446a92e718621df42ab8c21036a0e0c2048c3d28424952204c2d305c21024687437189ba1b5a0f8d2bd0c0e353a04bc097053e07c41b8854d012a0cd4968845b1a86181a1b8c4fd005e107c04b85330a720a7c03c9097012a3f946108c09165230dc11e92d108c2116c3e481b516a6164c5c2433586e222c204bc89703e212c414f845b08c2191c84b81f11bbe025c017856b001e02545688c09186e49a411e92d1208a2d4c30383b10ab60cd2323c1f1096213f414f802f08c215ac22d800f00f2191c37b88210a811bde37b84eb0b461fba410d1c119064fe2408c8cd07d2202e04a88c089a7052415285ef09a5110638d871d08821c5a1b8c37117be0ddc58e47ef86a231d41a64795807a2412370c03b007e3c2a0d9c62903651a9e60f86a71849193660f848b1841191e6788beb186e30f4594834704ce381a322c795024502d63d687a90dda02d2269c4610fde22a2265c4cb2281103ea2880d51016247a204cf5909a63fc21fcc0830bed0d8e2f88690853f0a7c04a8363192202540178fe5081e0c221b1c36312b61f2c93f923486c701a41478d09005e17dc91a812d0fae3f942a6809728424f4491a8d43117603ec19584090306348a14fc36300420a7a1b7c3f916e10a7e1b1941f24220fa44668671005e4f442078df5012a018c95e88c105ea011c1a883c712620fe414f836f05c20b4c1c190190dea2cb21b7c36f07373f6c989907a86df0e6c1b78c8f1589103e9e888cd132e103c3d743f997722efc24e8bac853f0a7c17082d3070640647ac8ff11e323f3c8028b2d0de60fe214fc29f1fc60dbc7ed4631a86629722f4d3e9179e4fa432685e887372f5418a839a88d31de4186439b89162ee21b7cbd50c8219345d84363a7a207c4258839b005e0d8c1b78ad100d248d42fc834906a204ec93c80470ea50dbe01785f7246a2b421b1c39b078a07c41b191950d1e1a1c4bb860905764f6a1b1c02f15a200bc1cd83c503e213f40348d1501f61a442f8834906a20d841b18047083e0dbc2348601812a0c2a1cdc1f1073612c607d8d20873707c427e802f15a2025407992d1096248d431a839b0bed12c60178d1500d20aec2a688210c121a3c3ef809709620f3c6d8820b05f225b42a044b180c212c420f891a8a93440c26d90fc895b096c0a9857f095911a6234845901921522234c4eb08d2060a2a4c947005912c603085490a8110ee3e18948883701a407d8630881f49541a843e9802e48ea1d6c63707ed0e6e04a881083e300bc7f241b385ae4d22017c09f119a03cc367868b0d1a1a149e88cc319d200bc0f8844f03663274352887d0c024644399932f049a091c12880a71342005c49c843b058234021a7cc1f1572121c60741f1805e33a466186cf27a21a14345809f119a01e40d98c9d211a21f4300919104a226841608bbd161a2a945dc8bb119f22eaa0d9d18b005f00bc18081b3001e47ca0d9c6cf0366113c04f8069014e005c6618ce90d4a02143e988cd005e0c0464e932f294e495499581f1075a50cc210834f057612c414188f50dc10d3e995844f0d0a1a2c079850f07d219120d9c09f00d2029c00b8cc319d21a9404287d3119a1b3c0178301193a4cbca53925527a21a14346868b01e611648c281b308420d3c15e85f9081e0a0c1cd86e10102106c4bf440f8ad6027c2d281e50c8e3644207851907620914112434f8fa61a3415d850f066e1bb42728541096e16ac1e0834e80bb096c02e4949870254023dac7b70f6923b607988ec916b0f1445a467984b619e2241c7c3090524ce3e18d2a81af00f406b48cba896232a0d2c71d03491d36079874c924b1efc4c3456384c2468a0f7c1ef0ac513c607f84f0923b06648e1450f81e62552039c0730a1d244604e809301e600b23f1c5b327491e6e01b879a8f6b0dec4f245a187aa16823b4c1e9299919e60c694c48bbb15dc78b45bd84ce1f8a21ac3b7273106ce8b08357086900be36781b3089e027c03480a7005e1a9436987d3265e529c92a868d27a2225c95f824d048e089c68085bd05ae425484190470bba3ca22decfe31faa3f6c78785bd01ad191625b8540875b03cc31b927b0ed212dc4aa41b3813e116435286d30fa61ed499794a70d9e1a346618ce927a213f495f824d048e094420f856b00d2)) (q (ReplayFast.packedGroup 6 0x19943488203054214640cf81830195025e0fc82a1018e150403680970a0e1414281909f084a188489a834b171a0a5c2c885f6812f01b406381f9089e0a84310854101e605ec20c84170a12129404b85aa82f7031c0fc82a10c42150427b82bf084a4fe4626821702f60254a3987191196275c41a8b5b02721cda10bc89b042d131e1868835049a48aa14bc5430cce22ca0fcc06d018e0d44982804705e107865f5831717bd051e4b8841c818f031c15086210a3a01b414180f303c2116433286910052051c273816d098e26ca0a3c34b09e6051ca72855d0abe111c3c68e4310110786310851d0b461dcc9c387df06c617dc0d1c71f12f9031e28e806d05060d441a488bb02da116417882eb0126244406380c301020d841fd406d96c601b2065c0f928e5023601d829680db3f9406593d503c21504079808d08a603840d1806d0c4207e41a582e90d0e080c2ca8b8d0a32106420b802d06661822174c62106c61dcc19e86e3135501b61a8820d042605a41188081005a01b417441f981e621940fc408d819608b404683430c42456419e802927964f04185433d8bee0d8c4764217a112227c814408d819608b40b4915b03c21504046820305e2107c488851912822912046c36305e2107c4888941011a27b20bdc6e9151e122c32140cb9fca16a41b18455089e07842a080f301961884150877302f605a44d5417b8c4217dc1b189bb11d9032e07983510692085c0b489df10ca0cf406582f902f5230620f82f083c3147418e817f08a6169427980f303c21654a72834a83c305fc2fb836303c2090c1a8834b0c42176ca72422b917208aa263c607019250cc995802d082a4f5a114c8c10afa15c466041e1845207840f384c693f7045c08a8ec0929325241b549f996f22e1418b8a9c93ef025441a49ed88fa0d224f4c0950611279655f8c37062e301a466c2671199277e15794089357138c3bc830a930743a480289ab262d25460008dce880f024c15a81a1080d23c64c090e8833306643c9c717104511f6278833c842311f43c987a30421133e26784db099a3e8a2b9c4cf225a13547d344cf9f5a44c42679138860f23c42b9420f8e9a0c1c126898280cb085410780648aab25442aa8ff30c1e3fc24e9c62922f104160828480894b00142524971805a04144b845d781460286050800089c31edc270433b8e9a0cec4e94211848e175a0bdc17b034608424edc6c70465275e3a68e2513a7138c18345738ae62b72460c8c1198d274620a8411088619342a049cd97b62f5c2be8b728ae72bcc2b98ae8937b05ec4de49cb9e82044477a472d8f821cb23cdc0a70849002e005879a8c4b025c3c18624938f084425449c18a06130a4dfc50324f526ee1268247044926ce271830a820b040408240298f4600a24d8c7a30c7126be62a8c5b0e1632ea108c21704220202065c21102f6020406581a2935743a489784d1227526963a3878c92a3155430e86132205132e6b984cb09ae2542265c4cb21f526863d08624933f2e9c2b98b9e8953004c254447b88b211ec52e499d807a3c524aad015262643ea312c7a70f5a18924a8c4cd21dd150e2a1946a923f306c5ff83b517e502368e0851d011919ee4aa867a802f005c0118ad90549129611d856886db1294215853f06d9129648f836d02e2129248fc36d01e61b3c34586850fd6254448f82ef06da511c405499b8e8624524a8c36d0856129404f81bf0371129617784a4927326c42d5489d9daa044478e4839980e30e41ba8be88eff1dfc08a81171d791fae38b92f8894b0db42db809f288e1292246c0c109191d9600b93008ebb118441c845a8d3f03a40708196837306e432ec2db27250db644e836d0a7210aa1b6c2ef0fd61d7444e80f30d16266c49c89510d3e0db2147c28f0cb91d7648f889d0fb21fac22a85d1013e4cc454a8523084a324ca53436d92721f64079868d0d0a25444b2871704a60ca43ae836d0b0e1d923f5c7eb1139266e908889daa3e22724cbcaf706e62dd24c9c993151926565938c0706e62fa24c9d4951569261e5c18a9d090e2dea44ec89d130e0bbc44b49878fb60f9c1239190913b227448fc2c905de027c37b8aa4913b0b2417786cf013e48cc229908d123e0e6a449c89d1ed6224c7bc497f934a34d2463c8c720f925b601e94a492ab47341fe495181e624e434286ca929309444df4947956a2b0c1c08a8c923f2ee4552891b890e2ec2482c979079d037e1a580df10111a7e196869e91eb097454b48cd84d6098454548c18aee32f245dc4eb06a122c683d8a991fb522a63ec94f690bf0d24a468350907310fc2d54821a0da2a647e94811809e4e7a405c9d326ed1fae3ec87ea8447492411186068efb1b3c7f2472f8d46027c71593928e374cf42b1470f964e506459445b9987216e456146f7a41a3c82147c28f16560de458c46e1877a2f4a36bc08503c61c7a365c71706d119360c0896c8b73121c60c45138d3203c46d14511a34a458428885130c6a3b3a28ac3a907560be42dc441b833615e441c43e9a7ae29721b1c5ff06c50dde2d18460830b1bd40c243659a62021216ecb8303ae2fda0dacfff09a2402208dcc930d9504662438bfe814f423493d402f800a15a2000c3e911ae00bc0228069014e046408d8001012a1cbc0ac80df05ba49a41a6408d96961502000c02f0002) (q (ReplayFast.packedGroup 6 0x508ca90836516fd106e04f8b85170602542428b7b038a03f42b6915f1701104e04a9211294e102e5c28b79062e0c4c54e83f116e10dde12a94ec838b2e0c0e2843f170204045c287c509162a7497b823d18f62bdc2018b7f04ce4a8c47584fb119e125ca508b7d1a122e1a0e2cb8307ea2a7408dc48b170a04065c1809f130e1a8c2488af7023614d45be81010ad615b439e8b810d1a50c420541018a7e2e1c2958b7f170614d45be936b0d46027c54e826b1346171447388d518da2e241bb91851ad6091c1288101083e1fb40e24377885a10fc5c087410a9d046e1bb936b0d4610ac21080a50822104c5b8811b0e722e1a08dcb7f0806027c54e826b1346171447588cf26120c445ba8b790fb6046c342868b08350dde351809f06ee38ac9e4842a8923027c4c3849108222dfc04f89870d464cbc5bc8b83153a09ac2018161170e0e0408b8c9486ef15ac1bb843f08b10dde5c094010ada1a341bb8b7c921b2e1404f8a9c91eb4bdc97f88a2824b4bdc000812491bb099c70381b091b34bdc451c00102411e5625887948e23302497b809f11462faa325c7110c9523365548b2687f70a0c1fd4141a45248b40a081c888670a440cb82ff09c610ca45dcaf717062dd4a688b869167344c5b848818f9e167434789a49083210461b486597fe12146044841a6863022417c7a1121920963e087c518791f963f288248d4f4bdc04f8b85170e2dd457b88131705108e21189c50e7a1a9a069c0d31ff12096291841c8ae7300c8228c26899f133c2b9482380460cbc64e480d8786025464592d08dbf1b7c604460b8c1617dc2ed47e380660b42387d2f7013e1c3a3d5d47118191da697b809f165230dc61e8ca7181106560ca8bca8eaf0cbc3b4473d8e7a15ec2bc8b888e9741bc83b84d120d91cf661d857f17051cde1e2874708111ace30a94a28ac350cc30382ff0eae1582301c6b328c117a630185e88e0f180c3838263159d1c965df857d17711c6612d88f48e0f180c2f48b3e8d5f1eec2e446a9910230ba34acc3b15be2b12321c09518f118e615793ae82c7300c5ef8c0502c62fc230fcbdf163a302c3da8c0c8bd309ac46e45e7a57e53ec18441198232301a2e5cab3157e2ad456288251585165630788408b232ae454e8ab1158a2b0c5018a8c8abf351457d455b96622cea20dc41b0fd515362ad854c8abb0acc175455383160d7a2a4c7a11361150e77e81111e911466649932e8a2727ec4e5441b88362642284d4a70a46324a094c12913191416123825109f20722280cb4516ae122454944f598fe2b842448caa89e70a443544105820a187a234c0f308d10d6e079835a85270a4c2a944a5852220ba240c1930a0111f63dd8706888f1edc6514077802601da00dc5b1003510de0118436884f1cdc3d5441b85261cf220bc3d50fc50e9e81983a685d300dc406422b91b2106c4cf41f9866214520d1c6950d2e20ca065c0cb00da0606000842a8197032c03682e88197105c0d187650196068c20b845303f201b427a8181272a1d9415f822b0ba21e8c4d9441783f20afc03680f308b2105c0e78b6307c2507c3d1835106920bac215813b084e02744888971088e067c23e441783f201b420b41a380da07e46cd81a288fb05149118228834707e41a88349027603cc9ea8419057e01b40d144198d5e02060408970882f025415f83510692105ca3984cb06aa130c4ef889a882f04ec07984ed03021bac46582af056211f4326422984522e945d4856f174107e603681f905d30ba41508095061a0c244658835049a325c3b942e9989a10aa0fcc44f057e01b417481cf03f2068a174c06d05d2165c2ce947312aa311c37a8415981a1c9461f42e9889e0afc036822ba11a068e0cf854880db01b40d1859d126a3f940d180f30d1e01b43e7859d0f1a1d1c3a5802925da091c101822b05d203cc212863708d10ba620f8c4d0c7108ae0d1868f00da1f3c2ce878d04064bb4122868710461d2c3a8885e8347068c03691f91fc9068e11586210d2219940d1838b08b20ba46d4849285d3068c11582a101e60ba20d1c06d0b9608ac31083630bee148c0d1822b0ee64e1a115c06d01e60d8c2978351118208ac9828047084908ae1a88349027609d42cf92a727aa1e843cf822b10be0794721875284574f544018d6501c208aa14bcee9099a3b7a082c3811889020620a810480db0204a0f806c842f0f8467a83de80db01b4040862107be091c19e41f987c20f7c3d19440833f2f540bdd4ff157e122460a40c7919a1712036c19f02f60004040806d07be0d441a4952704b2373c2f48593116217a42128403018e260c3948bd1155e2f645eb8bdb139a144a0cfc08101e60f841ef83510f46091c8c289d1090105ee040941f06c623041a88349027610944888a0113d905168738a992005031e27389c0810302047f240978e2e2522040c08108aa01b4063862112c2124c04b8da4818f020403680c70eca032e4218350818f031c2738350818f1474040845500da13cc0c09393017202ec54a8283069219741fd836105d5025e014838a810307e41508621018e1504036809708b219940d2869100520204281909f0c421094626834b0e320a5a040c09703f2188422c86650d22080c01482a1018e1504036828301e605140658419082e142c4d385e701860202065c62108b2) (ReplayFast.packedGroup 6 0x1e8c3d4877902360c1419883c30f1a1bb4585851503d6168c125834b29d2271c04780772405007e310833b0cce4e7c07988cb061a07a4411825116161e4c3b9801f07620d141e083a1077a052443e80bd0a1e0b3c25a87d901da0bba05ec8cb0c420cec41181e9061a09449cf801f068a052424a8b0b0ee6199c1d0887d077a0f041d880f30f26091c17c93af009a529c17780790da61524201810114ba21642b584e5095e065403f889b017a17f42de857282030ec425980ed814a226c21140bd9876301c41c86a8803f188419d88cb03d22c2c3b9801f01e6330c28a404d8c4203cc919804d01da04046458667017a1d441e181dd11ae124c22a84f302ad077615882b303f21822076c04d24661884079811b1b5203b404f849308aa4ccca8f815705ce0ac415988b9005a143c0b483331142322c18582511002052447d842a82af20d4465830d07821b8a076c621023636a4026923301e619c434894490bee0cf41b184710cca3454846845501da093412384e302061d3424985db1a6625e417382af16c60ec4400823907a2095461f8ac11652305c5fc8beb18621ef4134818b0b6a0dcc0ee815684ab0f4418b8a8d156e2ac455e89931566062c13285b503ba198211ccb1d181a2fc45ff8c09156a30145ef82630e861a6424481dd04721ee475584170e72301c2928c028473311c44d859909c1046e352838a82033a5422a8095009a36a418589b30926091c1e68d3281fb0a9c9d7407f80fe03f45c19211081501fe03f8af701fa17645c140fd80fe2bdc97b8a9d0b7e046c07e8b8500fe2bdc080944716f1040611c807f15ee4bdc54e826b02022e2435788f3110e23ac43580fd170a0f5c5ba8b8900fe2bdc97b8a9d04d60254459951f170e0dd43828eb720ea2df41d883b50bca4b045bb8321065e0a841ac82a7119508e611c8b7900fe2bdc97b8a9d01fa2e141888b71055e189c0ce896904a70264271423980fe2bdc07e94471709040611c807f15ee03f45c2944716f2196c479888711d621ac3e692f7153a09ac04a89a30d262e1c36686830d12040483a83b104a6268438b8b7f16ea4eaca118321054e131a129c7cd010a09543a382b329d904061ba835b16e903f603f8af725ee2a7407e8317020108e603f8af725ee2a745b88311020337b45bc40fd80fe2bdc97b86b1126204045ba8a0101f904065c48101170e01fc57b92f7153a09aca6488eb12560c641bc8b71121e2df41298238863301fc57b92f7153a09ac11f87e90c822df44878b7084a70ec403f8af725ee2a7413586f52566120c3a18b79077a2dda11cc07f15ee1bd4241943b16f1040603f8af71a4e03f603f8af725ee094c54e407f812a08e407e8b8700fe028e389938880ff01fc5c280a3153a2dd40808253862e2de2080c18b047203f45c38413170601fc5c280a3153a122c0968b890f76099c2d781a9012a1f5c2378b7f0e165324a9288eb11ce100c43591b3048e0c3415394230e6204045bb93fd16f503f62098b8300fe2e140518a9d091608e407e852d16e903f611c807f170a028c54e831714022de2051c0fd014608e420981a9012a324415382af1175028e11c942116f2028c2098b83025a2e243dd81a908ea2dd44cb818b063201545bf814b0a523a6a11cc07f170a2dc4216807f126207c613e81c581f6049207ec07f170a04b42098b83012a12145bd81c501fa457ca00407f812a01fc0b08b86820318e40f889970e622de203fc4130202027c54e86b1170604b45c4823916fe063403f8b71047a0e041bd8b7914022dd211ec18d00fe1eec13385c911d6233ca50892b15361c0c94480b312be2d2475b807d0c1e526c098925a80ff01fc1c194fc8473104c08082390e3a2dd404f8a9d08262e0c4e4852d16e108e611e841302022de42098b830e42027c54e86b1025a2e243dd82670352172418888eb16e224ac1ad8b75117608e49f78595090508f62098101012a1f6c042873f08262e0c04f8a9d047a2dc42968b752382502412982b70a1e1b9a11ec413170604b45c487bb04ce172447388d500fe0e0c4e494fd16ea08dc1b291ef0956125411e4365825a2e242098b8304ce2df471192b2847b2e04a0092b8825b0ddc5c38365025a2dfc28e8490825b04b45b8838308262e0c3e08267047a02cc944864100fe243211ec12d16e20e0c2098b830f82025420d809f170a1904242823316f6100c11e4491825a06a40c0442d86262de21bbcd0906c904b6096941f16f104b60968b8706ee104c5c187c906ca10b420d80a3013e2e1445e842516fe100c4ed442d825a2e1c1bb841317061f241b284c90ebe196c475886b12560d6c5ba818b04724fbc241940d00aa00cc30786dd025e1fea096c37706ca1f2c28f8b7f085a0c640968b74885b0d9420d80a3136d0c662098b830cb61cac475807910d60c621bbc1a9070210b21b2c365153a507c5bc831116e20ddc4fc442d932e256c5c3437786ee1a4c5c3437786ca106c2098b8316fa507c5bc865b11d624ac04a89a310c22dfc64486830d121b444d082b306ed106e54e8413170602542458c6d17090d96209809f170a2df404a841b26ae2de41898b7106ca324415382af0d4d0d965bc81a906ca256c4cb436588262e0c133809f170a1f142e48b7906262dc43e580a311d621ac04a80fb192211d41538b750316))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1443a887710e621ac12088fd06ba02ac328828686cf201442b84d9228d0d961b085e30d650d8630a86fd250a37ea0f5c60703d622da17bc76d0c2a1954a56890b1092049c36e82f683cb19bc69a81e512c10d66282830c83330f8c0cc41e38c0a078a13bc5d7085507a60f4827686671c1c2df85e885b3098438c4007813e001a06fc0df06a10a5e2409422852316bc23e422382e226f20fcc3c503f1038e13880e280371eec00d41ef86f6263a0f1c5f903dd07661e28514839b3c3c54c8f1e816315f43e281d90e8202c4361882a834714c40e6404b84b6097412f8a9080131f3c21580070a724abc004878100d9002697682430b3a24d43e792af001210ac29185390d1e4bbc33382910096068c3478c9d0046130403786671916001c148809512ca226c03f9473099e212c14b82d90aea044c55e404ba5da090c3e7868f084a078c252804b0dd62c2a025c68f0f9e012c21281e308a6032497682430b3a146c23d83c30445012e215859d000e11649778a95211a1f9421240298bae4792003c0070bae0484635802925ee0134406835100964c12003c5d70ee60bc4003432b88aa23d2194cc8b27810c7e03f873d184a15f460f43198e4e11544dd4305a75e18dc9eb41a39a6a181c305845c82673e540d18f5b1532068c099400b8c22002a0d1cf9503463b1c7e186111ef20b7c6ee8895111a216c44c8fad0d8e045c18f83bf0702474a005c00b1d5d08a61ec8ab4834701247e18229273e0a947e290cb03463de2155c049012a000415285ed25ee0c244d99269190a0cac65889991fc908a604a82e706123f0c1738f650c563de415f85d7014a08a41168fc50c1a1afc8fe8b2911fe24248b3885b05560dcc18d422d85ce007a114c0a51ef20b9c04a828d0d9e188462e86670dc21fcc44d83290d9505ce0b981ca83df1c543ce41458e8215bc4dc40bb849a091c11340b9845a01fa05ac52f02fe05143978a950a3a02d40bf84eb272602fc22b851d028a1a2c342868d017206e454a804b0daa02ec27380f323c2107c0f783410faa4cbc1e783fb0eb20adc36541ef8d161a149c980b900962a5405d807301e60d245e9828307f6197438b832d06c20c120a2c52f0a3a05fc2759393017e115c0a2868f0d0e14cc05c804b03722a5405d84e701e6032c1a083c90f0a1e041fd897712ca1bb43bc41458a5e1474299817f09d64e4c02587650372139c0f780f308324e4c05f84570bee2a542648073083a10948f082bf033e22c40a2859304521ca4478931720090c1634588f90a1d02d6212836d0c6e1072039c04b060a1d9403981b9030614cc1829393017e012c03981b90eca060c2758345066602d4182804b00e606e43b2818306da1cbc28e94a8816b01cc1828765009606e40c184eb272602fc05c8a9501760d0c1a280f323c20b9c22b82a30a3a14bc065868517a61b2c1fd4073860a4e4c05f80b9152a012c05d8343068a0c642f2873906b202d427683330e5e2f4c141842100e619721acc59711520cca039c0730a1a0fec19dd27b06d10cce0658456816b0c141a283430632179419982a327264b8c22a80b48667478421540b5817e258407980b50d9e067c1c340d987be03641f040b5816a38aa18cc305272601bc05c804b0176095c21541a183420d9a182c20d0426012c079816901c200b4182820d02d2084c07980e10461040e01b8102860b112c21242e992e6270c61d42d99e46133479642259a6a262c112429b84de14fc0b881c927be03cc34f41e583ca09bc1e08d4b08a24f7a134d3d908b500a601483c30bae109445e8c8b00521e143c081e307ed00a62eb842b0a3a168c0148453084a0fd493d88d684c719548e7890084ab096c12f8b1c84a30f541e88bde834f069c246423989561614a19420f89ce48b201ac61d006a0b6414d41bf808e070484f41b9837e06e20eec61307de39e20dcd2f70371068e1708dd8831f0f2400341238c2e19ea081c6bf0c1a0ba42ef867a80c7027c388401d8fa21f347f24007812a07747f2801d0616018c1238251000e040c1ef8dcf07ce1e849fb410383ba3f9433881a3175a2d8c908812300fd001e04a81dd003a0c2c1238fe5236637d40818251257a03cc338800127a248441ef819f076215345df8aa503462ee45d6819504d61d0c03f92b3000e14d45d9401d83ba3f942fb801d000209e40d180010cce025441a8301131616b491a401d83ba3f9404a801d034620d200ec20f0bee1dcc0ee8fe51b9e2eec55281a3275232745d8801d09120af49c2818f153223c46fa420f8cce07747f281a31a6907c60cf8eca83bb19c497b81dd000201fc09080cd08a648cc22a8e950cce34d48dd92d91b9e2efc5dd8baf0bba2eda0eed2f701ce228a091cbbf17721eec0ca872504c224fc0668115154a027c091936e8347025499781f1077a50ec74880ca832b1d0c1db866282af1dd415e836c823734d4364822682030bac00040ed857e254205ec131006618a48c088bf034620cca6184a7085e2d3c23b407790be0d2419783a50ea5007e4fb8621003e012403b833f07860db43b9820e80ef007c027834b003e01241b6804f0c4210ac03b80bd06621d3423883a5081201b205ec0f306960cc43bc874d0cce11c4206859d0b46254c4d0854080ef16dc921815508d1007e31080f3273e0cec17c801f0f5a) (ReplayFast.packedGroup 6 0x20c06542278f9a1aaca79408f84de089c6cb824d011e490a0e3cd9704de071c113824d011d03060608c9c851b2afc1888bb8845731ac1e593191fc9079e07089e081fb20141b382c91f6d0166546826706f6016407e88eb0b8a15ac0f38ac5079601fc2b88abd0e9e24ea0f3c5c50ad61c1475b85630ade2ae403f8abd03ce259a07ec70506f6062c3e0881d10d624ac9fa835d059a01e415382ef15490166382837b03161f041338ab504560a3407e881d10d624ac16081b1281a0d742419455059a016401986dd09b6183c37e945d124503f655a822b158a23ac32d931901f90a361bd818b208a49c446e83b111d6052c146422b8e0a0dec1338eb729b22ae403f817f04562af42b7904524e20ec4475828d90d6094a115c37b29b201fc13387051d6e2ae40f3858f051a15946cf822b092a2aec4ab9270851b000c382837b03160f543e082670e7e1d6c55983b5194e22249878ac729721014441887f103a23dc0d886b70fc508aea6c807f0b1e079c2b28d9f092a2aec499941d0ede316446940fd8b7e2b040cf80fd102502865dc8c370626301a01bcabf25ee2c9a01acf430d7e3d12001c2a9045613fc2a3854b014200dc14685270bf613742778003043e4b8c0df92f70be601cc22885990aa215146af91af00690a3626885fa806f17ec05084ff0456151c30a82a90a9600dc2a8804305ed00de05082a90a9608ac2a384ff051a17cc01b861505ef0bdc1ff428d8552152c05084ff0456151c14680030ff20bde44591831abe11442a2428d8552152c2eb8072814313fc11585470c2a0aa42a585c105ee17ec46188e50a4e237c47191831122357c1ff94130ff2151401b8551000602fc2f9828d00e604f404580a085ef13fc26b85fa855308ac27f8547055217043b583690bf50aa61548551262617ea154c4ff0456151c17b85fb0552149c27784e5019a16c42d985af09ba0d942ab8c9929c6123a17bc4ff0456151c154852709de139430a85b5000604f41a283f30eda45bc2a28c830c8a169c28182f703d61622154c5fb007a1002115c4ff045617ec30d854b1b06151422785c1055217521b2c54b0a8a17ec30d84dd06c90aa62d885af0552135c1b4889511221dbc41f88e307e6160c0fe8003068a10c42a843698b6216bc15484d711c10d962fa91b91cb50d8630d8dc523aa22342f09170845713fc11585b10b5e114c22a85890a8a17ec2e0843d09ae229c8c188e3111616043fc94130ede000c2a8834507e508ae2da85b108a642346098c8b08aa4b620fdc9530105026631a83f8811f03cc04c808f03f502ce059822b013e30841898bb281c7038c8f1422b81664bdc04f88d7055e0254610822b25a2001c84b422b97c60dcc59040df84e2278406f40bd939e056a059c0211801016e133818d0e061efca649525264623ac473805b125622ac0c6870304ce549454d87bf27e602cc4af93230db618fc01980bd2771046608c8ab481d301fc12f825d1569039e1e280e101d2039c7f2868b0d0a0db421280750c6e458419c8608833708ac72b819b194a15f464f42cb8afa098470191d118ed0b2626c838a858f0c441898ac5013e30fa160c26515a90aae03f826393ea1eaa12dc25b297d094ea8c940c84830e0483a41fb84de19aa0b9c53502e5068e13d81a283870c340ce8252836f1c04429412982d60bba091c305249102ae0e180ab057e000409182c702523d8c0e0903a825302ac15f81c30582048c1639035009200040d48095119604a4820412381560afc0e182c127a206dc09180490002420c7948095119642bc0b28f75058202ac15f81c3000206a426e898d059204bc4a583a68247070c16082bf055648cc00092f712c22d8c3be40ab857e070c00082c104c602ac16582e125ee3c6c81780730d7e3d74811804102461954329901d03ca409a055c0ab05960b841b08241204207ec7ae436185960b8415f81c300020704815424186ca0d8405580cd05960b8415f81c300024bdca1d902f0d7e02441b486cf04810da613788b486cb070c02482c086c30b2c16b82e11f8e098e15f93d1038502ae0e182bf01564f4433f40ab85960b5c1708fc705960b8415f81c3001e40c481790251b2a364c30786bf04c60d1419f90231eba02ac80f42638c520fb4818860f051240c419f901f0dba098a164c76d06c9070e0e183611da20b1c164436185c20b220e1c2df059106ee7bd838706c23e0c1b48ec5075a3e047bf86bd03763c240e182e7022a050c1708f688387070c7c041bb9f0206ec0e1c6571ea506ee1b48ec5075a01a41e28045070e31347b483bf0376070c16d802d083e3df4295853505ce0d847c18f7f1f021d5c00b8f670caa0b84a4c43bf86d23b141d682e709f90b1635e82c4875b3e047af83611f061afc165861722fd0e2e26b8132870f175c7628f7b06d30d847c181031f010d867bd8f6919723d4c1b083691d8a0dde11693d086d30d847bf81171ed20b7c04a8f7b1f02184436391d3158206a49978161128d0d867bd8f6919723d4c2eb804d024100960128fde850f49340414105820a156c5a6404b80962a7c2af4241971e0c445514087a95e0ff43088fe28063021c3ff803083ef14441d641438d9e2ab2055c4dd00820fac36e812f06c237ec4c681430ece1d84445889104b607dc0938913238a483ca28818b266a)) (q (ReplayFast.packedGroup 6 0x519c0b78069289211c439c921101e60004065809d1352040a0bec47119ed05be23889e8804b22c4a5584f5004a2a64463412586561112081c0cb079e0ebc1a08b8d1d0e51ca075c0a52405039e1748975183d0286400830c80cf20641e7400b9eda3dac00586c71ee9002e0338ec300163ddc00782bf15323d4417380eb1ee9019e0058f7702063dd2005c00b1e0e039c761804d00ce0282086c2e7001d03de15f800e80173dd400580e701ee3dda005cec302260b8c00540f781ee040c76140f78ce2175c367922081d73d747b586bd01561b02073cf6b001e0afc00e80a195323d4202cc52b0df100762eb8376802f0afc00e400f801e016400b80a126762ee2050c00f00b2005c3eb80e7012a02845d59421236634ec748829d154a091c139832107620e74185848b00fe2eb417983928143003c02c80171a4e2c340c5800f00b2005ca0f8e910e460f4c0078059002e2efc6938b0d04ce039c3e285bf296e46cc03f827d0ac6075c39283b7154a239c2ac810d04dd01660508059154a03ac5dc826b01ce1ac46fa87bf001e025404488e710e203dca0f82f516c62efc5d6836f00fe0f4c3a183b7264a1ad40eb82930dfe089a07bc0e70142016455280eb17720224475892b10d623cc473848b04d61ac46fa87bf17560f5438280f7051e2c3411f916927de5014a06818b0d7218ec03d810f055a015411382c9045621141c8867681ef039c0508059154a03ac5dc808911ce1ac46fa87bf001e37b4a1d8b63177e0ef45d6836f0d6a0aa202cc0e70d6202846fa80eb001e0c5455f8641062a03dc558837900b208fc6f6892f16c62b14477856300fd03de4b187bf283e0bd45b18ac51566467c03f81d70ac611fc24e86a111ce1bbc37986b50d860aa40db917a81cf0074007950f17750076007801d077a003c00b80f7187a47e40738beb2876549c90c8c3f00fe30dc13087c1064a2ca2073c00f05ea007600e807f16c6003a00ec09503ea039c00e80f71b52124c9e480eb275207c200ec01d01ef543c007401d81ce2fe407b8b29003a4ca4007401d801e09e461b83e7003a1c6c61f40f781ce2b0400780171bea06a41c180010ded039e04f80e7186e03ae908800e81cf027c5fc81d7001e23640669357187e0edc35040a18042003e007809f25ee235c74a81ed00020c0407b818f01ce05bc050812518122eec1be80eb17f24a5403f926f02f903ae0758af100fd03ae04f94d9187e0f0c0754125801e039c07b812502fb14cc0594125831e049418980f701ce14a45da818d0f8e003c04f816f01424bdc000847915e201fc9378db9175a350c19a4125975e003c97b800103da08bc16f8ef681cf063c007809f25ee225c0b780a102fa039c3e2932d0d8e049443293d72916100c1198c02824b003c04f816f0142039c0c788d7054e4cb440992f7000205f45788c1106262eac9b78cb31a49039e00792f70002027c578807f02de02840c7826711ae0a9c6048bbb187a1f0c0738beb09be10140f788eb03fe49c2073c00f013e05bc05092f7112e0004578807f1812536461f8c3d11b2033460888d71d2a0c0409280f305760a040739045107617bc337856b0bb630c20bec00f02de063c0be824b0ed20714140c09f048609c436f94e726a9092e00792f7112e08be00781ed212d063e00792f7013e2c745868313165105f6007809f02de028446b82a702fa4cb4a68916a82fb2eec5f5846d187905be00792f70002479207bc00f25ee0602073d2f70002236460894e71a69003e7f286cf1fca4c6400780e7037a3f92073c3050502039c08c828d04da03dc5528ac5158602ac1bf82bb22c22ac421080590fd214d448140f78622246a007c0951fca03dc15c82d5001e1e84287908d02f903de7f280e7037a03dc28780950bce199ca7a82ff02320a0440593191142063c03f400f9fca0b543ec80e705021e8400e850f058e003c08c8685012a114c227822f29ea179c52e86071312158448184b7097a224c530818f0a8201fc0b78432845f025415c817d865a49cc19d80010849003e287868b0d0a02549eb80f727524af4083908d2542522c9b5800f066e0be422784530856055c939822f241a092c12283ad154a2b1455f817d27fe1b6216ad29f1fc90b1e44b85171015063e14694d9177e063c1634281aa3e3f92073cfe5012a06f40b093190d9e0a0444b8001212a3b74171935d154a34941d880e70ded0a067f286cf05020b549e8931d003d0b567f2809502c2202c1cd42819fca1b3c345868501e6250c3f541ed800e3a520c7d4d90519019e16a82df1ea1005e00b82bf1a4e254200bc18f057e349c00087d700ce46cc121824704fa0a041f0941f08560ef42998529012a1cd4384830b0e1a258400b86071272117a0c7c2bf0fae0f8404a86d3031d055615581ed02aa182417e9340871b306458f838117fd0ad615a835b07190cee8e0841d0c660cea1c6d51f071a226a082c48702090ad6a8f82b4875b529c2a042b5871a225a0d0c2b5034102f6347868701790e9e00392d087170164558438781e625c21b4cac31562016455f4367816a0d963b288428007000c30142f7800647ea166c003088d0b2600185a08553000ca27429380064e42137c0030fe908ae001882c844f000c47b40838b52020ca894203852608ba041cc6b044e08ac1e687dd0406) (q (ReplayFast.packedGroup 6 0x254a53868d00c61e7c1d48073012a2044184837706160ac437b80ff0c9a2b0c2e5838b15b9037e0318073012a2044310804f078a199406f87f30d1a1b4c184837706160ac49ce877b0dee03fc326859081bf199404a860113d21a4495e89b3049a03fc15981010e8e113409e856480c701cc04a88110c420d0c02783c500c6199406f89e90d224e1c159815b1135037e33280950c420f1415a87f31136251c36587750c920b9c15b874502aa1dfa031c073102218841a1804f078a018c34280de80c701cc04a804f078a008430089e9257a0ac49c389b30ef6093407f82b30052226c0b6813d03d201fc1b987090e7230042b48063180a192c2ba816281bf025c3f9889a81bb438c54c8ffe816715fc21a4043808e013c178800e807702cc021803b1e6d02ce4ce8fee81171f2c4a98084807312c478880391ea901a676493131dad018e294841c80b7027ca108c3c806f30c404f8abc805307845584021a0922ca2008c00f07e2025400781db19220a9c01492f700424d5c44d808300fe00441d3809f212e2ca461b8c09187a062c41284051b720ec4a1f80b280530254968800f19220acc01085d70f9611bc17887350e1a0a8c924879a8043003c98585d700b6008404a800f03b603d41d3809f00522bc403f909700d100862eb802100b64bdc09080cd00222cac382809525a20bcc0078c91054e076c084889b15e22c74596807f08520954a0b8883110a21fc435882910e2508c1ae9335164608dc58d82071d1215fc2bb8037164208e4592405b8bae26dc02d92f700522c9c59680b30af2003ca108b1d04da027c59487b90022025496882f319220ac407985d7182211e4578812100fe10a40668da901ca00b40318b231ca649c42ac8b2511d6075c4678b1b07ca12543174063a5ee2c9c04f8b2900c61a6c387406380fe171c8bd8dbf11d22c6c0a58827065e052466a84b91649016e39c8533001e025464882b101f6076c079806300b609c411185d701c5016e2eb8095001e076ca10807f01e603ec9688c910562018c97b806f011609fc02d824300fe003c04a8c9105660e9c1788345084e098c85f408b82b20924045811c80c702cc007809503b60e9c2eb8af123ca01fc0a994211f56016e04f8c37181230fc03194d88023003c04a81db25ee016c5f694210022175c06e91e51329037604a800f03b6016c5f6942117be00441ec92f716324b4417983a718d601fc06e87cb0f4a0f0c1438bdd0ad649bc5f1869d24e220f45f340dd801e175c06e824305e2025400781db17de31ac03f805b17da50845ef801107b2027c5f592d105e6324415982b1074e03cc06f8bdd079e455c8bd40df85460be417d8427101218243d98399105e12ec25e84b517ca2f9c72980b281bb175c8da40118bae025400781db013e2fac02d8bed28422f7c3e392f716324b4417983a701ba020c09687cb04ca1e941d883c3050e0f6c5ee856b10fe0044438815325fa2f8c34e8be681bb025400781db17de03cc64880fb00b62fb4a108bdf013e2fac15883a722ba00a45f4934329b20ec403f91e301ba037a02dc0210bae025400781db25ee2c64a478bdf013e2fac3df8c9105660ac496880fb074e03cc1f88be900b62f94a4580e317c201fc2428189038a4d0a02dc095001e076c1f88be925ee2c645ef8265291e027c5f587bf13b2277464882b325a20e9c08482bf0e06016c3638af110ce281c0e2807e80b71efc4af805b122e135454d41c582960ec497b8b1903ea0ee41d9815317de2f745f187910b1a0d2c10583a3084d062604a800f03b62fa404a800f03b653645f7809f17d6324415992d1074e04242eb81c503124fc4a458be1090a4d0c8aa83b107661fdc5ee82fb0bae3044327838e838b027c5f5805511ba12142b88c1117c237fc5f341b78f861efc604418f8f6e24a43bb40b9829615ac0fe80b882fb0f140f3416f8e520d82092c5d7189904063468787078a1e0c343868f0f660404065812500ce10aa092c7870f061a1c1e2868f0f661a3408080cb089e14ac00780a502071e6c17741018f061a1c3c383c50d1e1ecc2d1859d25ee09dc312854081370f140fd4069986e3024a6c8c3e80933c940348ee10432012415290a1013601fc0b881c6810f4244851827720fe021c85286bd020640ac1628fdf0d9e04040558073101e01040054103801e01a477082e70205021e13b80691dc208640438f25008a04947ef822d0549049614a800f02070afc1aa4087a11641fc04390912146429435e82770d9e2b02043c27700d23b8404383771fbd021e02182952146236c043410184ee3c948488115292e428a076c5cb1571026e0fe820100160d14838406980f210aa012c7cb0d3900360de811f28ce1ce4092921101e610ac210806b001a165c2c3802500ce0004065809d1352040c3cf87a919ca1a02012c42b004a019e052800e804b0494006844f0b0e165ca3380690842188421583630e7248440008101019603b404e83cf07420e641c2820b2976060c1818137086e27ac84685cf0dae226c27b8024801b0494034842b084201ac31094670e724844079951d0ba2174c065879f0f46090c12383cf00ce00341d782f90c9a2324265947280d310ac348866508e20d8c079816f02fa11542c3842100d209ec052809b10620724a5d81f680d304940be85870b2e) (ReplayFast.packedGroup 6 0x186297808680bf009461b921118122fac1b981a9006601fc61081530016010c83581830272021c29c85230ec630a44d78c3f00b719e428d8cd08067009461b921118122faca328b2906e609940418c3f0f7a09d404a8033187a016c610859b02fe28a45fc80ed07b6101443f82a710e227a467382f300da181c97e866d0ace30c202dc705004a30dc9088c0928ca2ca41b98265010630fc00b87b50dea22b40a794b9125e249c04383b511a221a414b8523185100ce5f58025186e5194594921118120dcc29c8086804b016c012807f16c63024019805f187a01845f58373165214dc39c406180be30f400780950145017e012807f001e2d8c6048033012a0e041ba8b2917d60abc0e1891c804b00940088ac0804b009459480e300b5009602d805f0afa15c461f8c3100c23024012803280c3017c2be941f187d017e02f83b100c23024748805f00c2302461e83b107be0f84a9382430f421e7c61f871b17f22b2c1d58beb064221ba030c3d90065017e0d4810903ea003c02f8c3d018e23ac479881d110e0234604941f187e1c6c5fc82f500c1017e684805b984202f402f872101821f5c748805b2366349ca5b83b115820964594807f08de30a40c680df81be044408b91eb25d5037e0a9849b035e045440d882725d5030602f8771181200cc007805f012a2ca41b980a317d501860308bea80bf30f4610800f00be00cc1c0837516522fac045c0a51002190a02fc0bd00222b0413585c511d22484475886b119e207400b800f18120c6c500885517d6459c093805f165201864ac852c80bf1c1400b800f014a50ec13c91ff1b5e0ec43e88c29187e0f940c9930900be126431694dd06bd00962c5809501e61d3c0308c3d01160092030c74f001e0dd45f58643053e4e749c380c10f1100ce2df803307ae018403f85711862004406f80bd184215ac420808701da07fc28e94331312083c0054061817a30840418c3f0ade30c40418c3f03ea16fc00780f300c22b040b980df01ca30f4299808681cb2ca411e86c5010d037e96e819e817b15ec2bc80e900fd00ce822800f076203b40198beb055e317a019d04524e223ac04380ed070a21ac46783b1002e09b41eb80331652037c61e80fb185203942908c210fd230fc3a880bc81f74eac1f28135052d037e1d8829b0dbe1d4406f4033a4e223ac40e808710d6003c160803300f230f417782a7284614a461440ed87ae4d545fc8083076a30fa019d27111d624ac435881d0f92062ca2a83470a5a501424188dd0066045c16840e9810630fa072c5bf07ae1f7c61e80e5165249c482288eb0762020c40e886b00fe2cd46d88beb04b6052c12940e58a56021a071c90f001d02f605e878a81bf1cec3e580bd82021e3205cc21d02f902d6221845a81633144043409b805a0ac44654099809a1b3a010c0110041025e06680b880731e5401c408d84ca090203bc261016101c630894d680db046c11240038d76000a032c75503f1012e54781050dd100de0798047006e012c0b483c100ca088410e802d08b20ca406186008097070401b806d068a03cc023800f037e12a40c1836500de107c1758139009614e4a8f870901324f5c03886f10b56113c017407181e602f2025c047038201b40c18139006e107c0378365037e03cc038804b0f0e46341f44071808e070490883bd0a82327409f87a10f5a21e2025c047038201b40c18139026e00dc1a2800f05d6107c0378365037e0f3c02593d7086e086c318404b80960f3c1a0814b075e330c1cf94730042105403f889b0ec6187a036c06d008e02540b689b280db02d40b684eb001e4b84488403786ee01c401b8077008e070400782e7260a14cc036403797a600da03bcb63006d01c6175800e80c714e4006404f8a46003201bc00f0092025402183c5006e013c271810709f203fc0b6813d05e2529c2ae86d30f421f4c09f84c4809f00dc00782f1078a003c0248037012a0c2c18682b100c6529c027891113c20a0c0ac404f801e00dc1ad84f1009e17c442f404f89e2025418580c9001e012401b830d078a0ac4031868d0566199c038835b0fe6226c1e2800f004602a404a82bf00860e1c027817f02aa2082027c00f057e010c0c181f5010e230441081cd123e023449e4037801e01241ad809502960f141a1862100e60ddc00f82b3056201dc2ff87f3009e0c2c179803702f205c44ea807f01d213c406287b10d1a05543fe8c41184602cc5fd403780921a3402483c50bfe1fcc44d86b1012a19c4a53803702fe228437b80ec806f0ccc44d8043078a0a0c4da864d034e05540f1889d006e2b140a28abe809f007c27c8301009d01de007801f0566188425288ed09f2013a024c04906c617dc03b862106ee1dcc4768801009d01de0248363001e02540218349027626cc27188cb0c860ac403b4049810601fc04b80730091025e04b809b0195025e007809500860f140b284f91366232c158806393aa031412b82f08093003c04a8043078a18841bb801f05660ac4031816502f213e44ea89b328e603143a487b10202220462389e50ffa15ec2a182290091018e007801f0566188402787490195013e04a88110c42013c0398063012e18044f489b30ef60acc0b6813d03d251cc06f81010e6e032a06fc2ab0e95025e04a86d30c420f1434287f30686013c06f8073012e)))) (q (q (ReplayFast.packedGroup 6 0x191c06b405b9e6a016c83c4109813e1ac40848a9903ba3cec02d90828213027c35880d70cfa3f5402d8f1081af3f8c02d8f188187001c54c8ff5200a1b947ab40bb9ad61094210800f05d6029404f803700f21a34338951f037a543c19980bb001616e434a81190186035c1a8834f07621bd40c287992971035e04f85a508b2038448892c70211030e08c86950bfa01fc0a983b9069e10ec176851d055e2f9205dc09f056a012e3f7804a80cb0bc404c8065089e10ac053842480cb0bc404c8065056a021c0618345078202ec19492be81870bc404c82b519861a3404f831d0dee07d406b85cd1b3a0c1a032c2f10542026417786850d1603cca878121024a109431b80650c11008e011814680cb01d422c8cc301e6019430393a9257e269c4df80c30de1049604f8d5d128e021a090c2f1067e1a34a8783cf013e0a0c15082ef198633a4342868b01e6109431b80750c1224144d486ed06020be412740d79e4e424c84080d721510476221800f0d0a1a2c079836d0c6e182403a833905420bc208dc0f30fe5029e1b6811b117a029a08dc6850d1603cc1b686370c1201d42a0850b02360db404f82af2a1e226c37b83688237055c19682bc822f3b642328eda80b704544a3402d8842109429c85d72a3e045c21280010bae0ddc0c88425000204942eb84212a3e14cc08d8015023a3eac02d802d0121016e00a8fab28e600b626e805b005904760398343068a116c0f589e88003064421280012a3e0afc08d8015023a2a641c7411d83221094000951f023a0afc2eb842102361c8401b81210082049c7fa89d32009049e0c8842500020afc54c811a82433ea47ab8e971f2d047621285d7084214e408b411baa3e10942eb84210a72001c08bd3d7033d042628782b3003e0baa083c95929a104162c98a99200a3f6c7fa872913a503eea13892d1d7503b61e0921c81d31f1c0db8c0a81cb549c02440e3874a0e841a440c183720d9a01fc0ad0fe23732003c0e321d607b40078007007e0b9c77780e321d6039404a80e902c2003c003803f05ce3bbc07190eb0c4241ec15f80c105660abc026874913263cdc82681a9015a00c2060c0e9001e001c01f82e720f6349c74880c1151903a607190eb21d207b40748981158503a607190eb001e001c01f82e71dde0396088804d1e6d03061a280c0807f00fc00780e321d60bc42eb803721c900fe47890e91fde3e2c01f800f0366433446090e4800f27a400780e321d60bac003801e81c719c487486cf006503763678feb0029023e0b8808e81b3130c1a440c7861e0c22060ceef035a3e2a048c0912676307a048c00f1572005424594b700fe3a4450083b107920ef45fa8c250e86075c7018663059645ec47388e913de27cc5f186730cea3734438882712420a4442694290d2e0c8c2f5408d8e0a0dec396406f850a0a2c7e84067801a14ec29c80ca803300641f387d70fb6507c1ef83bd16c607b40e7867100fe011c9d4806e808f4f4c5fd8c41032a30e200cc739048e09e40238067077a0064194860080df067c911406783da2f4c065404784f20604215824703da1ce404a932f01960f741de822d069a5354185882305c900be10e84a0803300642d184e9005e113c02381ed030210ac049908d0842019c28c85f72979019e0c082bf039e13dc06c950f068a15541a0819f01ba164c91188370119011e00c85a309d205dca23827902ce0f9c3d087a315ea17dc079808114c1006601781cf089e040400c92f71a4e511c2699223184500be08081cf099203042278b630b5600640ba944723fe09e41b1879f005e050403391c8805f03cc2b4802f0122480a00cc1cf16c616ac254806f0032011c1f083e7077a090c1238c9d018e15a43d4830a818f2324215404796c6006425481cf0b561e7c023804320d5011e017804708550306a8781cf089e00540f68c43211a05ea05ec52b024900d677b8111006902ae2eb863c8147028c3588501091213d41c08c6281472b8454983811599023682f93171fa1022e264906b099501b63a182f680c300b402d805f8d86005202dd13b00671afc00a402da20a44f4016901b006642c48a882e10bae01cc7a7803d24820454407814305ce410a019c02d203604cc0338125208644148a8913d008202ac3c7402da16232e4882402785de003a012c6f50e821c140c74015802a009461b9211004e30f4604803316520e04030802c8067022c007402d9842009461b8015001e48446048027187a03cc5948381006601fc3b18153187e002c03784a9008641ac101802d130a1bfc09c805b185100ce0138c3d004a30dc00a800f242230241c08265012a020c61f86f500660d5c07694b90dfe4e22019c015001e02543d39388804f009461b8027002b2fac0128c372422302402f8b29002a0dd429e8c3c802b009461b805f00222b04594803300fe0054610808d00da16740128c370066017c0088ac100fe2ca400a8c21011a4914036c14b00fe009461b9211181202540798c3f0dbe15fca0b888510fe20a4438806d1ade082461881110b0e1d6c7719433247a1ccc464408d80be2ca40128c37114a003a036c07f187e15fc604825f17f20f3c4ae951b1c1100560128c3724223024007809501e6068c2358015004630fc4d9941705e60be443f93cd17f1017e5f58025186e4844604837300be) (q (ReplayFast.packedGroup 6 0x7c0b5835b0e3d006600d800f121e000401280950032049c3ef8177004200bc099852d06b600a2017c00106c64f5c20892bd275218e436b877301c500660078001003200bc9eb92bd0ee62302017c01b001e243c0008025005e0ef4065402f8036003c4878025140200445b1807f02b2006428e8001002a02543388047106a2494153802f0092309c60a8b2717ee0b74629818d01e21a641e9806c8093127458d881317b900be61d8b2d10262fba012cd090037000400a80fd00b2012418b801b010601fc0ac8025005e507c010402f80020054041807f0af6122c3e2875f062e003c0a9941f13ce278c017849b00fa044403d894d03aa075c0e987e110f60eec06f402f831a062c60189df17bd0096a0f8c0680370004024805901fa003c0178077293e0144073801b0a82032c1d8800106c617dc2528015001e19c44ef874d054e027c61d8c39185e23340128be8813f022413588eb103a027c050810717ce05145f740a198660514620409f965a0514592409b82ee008460594d10051006e00083630bee003ca4f84a5002a0c5c29482ef067a0abc95e8247236605dc0ad817518062ffc0148c0504a21a64385801a80a300042fb8363001e01dca4f80a70cca00bc02885290205014600085f706c6003c03b949f094a016401785410e9a00042fb800f293e04b41b180a70cca025419e82b1049a03fc2b481610972115404d88090086014203bc00100b203f400782bf005e107c011802d0a8213dc9eb8133000e05f444f817b017a4eec082404980b2003c0178049083e00b42a089df0021012606a8059019a099c00080150f8a03f404a800f293e028403f81530af62cbc474882700ee01241d880bb199a027a024c0012a4e01240dd80c307b2002a05dc74f293e0ec43c28787040a04a40e881370aca199416780a680ef03f40178001002a03543e28059019a099c050807f165e23a449086710d2211c406b8665095a02bc03b809f12f6537c11a83b109860e5c29480ba80ef03f40178001002a03543e28b2f11ce235402c80cd02a638dc03b8097076214a406540a1800219c4041869108e2035c702809f028a0ec490c80490632180202cc0fd0002003c017853f0a56029402c80d5012e02842fb836302d90286000801501761efc041807f165e23ac4358ded001e527c04a800102fe199c0508199054e00a40a1942280b3003c052802f0a5603f40008015062e03b40bb8c03011223ac467805902fe036c15982ee81b7000400a8317001e527c084816d0202145c01480db07ca301424a923d0ac105fe400860082db003ca4f816c80b30294a4f853f000217dc1b1869108e21f7c1a9938700b103b600080ed001d05b640088ec81fb0004007812502aa307c0488c2314022f8c2968b2101db02946f6949f10020cf2017c001005e0064092402f805e022e00787390002032c00c8049039500be045800f005e24640e5402f81161ce404380ed005e010c07e40ed810e11546ae8019028d022e0078739014a021c00c889b02da5352017c00f01fa022c017821501da2d8c4fb82af113501569bf88eb10d61f041bd818b281a546c02a417da21a13747cb417ba07213747b04179aa064012079c7ef113500460088368808f0044023402f802200ba048c0110121019e00880668147004405140c18022030204dc0f301350126008804882ef00444f24029802200a20bac011082905ce0088796803f004400f416d802208b20b4c01103c9059e07985ba80e70044039416581e627520b0c0f30c15056e008833282b3004416c408181e602020abc0f30d95055600884d281970044065414f80221d920a3c011128d050e0088658828300444c9413f81e6110209dc0f312c904de07985da826b00444b041338022067a096c0f3047500160798004824f00446234125802251ca090c0f31005047600893d2823700449e4411981e608c2084c0f30e8d0396079819681af004456240d580222afa066c0111519030e0088ab48177004456140af80222aca053c0f30c11027e0088abc812f004455d404b9a6a19a44bf403980723bb4000804b1dd6023e363801480eb3f8c54c908280bf017c842406b9e561af479440659532001a02dc0370029012e839804b1fd20b4c0258fe9153242ca025c0392192012c0268f328097012c85b90bd216600e48648001019a00f408a80af08b2035408088070ee6212442e904a809700e4864862100961994229844f1e66431c00080970d2203940dd40398ce200dc01c404b83da027c01cd0bf002900de00086ce804707b401b401390120cfc0d040018d0a1a2c0798cc30002026401c93d1054a10ac1b68425037a21f400991610c6e250c30480a7065a008a01cc00101321a3404f80f30072012c2ec85350a7e14aca2392c5014a109493d807500b61e6c2278443087e023c0cd851313aa1964449890680b71a1434581988097012c01c86850d160db4212807502361424032404b8002027c11640398002027c116842a8047047419d4001801e1a1434580f300020bac31b88c100321ce4178806b013a02946748095010e226c40181a500450006346809f0d621094210800f006e0afc052809d018602ec227845300721ac415f80c319d2027c0798001012a06f4997805b00160ad444d804b1b76200a02dc09f0212016c54c8ff71e26) (ReplayFast.packedGroup 6 0x3c0178005000e009c153800906860d14021814b00b6003c009805102b600843e2835b05620944014818b03de00e42998709003e14a401981d9009e53e42bc88eb11ce207443581af03620dcc0a08c0317e2122c087870b216a1d0c154855307124e2a009c05b001200641a1834500e6001c1f08e9107be1e843cf8243048a0dac1d58011275200f401a4009801e016c29c853b0a5e00040268009264e004a004c00f00b6002403f921106b6019c01c804f0066008401486f500b900ee085826f035604ac02b402383ae1ee4245857d004500c602d8019212d00be00082f08047008c0a6849e805b0bac00382ee804b47c44748921104e239c438826b0f8a1d0c63b8d8d12ba45ec70483b722e6482c068812f1b9a0c8c428884f102a244c0ae86fb0007000ca684023a3e223a4413826b007e05444ae40038e0a0f548f888e9124223ac495886b103a239c3e2837b281a0d1c8b6808d28aa1b74097807d0c7e2b9c4238845102a244c431815f0dfa0c9c0018d8c80134bb41238023023e000400486008047167422b846125da091c30087cf0c0e0f0c025401d827e048200ac001001a0372009c017212d001e000800d000e02c402d86c32445001e00780010e720b9c0039211005e30e4a0f8c4116c601fc70188e710e2031c3d782f3077a4cd45fd400780021ce401c400181ee107c016800f0002001c009809d014a116c02d909705ce025400b801504d205ca00ac2e70f5d004e007800100b6001c84b82e7014a004c00a87af002f0d6c44d4015883e00b2009c05b000e425c20f802d0002003c0038017014a016c173833f068a3eac02080131136484402988cd002213741b8848b02de4192009c33f05460674009844902ad001e00e8001801e029403c8025000e005422c845b02020064024859f1532000402c921101e5005600a80310046005a018ca99004900560128a99002a005e639805a802b0064018844f00be14bc1a684c301f202ac02d4007800e009403286c700b5001e012800f0126029420f803b0032012422984550a5e24d41088017153201d42518015000d00ee012861900b5009602d841f004a018400380451fea00ec314817922f10186363802480bf00642278934804b003c052841f00be3c647f19005005a045465b8025028d017e802800f014a107c02f80bf01c236ec06980c100fe00f458f8f590a5e22ba02fcfe3200a003c052841f02363fb480b801908a601249eb932701a60e32022c00702f201147ab900909ba40149dd80f706c1011680080451ffe139c09e81bf0426083410e811901b2141c16d404580b2402436d800700be011480190070ed6017c00389ad2011011620f8ff50382186c1f5804525c613ac22a8451043e3ffc8038ffb25a6401436d8bc90ca601bc239405f800e402426b81b520063ad4800404ba6a64d4402540598046013600c8049006214bc00c9211001e016c010803300720bc417782af009a0a9c07a93f100521bdca018705012e030c436886904ca234440f892713e2507426a9168806f00dc0484053806e0182028c03702ed008601b8020805300dc014404f806e05d201ec037026500e601b8126806700dc092402f806e047200ac0370146005200fc0630e71005e05c80c08003005c8418fd505ae00048428007140a0a62000c0012106023c00340178016043400f8007006e017a005ced700d23b7400b8ee700660404774861b003200041f58051089e3b4c76d82890cbe02dc22a85970b0e3aec01e8031005e3afc1a28059009e222c00584bf23063b7c21c813108c6045c3f08053083900ce7748ee309ae005c77380190002003429789350249005e019801700d20d1401c861701f6223c8e5806d0fce3ba200bc00b00663aec03b806d002e25b42ef80711dc900ce034809900663b9203bced709ba3ba2036c6bf1dc900fe2be91f111d2248441388e710e2122c3dd83d31b1a38240eb8c770e8645ec06787770dba061c13780ef007d018e036803700c60f3403f83c3079214fc29980190762256c143856b024a00540ad80770b861f1447488f3104e221c03d83db00520dcc010407b963a2fc40a9926480ef301c593899526f901b629f85290a66547c0aa87cb0032018c1e4951f129e00541e6807f07860ec44ad82870ad6058c3e3806d09162c9c4ca81de80db00640a090968013000400440678d6203a2031c0490f490086002802080b300041b1405180021dca027c0010bed012603180188063013c00c401b80321d72004c009003100160078095000a0d6415882b30ee20afc0d480a5001a072c07582f102e20d1403981652876109c05480490556492c644801b002a00c477f4049801e0afc7988031007100160078095000a24dc18540058a76001400780a50849001600780a510024b14158800524860bc415082b327c614ac4878019083a1e6c9d48123019205a435684270662202407284610786345c0a44005808605c43d880c5027200140b381f2808f098412e80d4805f019c00c4025a4220062006c00d0031006e4b58f24803300bc00c800f0036025408080250aba13b440b808a804b0064343868f0002005404a802f004a003c00d853511820bac15380cb0f0a1e0409d801127ae0c5c099941f013500be00d800f121e00640128001019602543c287870f020d1404288c512de))) (q (ReplayFast.packedGroup 4 0xa9c00180290916380ca68802511ce2f744ee89d900662512014cbe91406307a001c00100b600245b1807f099200a424580028053016c00c88cd212d009602d857d00062c640128b1a8007016c2be800317ba27744ec80288013000400a8b6300fe011ca0f8e9100560ef40048b2d17de2ff41ea818b03ae016c61d808911ce09bc07893a91835002600080150056003c15091b3048e3a441de83b10fae2d8c03f8047283e34242378009006e0c7c4e7830b05e6008c0a993f10166037c5fb4023964e45ec58d40178a5a28045f740158032005c00a401f8002016c1e3807f077a2c9c58d8b19091615f40124015802a016a00ec05b1416283c5fd8c3900462caa00bc02f001d00365fb8b1b00aa2f72004c001296e01fc01e800b139e053c0404001801e001402d8001001a425c00b87390003002401880170a72056c294805b06b605044ca848b299223ac467805b00020c5ca1a8bdf2612300a00dc02d001d0056809800f052a0054178400b8016016c00080191fd5002e178801903ea016c01e848b0016007c00e943700360b0c9d4401d8032233415182a1080e116c21280b50039007e01e81f5136e007c00d400b8016044c03540338af609ac1e981d71996497c06780d1007500a61db8022804f1ad435f82cc804309ac13380cc8027) (q (ReplayFast.packedGroup 3 0x5442074003800a003c02d80010012507c0058001000600545b1801307be090c50082170f5e0bcc09a82b3084e000400a8b6300fe002400d8007010e3584466917b0019004e000800307620ef4500800100b62d8c03f80090036006404388cd0916380c01288eb11ce1bd448a892b1d4245343cc80268007016c0008009283e000c005cc3b165a3104245801680070004004801516c601fc00983df0486280410b87af05e604d4159800b084e008c00d8003001a45ec014401b803a0edc5fd401380020afc0048b6300fe0ec41de801d1402004c593801f13362c6a009c00100b600545b1807f0012007400980070036) (ReplayFast.packedGroup 2 0x324220002001c005001e0004001800714020042003c0011d220ec4a5b807f0fae1c8400180d50e62507c05780d70e86188c24e861500b6000c06a80210e8615f40eb80cd0f8a158c2ac862311ce23a44388827072a4cd44ae8467015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36270 : (runProg 6 (evenMask 217) (s36270,get4 s36270 0) p36270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h87 h88 h90 h92 h98 h100 h102 h104 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R (R Z7273 u44 44) u104 104),(R u1 Z3 1)⟩,⟨Z691,(R (R Z4300 u22 22) u86 86),Z691,Z691⟩,⟨(R Z1737 u38 38),(R (R Z5366 u22 22) u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2535 113),(R Z6516 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3615,(R (R Z7648 u92 92) u98 98),(R Z163 u36 36)⟩,⟨(R u79 Z794 79),Z4720,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),Z5822,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6656 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R (R Z7766 u98 98) u116 116),(R u79 Z341 79)⟩,⟨(R u87 Z1167 87),Z4915,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2214 u44 44),Z6031,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6876 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4058 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1413,(R (R Z5083 u22 22) u86 86),Z1413,Z1413⟩,⟨(R Z2369 u38 38),(R Z6216 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3212,(R Z7125 u116 116),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3439,(R Z7332 u92 92),(R u65 Z27 65)⟩,⟨Z716,Z4448,Z716,Z716⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R Z5400 u22 22) u86 86),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2574 113),(R Z6556 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3661,(R (R Z7678 u44 44) u92 92),(R u100 Z185 100)⟩,⟨(R u90 Z904 90),Z4761,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2096,Z5844,Z2096,Z2096⟩,⟨(R u127 Z2837 127),(R (R Z6685 u44 44) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3847,Z7804,(R (R Z402 u88 88) u104 104)⟩,⟨Z1235,(R (R Z4945 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2272,(R Z6084 u44 44),Z2272,Z2272⟩,⟨Z3071,(R (R Z6975 u92 92) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4124,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z5185,Z1482,Z1482⟩,⟨Z2390,Z6280,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R Z7151 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R (R Z7396 u116 116) u122 122),(R u1 Z44 1)⟩,⟨(R u15 Z741 15),Z4510,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),(R (R Z5417 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2665,(R Z6591 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3699,(R Z7722 u122 122),(R u65 Z232 65)⟩,⟨(R u24 Z971 24),(R (R Z4796 u22 22) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2131,Z5868,Z2131,Z2131⟩,⟨(R u24 Z2874 24),Z6727,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7836 u44 44) u122 122),(R u65 Z447 65)⟩,⟨(R u90 Z1320 90),Z5009,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2291,Z6136,Z2291,Z2291⟩,⟨(R u63 Z3127 63),(R Z7018 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z606,Z4186,Z606,Z606⟩,⟨(R u90 Z1532 90),Z5236,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2475 u44 44),(R Z6404 u92 92),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7170 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3557,(R Z7612 u104 104),(R u1 Z103 1)⟩,⟨(R u15 Z762 15),Z4661,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5707,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u113 Z2727 113),(R Z6625 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3745,(R (R Z7747 u98 98) u122 122),(R u102 Z282 102)⟩,⟨(R u24 Z988 24),Z4887,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2158 u44 44),(R Z5991 u98 98),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z6824 u44 44) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z3986 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1381,Z5046,Z1381,Z1381⟩,⟨Z2342,(R Z6168 u122 122),Z2342,Z2342⟩,⟨Z3182,(R Z7061 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4268 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R Z5344 u22 22) u86 86),(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2515 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7234 u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R (R Z7277 u104 104) u122 122),(R u1 Z7 1)⟩,⟨Z696,(R (R Z4304 u22 22) u86 86),Z696,Z696⟩,⟨(R Z1786 u36 36),(R (R Z5370 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6532 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3620,(R (R Z7653 u92 92) u104 104),(R Z167 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4731,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z5826,Z2040,Z2040⟩,⟨Z2790,(R Z6664 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z353,Z3800,(R Z7775 u122 122),Z353⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z4919,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2223,Z6040,Z2223,Z2223⟩,⟨(R u63 Z3036 63),Z6890,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4080,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1453,(R (R Z5087 u22 22) u86 86),Z1453,Z1453⟩,⟨Z2377,(R Z6224 u116 116),Z2377,Z2377⟩,⟨(R Z3224 u122 122),(R Z7129 u98 98),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7336 u92 92) u104 104),(R u65 Z31 65)⟩,⟨Z720,Z4464,Z720,Z720⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5405 u22 22) u86 86),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R Z6564 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z194,Z3668,(R (R Z7682 u92 92) u116 116),Z194⟩,⟨Z937,Z4776,Z937,Z937⟩,⟨Z2109,Z5849,Z2109,Z2109⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6695,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z406,Z3859,(R Z7814 u122 122),Z406⟩,⟨(R u90 Z1262 90),(R (R Z4949 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u100 Z2276 100),Z6095,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3086,(R (R Z6979 u92 92) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,⟨(R Z1495 u95 95),Z5192,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u102 Z2394 102),Z6308,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R Z7432 u92 92),(R u65 Z64 65)⟩,⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1907 102),Z5604,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2671 u36 36),(R Z6599 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R Z7730 u116 116),(R u65 Z239 65)⟩,⟨(R u24 Z976 24),Z4830,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2136,Z5886,Z2136,Z2136⟩,⟨Z2880,(R Z6752 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z455,Z3884,(R (R Z7846 u44 44) u116 116),Z455⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5031,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2305,(R Z6144 u104 104),Z2305,Z2305⟩,⟨(R u63 Z3140 63),(R Z7027 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4191 u22 22) u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u90 Z1539 90),Z5265,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2479 u44 44),(R Z6424 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3274 63),(R Z7181 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7626 u44 44) u122 122),(R u65 Z117 65)⟩,⟨(R u15 Z766 15),Z4678,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1983,Z5730,Z1983,Z1983⟩,⟨(R u113 Z2739 113),(R Z6632 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3759,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u102 Z291 102)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4894,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2169,Z5999,Z2169,Z2169⟩,⟨(R u113 Z2956 113),(R (R Z6828 u92 92) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4004,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5050,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2347,(R Z6188 u92 92),Z2347,Z2347⟩,⟨Z3190,(R Z7107 u92 92),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4272 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R (R Z5348 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2521 49),(R (R Z6475 u44 44) u92 92),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3321,(R Z7245 u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z7284 u44 44) u116 116),(R u1 Z18 1)⟩,⟨Z704,(R (R Z4308 u22 22) u86 86),Z704,Z704⟩,⟨(R u100 Z1796 100),(R (R Z5391 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2544 49),(R Z6540 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3637,(R (R (R Z7668 u44 44) u92 92) u104 104),(R u100 Z176 100)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4740,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5831,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),(R Z6671 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u24 Z365 24),Z3816,Z7783,(R u24 Z365 24)⟩,⟨(R u24 Z1199 24),Z4926,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2236,(R Z6064 u98 98),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z6907 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4100,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1466,Z5167,Z1466,Z1466⟩,⟨(R u102 Z2382 102),Z6244,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3228 u122 122),(R Z7133 u98 98),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7342 u92 92) u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z726 15),Z4488,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,(R (R Z5409 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u113 Z2633 113),Z6572,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R (R Z7687 u92 92) u122 122),(R u1 Z206 1)⟩,⟨(R u87 Z949 87),(R (R Z4786 u22 22) u86 86),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2115,Z5855,Z2115,Z2115⟩,⟨Z2859,(R Z6703 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R (R Z7822 u104 104) u122 122),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z4983,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2281,Z6108,Z2281,Z2281⟩,⟨(R Z3097 u44 44),(R Z6987 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4162,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R (R Z5200 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6320,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7159,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3524,Z7475,(R Z87 u98 98)⟩,⟨(R u79 Z751 79),Z4637,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),Z5635,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2701 49),Z6608,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z258,Z3722,(R (R Z7736 u44 44) u98 98),Z258⟩,⟨Z980,Z4857,Z980,Z980⟩,⟨Z2144,(R Z5942 u116 116),Z2144,Z2144⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6776 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z470,Z3902,(R (R Z7852 u116 116) u122 122),Z470⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5036,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2317,(R Z6152 u44 44),Z2317,Z2317⟩,⟨(R u127 Z3154 127),(R Z7041 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5290,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u104 104),Z6444,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3294 127),(R Z7220 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R (R Z7638 u44 44) u92 92),(R u65 Z128 65)⟩,⟨(R u79 Z786 79),Z4692,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1993,Z5748,Z1993,Z1993⟩,⟨Z2753,(R Z6640 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R Z7755 u98 98),(R u15 Z309 15)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z4899,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6011 u44 44),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z2968,(R Z6863 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u90 Z497 90),Z4028,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1399,(R (R Z5057 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2352,Z6200,Z2352,Z2352⟩,⟨Z3197,(R (R Z7113 u44 44) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4286 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5352 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6483 u92 92) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7254 u98 98) u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R (R Z7291 u116 116) u122 122),(R u65 Z22 65)⟩,⟨Z711,Z4424,Z711,Z711⟩,⟨(R u100 Z1800 100),(R (R Z5395 u22 22) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2548 49),(R Z6548 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z181,Z3644,(R (R Z7673 u44 44) u92 92),Z181⟩,⟨(R (R Z886 u22 22) u26 26),Z4749,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2087,Z5838,Z2087,Z2087⟩,⟨(R u63 Z2814 63),(R (R Z6679 u44 44) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3830,(R Z7797 u104 104),Z380⟩,⟨(R u24 (R (R Z1203 u22 22) u23 23) 24),(R (R Z4939 u22 22) u86 86),(R u24 (R (R Z1203 u22 22) u23 23) 24),(R u24 (R (R Z1203 u22 22) u23 23) 24)⟩,⟨Z2241,(R Z6075 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6914 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4108,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z5174,Z1478,Z1478⟩,⟨Z2386,(R Z6256 u98 98),Z2386,Z2386⟩,⟨(R u63 Z3237 63),Z7139,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z7382 u104 104) u122 122),(R u1 Z40 1)⟩,⟨(R u15 Z732 15),Z4500,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R (R Z5413 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2645 u116 116),(R Z6583 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z7711 u122 122),(R u65 Z221 65)⟩,⟨(R u87 Z960 87),(R (R Z4792 u22 22) u86 86),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨(R u24 Z2866 24),(R Z6712 u122 122),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R (R Z7829 u104 104) u122 122),(R u65 Z437 65)⟩,⟨Z1277,Z4989,Z1277,Z1277⟩,⟨(R u100 Z2285 100),Z6128,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z6996 u44 44) u98 98),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z595,Z4172,Z595,Z595⟩,⟨Z1516,(R (R Z5204 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7164 u44 44) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R (R Z7573 u44 44) u92 92),(R u1 Z91 1)⟩,⟨Z758,Z4652,Z758,Z758⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5648,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u49 Z2713 49),(R Z6619 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3737,(R Z7742 u98 98),(R (R Z272 u22 22) u38 38)⟩,⟨Z984,Z4883,Z984,Z984⟩,⟨Z2154,Z5964,Z2154,Z2154⟩,⟨(R u49 Z2917 49),(R Z6820 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z481,Z3946,Z481,Z481⟩,⟨Z1363,Z5040,Z1363,Z1363⟩,⟨Z2328,(R Z6160 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R Z7050 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4261 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u24 Z1617 24),Z5310,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2505 u104 104),(R Z6452 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7230 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R (R Z7643 u92 92) u98 98),Z141⟩,⟨(R u79 Z790 79),Z4708,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2002,Z5818,Z2002,Z2002⟩,⟨(R Z2775 u22 22),(R Z6648 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3769,(R (R (R Z7760 u44 44) u98 98) u116 116),(R u79 Z331 79)⟩,⟨(R u87 Z1063 87),Z4909,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2204,(R Z6019 u116 116),Z2204,Z2204⟩,⟨Z2986,(R Z6867 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z501 90),Z4038,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1403,(R (R Z5077 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2360,(R Z6208 u104 104),Z2360,Z2360⟩,⟨Z3201,(R (R Z7117 u92 92) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z678,(R (R Z4292 u22 22) u86 86),Z678,Z678⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5360 u22 22) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2531 113),(R (R Z6492 u92 92) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3341,(R Z7262 u116 116),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7274 u104 104),(R u1 Z4 1)⟩,⟨Z693,(R (R Z4301 u22 22) u86 86),Z693,Z693⟩,⟨Z1765,(R (R Z5367 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6520,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3616,(R (R (R Z7649 u92 92) u98 98) u116 116),(R Z164 u36 36)⟩,⟨Z810,Z4721,Z810,Z810⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨Z2781,Z6659,Z2781,Z2781⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3795,(R (R (R Z7767 u98 98) u116 116) u122 122),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u87 Z1168 87),Z4916,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2217,Z6032,Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R Z6881 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z507,(R (R Z4060 u22 22) u86 86),Z507,Z507⟩,⟨Z1414,(R (R Z5084 u22 22) u86 86),Z1414,Z1414⟩,⟨(R Z2370 u38 38),Z6219,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3217,Z7126,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R (R Z7333 u92 92) u98 98),(R u65 Z28 65)⟩,⟨Z717,Z4452,Z717,Z717⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R Z5401 u22 22) u86 86),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R Z6559 u98 98) u116 116),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u100 Z186 100),Z3663,(R (R (R Z7679 u44 44) u92 92) u116 116),(R u100 Z186 100)⟩,⟨(R u90 Z905 90),Z4765,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2104,Z5845,Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R (R Z6688 u44 44) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3848,(R Z7807 u122 122),(R (R Z403 u88 88) u104 104)⟩,⟨Z1248,(R (R Z4946 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u100 Z2273 100),Z6087,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3073,(R Z6976 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4126 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5186,Z1490,Z1490⟩,⟨(R u102 Z2391 102),(R Z6284 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3250 127),(R Z7152 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7397 u122 122),(R u1 Z45 1)⟩,⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),Z5595,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2668 u36 36),(R Z6592 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,(R (R Z7724 u44 44) u116 116),(R u65 Z233 65)⟩,⟨Z973,(R (R Z4797 u22 22) u86 86),Z973,Z973⟩,⟨Z2133,Z5869,Z2133,Z2133⟩,⟨(R u24 Z2875 24),(R Z6736 u92 92),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R Z7839 u122 122),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),Z5010,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,Z6139,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z609,Z4188,Z609,Z609⟩,⟨(R u90 Z1533 90),Z5245,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2476 u44 44),(R Z6412 u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3271 63),(R (R Z7171 u116 116) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R (R Z7613 u44 44) u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z763 15),Z4664,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z5725,Z1977,Z1977⟩,⟨(R u113 Z2731 113),(R Z6627 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3746,(R (R Z7748 u98 98) u104 104),Z284⟩,⟨(R u24 Z989 24),Z4888,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2159 u44 44),(R Z5992 u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2952 113),(R Z6825 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,(R (R Z3987 u22 22) u86 86),Z486,Z486⟩,⟨Z1382,Z5047,Z1382,Z1382⟩,⟨Z2343,Z6172,Z2343,Z2343⟩,⟨Z3184,(R Z7065 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4269 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5345 u22 22) u86 86),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u49 Z2518 49),(R (R Z6468 u92 92) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z7235 u92 92) u116 116),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R Z7278 u44 44),(R u1 Z8 1)⟩,⟨Z697,(R (R Z4305 u22 22) u86 86),Z697,Z697⟩,⟨(R Z1787 u36 36),(R (R Z5371 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2541,(R Z6535 u98 98),Z2541,Z2541⟩⟩,⟨⟨Z173,Z3632,(R (R Z7655 u44 44) u92 92),Z173⟩,⟨(R u49 (R u1 Z831 1) 49),Z4733,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z5827,Z2050,Z2050⟩,⟨(R u102 Z2791 102),Z6667,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z354,Z3810,(R Z7776 u104 104),Z354⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z4920,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2224,(R Z6056 u92 92),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z6891 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4092,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,Z5124,Z1454,Z1454⟩,⟨(R u102 Z2379 102),Z6228,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3225 u122 122),(R (R Z7130 u98 98) u104 104),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7338 u44 44) u92 92),(R u65 Z32 65)⟩,⟨Z721,Z4468,Z721,Z721⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R Z5406 u22 22) u86 86),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R u49 Z2598 49),(R (R Z6567 u98 98) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R (R Z7684 u92 92) u122 122),(R u1 Z195 1)⟩,⟨(R Z939 u23 23),Z4780,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2110,Z5850,Z2110,Z2110⟩,⟨(R u127 Z2849 127),Z6696,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R (R Z7818 u44 44) u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),(R (R Z4950 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2277 100),(R Z6099 u122 122),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3092 u44 44),(R Z6980 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z567,Z4142,Z567,Z567⟩,⟨(R Z1496 u95 95),(R (R Z5195 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2397,(R Z6311 u98 98),Z2397,Z2397⟩,⟨(R u127 Z3255 127),(R Z7156 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R Z7441 u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z4632,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,Z5605,Z1913,Z1913⟩,⟨(R Z2672 u36 36),(R Z6600 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z244,Z3716,(R Z7732 u122 122),Z244⟩,⟨(R u24 Z977 24),Z4836,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2141,Z5890,Z2141,Z2141⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6757 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z459,Z3885,(R (R (R Z7847 u44 44) u116 116) u122 122),Z459⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5032,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2312,Z6147,Z2312,Z2312⟩,⟨(R u127 Z3151 127),(R (R Z7028 u44 44) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4192 u22 22) u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1542,Z5266,Z1542,Z1542⟩,⟨Z2492,Z6428,Z2492,Z2492⟩,⟨(R u127 Z3291 127),(R Z7183 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7630 u116 116),(R u65 Z118 65)⟩,⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨(R u113 Z2743 113),(R (R Z6635 u44 44) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3760,(R (R Z7752 u98 98) u104 104),(R Z294 u86 86)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4895,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2175,(R Z6003 u104 104),Z2175,Z2175⟩,⟨(R u113 Z2958 113),(R Z6832 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z4018,Z492,Z492⟩,⟨(R (R Z1390 u92 92) u95 95),Z5052,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2348,(R Z6195 u98 98),Z2348,Z2348⟩,⟨Z3194,(R (R Z7108 u92 92) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4282 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7246,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7285 u44 44),(R u65 Z19 65)⟩,⟨Z708,(R (R Z4310 u22 22) u86 86),Z708,Z708⟩,⟨(R u100 Z1797 100),(R (R Z5392 u22 22) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2545 49),(R (R Z6543 u98 98) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3639,(R (R Z7669 u92 92) u104 104),(R u100 Z177 100)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4744,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2055 u36 36),Z5833,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2806,(R Z6672 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z366,Z3823,(R Z7786 u122 122),Z366⟩,⟨(R u24 Z1200 24),Z4932,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2237,Z6067,Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z6908,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4102,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1468,Z5168,Z1468,Z1468⟩,⟨(R u102 Z2383 102),(R Z6245 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u122 122),(R (R Z7134 u98 98) u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R Z7350 u116 116),(R u1 Z37 1)⟩,⟨(R u15 Z727 15),Z4492,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1887,(R (R Z5410 u22 22) u86 86),Z1887,Z1887⟩,⟨(R u113 Z2634 113),(R Z6576 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,(R (R Z7694 u98 98) u116 116),(R u1 Z207 1)⟩,⟨(R u87 Z950 87),(R (R Z4787 u22 22) u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2116,Z5856,Z2116,Z2116⟩,⟨Z2860,(R Z6704 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R (R (R Z7824 u44 44) u104 104) u116 116),(R u1 Z423 1)⟩,⟨(R u90 Z1271 90),Z4986,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u100 Z2282 100),Z6112,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6989 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z590 u44 44),Z4164,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,(R (R Z5201 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7160 u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R (R Z7480 u44 44) u116 116),Z88⟩,⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),Z5639,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2706 49),(R Z6611 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3724,(R Z7737 u98 98),(R Z269 u38 38)⟩,⟨(R u24 Z981 24),Z4877,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2145,Z5955,Z2145,Z2145⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6781 u92 92),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,⟨Z1341,Z5037,Z1341,Z1341⟩,⟨Z2318,Z6155,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7042,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4232,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5296,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),(R Z6447 u122 122),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3295 127),(R Z7227 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R (R Z7640 u92 92) u116 116),(R u65 Z129 65)⟩,⟨(R u79 Z787 79),Z4696,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1996,Z5750,Z1996,Z1996⟩,⟨Z2755,(R (R Z6643 u104 104) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z315 15),Z3764,(R (R Z7756 u98 98) u116 116),(R u15 Z315 15)⟩,⟨Z1023,Z4900,Z1023,Z1023⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6012 u44 44),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z2976,(R (R Z6864 u44 44) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z498,Z4032,Z498,Z498⟩,⟨Z1400,Z5071,Z1400,Z1400⟩,⟨Z2354,Z6203,Z2354,Z2354⟩,⟨Z3198,(R Z7114 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z669,(R (R Z4287 u22 22) u86 86),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5355 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6484 u92 92) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R (R Z7256 u98 98) u122 122),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z7292 u122 122),(R u65 Z23 65)⟩,⟨Z713,Z4428,Z713,Z713⟩,⟨Z1808,(R (R Z5396 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2549 49),(R (R Z6551 u44 44) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3645,(R Z7674 u92 92),(R u100 Z182 100)⟩,⟨(R Z887 u22 22),Z4750,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2089,Z5839,Z2089,Z2089⟩,⟨(R u63 Z2820 63),(R (R Z6680 u44 44) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z390,Z3842,(R (R Z7798 u44 44) u104 104),Z390⟩,⟨(R u24 (R (R Z1204 u22 22) u23 23) 24),(R (R Z4940 u22 22) u86 86),(R u24 (R (R Z1204 u22 22) u23 23) 24),(R u24 (R (R Z1204 u22 22) u23 23) 24)⟩,⟨Z2269,Z6079,Z2269,Z2269⟩,⟨(R u127 Z3062 127),(R Z6920 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4112,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,Z5177,Z1479,Z1479⟩,⟨Z2387,Z6260,Z2387,Z2387⟩,⟨(R u63 Z3242 63),(R Z7144 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R (R Z7389 u44 44) u116 116),(R u1 Z41 1)⟩,⟨(R u15 Z734 15),Z4502,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),(R (R Z5414 u22 22) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2652,(R Z6584 u44 44),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3692,(R (R Z7713 u44 44) u104 104),(R u65 Z225 65)⟩,⟨(R u87 Z961 87),(R (R Z4793 u22 22) u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2125,Z5860,Z2125,Z2125⟩,⟨Z2870,(R Z6719 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R (R (R Z7831 u104 104) u116 116) u122 122),(R u65 Z440 65)⟩,⟨Z1280,Z5004,Z1280,Z1280⟩,⟨(R u100 Z2286 100),(R Z6131 u98 98),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6998 u98 98) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z600,Z4176,Z600,Z600⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5205 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6340 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7166 u44 44) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,(R (R Z7575 u92 92) u116 116),(R u1 Z92 1)⟩,⟨(R u15 Z759 15),Z4656,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5650,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u49 Z2717 49),(R Z6620 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3739,(R (R Z7743 u44 44) u98 98),(R (R Z273 u22 22) u38 38)⟩,⟨Z985,Z4884,Z985,Z985⟩,⟨Z2155,Z5968,Z2155,Z2155⟩,⟨(R u49 Z2920 49),(R Z6821 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3958,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1364,Z5042,Z1364,Z1364⟩,⟨Z2329,Z6163,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z7052 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4262 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1629,Z5312,Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R (R Z6456 u92 92) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R (R Z7231 u92 92) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z146,Z3598,(R (R (R Z7645 u92 92) u98 98) u104 104),Z146⟩,⟨(R u79 Z791 79),Z4710,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2015,Z5819,Z2015,Z2015⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6651 u104 104) u122 122),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3773,(R (R (R Z7762 u44 44) u98 98) u122 122),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u87 Z1064 87),Z4910,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2210 u44 44),(R Z6020 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2989 u26 26),(R Z6873 u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4048,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1404,(R (R Z5080 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2361,Z6211,Z2361,Z2361⟩,⟨Z3202,(R Z7118 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z688,(R (R Z4294 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5361 u22 22) u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2532 113),(R Z6496 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7265 u104 104),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R (R Z7275 u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z694,(R (R Z4302 u22 22) u86 86),Z694,Z694⟩,⟨Z1782,(R (R Z5368 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2538 113),(R Z6524 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3618,(R (R Z7650 u92 92) u98 98),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4724,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,Z5824,Z2038,Z2038⟩,⟨(R u102 Z2782 102),Z6660,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3797,(R (R Z7768 u98 98) u122 122),(R u79 Z344 79)⟩,⟨(R u87 Z1171 87),Z4917,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2218,Z6035,Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6884,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,⟨Z1447,(R (R Z5085 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2375,Z6220,Z2375,Z2375⟩,⟨Z3218,(R Z7127 u122 122),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7334 u92 92),(R u65 Z29 65)⟩,⟨Z718,Z4456,Z718,Z718⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R Z5402 u22 22) u86 86),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨Z2594,(R (R Z6560 u98 98) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u100 Z187 100),Z3665,(R (R Z7680 u44 44) u92 92),(R u100 Z187 100)⟩,⟨(R Z913 u86 86),(R (R Z4768 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2107,Z5846,Z2107,Z2107⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6691 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3854,(R (R Z7809 u44 44) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R (R Z4947 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2274,(R Z6091 u116 116),Z2274,Z2274⟩,⟨Z3075,(R (R Z6977 u44 44) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4128 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z5188,Z1491,Z1491⟩,⟨(R u102 Z2392 102),(R Z6292 u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3251 127),(R (R Z7153 u44 44) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R (R Z7429 u44 44) u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z743 79),Z4548,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),Z5600,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2669,Z6595,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R (R Z7726 u44 44) u122 122),(R u65 Z237 65)⟩,⟨Z974,(R (R Z4798 u22 22) u86 86),Z974,Z974⟩,⟨Z2134,Z5870,Z2134,Z2134⟩,⟨(R u24 Z2877 24),Z6737,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R (R Z7843 u44 44) u116 116),(R u65 Z450 65)⟩,⟨(R u90 Z1331 90),Z5029,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2300,Z6140,Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R Z7020 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4189 u22 22) u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1536,Z5260,Z1536,Z1536⟩,⟨(R Z2477 u44 44),Z6416,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7172 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R (R Z7615 u104 104) u116 116),(R u65 Z115 65)⟩,⟨(R u15 Z764 15),Z4672,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,Z5726,Z1978,Z1978⟩,⟨(R u113 Z2732 113),(R Z6628 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3756,(R (R (R Z7749 u44 44) u98 98) u104 104),(R u102 Z286 102)⟩,⟨Z990,Z4890,Z990,Z990⟩,⟨Z2163,Z5995,Z2163,Z2163⟩,⟨(R u113 Z2953 113),(R (R Z6826 u92 92) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z3988 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1387,Z5048,Z1387,Z1387⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨Z3187,(R Z7067 u122 122),Z3187,Z3187⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4270 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5346 u22 22) u86 86),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u49 Z2519 49),(R Z6472 u92 92),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3319,(R Z7236 u92 92),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R Z7280 u116 116),(R u1 Z9 1)⟩,⟨Z702,(R (R Z4306 u22 22) u86 86),Z702,Z702⟩,⟨(R Z1788 u36 36),(R (R Z5372 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6536 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3633,(R (R Z7662 u44 44) u92 92),(R u100 Z174 100)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4735 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5828,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6668,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z356 24),Z3811,(R (R Z7781 u104 104) u122 122),(R u24 Z356 24)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z4921 u22 22) u86 86),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2230,Z6060,Z2230,Z2230⟩,⟨(R u127 Z3045 127),(R Z6896 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4096,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z5144,Z1464,Z1464⟩,⟨Z2380,(R Z6231 u122 122),Z2380,Z2380⟩,⟨(R Z3226 u122 122),(R Z7131 u98 98),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z7340 u92 92) u116 116),(R u65 Z34 65)⟩,⟨Z722,Z4484,Z722,Z722⟩,⟨Z1871,(R (R Z5407 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R (R Z7685 u92 92) u116 116),(R u1 Z200 1)⟩,⟨(R Z940 u23 23),Z4781,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2112,Z5853,Z2112,Z2112⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6700 u122 122),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R Z7819 u104 104),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),(R (R Z4951 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2278,(R Z6100 u122 122),Z2278,Z2278⟩,⟨(R Z3094 u44 44),(R (R Z6981 u92 92) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z579,Z4144,Z579,Z579⟩,⟨(R Z1497 u95 95),(R (R Z5196 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2401,(R Z6312 u98 98),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R Z7157 u104 104) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R (R Z7446 u98 98) u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z5606,Z1923,Z1923⟩,⟨(R Z2673 u36 36),(R Z6603 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z247,Z3718,(R (R Z7734 u98 98) u104 104),Z247⟩,⟨Z978,Z4852,Z978,Z978⟩,⟨Z2142,Z5918,Z2142,Z2142⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6761 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z460,Z3886,(R (R Z7848 u44 44) u122 122),Z460⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5034,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2315,Z6148,Z2315,Z2315⟩,⟨(R u127 Z3152 127),(R (R Z7030 u44 44) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4204,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u90 Z1545 90),Z5288,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2493,Z6436,Z2493,Z2493⟩,⟨(R u127 Z3292 127),(R Z7185 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R (R Z7633 u92 92) u98 98),(R u65 Z126 65)⟩,⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,Z5738,Z1989,Z1989⟩,⟨(R u113 Z2744 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3761,(R (R (R Z7753 u98 98) u104 104) u122 122),Z300⟩,⟨(R (R Z1019 u88 88) u116 116),Z4897,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z6004 u104 104),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R Z2961 u122 122),Z6837,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u90 Z495 90),Z4020,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5053,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2349,(R Z6196 u98 98),Z2349,Z2349⟩,⟨Z3195,(R (R Z7111 u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4284 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6480 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R Z7247 u122 122),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R (R Z7286 u44 44) u122 122),(R u65 Z20 65)⟩,⟨Z709,(R (R Z4312 u22 22) u86 86),Z709,Z709⟩,⟨(R u100 Z1798 100),(R (R Z5393 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2546 49),(R (R Z6544 u98 98) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z179,Z3641,(R (R (R Z7670 u92 92) u104 104) u116 116),Z179⟩,⟨Z864,Z4746,Z864,Z864⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R u63 Z2808 63),(R Z6675 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3828,(R (R Z7790 u44 44) u122 122),(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),Z4933,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R Z6910 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4104,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,Z5172,Z1470,Z1470⟩,⟨Z2384,(R Z6247 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R (R Z7136 u98 98) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R (R Z7359 u98 98) u116 116),(R u1 Z38 1)⟩,⟨(R u15 Z730 15),Z4494,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R (R Z5411 u22 22) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),Z6579,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3689,(R (R Z7696 u98 98) u122 122),(R u1 Z212 1)⟩,⟨Z951,(R (R Z4788 u22 22) u86 86),Z951,Z951⟩,⟨Z2119,Z5857,Z2119,Z2119⟩,⟨(R u24 Z2863 24),(R (R Z6707 u116 116) u122 122),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R (R Z7825 u44 44) u104 104),(R u1 Z426 1)⟩,⟨Z1273,Z4987,Z1273,Z1273⟩,⟨(R u100 Z2283 100),Z6120,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z6992 u98 98),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z591 u44 44),Z4168,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,(R (R Z5202 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6328,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7162 u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R (R Z7482 u44 44) u122 122),(R u1 Z89 1)⟩,⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1970 102),Z5640,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3733,(R (R Z7740 u98 98) u122 122),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z982 24),Z4880,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2146,Z5956,Z2146,Z2146⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6818 u92 92),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,⟨Z1343,Z5038,Z1343,Z1343⟩,⟨Z2319,Z6156,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z7043 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4240,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5307,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,(R Z6448 u122 122),Z2503,Z2503⟩,⟨(R u127 Z3296 127),(R (R Z7228 u92 92) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R Z7641 u92 92),(R u65 Z130 65)⟩,⟨(R u79 Z788 79),Z4700,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1998,Z5751,Z1998,Z1998⟩,⟨Z2764,(R (R Z6644 u104 104) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z318 15),Z3765,(R (R Z7758 u98 98) u122 122),(R u15 Z318 15)⟩,⟨(R (R Z1046 u22 22) u23 23),Z4901,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R (R Z2188 u98 98) u122 122),Z6015,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z2977,(R Z6865 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z499 90),Z4034,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1401,(R (R Z5075 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2355,Z6204,Z2355,Z2355⟩,⟨Z3199,(R (R Z7115 u92 92) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z671,(R (R Z4288 u22 22) u86 86),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5356 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6487 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z7258 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7295 u92 92),(R u65 Z24 65)⟩,⟨Z714,Z4440,Z714,Z714⟩,⟨Z1817,(R (R Z5398 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2550 49),(R (R Z6552 u44 44) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3647,(R (R Z7675 u92 92) u116 116),(R u100 Z183 100)⟩,⟨(R Z888 u26 26),(R (R Z4752 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2090,Z5840,Z2090,Z2090⟩,⟨(R u63 Z2823 63),(R Z6683 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3843,(R (R Z7802 u104 104) u122 122),(R Z400 u88 88)⟩,⟨(R u24 (R (R Z1205 u22 22) u23 23) 24),(R (R Z4941 u22 22) u86 86),(R u24 (R (R Z1205 u22 22) u23 23) 24),(R u24 (R (R Z1205 u22 22) u23 23) 24)⟩,⟨(R u100 Z2270 100),Z6080,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u127 Z3063 127),(R Z6971 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4116,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5178,Z1480,Z1480⟩,⟨(R u102 Z2388 102),Z6272,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3247 63),Z7146,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R (R Z7391 u44 44) u122 122),(R u1 Z42 1)⟩,⟨(R u15 Z735 15),Z4504,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R (R Z5415 u22 22) u86 86),Z1897,Z1897⟩,⟨Z2656,Z6587,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R (R Z7715 u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z967,(R (R Z4794 u22 22) u86 86),Z967,Z967⟩,⟨Z2128,Z5864,Z2128,Z2128⟩,⟨Z2871,Z6720,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R (R Z7832 u104 104) u122 122),(R u65 Z441 65)⟩,⟨Z1287,Z5007,Z1287,Z1287⟩,⟨Z2287,(R Z6132 u98 98),Z2287,Z2287⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),Z7010,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z602,Z4180,Z602,Z602⟩,⟨(R u90 Z1527 90),(R (R Z5206 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6344,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7167 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R Z7576 u92 92),(R u1 Z100 1)⟩,⟨(R u15 Z760 15),Z4658,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5651,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2718 49),Z6623,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z275,Z3741,(R Z7744 u98 98),Z275⟩,⟨Z986,Z4885,Z986,Z986⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨(R u49 Z2921 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3966,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1366,Z5043,Z1366,Z1366⟩,⟨Z2338,Z6164,Z2338,Z2338⟩,⟨Z3175,(R Z7056 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4263 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1648,(R (R Z5340 u22 22) u86 86),Z1648,Z1648⟩,⟨(R u49 Z2510 49),(R Z6460 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R Z7232 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z152,Z3613,(R (R Z7646 u92 92) u98 98),Z152⟩,⟨(R u79 Z792 79),Z4712,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2024 u104 104),Z5820,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6652 u104 104) u122 122),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R (R Z7763 u98 98) u116 116),(R u79 Z335 79)⟩,⟨Z1069,Z4913,Z1069,Z1069⟩,⟨(R Z2211 u44 44),(R Z6027 u122 122),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2990 u26 26),(R Z6874 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,⟨Z1411,(R (R Z5081 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2364,Z6212,Z2364,Z2364⟩,⟨Z3203,Z7119,Z3203,Z3203⟩⟩,⟨⟨Z689,(R (R Z4296 u22 22) u86 86),Z689,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5362 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2533 113),(R Z6507 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7269 u116 116),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R Z7276 u104 104),(R u1 Z6 1)⟩,⟨Z695,(R (R Z4303 u22 22) u86 86),Z695,Z695⟩,⟨Z1783,(R (R Z5369 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2539 113),Z6528,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3619,(R (R (R Z7651 u92 92) u98 98) u122 122),(R Z166 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z5825,Z2039,Z2039⟩,⟨(R u102 Z2787 102),(R Z6663 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3799,Z7770,(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z4918,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2219,Z6036,Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R Z6889 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4076,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,(R (R Z5086 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u102 Z2376 102),(R Z6223 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3223,(R Z7128 u98 98),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7335 u92 92),(R u65 Z30 65)⟩,⟨Z719,Z4460,Z719,Z719⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R Z5404 u22 22) u86 86),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u49 Z2595 49),(R Z6563 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z188,Z3666,(R (R (R Z7681 u44 44) u92 92) u122 122),Z188⟩,⟨Z917,Z4773,Z917,Z917⟩,⟨Z2108,Z5848,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R Z6692 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3858,(R (R Z7811 u44 44) u122 122),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R (R Z4948 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2275,(R Z6092 u116 116),Z2275,Z2275⟩,⟨Z3082,(R Z6978 u92 92),Z3082,Z3082⟩⟩,⟨⟨Z562,Z4138,Z562,Z562⟩,⟨(R Z1494 u95 95),Z5189,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2393,(R Z6304 u92 92),Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R Z7154 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R Z7431 u92 92) u116 116),(R u65 Z63 65)⟩,⟨(R u79 Z744 79),Z4624,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),Z5601,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2670 u36 36),(R Z6597 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R Z7727 u116 116),(R u65 Z238 65)⟩,⟨(R u24 Z975 24),Z4827,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨(R u24 Z2878 24),(R Z6747 u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R (R Z7845 u44 44) u122 122),(R u65 Z452 65)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5030,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2302,(R Z6143 u104 104),Z2302,Z2302⟩,⟨(R u63 Z3138 63),(R Z7026 u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z613,(R (R Z4190 u22 22) u86 86),Z613,Z613⟩,⟨(R u90 Z1538 90),Z5264,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2478,(R Z6423 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3273 63),(R Z7176 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3561,(R (R Z7624 u44 44) u116 116),(R u65 Z116 65)⟩,⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1980,Z5728,Z1980,Z1980⟩,⟨(R u113 Z2733 113),(R Z6631 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3758,(R (R Z7750 u98 98) u104 104),(R u102 Z288 102)⟩,⟨Z999,Z4891,Z999,Z999⟩,⟨Z2166,Z5996,Z2166,Z2166⟩,⟨(R u113 Z2955 113),(R Z6827 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z489,Z4000,Z489,Z489⟩,⟨(R (R Z1388 u92 92) u95 95),Z5049,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3188,Z7071,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4271 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R Z5347 u22 22) u86 86),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2520 49),(R (R Z6473 u44 44) u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3320,(R (R Z7237 u92 92) u122 122),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,(R Z7283 u44 44),(R u1 Z12 1)⟩,⟨Z703,(R (R Z4307 u22 22) u86 86),Z703,Z703⟩,⟨(R Z1789 u36 36),(R (R Z5390 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2543 49),(R Z6539 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z175,Z3635,(R (R Z7666 u92 92) u122 122),Z175⟩,⟨(R u113 (R u65 Z853 65) 113),Z4738,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5830,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R Z6669 u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u24 Z359 24),Z3813,(R Z7782 u44 44),(R u24 Z359 24)⟩,⟨(R (R u87 Z1181 87) u95 95),Z4924,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2235,(R Z6063 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R Z6905 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4098,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,Z5145,Z1465,Z1465⟩,⟨Z2381,(R Z6232 u122 122),Z2381,Z2381⟩,⟨Z3227,(R (R Z7132 u44 44) u98 98),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z7341 u92 92),Z35⟩,⟨Z723,Z4486,Z723,Z723⟩,⟨Z1885,(R (R Z5408 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2632 113),Z6571,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R (R (R Z7686 u92 92) u116 116) u122 122),(R u1 Z201 1)⟩,⟨(R u87 Z948 87),Z4782,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2113,Z5854,Z2113,Z2113⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6701 u116 116),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R (R Z7820 u104 104) u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),Z4980,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u100 Z2279 100),Z6104,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3096 u44 44),(R Z6985 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4160,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1499 u95 95),(R (R Z5197 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6316,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7158 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R (R Z7469 u44 44) u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),Z5630,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3719,(R Z7735 u98 98),Z249⟩,⟨Z979,Z4855,Z979,Z979⟩,⟨Z2143,(R Z5926 u104 104),Z2143,Z2143⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6767 u92 92),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z463,Z3894,(R (R Z7850 u116 116) u122 122),Z463⟩,⟨(R (R u90 Z1339 90) u122 122),Z5035,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2316,(R Z6151 u44 44),Z2316,Z2316⟩,⟨(R u127 Z3153 127),(R Z7036 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4212,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1550 u86 86),Z5289,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2496,(R Z6440 u116 116),Z2496,Z2496⟩,⟨(R u127 Z3293 127),(R Z7199 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R Z7637 u92 92),(R u65 Z127 65)⟩,⟨(R u79 Z785 79),Z4688,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨(R u113 Z2745 113),(R Z6639 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3762,(R (R Z7754 u44 44) u98 98),(R u15 Z305 15)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4898,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R Z2184 u98 98),Z6008,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2966,(R (R Z6841 u98 98) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,⟨(R Z1393 u95 95),Z5054,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2351,Z6199,Z2351,Z2351⟩,⟨Z3196,(R Z7112 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4285 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6481 u92 92) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z7250 u98 98) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7290 u116 116),(R u65 Z21 65)⟩,⟨Z710,Z4422,Z710,Z710⟩,⟨(R u100 Z1799 100),(R (R Z5394 u22 22) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2547 49),(R Z6547 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3642,(R (R Z7671 u92 92) u104 104),(R u100 Z180 100)⟩,⟨(R (R Z885 u22 22) u26 26),Z4747,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2084,Z5835,Z2084,Z2084⟩,⟨(R u63 Z2811 63),(R Z6676 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3829,(R Z7793 u122 122),(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),Z4935,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2240,Z6071,Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R Z6912 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4106,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,Z5173,Z1471,Z1471⟩,⟨(R u102 Z2385 102),(R Z6248 u92 92),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3235 63),(R Z7138 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R (R Z7380 u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R (R Z5412 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R Z7709 u116 116),(R u1 Z213 1)⟩,⟨Z952,(R (R Z4791 u22 22) u86 86),Z952,Z952⟩,⟨Z2121,Z5858,Z2121,Z2121⟩,⟨Z2865,(R (R Z6708 u116 116) u122 122),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R (R (R Z7826 u44 44) u104 104) u122 122),(R u65 Z434 65)⟩,⟨Z1274,Z4988,Z1274,Z1274⟩,⟨Z2284,(R Z6124 u92 92),Z2284,Z2284⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z6994 u98 98) u104 104),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z593,Z4170,Z593,Z593⟩,⟨Z1510,(R (R Z5203 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6332 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7163 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R (R Z7568 u92 92) u98 98),(R u1 Z90 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4648,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5643,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u49 Z2712 49),Z6616,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3735,(R (R Z7741 u98 98) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z983 24),Z4881,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2153,Z5960,Z2153,Z2153⟩,⟨Z2912,(R (R Z6819 u92 92) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R Z480 u26 26),Z3926,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1362,Z5039,Z1362,Z1362⟩,⟨Z2326,(R Z6159 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7046 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4248,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R Z2504 u104 104),(R Z6451 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3297 127),(R Z7229 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z139,Z3595,(R (R Z7642 u92 92) u122 122),Z139⟩,⟨(R u79 Z789 79),Z4704,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2001,Z5817,Z2001,Z2001⟩,⟨(R Z2774 u38 38),(R Z6647 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3767,(R (R Z7759 u44 44) u98 98),(R u79 Z328 79)⟩,⟨(R Z1048 u22 22),(R (R Z4905 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨Z2979,(R (R Z6866 u104 104) u116 116),Z2979,Z2979⟩⟩,⟨⟨Z500,Z4036,Z500,Z500⟩,⟨Z1402,(R (R Z5076 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2358,(R Z6207 u104 104),Z2358,Z2358⟩,⟨Z3200,(R Z7116 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z676,(R (R Z4290 u22 22) u86 86),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5359 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6488 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3331,Z7261,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R Z7320 u92 92),(R u65 Z25 65)⟩,⟨Z715,Z4444,Z715,Z715⟩,⟨(R u100 Z1853 100),(R (R Z5399 u22 22) u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2551 49),(R Z6555 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z184,Z3649,(R (R Z7677 u92 92) u122 122),Z184⟩,⟨(R (R Z889 u22 22) u26 26),Z4757,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2095,Z5843,Z2095,Z2095⟩,⟨(R u127 Z2834 127),(R Z6684 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3845,(R Z7803 u44 44),(R Z401 u104 104)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z4944 u22 22) u86 86),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2271,(R Z6083 u44 44),Z2271,Z2271⟩,⟨Z3068,(R (R Z6972 u92 92) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4120,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z5183,Z1481,Z1481⟩,⟨(R u102 Z2389 102),(R Z6276 u44 44),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),(R Z7147 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7395 u116 116),(R u1 Z43 1)⟩,⟨(R u15 Z737 15),Z4508,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1899 102),(R (R Z5416 u22 22) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2658,Z6588,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R Z7716 u104 104),(R u65 Z227 65)⟩,⟨Z970,(R (R Z4795 u22 22) u86 86),Z970,Z970⟩,⟨Z2130,Z5865,Z2130,Z2130⟩,⟨(R u24 Z2872 24),(R Z6726 u44 44),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R Z7833 u44 44),(R u65 Z446 65)⟩,⟨(R u90 Z1319 90),Z5008,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u100 Z2288 100),Z6135,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3124,(R (R Z7017 u44 44) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z604,Z4184,Z604,Z604⟩,⟨Z1530,(R (R Z5207 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2454,(R Z6348 u122 122),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z7169 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R (R Z7590 u98 98) u104 104),(R u1 Z101 1)⟩,⟨(R u15 Z761 15),Z4660,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5698,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u49 Z2719 49),Z6624,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3742,(R Z7746 u98 98),(R u102 Z277 102)⟩,⟨(R u24 Z987 24),Z4886,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2157 u44 44),(R Z5984 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2930 49),(R Z6823 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3980,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1367,Z5044,Z1367,Z1367⟩,⟨Z2339,(R Z6167 u122 122),Z2339,Z2339⟩,⟨Z3177,Z7057,Z3177,Z3177⟩⟩,⟨⟨Z643,(R (R Z4264 u22 22) u86 86),Z643,Z643⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R Z5341 u22 22) u86 86),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2514 49),(R Z6464 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3316,(R (R Z7233 u44 44) u92 92),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z158,Z3614,(R (R (R Z7647 u44 44) u92 92) u98 98),Z158⟩,⟨(R u79 Z793 79),Z4716,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),Z5821,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6655 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3793,(R (R Z7765 u98 98) u122 122),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1074 u86 86),Z4914,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u44 44),(R Z6028 u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R (R Z6875 u44 44) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z504 90),Z4056,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1412,(R (R Z5082 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2367,(R Z6215 u44 44),Z2367,Z2367⟩,⟨Z3211,(R Z7121 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z690,(R (R Z4298 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1736 u36 36),(R (R Z5365 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2534 113),(R Z6508 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z7272 u104 104),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36270 ok36270)
