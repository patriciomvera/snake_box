import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s35153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 990899676335603760) (lf 57349)) (node (lf 22542605918217) (lf 963862685005709340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 1135023662652325972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323012656) (lf 8707601867903835865096) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9597722763) (lf 878301994572759086) (lf 8707854098070271393852) (lf 9597722763)) (node (lf 26941189333009) (lf 7822203205952626606120) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 909804095509356556) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020102025498287898684) (lf 882782497342357516) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12013723795) (lf 981897979403911246) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 7896044228741662457902) (lf 3825655849) (lf 3825655849)) (node (lf 104575551798932480008470554) (lf 860288695038050342) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293443) (lf 882786895388868628) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 6715398548333900709904) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 8265069188806141919290) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1004417079266902084) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 7674674287159932289060) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 954852740864573456) (lf 7674692309255023198258) (lf 1335443)) (node (lf 12416524425) (lf 1135002771930857500) (lf 12416524425) (lf 12416524425)) (node (lf 7315529797) (lf 1135030259722092640) (lf 7315529797) (lf 7315529797)) (node (lf 16980582613) (lf 6789203534629336137736) (lf 16980582613) (lf 16980582613))) (node (node (lf 1171471) (lf 1135002774548742190) (lf 8707854105766852788298) (lf 1171471)) (node (lf 133603213631667) (lf 837761897184313384) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 860280997248581652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056891) (lf 8707691942095406694412) (lf 1056891) (lf 1056891))) (node (node (lf 14228299908) (lf 981902379597906006) (lf 14228299908) (lf 14228299908)) (node (lf 105565532897448) (lf 9150512897748741242926) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 107758515421232) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 7748461254658811691028) (lf 3473693) (lf 3473693))) (node (node (lf 270365) (lf 9150404794865009737744) (lf 270365) (lf 270365)) (node (lf 9445602264933595545760) (lf 927847083871420480) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 1004417079669555274) (lf 6778560549) (lf 6778560549)) (node (lf 3490127) (lf 8707800041680603316260) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 95668450738204) (lf 8117414170323392626744) (lf 13221568645)) (node (lf 11476967565) (lf 105560632983580) (lf 11476967565) (lf 11476967565)) (node (lf 100949364644900102929432590) (lf 860288693024784392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 8707709954294892953608) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1135014320695902262) (lf 1187857) (lf 1187857)) (node (lf 3825508373) (lf 9298086847040151207976) (lf 3825508373) (lf 3825508373)) (node (lf 14832804051) (lf 909832138022010900) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 7674755338759085572108) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450144256008) (lf 1117015863829921888) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 103916399648923) (lf 9150593962542034059310) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 936846585403932722) (lf 68725718556701) (lf 68725718556701)) (node (lf 3309863) (lf 8707754996888236507156) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 9298023783451228373008) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 990907379560972370) (lf 7315742763) (lf 7315742763)) (node (lf 3473761) (lf 7674755353052736733222) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 13087146012) (lf 8117513249515194957880) (lf 13355901063)) (node (lf 26941189349415) (lf 1008923970718318620) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223439) (lf 860268902083624972) (lf 6510223439) (lf 6510223439)) (node (lf 8255135803) (lf 8117234002149041668108) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520417976457) (lf 963875884313002048) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669463) (lf 1008898683024703528) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1004400584444756004) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034753) (lf 7748371182666264117268) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 1008885487810871312) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 7896161326730020814902) (lf 4094124061) (lf 4094124061)) (node (lf 1843423) (lf 1062954527768805432) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 882795691481890852) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 9298122862643030704144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712327) (lf 981897975981359182) (lf 1712327) (lf 1712327)) (node (lf 16913375466) (lf 6124985639985762959368) (lf 16913375466) (lf 16913375466)) (node (lf 3473785) (lf 846777889042399280) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047613968) (lf 990902974870536240) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 1116985074618007580) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 9298140915524447191126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023667) (lf 6936723444023752441864) (lf 2023667) (lf 2023667))) (node (node (lf 11476787339) (lf 927848737299611694) (lf 7674755369545411149892) (lf 11476787339)) (node (lf 62125695688721) (lf 9297942731852075089960) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 1004417075508805644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067180253) (lf 990868890009862156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161436819) (lf 113262784806990) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 9150422825756193669166) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439131) (lf 1004423674323501094) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 1062930883168043028) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 7895990169053459496976) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 8265105217603160948794) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1062957277017636932) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 7231970443788607258660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 981874338628845584) (lf 7674728338052042227762) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1116992771199516700) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315529741) (lf 105015709261880) (lf 7315529741) (lf 7315529741)) (node (lf 16913416404) (lf 6936804508817045258248) (lf 16913416404) (lf 16913416404))) (node (node (lf 5301723143) (lf 878307492667850806) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620322978) (lf 7822284270745919422504) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 860285395295158292) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 7674692288364302270476) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 117660831318102) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 8265096203806836424750) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 120959097602096) (lf 53332555816989) (lf 53332555816989)) (node (lf 3408159) (lf 7305757411287486660628) (lf 3408159) (lf 3408159))) (node (node (lf 270353) (lf 8043618164838932889616) (lf 270353) (lf 270353)) (node (lf 565315) (lf 8043735284817523802176) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 990902981514461258) (lf 1892551) (lf 1892551)) (node (lf 3277139) (lf 828753594659766310) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 105564055535644) (lf 7674728341350577111096) (lf 11074183301)) (node (lf 15906201741) (lf 963883575726948380) (lf 15906201741) (lf 15906201741)) (node (lf 131405666967751) (lf 882780300131205128) (lf 131405666967751) (lf 131405666967751)) (node (lf 2039929) (lf 7674755336560062316552) (lf 2039929) (lf 2039929))) (node (node (lf 44531361882121) (lf 927848738104918074) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 954855487496159272) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916693) (lf 945837291984273428) (lf 14295916693) (lf 14295916693)) (node (lf 2023663) (lf 8117504218126684389388) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 136350381572208) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 9298276001523035996206) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766869) (lf 1062954527366152242) (lf 139103053766869) (lf 139103053766869)) (node (lf 3309867) (lf 8117504222524730900500) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1116998268758130752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 1062970471157170268) (lf 15906726091) (lf 15906726091)) (node (lf 3309923) (lf 936842186350526506) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2751602697) (lf 783718705078321192) (lf 7453367414664683094076) (lf 2751602697)) (node (lf 91277957943850287122169870) (lf 1008926169741606940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412305) (lf 738667311078342668) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980598971) (lf 7231862344203410636812) (lf 16980598971) (lf 16980598971))) (node (node (lf 7674566190327676371080) (lf 1008911880586788928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 1134999473396514856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712789) (lf 1004406082002976804) (lf 712789) (lf 712789)) (node (lf 17249050873) (lf 6567788569145960087572) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280076) (lf 6420223621556246741008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1004410481660166204) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 945846087204601892) (lf 3473723) (lf 3473723))) (node (node (lf 100616656707719) (lf 1008885488885170192) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027366537) (lf 9150593980134220103758) (lf 14027366537) (lf 14027366537)) (node (lf 7449731119) (lf 6936642379230459625480) (lf 7449731119) (lf 7449731119)) (node (lf 3219847) (lf 936849882931986480) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 819744752043212816) (lf 1062963868517138480) (lf 1335429)) (node (lf 101716168335525) (lf 864786790262095900) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436432397) (lf 1117010363386036310) (lf 5436432397) (lf 5436432397)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 981880387217866798) (lf 8117504248913009967172) (lf 13624500363)) (node (lf 62126769446929) (lf 8264961092519480180776) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 1004423672578670604) (lf 133605361361107) (lf 133605361361107)) (node (lf 17249050813) (lf 8707664920497642422284) (lf 17249050813) (lf 17249050813))) (node (node (lf 5704491029) (lf 963886881576763476) (lf 5704491029) (lf 5704491029)) (node (lf 4362543145) (lf 7896071250339426730030) (lf 4362543145) (lf 4362543145)) (node (lf 138003407855819) (lf 882798991828877354) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 7305712375291212873748) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 9150368766067990708240) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 9150593969139103825978) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1004413780866187334) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 7453367401470543560740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 89619862257680) (lf 8707755013380910923826) (lf 2483134469)) (node (lf 15772016811) (lf 102262098051100) (lf 15772016811) (lf 15772016811)) (node (lf 7315628045) (lf 630578720997998600) (lf 7315628045) (lf 7315628045)) (node (lf 8121147447) (lf 7674674271766769500168) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 963870386754863158) (lf 11745239183) (lf 11745239183)) (node (lf 4094107699) (lf 864783494948585512) (lf 4094107699) (lf 4094107699)) (node (lf 51132995625029) (lf 1004403881905946644) (lf 51132995625029) (lf 51132995625029)) (node (lf 974943) (lf 7453367388276404027404) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 1008926174237950042) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 8265105211006091182126) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522847) (lf 8117414150532183326740) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 9297996761853464100880) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 9298113881832055013440) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1062960569982378058) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 936839987327270950) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 116561319460892) (lf 7674737348549831868472) (lf 1105927)) (node (lf 15906349197) (lf 1135020364117164060) (lf 15906349197) (lf 15906349197)) (node (lf 131405532717199) (lf 1004413776705437704) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130745) (lf 8707800026287440527368) (lf 16712130745) (lf 16712130745))) (node (node (lf 82208726765350394861289480) (lf 1008908582051905594) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93694038668630720082395158) (lf 8265105207707556298792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295802005) (lf 1004423673115541524) (lf 14295802005) (lf 14295802005)) (node (lf 1958079) (lf 6125057704176870785044) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 756683904920027152) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 7822284278442500816950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295962) (lf 882810542673657912) (lf 138553499295962) (lf 138553499295962)) (node (lf 3244337) (lf 747687701318516772) (lf 3244337) (lf 3244337))) (node (node (lf 11342749829) (lf 8265096187314162008080) (lf 11342749829) (lf 11342749829)) (node (lf 13893165191) (lf 8265096221399022469198) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 6567671468958578475016) (lf 16846250187) (lf 16846250187)) (node (lf 3482023) (lf 8707664936990316838954) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342520455) (lf 864783498371137576) (lf 8707746011679214305340) (lf 11342520455)) (node (lf 131403384971431) (lf 1117015860944044060) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 860285394758287372) (lf 7583965201) (lf 7583965201)) (node (lf 16846250171) (lf 7748371178268217606156) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155217544) (lf 1116998271643877440) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 7822239238048180518958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 1004411579561197604) (lf 8120967253) (lf 8120967253)) (node (lf 17249018049) (lf 8707610881700160389140) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 7600815242275805528080) (lf 270351) (lf 270351)) (node (lf 139101174472891) (lf 1116992771199991862) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890896033) (lf 990895278490615868) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375425) (lf 7305712384087305895972) (lf 3375425) (lf 3375425))) (node (node (lf 6715398561535624495238) (lf 1134986279256981520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 963886876006727764) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8707529810309797806088) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 882808885621522480) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 864780748316999696) (lf 7231952437086679138354) (lf 1597575)) (node (lf 11342766217) (lf 981880382318559260) (lf 11342766217) (lf 11342766217)) (node (lf 7315628107) (lf 9150593986731289870426) (lf 7315628107) (lf 7315628107)) (node (lf 16309182643) (lf 909801896485978120) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 95668451278894) (lf 8707773038774536716358) (lf 1946296333)) (node (lf 3959873587) (lf 7084387486198430908456) (lf 3959873587) (lf 3959873587)) (node (lf 120410953375891) (lf 860277698713649172) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980484285) (lf 7453313345080875483148) (lf 16980484285) (lf 16980484285))) (node (node (lf 116558232961156) (lf 116559172206676) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 9150449847353957941294) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191345281055680184474) (lf 105015708942384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 7231952420594004721684) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 7896026197850478526480) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 7822347334334842257472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 990900782491205702) (lf 1990819) (lf 1990819)) (node (lf 3457357) (lf 8707745998485074772004) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 1134996725959720976) (lf 8707854092572713254962) (lf 4630814725)) (node (lf 102816082649227) (lf 954868679756480540) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 1004392885984198664) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 7231970428395444469768) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 100066497790006) (lf 11745222791) (lf 11745222791)) (node (lf 4094058517) (lf 8043708250025619996712) (lf 4094058517) (lf 4094058517)) (node (lf 6241820693) (lf 882786897200971796) (lf 6241820693) (lf 6241820693)) (node (lf 2105591) (lf 8707745985290935238668) (lf 2105591) (lf 2105591))) (node (node (lf 3825377289) (lf 1117012567442522202) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558541550665770) (lf 8265123225404600696878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 882803389875388466) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 7674728321559367811092) (lf 3326245) (lf 3326245))) (node (node (lf 15101075617) (lf 8043645186436697161744) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 16711999657) (lf 990906273606893648) (lf 16711999657) (lf 16711999657)) (node (lf 3318163) (lf 8707691956389057855526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 123151745048604) (lf 8707773031077955321912) (lf 11208302727)) (node (lf 129754989936780) (lf 116555749425180) (lf 129754989936780) (lf 129754989936780)) (node (lf 8781650092566125297806) (lf 990866691188293640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17249018041) (lf 7231790286609372577804) (lf 17249018041) (lf 17249018041))) (node (node (lf 82209907429036952849072136) (lf 1135014320964337722) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 8265123222106065813544) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1004393987374891044) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067553) (lf 7231862348601457147924) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569883) (lf 864770297587531792) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 9150449851752004452406) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1004413779926663224) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 765702099828031524) (lf 3359031) (lf 3359031))) (node (node (lf 30239321546759) (lf 8043744265628499492880) (lf 30239321546759) (lf 30239321546759)) (node (lf 118211393151111) (lf 963883577471844430) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 7453115184498247565320) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 846774590507466800) (lf 3375481) (lf 3375481)))) (node (node (node (lf 756683911430455428) (lf 92369916395560) (lf 8117477222917199183932) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 1135043453861691420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085573265) (lf 882810539720867852) (lf 123709085573265) (lf 123709085573265)) (node (lf 14020102025499227553884) (lf 7674593209172499939340) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10134659219) (lf 954876381639639118) (lf 10134659219) (lf 10134659219)) (node (lf 466999) (lf 9150404811357684154414) (lf 466999) (lf 466999)) (node (lf 1794139) (lf 990896932388569124) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 8264898028930557345808) (lf 778267) (lf 778267)) (node (lf 532543) (lf 8265006138411358617658) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 909834889686761540) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 6936804524210208047140) (lf 3506497) (lf 3506497))) (node (node (lf 8486322024707295297670) (lf 837761893560287260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 1008922872280514644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242064) (lf 6936714436824497684488) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359103) (lf 1062952873400696880) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 1062957271447273520) (lf 90117)) (node (lf 31339370061863) (lf 981877083783626780) (lf 31339370061863) (lf 31339370061863)) (node (lf 981897982089117834) (lf 8265123247394833252438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132188794928) (lf 747672308155727880) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10403029131) (lf 837765199141748782) (lf 7453376426261984362564) (lf 10403029131)) (node (lf 62125695688745) (lf 8264925063722461151272) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 909832137485139980) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599021) (lf 909804095509233676) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161207443) (lf 1008919577168183374) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 8043618181331607306286) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961242) (lf 828753597277077542) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 909808493555744788) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 6862972500923845558288) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 8265096210403906191418) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 945863680263340100) (lf 942181) (lf 942181)) (node (lf 3260741) (lf 7748461263454904713252) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 954870333050617872) (lf 8707709977384637136946) (lf 1597587)) (node (lf 828755251310133384) (lf 954863182198259740) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436383245) (lf 9298276029010826690656) (lf 5436383245) (lf 5436383245)) (node (lf 138555110080724) (lf 7231925392399170682888) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 3154255887) (lf 1135014320159031342) (lf 8707854109065387671632) (lf 3154255887)) (node (lf 133602945163411) (lf 9150422822457658785832) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 1004396185324437524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1056887) (lf 7231970430594467725324) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 1008923975214694486) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 9298086850338686091310) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555817045) (lf 111063492804656) (lf 53332555817045) (lf 53332555817045)) (node (lf 3490077) (lf 8117396136133673811988) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 9297978747454954586128) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151776) (lf 9150512907644345892928) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 945866985240674378) (lf 6912794663) (lf 6912794663)) (node (lf 3539279) (lf 8117513238520078680100) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 100066497314844) (lf 8707709980683172020280) (lf 10000375941)) (node (lf 15906201765) (lf 1116998268757737500) (lf 15906201765) (lf 15906201765)) (node (lf 114912858300615) (lf 1004403881100640264) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854093) (lf 864793393975787578) (lf 26939175854093) (lf 26939175854093)) (node (lf 4093943829) (lf 7896161319033439420456) (lf 4093943829) (lf 4093943829)) (node (lf 121510330785941) (lf 909808494965243924) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056431) (lf 7748542315054057996300) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9298167915131978907694) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 1004418177570586674) (lf 8389369885) (lf 8389369885)) (node (lf 3162411) (lf 7674755343157132083220) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 7822347307946563190800) (lf 417827) (lf 417827)) (node (lf 12027736550504854511682) (lf 1008911877164236864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 8707773021182350671910) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 136352529055772) (lf 8707809059874974351416) (lf 13356032135)) (node (lf 26941189349391) (lf 117655261069340) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965263) (lf 666609717040283660) (lf 7583965263) (lf 7583965263)) (node (lf 16980599027) (lf 8707529812508821061644) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697043081) (lf 963877535526600768) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617327796375) (lf 9150593959243499175976) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 860288694903832612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969249) (lf 8117306064141126238228) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 79172353622032) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 8265096208204882935862) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 1062972119954849848) (lf 1827035) (lf 1827035)) (node (lf 3359035) (lf 891802890870849572) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 8265123208911926280208) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382921) (lf 9150566958536455831630) (lf 14027382921) (lf 14027382921)) (node (lf 1957999) (lf 666607514862911496) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 882806686598234160) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 756694357259911184) (lf 1062960569982206000) (lf 1106053)) (node (lf 26940786647049) (lf 1134999473395925020) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436432453) (lf 1008923971792142422) (lf 5436432453) (lf 5436432453)) (node (lf 2056435) (lf 7231871349203642138632) (lf 2056435) (lf 2056435))) (node (node (lf 13624270987) (lf 954870335063883822) (lf 7748542345840383574084) (lf 13624270987)) (node (lf 35737416572945) (lf 6863008542915004121128) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953392339) (lf 945832893937762316) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067049149) (lf 1062926485121531916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7748434236364146507923) (lf 1117005970372755534) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 9297996778346138517550) (lf 466985) (lf 466985)) (node (lf 138003542139083) (lf 860285396771553322) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326217) (lf 6789203541226405904404) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 8043564121643404345360) (lf 1269911) (lf 1269911)) (node (lf 35738222010417) (lf 9150548933142830039098) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 1062957271447494724) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 7453331372673524531236) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 7748515314347014651954) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 864793387331960860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7315628101) (lf 107764958093380) (lf 7315628101) (lf 7315628101)) (node (lf 16913465556) (lf 7231952413996934955016) (lf 16913465556) (lf 16913465556))) (node (node (lf 5301985295) (lf 927841589735833654) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 7896071247040891846696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 1004400583371014164) (lf 6241820755) (lf 6241820755)) (node (lf 1007727) (lf 7748479264659274694668) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 1117010366271782998) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261800) (lf 954858786031042606) (lf 136352328261800) (lf 136352328261800)) (node (lf 6241869909) (lf 122610311200816) (lf 6241869909) (lf 6241869909)) (node (lf 3440927) (lf 7453331363877431509012) (lf 3440927) (lf 3440927))) (node (node (lf 532513) (lf 8264979093723850162192) (lf 532513) (lf 532513)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 990902975072010314) (lf 1892519) (lf 1892519)) (node (lf 3342675) (lf 846767993437683750) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 107215269134364) (lf 7748515317645549535288) (lf 13221666949)) (node (lf 12684927117) (lf 981897974504865820) (lf 12684927117) (lf 12684927117)) (node (lf 131405666967695) (lf 891787499385962504) (lf 131405666967695) (lf 131405666967695)) (node (lf 1693423836756623416) (lf 8707773004689676255240) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 44533509398541) (lf 954870335869190202) (lf 44533509398541) (lf 44533509398541)) (node (lf 30239992635415) (lf 9150539916047970631720) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 1004418175557320724) (lf 14832804037) (lf 14832804037)) (node (lf 2023647) (lf 8707800028486463782924) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 136352529055856) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 7822257256844736544822) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218709) (lf 860290895269298232) (lf 139103322218709) (lf 139103322218709)) (node (lf 3359023) (lf 8707800032884510294036) (lf 3359023) (lf 3359023))) (node (node (lf 1466531) (lf 927820695592353808) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 1135012667536048192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 1062970465587028060) (lf 15906726059) (lf 15906726059)) (node (lf 3375473) (lf 6936777505910978658346) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061023700435124228) (lf 819747502097350696) (lf 7674728343549600366652) (lf 9740061023700435124228)) (node (lf 91277957943850287122137102) (lf 1117012562409111580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434513) (lf 1004392886252634124) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315739) (lf 7305649320498383061004) (lf 16846315739) (lf 16846315739))) (node (node (lf 936828446616682632) (lf 1008913531800387648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 9298275998224501112872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967255) (lf 882810541331480612) (lf 8120967255) (lf 8120967255)) (node (lf 17249050849) (lf 6789149498030877360148) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663780156267462668) (lf 6715371526736136437776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 981884781841825846) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 1004411581171810364) (lf 6510321745) (lf 6510321745)) (node (lf 3506491) (lf 990882084149395492) (lf 3506491) (lf 3506491))) (node (node (lf 127005875314855) (lf 9150593946049359642640) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613961) (lf 9298167932724164952142) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 7231790284410349322248) (lf 16040943823) (lf 16040943823)) (node (lf 3375485) (lf 945857082320945200) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 878301992559493136) (lf 990907372917112880) (lf 1597573)) (node (lf 92919941079177) (lf 927837185984806940) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241738821) (lf 1135024762163953750) (lf 6241738821) (lf 6241738821)) (node (lf 16577880243) (lf 828737101985349640) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 981891932828155950) (lf 8707800059272789360708) (lf 7453250302387237781643)) (node (lf 11215908654132681310224) (lf 819747498674798632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410819158163) (lf 1062954524816015372) (lf 120410819158163) (lf 120410819158163)) (node (lf 141304224653533) (lf 6936804511016068513804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 696341) (lf 981901280086278228) (lf 696341) (lf 696341)) (node (lf 66524816023593) (lf 8043645202929371578414) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 945849386612178986) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490065) (lf 7674647256766074994708) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 9297942718657935556624) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 9298167921729048674362) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 936857586962661446) (lf 1925315) (lf 1925315)) (node (lf 3244363) (lf 7674728330355460833316) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 107212048302096) (lf 8117504239017405317170) (lf 4630618117)) (node (lf 12550758539) (lf 1116994970222805020) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285802479684) (lf 666607518017028104) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7986667575) (lf 7748461248061741924360) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 963877534855512118) (lf 13892722831) (lf 13892722831)) (node (lf 3825623077) (lf 9150449844055423057960) (lf 3825623077) (lf 3825623077)) (node (lf 51132995624981) (lf 860290892853379092) (lf 51132995624981) (lf 51132995624981)) (node (lf 909407) (lf 7674728317161321299980) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 1008926176385433690) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 963865985285799982) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321749) (lf 860290894866645042) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 8707709960891962720276) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 7600923328666862616592) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 8043744292016778559552) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1062972121162809418) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 6936777503711955402790) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 117660831105052) (lf 8707755016679445807160) (lf 2617319431)) (node (lf 103365502861452) (lf 963886874261880860) (lf 103365502861452) (lf 103365502861452)) (node (lf 131405532684431) (lf 936823495659749384) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105593) (lf 666609713886167052) (lf 2105593) (lf 2105593))) (node (node (lf 82209907356971112272592904) (lf 1008913531397734458) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 963862686750916648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 1062954525352886292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445859000902036996286) (lf 738671705970737172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 783705503086903312) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 8043645207327418089526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944788) (lf 1004410481391730744) (lf 138553297944788) (lf 138553297944788)) (node (lf 3375413) (lf 6789149506826970382372) (lf 3375413) (lf 3375413))) (node (node (lf 92370051022980) (lf 954842293356625936) (lf 92370051022980) (lf 92370051022980)) (node (lf 15503909063) (lf 954876378217087054) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 6789032397843495747592) (lf 16846250155) (lf 16846250155)) (node (lf 3506545) (lf 8117414162626811232298) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 963862690173468712) (lf 7453376421863937851452) (lf 92918464454789)) (node (lf 131403384971407) (lf 1135030259721961500) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 860288693293219852) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846119099) (lf 8117306059743079727116) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 1116999922857476160) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8043600166933097791534) (lf 1515577) (lf 1515577)) (node (lf 794709) (lf 1004413778584485924) (lf 794709) (lf 794709)) (node (lf 17248821441) (lf 6789167512429386874900) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 7822176171160722800656) (lf 778273) (lf 778273)) (node (lf 16980091067) (lf 1135007169977909302) (lf 16980091067) (lf 16980091067)) (node (lf 141302345474209) (lf 1062954528037240892) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408193) (lf 7674647265562168016932) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707362447522) (lf 9298275985030361579536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6107553867) (lf 9150548947436481200212) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 6125057697579801018376) (lf 16040714415) (lf 16040714415)) (node (lf 3473789) (lf 909830483788398640) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 878307490117713936) (lf 7453313365971596410930) (lf 1204363)) (node (lf 101716168319113) (lf 1008901980485435420) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241738765) (lf 9298167939321234718810) (lf 6241738765) (lf 6241738765)) (node (lf 16980582643) (lf 936823494652854280) (lf 16980582643) (lf 16980582643))) (node (node (lf 9731940491) (lf 107214061568046) (lf 8117504252211544850506) (lf 9731940491)) (node (lf 3691405331) (lf 7822257249148155150376) (lf 3691405331) (lf 3691405331)) (node (lf 133605092909203) (lf 1004392886789505044) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980353213) (lf 7674674273965792755724) (lf 16980353213) (lf 16980353213))) (node (node (lf 14228299922) (lf 116561319690324) (lf 14228299922) (lf 14228299922)) (node (lf 136902151184567) (lf 9298023799943902789678) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 105015977410608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 7305739396888977145876) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 8043600150440423374864) (lf 1826959) (lf 1826959)) (node (lf 141300197695649) (lf 7896134310629814681664) (lf 141300197695649) (lf 141300197695649)) (node (lf 1089999768120737954) (lf 1004423676470984774) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3359055) (lf 7674755351953225105444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 1135014318145765392) (lf 7231970454783723536440) (lf 9463472261)) (node (lf 129205167055019) (lf 963875879145439260) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 105012487651336) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130743) (lf 7305757404690416893960) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 107214598438966) (lf 13892706439) (lf 13892706439)) (node (lf 3422855189) (lf 8265069178910537269288) (lf 3422855189) (lf 3422855189)) (node (lf 5704818709) (lf 1004410478975811604) (lf 5704818709) (lf 5704818709)) (node (lf 2105583) (lf 7453376395475658784780) (lf 2105583) (lf 2105583))) (node (node (lf 172041) (lf 1135026965952036954) (lf 172041) (lf 172041)) (node (lf 94905178124558541550665754) (lf 981880383795314734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1004410480989077554) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162407) (lf 7748515297854340235284) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531856) (lf 8265006115321614434320) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953940565910645915652) (lf 9298122889031309770816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892521) (lf 1004423677142073424) (lf 1892521) (lf 1892521)) (node (lf 3375457) (lf 8707709970787567370278) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 123156241842204) (lf 7748569360841078079544) (lf 11208351879)) (node (lf 1062952877562298508) (lf 1117009263874179100) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8781650092566125265038) (lf 1004423672310235144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 7305577262904345001996) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849055752) (lf 927847087293972544) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669491) (lf 981877085260431400) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 860280998322323492) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067521) (lf 7305649324896429572116) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 927820693310242832) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 9298023804341949300790) (lf 4362575931) (lf 4362575931)) (node (lf 778331) (lf 936853738202202168) (lf 778331) (lf 778331)) (node (lf 3408183) (lf 801730896981262372) (lf 3408183) (lf 3408183))) (node (node (lf 56628540153895) (lf 8265105194513416765456) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 9150548944137946316878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 7674476113383164837896) (lf 7584194661) (lf 7584194661)) (node (lf 3408249) (lf 882803388063301680) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2885787659) (lf 1134999476013858856) (lf 8707773033276978577468) (lf 2885787659)) (node (lf 1071961176664227982) (lf 6715398561528040243240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 882782499154460684) (lf 15101206673) (lf 15101206673)) (node (lf 14020102025499227553852) (lf 8707610877302113878028) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10403094675) (lf 954876383787122766) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 9297978763947629002798) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 1004423674189283364) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 801722100888240148) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 756683909751963664) (lf 188431) (lf 188431)) (node (lf 516155) (lf 864793390553235514) (lf 516155) (lf 516155)) (node (lf 9445746397716005126304) (lf 909834883244310596) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 7231952429390097743908) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 864783491727163420) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 9150593983432754987092) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242032) (lf 7231862342004387381256) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3383707) (lf 909834881834975280) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 95668450910254) (lf 936857579513495600) (lf 155653)) (node (lf 26940786663433) (lf 1008898681950502940) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 981902374027870294) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 6567788562548890320904) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 864786796906020910) (lf 7674737355146901635140) (lf 11476770955)) (node (lf 35737416622097) (lf 783718701655769128) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 909804096918732812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599005) (lf 936825693676109836) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 4362543145) (lf 8264979110216524578862) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357895706) (lf 1004406082137194534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 936830091722620948) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 7084333429808762830864) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 954865383100809274) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 990899676537126980) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 8117396144929766834212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 963859940119330832) (lf 7305793456577180106802) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008906378532012060) (lf 1400875) (lf 1400875)) (node (lf 7315628113) (lf 1135043453861691504) (lf 7315628113) (lf 7315628113)) (node (lf 16913465586) (lf 7674647250169005228040) (lf 16913465586) (lf 16913465586))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 9297996775047603634216) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 105013292957716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056879) (lf 7305757406889440149516) (lf 1056879) (lf 1056879))) (node (node (lf 450583) (lf 1008923977362178134) (lf 450583) (lf 450583)) (node (lf 136352328261814) (lf 7896161322331974303790) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 114362027737136) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 8707691946493453205524) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 7084387473004291375120) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 9298086860234290741312) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1958119) (lf 945866978798223434) (lf 1958119) (lf 1958119)) (node (lf 3162451) (lf 8707854084876131860516) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074117765) (lf 107214597963804) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 12684976269) (lf 1135012667535654940) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967755) (lf 1004406080123928584) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854089) (lf 878307492936286266) (lf 26939175854089) (lf 26939175854089)) (node (lf 1387141674337452052) (lf 8043735271623384268840) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 14295916741) (lf 1004413777510744084) (lf 14295916741) (lf 14295916741)) (node (lf 2056415) (lf 8117477196528920117260) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 1135030262339436640) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 1116988373153480750) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890978005) (lf 990896933328093234) (lf 123709890978005) (lf 123709890978005)) (node (lf 3195179) (lf 8117477200926966628372) (lf 3195179) (lf 3195179))) (node (node (lf 1351843) (lf 7896134284241535614992) (lf 1351843) (lf 1351843)) (node (lf 12027664488512300269574) (lf 9150593972437638709312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 1004423677276291154) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 8707800042780114944038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 138549404860444) (lf 8707854095871248138296) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1117010363385823260) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 1004384090159480844) (lf 5436465169) (lf 5436465169)) (node (lf 16980599019) (lf 738667307924226060) (lf 16980599019) (lf 16980599019))) (node (node (lf 114909770817677) (lf 981890282822516800) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 9298167911833444024360) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1004403882979688484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657969217) (lf 8707601874500905631764) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 1116971880478375952) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 954863184077553718) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 882810542942093372) (lf 1827031) (lf 1827031)) (node (lf 3391803) (lf 909817289648767012) (lf 3391803) (lf 3391803))) (node (node (lf 96218610196615) (lf 981863891120898064) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630345) (lf 9298140911126400680014) (lf 1630345) (lf 1630345)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023)) (node (lf 3539321) (lf 891813885987192880) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 783715955024183312) (lf 945870276460675120) (lf 1138821)) (node (lf 31338833158153) (lf 819750793317302300) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241787979) (lf 9150593984532266614870) (lf 6241787979) (lf 6241787979)) (node (lf 1990867) (lf 7453232278088559411208) (lf 1990867) (lf 1990867))) (node (node (lf 11476885643) (lf 963865988708352046) (lf 8117477227315245695044) (lf 11476885643)) (node (lf 62126769446953) (lf 7084369471799921393704) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092925651) (lf 990896930777956364) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249050861) (lf 6789203536828359393292) (lf 17249050861) (lf 17249050861))) (node (node (lf 1220629) (lf 1135020366734786638) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 7600923345159537033262) (lf 8120639529) (lf 8120639529)) (node (lf 121510733373595) (lf 860288695306485802) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375377) (lf 6936777493816350752788) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 8264925050528321617936) (lf 1269903) (lf 1269903)) (node (lf 96716463925156082222497824) (lf 981886980865081402) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 1062972120760156228) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 7674692301558441803812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 1008895936393117712) (lf 8117450195821876772914) (lf 2483101701)) (node (lf 12550791339) (lf 954865381221548060) (lf 12550791339) (lf 12550791339)) (node (lf 6241689613) (lf 129755190755423) (lf 6241689613) (lf 6241689613)) (node (lf 2023543) (lf 7305739390291907379208) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 927848737836482614) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 8043645199630836695080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 860288693830090772) (lf 5704933445) (lf 5704933445)) (node (lf 1007711) (lf 8707709956493916209164) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 1117010368419266646) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9150539919346505515054) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 129755190755376) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 7674692292762348781588) (lf 3473695) (lf 3473695))) (node (node (lf 794657) (lf 837748703044780048) (lf 794657) (lf 794657)) (node (lf 614467) (lf 954868681635692608) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 882796790993518630) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 113260637044764) (lf 8117450199120411656248) (lf 13221798021)) (node (lf 15906349221) (lf 1008919572671741980) (lf 15906349221) (lf 15906349221)) (node (lf 131405532717255) (lf 909832137216704520) (lf 131405532717255) (lf 131405532717255)) (node (lf 2040055) (lf 7748569334452799012872) (lf 2040055) (lf 2040055))) (node (node (lf 26940249612297) (lf 963877535123947578) (lf 26940249612297) (lf 26940249612297)) (node (lf 65424633258023) (lf 9298113868637915480104) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 990896931314827284) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023615) (lf 8707809035685718540300) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 138549404860528) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 9150422830154240180278) (lf 138001260109979) (lf 138001260109979)) (node (lf 123160135155924) (lf 846777891391242296) (lf 123160135155924) (lf 123160135155924)) (node (lf 3457327) (lf 8117513229723985657876) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 9298086833846011674640) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 9298276011418640646208) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 1062972122370768988) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 7231925411090868355114) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92918464454791) (lf 837761900606865448) (lf 7748515319844572790844) (lf 92918464454791)) (node (lf 91277957943849737030778894) (lf 1135026961187029020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7584096337) (lf 747674510333100044) (lf 7584096337) (lf 7584096337)) (node (lf 16846315707) (lf 7453223273088327909388) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233932) (lf 105564055928896) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925142) (lf 6863008546213539004462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794711) (lf 882795693293994020) (lf 794711) (lf 794711)) (node (lf 17249050817) (lf 6936723450620822208532) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736230924) (lf 6862945479326081286160) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 1008906379606097974) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095471648) (lf 1004418178241675324) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522875) (lf 1062939679261065252) (lf 3522875) (lf 3522875))) (node (node (lf 100617059360903) (lf 9298167898639304491024) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712265) (lf 1117005965339525198) (lf 1712265) (lf 1712265)) (node (lf 16040943791) (lf 7674512142180183867400) (lf 16040943791) (lf 16040943791)) (node (lf 3391869) (lf 990893079265738800) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 837759150552727568) (lf 1062970465587003440) (lf 1138823)) (node (lf 11342766245) (lf 954858784151683100) (lf 11342766245) (lf 11342766245)) (node (lf 7315480645) (lf 9298276023513268551766) (lf 7315480645) (lf 7315480645)) (node (lf 16846315731) (lf 846751500763267080) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 1008901984982138926) (lf 8707809066472044118084) (lf 1155085)) (node (lf 11216124826914795094032) (lf 9150404808059149271080) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133604958691475) (lf 1062926485121916940) (lf 133604958691475) (lf 133604958691475)) (node (lf 141304224522429) (lf 7231952416195958210572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5704491029) (lf 1008922875703066708) (lf 5704491029) (lf 5704491029)) (node (lf 8120705081) (lf 8265006131814288850990) (lf 8120705081) (lf 8120705081)) (node (lf 138003407790235) (lf 105015306240048) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522833) (lf 7748434233061047418900) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 7084369458605781860368) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 1116994970223247418) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 936857580520210502) (lf 1925283) (lf 1925283)) (node (lf 3375437) (lf 7748515306650433257508) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 1116982327450206224) (lf 8707800049377184710706) (lf 2483200005)) (node (lf 15772115115) (lf 1135009369000722460) (lf 15772115115) (lf 15772115115)) (node (lf 12249124504285802479628) (lf 1004384089891045384) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712130803) (lf 8117396129536604045320) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 1008906383028650038) (lf 11745222795) (lf 11745222795)) (node (lf 3825623061) (lf 9298023796645367906344) (lf 3825623061) (lf 3825623061)) (node (lf 46734814781461) (lf 1004406080929234964) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138689183988937637950) (lf 7748515293456293724172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 119857707090010) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67623924883483) (lf 9150548926545760272430) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 1004406082942500914) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195173) (lf 7305793440084505690132) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 7822284257551779889168) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 945870283775557712) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 7231925408891845099558) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 119857706909724) (lf 7674755362948341383224) (lf 4764803079)) (node (lf 129754989936804) (lf 981901273039798300) (lf 129754989936804) (lf 129754989936804)) (node (lf 8781650092566125297862) (lf 945830694914506760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018041) (lf 6789068428839538032652) (lf 17249018041) (lf 17249018041))) (node (node (lf 82209907429028706310520840) (lf 102265521045562) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93696104730989123407757334) (lf 9150548923247225389096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 6789140490831622602772) (lf 8658067577) (lf 8658067577))) (node (node (lf 981886983751221386) (lf 819734300642738192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 8265006136212335362102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295956) (lf 891817741928415288) (lf 138553499295956) (lf 138553499295956)) (node (lf 3391797) (lf 7674593222366639472676) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9150539902853831098384) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 8043744299713359953998) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 6936606350433440595976) (lf 15772246187) (lf 15772246187)) (node (lf 3539313) (lf 7674728333653995716650) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11342520453) (lf 963877533915988008) (lf 7674755365147364638780) (lf 11342520453)) (node (lf 855780147877691534) (lf 136347495825436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206735) (lf 860290892316508172) (lf 15101206735) (lf 15101206735)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 1135012670153392192) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 8264961095818015064110) (lf 4362543159) (lf 4362543159)) (node (lf 991317) (lf 936838888822538276) (lf 991317) (lf 991317)) (node (lf 1157563659344150720) (lf 6936741465019331723284) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 221207) (lf 7895963147455695224848) (lf 221207) (lf 221207)) (node (lf 16980123837) (lf 9298276005921082507318) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 891820491177246788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 7748434241857140441124) (lf 3440961) (lf 3440961))) (node (node (lf 8486285992611741450374) (lf 783718697226534940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181393995) (lf 8265123246295321624660) (lf 7181393995) (lf 7181393995)) (node (lf 1076488969238724782) (lf 738665108900970504) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3506557) (lf 936852081955274800) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 927831143100301328) (lf 7674674294856513683506) (lf 1335435)) (node (lf 12416524453) (lf 95665028186140) (lf 12416524453) (lf 12416524453)) (node (lf 7315480589) (lf 9298276025712291807322) (lf 7315480589) (lf 7315480589)) (node (lf 16712098005) (lf 990866690986606600) (lf 16712098005) (lf 16712098005))) (node (node (lf 9731940485) (lf 1116988376039227438) (lf 8707800062571324244042) (lf 9731940485)) (node (lf 7717969971) (lf 8043618178033072422952) (lf 7717969971) (lf 7717969971)) (node (lf 133605361344659) (lf 860278798225293332) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104127525053) (lf 7748461250260765179916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 116558232961156) (lf 1117009268907638868) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297257) (lf 7822347324439237607470) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 122608163455024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 7453313349478921994260) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 8264961079325340647440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 8043708263219759530048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 1062958370959122502) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 8117477209723059650596) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 92369915805724) (lf 7453331383668640809016) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 981890277923356700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465414) (lf 860285394489851912) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880279) (lf 7674692286165279014920) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1116999922186387510) (lf 13892968591) (lf 13892968591)) (node (lf 4094107685) (lf 927833889731887144) (lf 4094107685) (lf 4094107685)) (node (lf 51132995510293) (lf 891794096455729172) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105567) (lf 7674737324360576057356) (lf 2105567) (lf 2105567))) (node (node (lf 466965) (lf 123156241973344) (lf 466965) (lf 466965)) (node (lf 94905178124558541550600218) (lf 9150566940944269787182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 1004411580500721714) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 8117450179329202356244) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 864770300809052176) (lf 303139) (lf 303139)) (node (lf 14295801989) (lf 981890279399964736) (lf 14295801989) (lf 14295801989)) (node (lf 2039977) (lf 1062963868517261392) (lf 2039977) (lf 2039977)) (node (lf 3408225) (lf 7674728331454972461094) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 123158389325852) (lf 8117504242315940200504) (lf 13355835527)) (node (lf 129754989887628) (lf 1135023662652096540) (lf 129754989887628) (lf 129754989887628)) (node (lf 8781650092016033906830) (lf 1062954524547579912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 7453151215494289850380) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 927848738507571264) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 9150566937645734903848) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 105014366699556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034801) (lf 7453223277486374420500) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 954842291477118992) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 8265069186607118663734) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 936849883938816056) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 828752495148138532) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 963849492611383312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382981) (lf 9298122896727891165262) (lf 14027382981) (lf 14027382981)) (node (lf 8389533805) (lf 8707493781512778776584) (lf 8389533805) (lf 8389533805)) (node (lf 3424633) (lf 936846584397054000) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5033271307) (lf 1135014319756378152) (lf 8117504244514963456060) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 6862972514117985091624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329751184) (lf 1004410478438940684) (lf 123159329751184) (lf 123159329751184)) (node (lf 14020102025499227422780) (lf 828739301008605196) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013707411) (lf 963883580894396494) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 7084387489496965791790) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 1062972118612672548) (lf 67626206978123) (lf 67626206978123)) (node (lf 3260675) (lf 828743699055116308) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 9150341744470226436112) (lf 778263) (lf 778263)) (node (lf 516151) (lf 9150449853951027707962) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 1004413780731969604) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 7305739405685070168100) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 927833887449874460) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461643) (lf 9298167936022699835476) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577312605488510795824) (lf 7674584199774221926408) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3408255) (lf 936856480001851440) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155655) (lf 89619861569552) (lf 936859778536783920) (lf 155655)) (node (lf 31338833174537) (lf 92366493253660) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 9150566962934502342742) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 6789149491433807593480) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 878307492130979886) (lf 8707755023276515573828) (lf 13624254603)) (node (lf 62126769446959) (lf 9150368779262130241576) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 936825694683004940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598973) (lf 945832893065068556) (lf 16980598973) (lf 16980598973))) (node (node (lf 14161240211) (lf 113260637323342) (lf 14161240211) (lf 14161240211)) (node (lf 532537) (lf 837765195719196718) (lf 532537) (lf 532537)) (node (lf 121510733439179) (lf 882796792805621798) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 990873288056373268) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 7822203192758487072784) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 9298113878533520130106) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1004423676336767044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 8707691955289546227748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 963877532305375248) (lf 7453367409167124955186) (lf 1089541)) (node (lf 10994736881380318601250) (lf 100063074762780) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241787917) (lf 105013293342740) (lf 6241787917) (lf 6241787917)) (node (lf 16644980948) (lf 8707664918298619166728) (lf 16644980948) (lf 16644980948))) (node (node (lf 5301723147) (lf 864791194952532022) (lf 5301723147) (lf 5301723147)) (node (lf 837769598262853778) (lf 7600923341861002149928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 122605479002132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056863) (lf 7453331359479384997900) (lf 1056863) (lf 1056863))) (node (node (lf 712727) (lf 117658683834454) (lf 712727) (lf 712727)) (node (lf 136351858475176) (lf 8043735274921919152174) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 122609505796144) (lf 68725987057755) (lf 68725987057755)) (node (lf 3359007) (lf 7231970434992514236436) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 7822257235954015617040) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 7896161332227578953792) (lf 1597507) (lf 1597507)) (node (lf 2023655) (lf 1004418179181199434) (lf 2023655) (lf 2023655)) (node (lf 3195219) (lf 765703199339659302) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221601413) (lf 102265520603164) (lf 7453367412465659838520) (lf 13221601413)) (node (lf 15906349227) (lf 954876376337989660) (lf 15906349227) (lf 15906349227)) (node (lf 114912858300559) (lf 882810539452432392) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150697582724241866934) (lf 8707745983091911983112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175837705) (lf 927843788759089210) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 8265096200508301541416) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 936830092729516052) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056383) (lf 8707773006888699510796) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 1135030264486920288) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 1135002771931398190) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 990889780932476978) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244331) (lf 8707773011286746021908) (lf 3244331) (lf 3244331))) (node (node (lf 1368227) (lf 8043708236831480463376) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 1062964968028889170) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 846770192460939306) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 138551552344092) (lf 7305793462074738245692) (lf 1122313)) (node (lf 25841409253391) (lf 1135024762163740700) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 860277698176778252) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599003) (lf 6789140486433576091660) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 981891934036115520) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418967) (lf 1116985074618597416) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510272597) (lf 860290893927120932) (lf 6510272597) (lf 6510272597)) (node (lf 8657838145) (lf 747678905225494548) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 1134986279256293392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 9150539923744552026166) (lf 4362575901) (lf 4362575901)) (node (lf 1827023) (lf 882808887433527356) (lf 1827023) (lf 1827023)) (node (lf 3440955) (lf 936838887815643172) (lf 3440955) (lf 3440955))) (node (node (lf 127005338443943) (lf 9298140877041540218896) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712325) (lf 1008919573745631310) (lf 1712325) (lf 1712325)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991)) (node (lf 3187075) (lf 909828284765110320) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 878297594512916496) (lf 990906273405468720) (lf 1204357)) (node (lf 31339370061833) (lf 837765192095219740) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315529803) (lf 9298167937122211463254) (lf 7315529803) (lf 7315529803)) (node (lf 1990835) (lf 7674593206973476683784) (lf 1990835) (lf 1990835))) (node (node (lf 13624369291) (lf 963877534318641198) (lf 8707773037675025088580) (lf 13624369291)) (node (lf 62125695639569) (lf 7822239234749645635624) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211795902611) (lf 990868890211549196) (lf 118211795902611) (lf 118211795902611)) (node (lf 17249050845) (lf 7231925394598193938444) (lf 17249050845) (lf 17249050845))) (node (node (lf 237589) (lf 1135020368882270286) (lf 237589) (lf 237589)) (node (lf 991289) (lf 7822284274044454305838) (lf 991289) (lf 991289)) (node (lf 138003542139035) (lf 882810541734133802) (lf 138003542139035) (lf 138003542139035)) (node (lf 3408145) (lf 7231925398996240449556) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 783705507516235792) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241712) (lf 1008908578629353530) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 909835989198389318) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 8707709969688055742500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 8707746006181656166450) (lf 4630585349)) (node (lf 11745452171) (lf 1008908577555300380) (lf 11745452171) (lf 11745452171)) (node (lf 7315431437) (lf 860264503768612872) (lf 7315431437) (lf 7315431437)) (node (lf 8121147479) (lf 7453313342881852227592) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 954870335600754742) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 8265006128515753967656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933397) (lf 828743701672427540) (lf 5704933397) (lf 5704933397)) (node (lf 974959) (lf 7305793435686459179020) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 1135024766928781398) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 9298113871936450363438) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 860288695843356722) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 7748479269057321205780) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 9150539929242110165056) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1062960575552520266) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 891803990382477350) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 113262784528412) (lf 8707746009480191049784) (lf 7231862348606289805445)) (node (lf 15906152589) (lf 113257214492700) (lf 15906152589) (lf 15906152589)) (node (lf 113813078204559) (lf 909801897895477256) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130745) (lf 8117504215927661133832) (lf 16712130745) (lf 16712130745))) (node (node (lf 44533509398537) (lf 981891933633462330) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 8043744278822639026216) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803989) (lf 990873288258060308) (lf 14832803989) (lf 14832803989)) (node (lf 1958111) (lf 8707854071681992327180) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1135043458626453624) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 7600923349557583544374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520916) (lf 1004406083345154104) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3506479) (lf 8707854076080038838292) (lf 3506479) (lf 3506479))) (node (node (lf 10773348921001831055364) (lf 7896161305839299887120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 7896161339924160348238) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 6124949611188743929864) (lf 16040943787) (lf 16040943787)) (node (lf 3457393) (lf 7674647268860702900266) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9731907719) (lf 878304193193394216) (lf 8117450201319434911804) (lf 9731907719)) (node (lf 96218744414351) (lf 123152819290140) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 105012756086796) (lf 6510223377) (lf 6510223377)) (node (lf 16846250203) (lf 7674584201973245181964) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155233928) (lf 107215269527616) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991319) (lf 1004410480049553444) (lf 991319) (lf 991319)) (node (lf 17249018081) (lf 7231871355800711905300) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 7084306408210998558736) (lf 270363) (lf 270363)) (node (lf 12953559227) (lf 9150593966940080570422) (lf 12953559227) (lf 12953559227)) (node (lf 141302345474257) (lf 990896933999181884) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 7231925407792333471780) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 1116971880479064080) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362498449544) (lf 8265105231896812109908) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040911055) (lf 8117233999950018412552) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 1062950674377408560) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 878304191582781456) (lf 6936804531906789441586) (lf 1204359)) (node (lf 12416524455) (lf 963865983540641820) (lf 12416524455) (lf 12416524455)) (node (lf 5033730061) (lf 1008926170815397978) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 882780298319101960) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957195) (lf 1008913530592428078) (lf 8707854102468317904964) (lf 1140957195)) (node (lf 1466419) (lf 9297978760649094119464) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1062972117002059788) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980484317) (lf 7305739392490930634764) (lf 16980484317) (lf 16980484317))) (node (node (lf 10000416900) (lf 1008922877850550356) (lf 10000416900) (lf 10000416900)) (node (lf 8120639529) (lf 864786793483468846) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675210) (lf 122607492284464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 6936804515414115024916) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 7822239221555506102288) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 1135009369001164858) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 945864779774967878) (lf 1990851) (lf 1990851)) (node (lf 3391821) (lf 8117450188125295378468) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 1116999919636250640) (lf 8707809056576439468082) (lf 4630683653)) (node (lf 15771984011) (lf 927847081589604380) (lf 15771984011) (lf 15771984011)) (node (lf 1695823) (lf 860277697908342792) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 8707691939896383438856) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 4094058533) (lf 7822347321140702724136) (lf 4094058533) (lf 4094058533)) (node (lf 6241820741) (lf 882810540257738772) (lf 6241820741) (lf 6241820741)) (node (lf 2105595) (lf 8117450174931155845132) (lf 2105595) (lf 2105595))) (node (node (lf 188425) (lf 119859854573658) (lf 188425) (lf 188425)) (node (lf 94902964506261946789871642) (lf 9298122879135705120814) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 882810542271004722) (lf 8389402717) (lf 8389402717)) (node (lf 3309861) (lf 7453367392674450538516) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 7896071233846752313360) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 963875880890449984) (lf 1728707) (lf 1728707)) (node (lf 2040039) (lf 945870277333106768) (lf 2040039) (lf 2040039)) (node (lf 3539291) (lf 7674674288259443916838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 119859854393372) (lf 8117477220718175928376) (lf 4765048839)) (node (lf 129753781928076) (lf 1008922871206674460) (lf 129753781928076) (lf 129753781928076)) (node (lf 8191291231262545068174) (lf 990896930509520904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039993) (lf 6936642381429482881036) (lf 2039993) (lf 2039993))) (node (node (lf 82209907429036952849072140) (lf 1116999922454822970) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 9298122875837170237480) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151175) (lf 860278799299035172) (lf 5839151175) (lf 5839151175)) (node (lf 8658067569) (lf 6936714443421567451156) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 837748699420655632) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 864791191529979958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 909828286174543928) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 8707610890496253411364) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 9298113855443775946768) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 8265105228598277226574) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3252619) (lf 828760191729549360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11342585993) (lf 1008898686447255592) (lf 7748542341442337062972) (lf 11342585993)) (node (lf 1071961176664260774) (lf 138546787516444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027448465) (lf 882782497342480396) (lf 14027448465) (lf 14027448465)) (node (lf 68726792364093) (lf 7231871351402665394188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 1135014321366990912) (lf 5570453523) (lf 5570453523)) (node (lf 3825655849) (lf 819750797209681966) (lf 3825655849) (lf 3825655849)) (node (lf 991329) (lf 1004418176631062564) (lf 991329) (lf 991329)) (node (lf 3162371) (lf 7231889370199221420052) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 8043537100045640073232) (lf 221199) (lf 221199)) (node (lf 138551351550138) (lf 7822284280641524072506) (lf 138551351550138) (lf 138551351550138)) (node (lf 1013431976714698912) (lf 891820484734795844) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473729) (lf 8707664933691781955620) (lf 3473729) (lf 3473729))) (node (node (lf 8486322021408760414342) (lf 819747494782369820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521035) (lf 981901274516242516) (lf 6107521035) (lf 6107521035)) (node (lf 62129722499121) (lf 6789140484234552836104) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539325) (lf 990895278289027120) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597579) (lf 927848735286345744) (lf 7231970451485188653106) (lf 1597579)) (node (lf 11342749833) (lf 1116988373152940060) (lf 11342749833) (lf 11342749833)) (node (lf 6241787973) (lf 1117015860944175200) (lf 6241787973) (lf 6241787973)) (node (lf 16980533461) (lf 1062924286098276360) (lf 16980533461) (lf 16980533461))) (node (node (lf 79174300680324) (lf 1116999921649516590) (lf 8707809069770579001418) (lf 79174300680324)) (node (lf 102816619585683) (lf 8264979106917989695528) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056162730178) (lf 1004393986301149204) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445872513899808129212) (lf 8117396131735627300876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 116558232961156) (lf 1135023667417153620) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184553) (lf 927837188266770478) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956382669815962) (lf 107764957872176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 7674674278363839266836) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 819734304535265296) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151800) (lf 8265069192104676802624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 936859779543466058) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 8707773020082839044132) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 107213658325020) (lf 7674692312553558081592) (lf 11074084997)) (node (lf 12684976293) (lf 1008911876090232860) (lf 12684976293) (lf 12684976293)) (node (lf 100949364644900102929465358) (lf 1004400582565707784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 8117414143935113560072) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1135007172595253302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107669) (lf 9150512894450206359592) (lf 4094107669) (lf 4094107669)) (node (lf 121510330785989) (lf 1004411578487455764) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105535) (lf 8707754992490189996044) (lf 2105535) (lf 2105535))) (node (node (lf 466953) (lf 123158389456992) (lf 466953) (lf 466953)) (node (lf 103916399648939) (lf 1008901981559586862) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 936853737799548978) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 8707745989688981749780) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 9150449830861283524624) (lf 319523) (lf 319523)) (node (lf 116561454579844) (lf 9150566950839874437184) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644882600) (lf 1062972121565462608) (lf 16644882600) (lf 16644882600)) (node (lf 3440993) (lf 8707745999584586399782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 10939662364) (lf 8707800052675719594040) (lf 11208417415)) (node (lf 1433647) (lf 981902372551442460) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1062924286098661384) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 7748299120674179547148) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697059469) (lf 954870336271843392) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 9298140890235679752232) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 860285396368900132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034785) (lf 7674584206371291693076) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 981863889643995152) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 9150512902146787754038) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 990893079467360312) (lf 778319) (lf 778319)) (node (lf 3506487) (lf 846766893926055972) (lf 3506487) (lf 3506487))) (node (node (lf 88859811084653856798556166) (lf 9150548910053085855760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630405) (lf 8265123242996786741326) (lf 1630405) (lf 1630405)) (node (lf 16980484331) (lf 6051198663690790535176) (lf 16980484331) (lf 16980484331)) (node (lf 3449251) (lf 1062947375842476080) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033517067) (lf 819750800632234030) (lf 8707800054874742849596) (lf 5033517067)) (node (lf 35737416622121) (lf 7084333443002902364200) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 891789698409218060) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672121417788) (lf 846753699786522636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 963883583041880142) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 7822257252446690033710) (lf 4362543159) (lf 4362543159)) (node (lf 51133398212635) (lf 860285396503117862) (lf 51133398212635) (lf 51133398212635)) (node (lf 3285391) (lf 846758097833033748) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 9297915697060171284496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 9298023806540972556346) (lf 516143) (lf 516143)) (node (lf 843877) (lf 936856481008582724) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 7453313358275015016484) (lf 3178821) (lf 3178821))) (node (node (lf 31338833174565) (lf 954855485616750620) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314768011) (lf 1117009263874408532) (lf 129207314768011) (lf 129207314768011)) (node (lf 111225898279995991998988336) (lf 8117306057544056471560) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3441023) (lf 945863679390810160) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p35153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c13b427d870e09f222ec56708b9472e1da90aa8a2f158c28b43bf87620efa204c3b50811100e1da840288030ed420044578ace115a22ac56708a9116e2b3845a85d70e1417542ef870a0bba178c38505e10d5e1c1835686a30e0c1a8434f87060d3a0fbc1c703ed07ce0e381f283f3071c0fc42a783960a9a155c1cb0555129e1db84a689430edc25041f1838e07c2272c56509c9138e2b284e289c3159427042e9870a0ba2176c38505d942fe05a90be855f072c15742a983960aa2156c1cb055908f60e4823c87b70ecc1ed4405876a1012203c3b5080d12961db84a489bb159426e44df8aca137a1cfc381073d0e861c083a0873b0e041ce45798ac215e228fc5630a3d146e2b1851a8a33158c28c451d8ac614722bbc5610aed15d62b085748af715842bd51b9876646e224fc3b7093d074e0e281d2a1d71594875510183964402876c38521d9438e0e390e28f53012c3d447178fbe1c5a8e4c17702c5471e2d581f6a38b03fc08f51c384ea02e405880788e531ca40bf51c18b5607d28dfc5bf237b162c312475d8fbe1d728ddc151024146e603185b507b546de05c80b500490eee1d483baa36b152c2bc51b39e0e3fdc0ad8e88a36306941ae91af828a059a8d6c151015a06728d5c1a70f8e059c392c77d0e4912ce3348350896312c47ca8ed909663e5a3eec7df0fb946a62d585bea34f016401e8078a347468c43151a58aca19041e984e2a34723cc1ae88d6a3430ed42ea859a86a70e0c1a9519f809a0efa8cec0ff0949466e009801900f1466600b8078a32f1aec2e2869ea32b01640fb449f8ac6159424f51938b6616bc3695191845a0d427d1c2891631128e1db80ff094512f63348352896312f477084b11dc512f625e84b51f45463e1db84a28e131ee4384518d838e16ac0f9518b814609aa1aac38306a946261c1866906a9461e36a867c84f70e1c13d518584ee460e2f885ed0b3508ae0e0807b0455460609f813b1ca90e9637983a49d8b3b148c08eb7082a3b3a8c0cec52302104c75c518188323b167638ec508563ac28bfd17f1c26032473e517f8196033c6e9517d9dfa04ec709517b8092045a8bcc3830c16183c1ab51778836105c84b51758706182c3078350a2e718ac30684d283a701340e951718d3218928b7c42b085a3772862c5b5218945b608a8166a2d70e0437981b9074145a6376869ea2cf11cc37185e722cb1f048b1c7d10f9e18028b0c6f303720e8a8afc5e706fe0a240518268a2bb1fb43f787cca2b702c407651598dda0e8a8abc6db072145562ac86e308e615b28a9c1b5074545463a18732a29f198c37486d2a29b06dc899457d8de615f28a5c13f02763c628a4c6510cb21b4a078c07f045103ae078818501d5451e0e2804903a54516141828d130915f62b081b90af9450e2cd861b0bc1450608484a685a70df416947818e0e1e0289fc02521960a8c176513d810e100a89dc7710e971fec3a551398ab215b40b291378f7a1c763f7871c8f0f18043c3879a8cc71994331859aa26b06d4899c0b101dd44c67b38fb10402386a897c5cd0be907d60e381f4a25b021c20250c5838e4312895d011082a401a88dc3810de20c6c1d24ecb9d96424c88d90889d9744ac20b84151d9544ae84e842f1d8144a62e8840508020074335859aa24f08047d04e499c8a394420a8e48a24b0e041d251238cae16fa890c17701ad447e0da80f0a23b051c282511b883a105475951198bce0a0c30051178bce075c13544598ace02f422c5115810e101a889c66b0922146a888d111212610b47655111885610c4759510f9d92428c2179090a21b02c407551078ab206cc883856d22171de43e1c7c50f8544260da80eea20f06cc1ca51058cc2052419d51038ac60e0c33986d2a203186408482aaa1ff02c487ec1b501cd43ee304859b0c6e189a87cc5a300ae0f2287bc2010fd306f403587350e0f1fa438350f581fa43c2879c1b70de611ec87250f18086045a877c6f90efd43b6322813305d943ae322813309c143a632686530da5439e0c2818304f61b2417741218cce146a08dc121001e046a872c5610af9437e1da90dea1c716ac10b82dd00be07da870d0db022d437e2ea8091080943762cd85f50c161b4a86dc0fb01f2067222cc5f308b109e61c38278a1b3159c2f9845ca173072c85c47cb8ace11623c7c7b90f1d1e1e3fd87ca8df31be43c350d7838a074a3ccc7d10f311ea61d890d68e871f9c3a147898832400237fc6ff0f511bee37d87888e7b1fa439e50d789a20efa13ac38704e9435639e87e90e891cee3f3873a8e8f1f5c3a350d3835a156423780690ada434606d90cf8f821c463e88710a19b04b40988024a19704bc0958024a193158c05980af004a124c28d85190ba210121d1c3810745431e051828501b1431603181f6a1871d8c3fd87ea87270de41c950c180da01cc01250bf8d7e1aec117827896b30c3c18382f916b142f625584b7209542ee2158e4ea17303f430782aaa16f42dc82c842f208d42de20e8417209d42d62179068839f0b5c19241bd837a073a858c1c70b160a840fc489b913623bc40d8289110d226e858889b050a20ca859c2870522260a858c2870522203a857c05b00be0672856c28705222642855c047077d42a6021811e9e9b12b425b8f4ca14f16642cb807100ea0092852c1b30721) (ReplayFast.packedGroup 6 0xc6489292d38d721aec96152d18fee05a2967c28925762d023b5c7230ed548960a2865f244a05a2966c1f505dd4b2e3fb867ca39f14ec8e752c9845e09e2963c76f0ed54b160c6851ca583078c13b82750d924b0292ec289051e0dbc1ce925d05e62a1c18c8af9021e04940b680c702814b0e0f1827b2583064c17752bf891643aa95ec1d705ee3ea295dc36f24b94ae611691df817a477a380c7010e914ade363869ea56b19c4959c23506a94ac60c680ee9f7739047dd82011f1d4abe38e8168a3ef06cc8fb52ad80ee4532895d12b1ff94aae0db92a98dd64392953c5910c4d4a4e1199292a54b04440b252a38f5e1ef2950c393253f05a494ec7230ef14a6e05280d6a2eb45d43135251a4a20eea94cc5e5014a461294bc18521c9497692e822d074606040c2925aa52b06141d15293853e009292cc14524b14a4637191650ad949661b29258a51f06d48ac528d85c60aaa945c7110e594a263d7879ca50f1ae417752858d721b0434f52838dd619a434f52819d123a042098e82a4ff0fcc3cd843ea4fb08548a3527b882e400a93cc63d0da549de1f992758bd210fa309c6130da509a62f48268a4e71aec13d5271a4e210b420d8ffaa4e3400420b9008a4df174c11e526d8ce20d52935c5dd24cd49a633385470d3d499e05185e7230949963048626a4c705141ae8168a4c30dac36d8392a4bf14ec36c856ca4bb08b435b86bb06aa063491651198f821f3c88c51678512459a92dd22d0d860d5292cc65f0679495e36d83930cfe49563eb87728c0702840bb8602a3a31b8c8e89154a4571b94915525382ee48da928c7390f09493e3a5870ca49b151c2bc524b8cc20fcc28252498dd647aa039c073013a03aa923d0cb05dd49160558440a487117c2ba52418ce6147a91fc25101d548f604e809b004948ee28f851d091615528fac5e523e948e6021809ea46f0e4c8ff80d6a46719b49195235815e03ba919c14b054a0d5a918c5e7050e48aa917c0b1245b08b413c522ba40648a63ea85fea41b177436b8543028e19741f9867f241a1412913c71d0e51489633f87f78e4a1fda911c07701d5488605980eea43f05a48ec80d6a21f443c0b4521d844a095a90dc3cf0b35486602c81f4a42f47442b65121a24205a290ac45f0af9484e2f2843ea4230634074520f8cba1412906c76f0fe947e60d391f8a4171f4c300520982a619cc28e5207879a116c352c6c909c5180e19e822504f117f630186a50bf948160d3856ca4070694900c6e5072547fe3898778a3fb02c413c51fb8dce0e4a8fcd155226e05a28fbc6e70726442e885856ca3eb029421f51f3a002108c74451f188423a028f7c169226e15b23eac77b0fa947b60db8578a3d711ec8f4c1b721c9479e38c8778a3cb179430051e38ada1f0c3e951e18f361c328efc5f304f147762f4826aa3b7036438a8600a3b31c4439051d78dfe1e0a8eac65d0a05474e20b8f92a3a319fc8e3c7d70f7946d61c083a4a35b14842bc51919fde3f8c2178e7c8b0f1c042c350d188e643448aa518b82fe1f228c2c0d70bfe1c5638a87d4a2ef005403c5157879a138a8a2c65d0f8944fe05280d8a27302d413a403f807e435a894c76d0f8d447608486190559445e3eb8680a21f025407550c9815a4322883c385227d43de0e391c6a1cf0e1c8c250c7834e44e2852c02d21ed200e141911690030de488347ffa222443a3fec56123691fee2b191ac8fdf10748bb47ed86fe462a3f3c38723211f7e14791448fa30de48ab40f18b8603c23e2c55b22391ee60c390e687f30ed4894439586f20e52134c37f04d1089e0e082268453070411443ad875a0fe23dac1af218d15b62ac856c87870eac1e143c987560f2216ac37d05a907860df81e083bf06fc0ef41dd837e0772135c37f04d50b461be82d086730dec19c426d86fe09b23bec37921490e461bc8390871f0de41c7438d86f20e32242c3af09090f161d583c4878f0eac1e343cb87560f2a240c3af090112261d7848889070ebc24145018ab61402282c55b0a0910fe2af843e8e571df4395477b8efa1dea3b6c77d0ed91d863be87608e2b1df438a417f8f8a05fa391c7c50e451e863e287a08edf1f143da47138f8a1c4a38cc7c50e3100263b780088e731dbc39c470b8ede1c2a380c7b90e011f3e3e887ce8f3f1f443cf474d8fa21d323abc7df0ead1f5e3f787ec8f5f1fbc3d747978fde1e5a3b2c7ef0ec91d563f787548e5f1fec39747038ff61c0a3d6c7fb0f591e6e3fd879a8ec71fec3b147598ff61d623c9c7d70f251d463eb87508def1f9c37b47a58fce1e9235ac8030d691fe63fe86b48f93200435a47318ffe1ad2397c7f90d69161e3e4858682ff1cbc0bf472d8e5a05fa395c73102fd1c9e395817e8e071c9c0bf40098e060022380c70100111bf637e80088def1bdc00451cf834e15642b687bd0fde1fb432f867ca39b012c26683be866f0dec19b433b86f60cea19ec37b0679140e2ad8502887b157c21e44418abe1102243c3af090d3d3625d8f4ca377158c8dd44b3870612ca090c56302410e960dc83a4a32f1b0c8cb5195838e4652855c3b12155467e1d8919ea34307248d044bd870612f28cec3b7233945560d89154a2b706d48ad513d876a44f28a0c619228144561da9114a20b0dec882512d876a44b287cc3ab21f1444e2b1911284ef)) (q (ReplayFast.packedGroup 6 0x6f439b870900d63554060809e9aab355468c8c7300aa4dfa393c75d0e4d4e2e2c485e0a713188c9c3c5910bc14e161488289161d4e0e2e4912ca7031a5c311537f818e01aa9bec5910c494dee30680ff0992463a9bcc383070a0e1c15482a70b164dde00b81f8a6eb0e0c1c293451a6d4dce042823ca6e30e0c1c3936f8baa024411e536d80160efa6d1c211228d15ee64e857b07ce368a9b4c6ff0f19368e1c28387231a0e141c082170b7a2d646ad4d9989de13dc4ed4c5793be13b44f54c4d8abe02ac0bf457b870a0e1c2bd83bf001607c42dd81f88af7117c6d1857b26d21b1c0c784c50996146a2bdc57b0996315c2068c4c9b1f0e141c38cc18b6a018c0fc4c4d99820fac09d8c4c98af33341f5813b18ad15ee22f8da3032a1b1c35f8187031e1b348e684c70af6146c27091b926d2363c6e08d991b52135c21c936b97ae11b45ec4d8f884e10349b58d8f19054dae212840d1b5d4da61c283870802100c2c4801503f1368e3688199070a0e1c22d83cf07a207e26c7c40d032a1b34270818f0d8e146c35f818708be15ec368819926ce368c3e5856b2372363c26b8c030a5e29829b3c5c922294d9600a809ea6c7110c86f53618a0e44529afc30315dd4d763068622a6b7132c85553598b92178290ec09524394d5e5e4830316ad4d56267811aa6a7006c08e422b8b8208aa680c38507020c9264ecd01193a0e141c093518b7a0c929a7c60d0c4d4d3630380f7090934066808c9d26970e141c085bd16b14d2626491c499ff18348ce4cd7870a0e041904c9d99fe327466b4cffa68e33fc1c2838105664d2264ed34719fe0e141c09147193a0ad49a4c3211a014d1e1c18385268b183c154472f86f6197c39753438eb21dc291bc6e5035e0a4491b53418392071c13b461789361392309c6170c254cfe32f867ea59300948db92c8a67b02640d18168a677187c8c141e784f209ec11881e70b354ce635c84e2a4eb062c28f521b815649d28e3c7cb08b60fec90d45278a4e197436c81a724be0db48e3533782a619cc28d5335815a02bc0125333828a197c19d533186e6462296ec1b925b94cbe32182f0a65b14941f9846121354cae0da9329863e4c7a993c75d0ecd4c962a19224a6471d943fc53218b420eea98fc6f1224948961b29224a6030d94980531d89ee13b460a531ba19a138a98cc6310606192a98bc303024a18c416a531589de13d45f750a182661392846cec50fde423421790a0a627041c081819c94db14dc29c852514d94c4624584dca61f14dc29c853314b94c360d583690db64a361838390a16342c49464bed97da307a985c5f3017a116a984c7650ee547ee0d991fa97db11845f653078c1e189a982c1a30dae0264935512183461c4c3919120a19f433c06b5303845a0d5294cc6e303624a6297ec1290c6605fc3af82d2a5174a2c06b52f589161382061c14506f6068c97a81630186031c97dc7270e2e050297ac71f0e361c5c38180c50281497692e814d054d4bce02981e0a5c717cc9715151a2a206f2970c275259f064c178525da2024bcc15447958de615e21d2c3a5137e2f2452184710bba02642a186d7034648945be92cf0512497458c822d23be2e8c05285e5241a2efc339815306ae440428f83f1086a10fc3cd8794a59f26fc52181a317921b5c04c85dd08e249ac58c822d23be4a645d1525d8bba026436b8543034648945be828f05122acc58c822d03c64b0413b827505e61b0c0c68357021e0a5c0b6871f235b1d5c16243a5a5ea0e944b291ad135e497497c89eaa4bb25943f9c5430bba1b5c0d3846d0fe6485c3e086ab23f31f3c2fc51d982ea05028d6c5430bba1b5c32f81450cfe1fd43918a6b821e06840b347f3834e11b492f43a5a5ea0e9497c87f29467197433f47f38dae4bfc3f98a7108e217748aa91d10f821aac95d87cf143e0a242ff47f3a5fe1b5c0d184710bba02643f9926b06de4aec1d18ff91cfe2d0412486b723f2050c1aa47f383464b3c8aa87bf0f7a1c5c38e925c8ed70a2450f43a5a5ea4bf437983a5235a4bf4379857925fa1b5c33a876b146628a42ee865f053219fc3f58763220a29ac2a2862a8ed71b5c0d185dd0132043c0b687230fea1a02301c76b02cd0e9697a92fd0de646b41c092fd074a0c6497d8603051e28cc23880990346043c03480db23b205b2301c28f0dae197c97084710bba06a4034867f0fea1fac3f987130ec61f3c06c85ff0146178c3018a1ea5c30a3c1c083a505e6051490a92e0a603177491252e18346043c03481670e3e1c8438b871125c2050297dc6d714124bec55152fda5fa4bfe29b854314e14bf636b92fd22aa1ef43eb85dd0d014bf636b8a7117224bee0d185dd0132489297bc5dd242d4bd64f78a7525ea2e5497b8c1f25f30dbc8b052f793de29d42a18099034611bc92f87bd0e3a043c0b652f58a8602640d18381028a197c0b4871f0e361c8438b87630e220cec14c8b7125ea307c1d282f306322b9c0878069028205ec2be845f01a54bd623786d9239d4bce30b851aa5e304ac17452ef85324412976c29906754bae07e82a6a5d304cc27151c7a38e19f290bc6d9242d4b9e13d81e503da0c9a972c3b7076a1462603c4ed180d4b8e05e827aa5c305ec06c47a38e561e8a96fc72302cd4b76379857aa5b71adc35d92d98a3a4b5e0c687caa5ab) (q (ReplayFast.packedGroup 6 0x2682a47c30f05f22dc2a46cabd08c22b82a45c05f03ed522655882ff152537ce10782031be5521e2a28794a90b44741785483a8da2ffaa40cf991cea105c7cf547f959213cc570547da8923e642118e74a8f751b45ff84f3183d51e65e18461174151de5e284f3175d51d60a983569f2f3e5c7cf8f9908263e92a39c06303e951c62158e688eab1d543ad51f9816a47e298bc6e103564c5aa37c9cb08c227a2a36c4f709ea2fe21d2c3a518490d061a082aca8d713d44eb546989ee2c52a33c2992855519638487488f1f1ff408d41dfa1aa077a3a0c7410f1e43e2a31c41d087d4d0e02a8780a62f4c5c9a18390a8c31be41e4545f88f645328fcc08504e944e622290df22711f868fc87e0a8bb064c073545b836a4492a2cc5f308f9515e23b80ee9f3b111486f4f979f3a3e5c20c8f909f3b10542158f9ca8ab02c413a5453a3f21f02a28c307061e2f22a27cab1062a2b9aa26c2710be93a9e75384151d45512ea258f91083a39a2a25c42f082a39b2a24c421085239a2a23cf93085e39baa22c4171d59510e0c0818d01cd44e62fa913908095106222912ca193063486452c9a6824b220f3d18303cd4bf62ae92fca5cf02e497352678512499a883c597220d50c631e9430a27706bc89d4ccda68e3332858c05f21614a662359298a60b11c498252318dca48c28e7c363239d50fe2d29424a82313d4a0850cf8362433aa1ec031037931361bf8c4ca4ef02ac93b524b8292492a401c37f1005508e09794228c2f18f430b533386ca4cca930c1a524c1497e0d3925e8ffb1bac3fe40f1838203c23bec6e70ef933fe2648cfea87706040c680eca87301ec2e08228a86f12ec1dd54358a0e101aa19c049023150c62cc8597219a00941ea84e2a85f436c08f52e98c8a4ba2a16c5a50b4e1b4aa15c63105a550a61169280a84f006c00780e5013d50962e2859a80bb01740ce542383d20bba89dc285071a44ec3f65421843e00fa666cccd18f1507e2bd820103fa30eaa0ec6130559506e2b380b3033924ae49584ed12815066a0c842b082a41e2a0cd06f083241a2a0bc5590aba3032a0ac11314b5504e08781131471504627984e91819503e14c82c4a81b0dd4947540b8bd6166aa04c6c30f95433e14480a308e6433c8aa48018dce2002a03c0a508d61794220479583721e52a02c08f0a1a101aa01c1a702cd498e0d29262a80315842b2856314be149453053ff89ae4d329fec60d094d4fee14780d8a7f3183c3124d35a7f233841618d34a7f30aec15c8ce8800300041dd53f7845a4cc29fac46315754fce1618d04a7e31cec38253ef8382098407853eda7da0acc15e8d34a7db353c15b8d30a7d71c2c3c844a1899212829f4c2d7055143460d890d0983b149460e53e783f6074a24fc4c1093d0a561308294a14b014c85253e5a7b234ea9f1c2c50eae1d9a9f0c0fd022d4f7e2b08563099e4f1a9eec60f099e4e6a9edc69b0c511e8e3d1843e89ff1e8421f44fd89fe13f48c54d099a1246e46cd53d98c1e4f5e07e82aca7ab086c01f519d8c1e46729e9c00d0036045a9e8c5630ace44f29e7c10f14c94c5627b9314878f015c2d183c68dfb1bfc37e53cd87460caa9e5c5610ac615329e4c5630ace02442ea8408a78f1a6c2a753c58c1e0ab29dec29127794f0e92a867aa7830bc41924269815609a29dfc2ef05514ef637285e5035e11ac9ddd16307294596371847322ca4552991c66126464bba8b1d1630eed4ee692a867ca76f09840ef44a18aca158c25053b581fa45ea24fc60d093d128607f84a0a2830edc8a053b38ac6159c950c5c90801494e2a184710132068c36b836b0522494c95052818ce6054c1aa52718afe0eea908d271250136660c0921098af366462b53b180ae077a850c5ab21414ebe3b2833aa75b199c28b53a78b9210129cec58903e94c862ea8406a33b0cfc15650a185ae07da6c7c64521413516119814f069d0a560ef82950ea21cfa666c5a1007231c415b82b318ea31cc9d08c8d096e363c1c2838103f60c82630c5072339161e1648c7283b700e499041d999b64d1c0ec81db056e4e720edcca9058634ca0ecc1d919b64d1c2c393a104a2076a2c3cc71057631820edd3a71a8a33342158cd283b3336c9a38d37057632da0dfc1bf03b2076c2c353ab882a324a9d4c1a525414e9e66982bb1a914e961648d609a8b0aec2158d44a747195c19153a187060e049cfc69b06ed4e7615d8cb2a7371a5c3145399a68e4e5e15b8d3699f31dec3f24cdba68e33ac66d8ce3070a0e04673d3510641337e283840299b7336c66f8cf907060e041bb4cdf99ce337a67cccdf19f2339e1588ce699f312dc34d8cf8a72b16443114cdb99be319c2bd82c907060e141c383810562339c1bb824519b633741308aef15e20c243108af8a7271cec0ef5391801e006c04f538d86423462975c383070a4baa8c2c5dd230930be617802f005231e2617cc47006630ba64ec60d231d3266268811c8af732742bd938d19314e3e306859aa71b0e141c385ab03f24de600b800b022d326639b8c9905820acc9bc8ca899330e141c3918d042a326415a937919bd01f603d807d1a1e4dc46bc52518072363e92881bc8f0300bc1dd878100d5355612e82530b9608f239bc385070e16ac0fc801500a2002c8c681fb042e086410a8d8f19c6354462085a10072) (ReplayFast.packedGroup 6 0xbc40ce95b3068156e61b08b7cab6f089412955b5821e197c16855b38da21b3c0809116a78301dc9e05495829e5252ad8c6c30d761a7c2a58626ab5f06dc059847901d956b63728390a5ff0234ac84c1d983a4bfaaccc94911e20a1c44e55178dc20e429e0d5170b8a4f040da954f2af5558651f8b7906ca2f1a97fd2ff1845307697f8c1ca783545c2e285a50bea56b4a8b80732b5e0ecc1e880eb049e026ca9180730d924f0411181c72ac2441ca1f53c18d92085c1929599278156be05992b101d6171436184570bc20fbc9b383bf0a92131428d55adaa2e171423b957b8b4a17d2a8bc6d12a2e548c958957b036a5034a0d958daa561892abdd51701d6548c35d91eb0d92525ca8291a509c613841e683d52a5617d42ca923d091e189aab4d4832ad213ccac65483a90651b42799568aacf550c27b84f5050e2ca2a8bc6bb23d61b2423b95172ace516c2d294970bea1654abd945d2afb0f84271557b8da21b3c364809d0136037c07290cd2636067427083d5020e48f2a4cd57b2931559e35d91eb2ace525c23b952b281a1892abdc4f709de302aab3c4772a2e1b4436186cf0d761b24a1683e12af617d4271809d013616548665497aace55f4a4b9568aafb55f4ab3c4f709de559aabed56909da55f2ad3c5ad07b556662f785eb0166566403295a7054556ae20b8f3eab3f567c28f55a98c1e0aaaac9d5712b25569e1da95172b4b02cc22b5573aae62dec1b08a40ab47118c52655a18b424292acfc51d09261552acec0af00c9566e361824506a65642accc5ad076617ac1e882a2ab2f0154a64c02d0fd14d5ea649356ab2b017cab0558baae6562a9e0c2172781564e5e5836d148156462e7823ca8bb060ca2e558f815e04bc032558d975e0a1c596558b979629041b28b7aab133d0c7a584151e71561ea119106a637541498d42a38396166c151923c946b0d6c1b383691469548e0c1952297270d6c5c9836d145d56160878602ab07068451f5581864a0844178557f8392071412b557d966a0a1c5dc5567aace2cc2abdc6d10d861b3c35d942d043a55e62fa85cf04ad05b61b3952d253a05b2abbc25906a608f2a3cc5f720852e7ea3c846d08c62e7aabac1a506ce54b494e8162a53f06941b3929eaae70d9c1ad8a30aa2f1634a8b5571aade0a1c1b38369144155be1b3836914ed558636886c30d9e1aecab0556d86ae0ddaab5c5cd080955a660f8bc5050e2d02ab3cc0b050e2ed2ab2c6d10d9e558e0418081033955868c981f8a5630604958555f89a61834312555d91d6118446e555b9e5610347985559a2f21892aabc18d06ad550e27b9542aaab54444535553891613bc599555189ea2caaa90c1832a412bce57d952915e5553e059807728ad54a632e8531028e54a2aa6c18305d951a6a348b18aa9713dc594554988ce2c32aa3c4f513a5551627a8bacaa8713d45d54a23821e044c51155418a961e52a9fc4ef15a154f631887e0aa7713d44cb55398a72431aa9bc2f3044554d618188a8aa670c0c40952e18392071c0e592e0aa63072c178552f8d3218a2707ce0f04163d52a96c1a506ce0e423a9c1c7038a088a168c125281e0a641688752aa57162c2c885f48ff3157c92586610ff154a60b387f78fee461aa93c18309c1549617682eb025e07d2a91c19301dd54860c980ecaa3f0d84061448d891a1382a8ec1810745546e0fc82228fc31b742ee87e10c9554660c58120aa2f164c2fa5515828a0d848b65513879a1372a88c1c703960baaa87d11d21d51fe63d787f8aa1b16942df4603a6660d940a28602aa170f34a7d540b8bde502a8d6d1ad0ee9511683d944520e1542636886cf285d541e0dc9328a55b11ec956529fa53e0e42a82c3b707661372a81c13305e243aca80c1cb076e18642cd46a583061a9296ac31925aa1ee60f187b8a9ff07240e394549dbb3b6476e84151dc953f634d862aa9f7123426e54f98b36123487554f7801607e2885c1b306ce442aa7ac3f30f4553ce1f98f42a98f138ca6384dca9e3492c9449276a9df147c0c584e4a9db044c4ff4ee983ae3ba2a75c65d028e19f4a74c7f702cd539e0928a8ca9cb1d7416954e38daa4c341b490d4a9c313d44da53238ab64c8a89bcaf505322c1219cc10f226d0b463ac876305a2098419c54df8352043c04c9136a9bb04cc178513786da44da96ec47b25b9536e087811314b1536609380c2a6470df499151aba35615b2a6bc1ad035225e2a6ac4f717f1534e36f8ae6a9a313b456a54cf933e26b40929466a82b043ca0a54cd89ee2b82a65c1810a35532618a82ff16e1531e09684a4a98b0f0497454c383160bc2a60c1252855463e28e8517029a463a885c539221552fe373910ba2161df2a5ec7d70fb552ee2a3851ca97313b45f854b788f247a2a5ac3cd0be9445e082819ca1ab445c3b950b7a16e3a8474a84151d3103c613093b121aa03c21e5c5a3079552ce0a9814b094952c623a857ca95f1cec9d854ad82660bba9c9d3930e654ec62d193b0a957060c87254a9820a0d023e8c1a506d61f42a53c7af0ee552960a392d11465528e087814082df11ec83f416b82d605bc0b654a18dae1c7c39187dd0fea461ca4fc6a90c9552762908794858b0a5c16251378a76497c89b816ca9371b648e75499983e525e2768c10a92b052c8605493810e115aa48c30f05f2)))) (q (q (ReplayFast.packedGroup 6 0x57be9c295ef175957ce0d581a112b157c64ca8285168d57be1428b2aaa7b0a44144953cabdb0684af5c10f2b75572eae589b4abbf5384ae5c9d32b630a1c4c355858b8a1782885c2fb16b5405e78b901705763de27a1cf4313812bde3eb867893d7577c1488af6933311b44de43418d760dd41d181830ad21b2427682d1234a455c27085f52a56465c260862685a352641448b34858b1b9c88540cf93321aec1a080cf224a060c0cf839f06ea0dbc1ac91b5012a1b244f58c1f061e561459f8b8f14de30840a2810f0cbe058c168871f16da1d5c16282ecab0b0c3c1448a1b160a2d0c087814502c6150ca5049eb89ee266435d8341019e44940c1819f073e0dd41b7824b236a169404a86c913d60be4ad882ed052e572c5ca8c2514ea56fcac255cb851211cc50f8339169156c6a47951b85122be24f5c9eb05da4474875951a93d727aca8dd5cb293127ae27183e507aa546a4ccc6bb0682033c8928183073e0dbc8da93c10d922664ad894909333025435d91b5073e0dbc1ba9125033e26641ac89eb131a25844d589ed021e051432f816309de0b4438f89db133a1d5c16290ecab630bb488e9595a1d6315a4f5c0950d760e7c1b78375224a067c8da84f7133327bc4f58965135e27ccade86e3067217dc91240cfa7823e8c18789992782226c1a080cf04a2093caf495c5287e4544af1810f1e2e3b5415b860f1e1545461488285143a0d9c0878f16819f4f041a08fa3133257442d281fb2b2a3e8caf491512bc6043c277956725d20f941f080cea2a306a404a8291050a1b8450e83672a5a043caba8f170eea3c940ba8145048a092c38b8ef31daa05042e082270b3e00b48a855959f46226c04a86c32aa64c04af1810f09de559cad88b172bd213d45d6950b26ca56542fa55e9a72243c2ad8c10f09de559c98085e305122bbc318812509ea2c3ca85952b161a11c43f0855f132a547cad8837315f9554e14882850dc22874087957509ea050c0a38b2b16761514aa9851a93334f04af28998abb354b4a80c28712a5524e1e692e8a14f13bcacd4999abb226649e083410b4a1aec853956925d243b487583e1223a540487285cf03024cc49fc50a789de3e8a4ccd3c11f46226c1a085a509ee520c4cc824f0b8a17d423a939126ca57140fc943f04460f9485380b7292526669e083411f46226c2d28999130a20644ac810f09de13d4ab489b52a164e449b285f521e256560fc85cf1dd609847794999a7820d047d184f72906169435d86c909de55a44cc90e50306455c271952b07ca0f540fc8223049656c43124999a7823e8c1a084f7290613bcab485a5012a1b0c35d86c907da0f8423a84e309ba17d4a95818b0306565488085cf06ae15e41118521049656c44b38998abcf042425255e5860e0c3c4df55dfabbe2d5a067cf1f019e379aaf1ca41133f0a24508499597960a2458d43cb80ae0f2a4c0c9951302267aaf0d5e1062a0c0c4ca55e1937e0bfc4d055df85122bbaaeec37522d1259e1b4836712cd54f627a8b0ea9e71b8436e89bca8cf20c4143881895ef0a1457b4981850e26021ecc3d900c9307e5a08289183d4c06476828911093d0e4c9828713e10d061a08f4322c215f41ba84752b19266622f83e11332258c4c789f1135a56d44cf49998bc61b2498084ef1332138c091946712aa54f44b35467821e05ac38f94a10eba268ca3389b093332784a9e8998a60325944d789f303421b5c9804f43a7820254aee94f32bbe23b45208fa31136169427a84ef021e0c945d69567257e542c9749391177a44bc5d083e121e20fcc2328f42abbf3e8c1428a1d050a1b8417984f509de043c1928b2b2ace55d495f8147167553ce9e095dd05120a444428a111f46226c2d284f509de043c1928b0f2ace4afca8592e927222c4c8978b0d07c243c423894f2abbb4f047d182f3012a13d427783252bba26f44b189d313ba1b8408792bf2aea051c4f255dd9136169404a86dd2bba256440c89b5136e043c95f92e92a164e444dc83e1225e26cc87883f308c63d0aaeec28712a6261c4c4810f257e55d40a3898aabb7177458d434185e616949e086c30d761b241a08251049217142fa95d9074606040c1835522ae526462b95cb85125724ae58b3114362c142ae8127021e547aaecd3c12baf3e8cae8c4f72905566eab39569ab362622a41d4832ad1559eae88289050a2edaa41d5670522520aae8cb1105222ccaab4d56913d1566e4db828713b9559e5e18285167d3e8eab38fa317920a145a24fa3a15a3e8aab3d56713dd55964de952d12c5520e1448b148683574410e821727820d0418c956506ea5714ac686c92a0a542c3154341a90606ec36495050b4a4d94ae2950b068151a6acd8291051251a2acdd56709ee55a64c682871375559e85689beaa171b24a85940aa907520cab39568aacb1aec12a83a3010a1b240c08183072e138412a91012b350d062fa952b0b9e095419281330682559405f55d587c2574e9748324aba34f04ae7d49918ae0a24ae6d5c91682572e2768b34ab9313dc2778b30ab8f44749ec84d2ab8b004400e809eab87060c177536580164d92ae0d391055956fe60f8c250a7629d2adec9eb13e614ec4b24c1793c6305c1448b38a9eb157ca7a54ef8d861b24a77426d815609b2addc2990c0556ce47982ff11790d0636886cf0d92) (ReplayFast.packedGroup 6 0x33c18c839f224a46d41ac836f06ea067c0c0818305da0a5c88e959504ca0d041d2828909ee29ba1d2c4f714350d063b58a7484cb09941a0810f09ee2e3c61086032a52148428d8c1686830a24187810f09ee2d0c58293e32665099660f810f04ca2e544af8c2484cb0a2437184731612473c5a440cfa7823e8c22487552a8a099404993c106821d54af184491f4657449e0810f26023e8c187889b2bea033c1ac83732b360e945bd475588924f047d1826501260d04142889909de559c27b94832aa2033e9e08fa3113657d42a58373019d11269e08fa304ca024c1a082910512578ca34953d2782043c9808fa3061e226cafa854b06b20dcc0678afd2b360e962ae94d886834f0413281a91f46024c1d295f12b261124af1810f2a5213bc5de83412acd11260d48285143a043c27784f52a52559c59592bf16750e967d181a905220a244ca95e306da043c27795292ace2c4c1a0d2bf0c550b462a0916c84cb4f047d1809329e60d04af282652aca258c3bc87232a8e4f047d189bd09de55a4087883105a226b48d8852109ee033ca4142d190620dccafb95d084cb4f047d1826529c24f04049834104ca51a440c83a51f46152c06790a684cb4f040498341074a0994168810f2bca3e8ca7995d9050e51a43bc880d0e4646c429090a70eaa033e09993c11136033c35d86c925d243ac24685750b5a4474224942521da5604abc43a59f460dcc1d283731f460a1c40694692bee1d5627a8986874b2064a3495f729c10d069e0834085a354044ac4265a1662692065d5fd12b20d944d24093a782024c1ac80cb06de0dd413282d103520e943aa8a2716e6043c27b952916da2daca43862a8eab06a41448a0d15da2bec087830f028a2bcc27b8af5290e2bc42a094a122d90e962f1837d060618c43aa83a514ee28c436a82990cbe53043ad875d0eca1cc40bc833a874b06a408783a5172e13d427b9529170a2e3ca438b8c874b043c092830307491d5631885e30dba0a243aa8a0f09ea13dc50a8a1b290e4c8c50c475585120c0c0d4899b09ea13dc08795290eaa1e5429094a102ce051457f854516051d561818b05226e503c3aa94c0933704941818b0b021e0e9614c81452a3e530435693af0eb50b46168951b16e10b460d4838905a20a2453a83a5172a309408781b90532257eadf860285a3049417c8b09143e2d2414c810f2666547c3b386b129c9099613282d112aa268c0d084f7021e2674a94899b290e54ea168d49105a2258c4c789ad2b6a27c2168c5e304ca18c4a4886dd09ee13d41688795134226a44ae89570a8a4c8c4af49a98a42068408794a12a52059c0a289a70a8a26a24d5c5dd267d2686318946b1362151499189e685a327b44d589612b6a2632132c9a112ca26bc4f981a1021e0a6430185210f2a56f2065d3c10d863e8c4c0830301960b4427b84f509de520cab382650a964e145988bac85a3032c9e081a91f462604181809306b21b0c27b84ef2906559c132852105a257c431586d50a8a2cc4af18bbd021e53aa598c2852aa6026450e42d183520a44144953d2bc626542a2810f2a522c4a065d3c11f460c9427b84f52906032c277956904ca152cae542658d761b242ba8579030655f2065c981060653cc27a8f432bbe561406595650eea1f7498c40cb8bba032c4ac95ff021e41942678f248197177414394e30a86254a049c0cf2782024c8b08fa311362604181832504ca0b4406584f509de559c598811b22a22eb2598c6bb1661032e0678093278245847d1889b13020c9413282d10606564c74980c7019638a41f6903e85a3458435d82912602578c27a938505a226542a591970c3e13bc2cd9567234a27ae0c1857885a30c0c1b680991d2509969e09161130204947d1830306fa1b0ca7995f305a255944de8963131e1dd43b883670eba4c5c6a694c1299e0994381829702860d4a168d3c122c23e8c27a86bb09de55a44f582d11663152c3fe91970aea060c23a8b3093d74f048b083419f4613bcab484f51136033cac295df2afe542cac642d1ab6226d2049c2d101260d040e280cf27821aec4f594830746060cafc86bb0746060c12c85cf2b9224fca4c946d234a542c2fa55c98d920a2444b84f516525724271950b0b5a17d24f5c4f705a3024c06793c10d761b247d18c1f0746060cb0782590b9e0b42049c34103a2071406793c10d761b24b089613290620bc1d181810306061427a89d118ae1384271848f0b5a0f341ea89eb004a44bc2e78092ac2713dcb08d3c1019e1aec7d183a30306583c12c85cf13d557e62e286c92c220a24afc9498ac23171436495f92b91583e2e293c10d92583c60f82d189da584459882d0ac23307c276915705a1583e2e289eb8d92315c4f58b31a34a17d21a0c0cf04ba17149e086bb0b4a17d4aeb83a303060d04b0786c909ee13bc8ab949905122cc21a0c6bb2782033c12e85c50b4a575c1d181830bea5614b078341183d583e36489eba2ae315a4c0c9eb130158361b083631489582e1b3835b12ad582681d9043082a40f2b03c03b013d58161b69528ac07060c1d1416d821e05b2b00c147253d57fe2a18958abfb0d7c1b5895697cf11945f355fb8a961a7aafcd1a522ae17d2afac6c30d76152c34f861f09de5094afa9566abef226c36186bb0a961a7c30f84ef284a55a4afac5ad25d1)) (q (ReplayFast.packedGroup 6 0x122ca7d931109be1b04320818b219a166c1ff851eac83502c22a845b07f6064cafc859aa813062c0c994090a3d49d693a84e0ac7f04ec6184c09831a113c28f4c0589be13740c986c908b518562ae855b181258fc602845f0afa2ecc23889d9036e1854b208576ac7f117cb1f5645a45218e4a935643a53a0e42b20c55d0ab6297c1b58c050abe2f5435681730ae611c42ee89d924ae0a34aa78aceac7f15f42ae855b176615d48f4852113b2297c1b5963f0e3a1dcc9308291180958fe0bc933cabcf1bacaf3563d879e17bc22d563b88aa115c364963983261392b1bc6670a3d4b1622a84570d864b1296bc5170a321b0c96b524182a64902a77d4ef08a958d6335866f0b3558ce059845aac631b2422684e4a6a700349a9562f8bba362ab16c5a70c7a166ab15c047010e027ab14c04521ad2f6e2af855d0ab22f6c5eb85c38dde15d21d6c5c90b3501fe2af855b00fe170c1d656278abe156c2ae855918060f345ef56258dd615d2630c4c318c1588e8eb83baac43021c012561f8102021c3e5561d8ab6157407a8482ac3703fc012561980aa0f12b0bc6ed073d5856014806aac2700b404f80c10fd15846371856ca97f06cca5f5171a70e45c2b07c1b52a9d57fe30d940aabfb0e1431d86d2a643024499050afa15e07e2afcc64109c54b1e30982a8867b19840a4924b258e0cf2afbcf4f1e7e104c7a340b9817207da30ac5430a5a297a308c6150c221b4aafac0b504f1430e861867cabe7182c30486d2abe3195ca7e51dd8cd20d5a31bc0ab23b918d631b86350b3557be2ef859a8bff179423585fea90b1914a4255e78a9615d2af1c3cd22ae064c22d55df85223b12aecc6f128b557462db8662ab97075c77355c9898a0efaadfc63909c5127624e851eab7b1bbcad9c4750ae92a16ad98a8512f60a1455855b5abde572a1c7c5e5071d16c62d886d2ab6756cc148828712d156ce53f828912dd56c63778578ab3f2acc4be829115cd56560e3827cab2706bca3253fda7fa134aac6c1af072552f6a5e867aab0711ac91b53b986d21b6c9dc930cab031744200550faa1e43b2a42c13325d243ac2da9484aafb3f8c7f6842b1fdd48a637790e4871f1b94914838eaaf316242e391490b7d55c6105943caad30fcc2f286d70bba14b432e85f90fa61dbc3d085052acf05dc21f556593ea281c14389faaac305740b08efe97272e4cab055538dc61b645e5554985065522a1bc5350a4628f295fcae50a6228125e1cbc3257d00ae0159436a1630404858530585124c12a26c5cf289955460d495f2891b18f424654bb8cce52eaa60c303298153ee31e94faa48b17a4922543d8b3e50f2a56c6ef23d551ce32294ac8b6b16d4a3954418b9a510230bc12d0c2d13f62ad84fc8f47157c3d1526b88e249aaa9dd53b0d3d3b2e765908fa11e1084214840f1d615516aa29547aa8e10842148e94aa8f3a6c2179048aa8b417c82784231d41550e2079046aa7b10b420f8e9a972f2e5c5fd492b925613dc2778922aa774d6c12e553581c60972a94c5cd0801423ea9484110846423aa94ceb908163b1aa8dd53f15c551dea3b8bf8aa172eac51c85291751542601e9508a3cf479c1c654f380b24e12a74c6c30d921394a70c18b0a355366297853917e95346047851302a9533e737840b1cd95236213842d1ff94fd6a46846d27e952e613f828d16552c7e13f8b1ea96b11ec0754a9d828e051454e54a18162039aa43c5af03e517ee2fd8ec4a8ef13cca5c546d824a049c5b44bc3978609fc1468b3e9a9b35345e251e38dc6478c2ff52bfa57e2abaa35c4f729a1305e60b8ec4a8d313a456854538dc6514c2b6544d8b5e5132893cfc5224e39423eac46317d117ee3ea85faa8cb480460bc7d5182d46ee8dd93a6a85707240e28254a84b2a0455482871591500ea32806aa7c7249c276893ca7830a0c146888490e721cc27688769c07083470153af9c92102c2108e4a9f87102c7e153858b5e07d2991cfa1082a3e6a980c4c323894bfe09d8f0697872f0c1418b14a57f2b841438a82a1ab0d7486a51ef955e28141ae8a9ea39f17ac88a95a4a32f11348974faf80aa014c7d7516d8c32579a8b1c35d11a5454620784211ff544de2e785f4a0f306ac83c51298dca458c90150d5828a4ea25a7c303169d4236aa19476a0f306b4ac14c1f983e56ca837c1470a52500a3fcc8b7120a217446989330c6214bc3fc4ec58dca0e526a6c4ef1769307e18a9534982f1b942ff45fb8dca17ea5f9c13b1e2d2e5e2768bf2972b1f5490040e98306064c0744b8f971e107c2069068971f41e4205906e8cff197c0a2867e971b08b41b9825496e70254129467fa9d219fa5b8c3b700260ec40118b6d822e134a5b5c7970f792cc692f912924b12bce97a855094330534acf4a0d88da2fb23aac3690eaa54b24d7c41720a926a62d694b4934314dc2b640cb92ce032c4e0499d8b9a1114200499b92be55c41b695e2932b1b4436785cf047a4bfc044819c8edb0dec31882fb05321ad43b0876d02eb50ac0ba833a92bf57c414889948eb706c43ad47ef9d8a42343f78431085a423a3b5d4a7249513fe27f87788ecb12f401182aa8eb7026429c91ee8eab150c86a4449824a547a1d2ce9b018e38c21a0c4ef177509960e481c504a507861b689c0819f015c0f04093a7821b0c35d86c90126) (q (ReplayFast.packedGroup 6 0x2f5c9748b5d0d5a05cc0be86a7185a33e431c8be926321f8c3ed84f50e321f5c5e8814109160ffc086803b09a614842a48beb181a19e267cc55f0ab229342ae8bd70ab62f7c2ab84e32622060c0c9819517a2044427a8be90cae43a4a848cae985b0c0c18096489857157c2ac855d17ae156c5ef86410b6e4c44613cbe909ea2f42609c5910c513036214842118f530266138b69085258fa5b4c13b18bd1856b1a83ad0a390f5e968867c86270c4cb28855d16d2156449189250c2a0f5c18986bb08be302c23889db0166471a602c6b12786545a5b4c61506261bac35b845f16d2151496d857707f606042f0851b098a50225b4c31308a31bac2284ad186d61aca498c1b507391856189855b0aba156422f86152bc6300a30ac93106261bac30a46b18d6205cc35385f719f124c6b2883128a8306dc2bb444f862a0c0c5a943d786260f5c3758541089e1852359c67d24aa545a1ebc5590a82156c22f83130d721aec306855d07ae300a2a0c60d06261adc35c855d0ab2150499b851b0302062c359893109c22fbc530853f1b8612bc2568ccf0f523612498c31308be1adc30685410fe3146c0c085768d67117c2bb861f0c1e1ae42ae8559091a303c5308b890a860db46a38d7105320ddc5b4839905d9150622f83130c1e148434785410a8a132c30e95e30d5a05e40b9855d0ab2303c5308c0d06da461c3fa872302d2059c21184291a72359c6c582bb049a33b22a0c3130d1e1554189868f08a31bbc315444f8626183435d86b908be0f5e1e6963908b50c4e22f831308a218341eb83cd2c750f5e22f844f07ae4994189445188be0c4c227854124861acc2ab855908a22454245965a8a830edc1da83b329dd1146a058c132c8258d42cd83fb0f96066460486d2889f0f5c18992430d66156c2ac845f267a2fd21ebc313079a0c4c22f83d70c1a30121ebc45f0ab6490c2ac83d7126624c418986b317ea502c22d8193089e3014afc84c5075a5022227d2430ab2156c1eb893112660c4c22f844f2c761154306940a889f0f3418943d78626117c1eb83cd25890f5e18992430d66155c2ac83d7031a0664228844f2be65964360851b09162454b2e43d78626117c1eb86c31a050f5e22f831307ae0ed492186b30aae15642a083cd08b653a42458513122a1fc22a0c60d0a36062c0c796312be50c4e92186b30ab615742ac845f180624944918bef06261504607861f0cce502c96c83fb0b362b441e7845a95a315642ae9243124a248c3598bef0a82303c30f855b1806117c189866728164b641fd859b0aae0664a164541a48615742ac8c0b0cea0c4c3598bef0ab6300c22f847113b602cc56892d7098a1502568d2430ab215741898c2b181617745688675124624942ad8c030aae0fec22685e1185a57cc2cd4c2b8ab21574605847113b6177433a855b1806117cad283fb0bc2372c2a18a6095a315642ae845f0bde11c44ed83cf2c651fc6b1a859b07f61472189d2430aba15643598bef0ab6300c5308549181e132c2908923124a1ab4353845f18161774238867913b61fc43fa80b30fba1c8c2a083fb221e2b4418994170c3a18d4a05935918550c4e35886a70aba1564325831305e6516c5da510f82f205cc2ae85592c1e01dc5da836b221d490e22f92432cae59942a295e70c295996b2b86b30aba2fc423891eb139d595e22f90e503060614903533d8982596a932c5072cb51ace27a86b2984f3354214842118c64d6c65c49e186ee155499b49d982a619cc1a944b59b8e12d46c546b38d662764a0b85590aba29842ae855913c22ed41c0811109521ab40bc81730d4e046c6139265181d309e2ae8559124624942ad8c030aae199caff95fd0da62da432782f9195d2786088855d0ab2248c492855b180612a4356855702f205cc3539265181e199caff811b060e309c657864f0da52766359855b02e61a9c2ae845f0afa15d48f4852113c22ecc52f89d9013205b6183816c93c3148435985472cae2782965d2cb2679595e35986ad02f205cc353855d24ca4ee451d49e18aba2782932c36d05a130661b582d08d67117c35981850326595c93290e50ab6156460c96638c72455a932c6b3032612a4324926522ad59862118c94acaf1accb2b96590c7206642ab95f32cbf12a43134cf9872a33e4325565d876a117cb204c098d82136460456598332064c2ab845f0da60f34272851108a9595e35981930d92114c2715409acae5022b2ac97908e22b82615c5572cae30ac369850b281336142108dca985730ac2108c2c8a83117c3e596552b0a5022168c54125960b42b2bc41f084a362a1ebc5ef07ae116a359c45f0d66595cb2c860d2cb70f3460256598d9212a41e694c6acaf117c68143ad876a0eb2359c45f0d66340e1e6845a8d67117c681860d0d9254142f585ef0d66166ab25d655281336c42058d8a9a071b2460284e1089a5022359c5eb0bde1b24254845f0022071ca8183bf0d6615d48f490e50a8e57140c1958509c6113476546b3838e17cc2f7855908be24f444a88b508e20f3441683ef00ee448c43b830103ae340a189c6b302e60c4cb255655881e10846bd56538a8a4bd40c18576aca3117caf1c6bb0d72578a609c58b0b1e0f5cb2049e193c211c4609564f829a0092b26c4dd0c72591ab25c28d0bf5592655d85bd17d1591e27a8be887ff) (ReplayFast.packedGroup 6 0x1d262c685be8e8b163c2df473d8b2a17822c9c5930bc11c260e495948b0343ac8624229a5d216d4a394227870a04ac88b81dd8c760bb203ec57b07060e141c38d1f0452343c3ed870918f24d1c69b8581188e081403e824b1aca0cbc5768a7d059208746a8407d9a3e15ec2c08c47040a014c9a38d3700fa36241148d0f0b821f6c675859f005a06f439987430e76089c14c81dc8b03160468f82290fb60e0c1c3873d0e9208843a28a7c8e9333ac9a38d37056635423a2c229268e34dc68f87db070a0e1c14c8a7a8e7b160438493471a6e31e468f82290fb6343c1c183870496087c6b2832f14f9160668f857b03fa1602384c22900fa347c2bd809504ae1c241029421188d1c261148d0f00fa362468f87db28721d2438480950af61cf46238c2f00a64dfa39ec2291a1e01f46c48d1f0fb650e43a2873d0af64ec43f44581a84233aa114c38707064dbc6bc807d1b1208a420e8c788453091412093471aca4e5c675407d80fa347c1148243049e343c3ed937518f215ec1c18385070e0cbc57682c91aa208748a38cb702b6283a114c07d273233aa03ecd1f0af635941238d0f0fb601f46238053040a09441268c79185e1604675407d9a3e3594123857b04a2093463c8ceb00fa00c411480570fd30f946ba42299a1e15ec3ed81fd04511f6e2bd82611a1d1f661dc87ff0846107c76746b1807a0472356d5611ca6057c73f44398d5a10e49e893b3192210a46e644399b5a10e46e6840f0d5910e621c8cfb049e1ab42088c908d5b36ec1f38d87087233ec3568dad0d623734127841719211ac63568dad07ce10546c346ad87ce361c9e893b3192210bc6e644398fb2361c35687d91b0e1ac41f38dbb27a236b485583df1b3610e43ed84d71b8a131c09d8cd08fb715842b2856726d51f663ed8c5b0fb2168401c86b10ac2159c3f88dbb08fa0304695820b0fd11fc62b1856708161fc23edc3ed0ace1ac42b187db0fe344f46d647db881636ea358cc910d6236b420b8d8708220f9c6dd47d98aca159c02980551a111ac69d98dcd085210bc6dd83e71b0d1ab61f58c5a8d4f11b4b084585808e027a2c0c07b045316142c0857f03bf077c1144585837a185439985850e8608a230ad393037915ce0878a0682eb0bec14c86310cbe1b540ba87d90c9505d63ac876302e9155e0c19124889f18e426e43138c3a166a0bec3870be21b4a0b9c17d08be113c30a817302f3309c2bb857503021bbc5c0860d098a188a0b9c45f02fa1854613857d06261ab42af817902e61a9c2ae854517d2113c0be86150a8a0efc006831308be155c87287db0d721adc2c8860d080a49d22abc44f02fa18542a283bf00820044006935b0f520ec418985570302060c0c38573234a3024b1a93a70a3e18349c0859b0c7217143694615889e1ac4265935b077e1ea402086150d2e302230ac44f0d62132c22f86a702e605e42ad855f0d5a0c4c0be83bf00821ea49ad857d173a2f943f8922927123022227c45f02fa15f418986ad0abe156c0bc81730d4e157430a8bd5173a1ac447c8be50fe248a45f1844f271223f4b25444f8a4215f45ce84c121d6292c2278ad091fb0c4c200913d0b92303247cc3130d2e592c89e8c0c8fe3292c0db89c70a420dac04c83d68d63157c189855b08be05f42be8b9d0d5a05cc35385770aea06dc52586ef0dd6271c5f18be117ca0a4418a836b0d620e5230ac45f02fa0c4c2af855d0c2a162c3ed81830fe2469452447f1a34a117c0be8c270afa0c4c356855f02f205cc353855d17362f741b58c19179e15145ed8315180a2f62358c6b12785185622f817d184e15f418986ad0abe05e40b986a70aba1854305860d11f22e6c52488fd0a8a1fc247cc60902fa117cb2988f891fb2f7460c8bce91f31824306860b0b22117c0be8c2706265914270818b0a3e44b49c48c0c8c2b117c0be8c270afa0c4c356855f02f205cc353855d17d6185447e890d109a236c2458c1911f1185622f855d0d4e05cc0bc855f0d5a0c4c0be8beb076e1f6c0c08c272c6a166c4ad85450c2a5022613c6eb0a8e15d24adc45f0aba1a9c0b981790abe1ab4189817d17d61f6c0c3857d0aae188c37785750a0e256cb2585c50da618e45e78b9b18322f724adc17d036e0c4c2af895b08e2293a5f5c7db030215f45ae8b810a8a188cb228be9979e2e6c5ee8c1914912e0628d86b70ae92d762a381208fb743942bb92290d1e1514311417d8626157c2ae855917ae29340be83d30fb61f8e2af855917a229340888c270cae16f455d811b061632ba3edc55f0ab615645ef855d17ae05e40b986a7091643ac5ae87db0c3e18742468beb17d2062c087836d2632444c3f1852125bd1f6e2ac855f120624142cd855d17ae156c5ef848b21d62d74b1a86ad0d4e30b46148be926321f643ed87590fae530414b8c2b02a60a645c04c2b920a240cb1a851f0a364684290854906ae2fac5c083650cf930a624585570c72195c97a8c29031643a42e6851e984f157c2ac8c26981b3034b308d8a8e330544b274679807658820bec31302fa157c2ac855b17be15745eb8903120a1c645e886792c8d1c661de83fe8cf315642af855d17ae4ba45ae8c2d149a156c5ef86392b7e4c440968bd1022219e432b8cae8cf3012c08c417d8626157c2ad855917be2414481845f185658d41f780670aba))))) (q (q (q (ReplayFast.packedGroup 6 0x117447d543987620ed43f7488b87660ed405180a51115505e27b84ed282e247431c8910a8130ecc1db8125024e5022a0bc4ed2a0a244286cc0bd21b150264578d8f1221222e47d90d91115500e9e2911d020a04829f7c31b073d4f4618d863b05da060c88d53c388da17748f153a9a18a4b8a9ced44b29014e66a249446a72f003c0068154a7270a4455746118da6144430846938d261a243694af395e615529c7c1b52235184630884a492eb25d4570538993f2282c0ba89f6a42f069c29491aa9f23366c7654eb18a4a14e42998a549b5f10bc20b8dae9cdb14ec0d39216806300c473680331f2100c601880391d610d162e98345047936a621684171b514dfe0db9228a6eb21e4434828710e12a3618382f9151925d64bc828915050f4e1d983d3271e25d29b5c5c50b8e1b4a99ec4f7150d37166e283a2a4a31684928531987a64c263229502a5e7183431452df93e20a2c5e552db851a26d2968d1830b36172c13c44f189e24b4283ecbc709da2eea5c7cb8f20fa41ac2168ea8a5b317142e591fca5af2b8c27a8ac6a5a313dc5654f9f88b20cb27ccd2c51f32102c7cf52c58842103c7c85255a5c655ac92a52a392c60a1450e5279821243aa93ac5770aea499e0c286bb04f1499620a9054a4ab437c13b524f846209525abc2f916ad490e2768bf8a3ff13cc60551d3891e471e0968974a30b183425251739d96024412b43fd816e0ff288bc61b0b35444e239949aa21f06dc07650a7a14e3e8a819cfa309ea56d2816c2f915f140a6acf9029051e0a344df502993de0a2c5e4502593a640945645027a5c6437a812c28b17593f36147829115513e861b68b7e9f37281427b8a089edf51aca8d4eb9950e0a244be4b57860e2d5a74cd3ef1fa939de2148e769cff25d41934e038c760bc26e6d4b9161e0a0c5d64dbb943215421d5c591075536b61d983d329f11f7e3ef8dbb1b5937160c2827a9b770a0413f89bc9b5b263c1458b169b4713dc4f44d9b816602b4202449b87660f4c09684e10936166a6c4c6b92a4d361e30683ac9aeb0974042825487fb0ff43e54d658d2e4d6269dc6970bc1337e058827a92eb18e42704743834e14a42b6473588da14e48f1470788c655a237bc64529b9160623b9632890b08d43388356875708c4873422b890a10bc2c08f6f1fb608ac2cf8485085e0eac71180c7214a04fc7da8217203116061158485085e160410e90188b0310bc24283ab027e388a1d5c42f085212141f69028865b16048dc422b890a10bc214902907da388c1f09025083a409c218902d045617540489435205604ec78790df086e015426b83c50f221ce46b88f9d1b0e451c7da8d651edd08ae242842f1f9a3f6c242842f085240a41f0902507da388c02a8029018e08ac6c4806a84571214217842920520fb471183e1204a015439a8fb50b5601ec0e083ab00521c1c03e8d3b086240b420e90270e0a1d0c37b8d75287208ac079825f065a07d402f805b033a14340aa4735818e00a439a4707885e10a42429029086240b420e90271fb60fb41f08e23204a00a4063805519be25d47e687071f6a1cd6102940319991c1e2178485083a409c218902d085240a47ed83ed1c46031c66f897507c2409402a80290bb202546cd8da32032083c03587070e6a55c48a38f6e9b47368c12b4d9b890a10bc214902907da388c09d8f0e92eb0f8481283ed1c46060c2ea809121be50d423b902b09be135c4ba8d89840a083c7da90190b56448a66fc485085e10a481483e1204a0fb471180551fb6031c0148431205a107481381fb00d61c1438387430df21cd4ab88f6f042a3ed46668cdf01223f326c3c07d1a7643a48d44cdfa1f20f1c26b843719be40aa695c4c11a5535e62038447273935d620e842f090a409c00a809103ea3f3412f94389ae317442858406888f4c848ef84028117022c22384029acb0804a1e4d5189ae409269bc50b2b011216242842908620f9c81991cd1e251216214813b1a6d0ebe1d7805509ae00243d584849a8f003c1df4d3787d60f9c7124d2b8c1a141c252415782ae034268fd1ff01a91c9e09287272981343e0d1809924cd1a061b686809a130d749014d03828a0d940b44cfb8a62529267cccf912fe0a4455a4cf9851a0a3c4e04ceba2e61892668c4cb29f933361309438945728d4b068a2a996f141c67f4caf84820762648c37507450cde984833698f3159493c4c678c260aba62dc6d72309141629f951482e30a44235946482930fcc3308149249614143d981710f3e10fa623c145066d30be099864521da0bc40f1832a985b132c1df4c2b80aa08142d1806b27e24bca06dc03d2c35035606a817101b530a62bd8c37040a337260cc6db028e14c49d44c0d814a560a282c56d254614123c4c4150f113026354833a980b028c06b4beb8cd245a25f4c3610eb711bc3ad4be586ea585a5f1c46f293526ae36b89aa97c3162c314417586c605d25eec53722c92f6e14781d70146179c3f6924f01b12f660ff82011c252f3e7018fa897371b0c36786bb285a448a5c0c427084a3ae2576caed23a63e6a576c41108463e42568c6c929e60bba4e3c5c9080d26be6668c6692b7256c74a8e9b08163a624adc95b20921044823495b884626ba3ecc4210fb123f639e957e91f3108c2178fa08fe31f6c2f047e986222f223edc5890b7d) (ReplayFast.packedGroup 6 0x165c01183b5076e233c1568621248224bc490865d277205bc429810f034253ac36c91b51249233e42980230026043c08b8f0b061616f443a48c99d1a105c80d48c587620ecc1db8d51205522a6277891c913712a4443c59727b5212e0c886d2907f18ec17544898aba156c244481b8742307a3f5c6f122a51ebe0118013022d1e76011801302311986378839e8a0b08540fb44fb8d36134a273d0ef0775033e2d180ce82df13ec0b782af87660ed4157416f8f3a239c0b788f70cc2062ca7c854911be141447583b3076e139ca35479d8a0a557446e88eb0292221c29283f324ee1e743cd87af0f76212c291c7c50d421d0a282c4fb02de492447b44fba9d2206ca5c816f11ee141447582f711ce052444d83b5076e148c74184fb1d0d148e28288eb0a46052444d8e888a4705bc47b82f711ce052444d88ef110e206c05185210a96212c46f84710346051c06b870f0e3a4a92282c8ef1036052444385050a425374867450591de05bc47b94f92872239c2ec85050a4613dc46f862111e519861da83b72c6d05be0b7884a8a0b052444385e71036226c0d8847323c505be0b786610a0a23ba330c8eb034e1b642a18149110e0ed41db88dd2aba15b43dd87bd0f361c743eb92772436239c92088c51a06107499f45058292221c1d983b5260a206c157c4772b4905be0a4888707660ed41db816f06ca2314920850511ba23bc98282af1035141647385430292221c1f991450f661e7c93b846311dd05be4778149110e0ecc1da9305103605bc46e82af88f256920b7c149110e4c1440d85e70dae150c1da83b70abe48344739241118a26ac3f5872f115252b44794149855e052428283b7076a05bc92088e7109623dc1b6944b11ba4834477416f855e0524282884b11ee0db41bb866102920abc28288f7289623742c988ef0bba118c0b74661855e052428288c511ee212ca2588eb2aba526a282c505036a0e8c2cb86f10c4914160da80190b1a10ec994911b03ee515412290ff07da456a21dc5970c490526157940d11de052447394f9076a0edc2a488df0a424904462884b087623ac0d386a70f7a1c742824149909610ec4758529034e05242ec944b11ba557447785e528a510ee92482ae82930abc924814885ef151ca7c414991d6512c46e8461109614e415782f7118a069c47785e50dc61a9c3de871d0292239ca7c85492a2a237a17bc0b10b2e008c009822d06e62e3413a84b321ae078c15542af9d8e2e3c157843b0cc22184a25884f08d60b1c00c858d0026232486b81f7107e0a3c17b88cf1f523fa47ae83ed17b1233e2c691229193165c464831f10c613dc27a885d10a2152c31248c9a36a217427b85bd10c522b60d4806927f521be36e886e88770abc21d8ec6914b1c443e0856c90df029423585e5051e476a3fac2df03ed10ee2cb802325760ab442293d110c621141d983b71b1e13bc42942af9d8e2e3c33085212896165c01183b3076e068c21d92bb055e0ab44378ec1115a22942af80a506c6043c1bd81450cbe059c38d87230e061fd40918127230e22cc45e863909c921be2cb8ebd11810abe95d866128960aba38fc4f709da242ca2488fe855f008c2cb82c7055e1c7c48788d90abe4cb238fc125034614841da83b729e623242af80a506da043c17c95090286051c467851f0cb61c7c04c816a8e3f1c7c39187170fea05048c3806911ae16f44375509824a0df49138a6aa9e7068c29095ea9d83165c01182ad1d7b4f443124689a936233221dc01f0026027c7638b8f0dda0dd41d181812576205c330852128960ec41d983b5076e11f4a7980991d963aa475e8ec10bb21a2428f843b06c2232221dc1a307e610ec49b94531265205e1ba91608cc35424417916106b220cca25881f25760dd440488171076051433086d72a3a208ca8fc1a105a154762a2920d105554264198809034e512c40f85210bca1b8c233856d0f7a1f0c38e9509106e1bc4a25881f0abe0ecc1db92bb102e0dec0a286610f9218b4a8d93ef0746204c0c1863309ca209aa8dc35914d5542637185211012069ca25881f08ce15b43e185e50abe0ecc1db92bb102e0dec33087c90c6218bc4098d8f104d19861da83b70cb6197c330883b10561bb41ba951d0a3d540ea8189430dc6252aa81c6dd0dbe24fa84dc41521352e3e763801f0026027c5c754f9876a0edc9d654f388de11944824b8fa8960ec41da92bb0fde2e3c2c9532d8532219c0118013022e049408782f92a3e3bea5c7c3b50dda0dd46489161030211f497294f3171e233c464932d11a52e3e1d883b506c22e3aa79c3b5109e21749968856a9df1bb41b8951d09794a2690992890f8953a600f8013013d238e04c8d0291530ecc1db86310c5e22a46c788e2a9bb206ca5cc09910953b1e477944b11ba3b1c475847d103606c42f2846b003e0ec400983b51096027c29c8ecb0bb2514a763c81b11ba23bc00f8013076a0edc0d48ec71096027ca5c88e70cce151c28b54b9903602642f2846b014a0ecc1da83b707e6051c64087a30246049ca35c4df11c53b1e46e88ef11ee164c36b85dd1036007c00983b5076e212c04f85430132489476388c507e651aaa52c71301a94cfe1b2933ea9030264868544b8be6512aa35d24111cd512e1d983b5017a1172a24c6392a09511e0c08578a87b0ecc1da85e30bca)) (q (ReplayFast.packedGroup 6 0x14840e180a7127624dc8f5882b02934c1492981491125070e1d995050d920ed41db84df0326117435c8909121e47ac054c81f260a494c0a48888814f068422f837d08f60ec41da83f30062051c2ad83a700121ecc3db879f0ef61cac90d80a5101e20dca9988968013051c0e187c50a021aac07b934d0f461eac05380a900111cc625489aa887710ec27b885c88775124431411f90a610ec492811f122213d449694ad104e227c23a89290b1b23fc235858d03460264398458d85220a242c647318bca029462d80d7125e1c3417b879b12420fcc909443b823e13cc488411f88761a6c08f892d0f3a24bc36a83590a42151442989210cba051c39892cb104d1cc649783b1076a24a42c9920d1d9611e447f411f88761a6c49783590e622494377854510a6047c490473188761a6c1ebc92f06b2214c0d686d90a420ed41db810f29d6248492088cd028a197ca4d867f08520f5a21dc43b110224ba21dc7310cea10ea440c731125a152c3ce473190a61484324888102de22bc398892e915f0dac087930d253a23ba440c6490e6224bcadb88808e63152c3988924910322048b08924910319d41c488530a420ed41db8569115e220459888cd105f49042a845238de20e8a00cc5230032214c00c882f111f13b442e482f905e21d23acc3b3076a0edc3ac487589d22142417c3b3076a0edc2a5854510ae219c2778863295a227c23a88610b26213c2ee83f30eb3427c26b90988033006427780190a461d643cec4f712491d663ac892f0a9613d4488475987620ed433a8759104e164c23d8eca8eb324a498292530b1b052444740198a461e744178759125a1bbc00c89110a961514497892106da047e08f88ff241a24a208fd44b296e223c4139305125100662cb80230032163400984a9023e0d9c0a4816f111e45ac18f831b023221d40fb88b30556237a08fc4a900460ec40098b8f1a1e047c7934759905e1e743ac88bb118a0d9c0b748c58b2e008c009916b023e2314155831b09d22472462c8dd0586231245dc759105e148c3ce854b06ce05bc8b5836d0b2e008c009894f0636045c15588ce8eb31e743ac88d91175343e0118013076e12a472d482f8a4620bc7028d0e9cb72e3c256811f1e5d38162748d51a82e245a687c91109e624925c7c3b1076e2e3625784bb20d920be2918521076a0edc4178b8d124a24849208549119a24bc32f93330db20d948614b8d905e1e741d983b7171a22ec5c784d71cd60b0c2678e5a971f39c416184cf1cbd2e365c78b8c983f422c26b9082971f056c2cb802307660ed41db8c1f09ae133c46e8edb06ce0af415582ad02de2e3c78d4c1f899e056c2cb8023076a0edc46e8ee106ce0af415582ad02de3c845c7d241063624e25c6c75911b3105c1d883b3076e236247bc3b107660ed41db893324821524469894706ca1d6445d841711b341b426b9066918311c468748bd8bce0a1c23691e291770ecc1db8ea509ae3aaa45bc09902c922be0a4888f11fe0abc413892911470264867489f87620ecc1f785bd2335220623384ed125120be27c85230aa21cc431089428eb30ecc1da83b720e6135c83b473189da188449645238f3a14841d983b5076e363ca8284df289218b435c86c10d92048c0c581830326147c22e881b10260b4c3af87590ee21cc449c890b10c606840a38c4d113e05243e8894f1146250c1f984610a451cc63ce87310a4220ba398d5050c5a0ecc1db8d8f28921ae426f81831036048c40982d30eba0df40c983b50d9211740c586c10a3e228c4408857109e219c2ad865d0daa1cc42f288609147152c47b4881aa0a1ae41d983b709be060c872845f0c5a363ca24881b0246204c16987590ee21d7c3d0876f03261b240c586c10a420ecc1da845d076e147c0d088971102228c3e8916102dd228e48792771275225e0a487d12a2e0d7491688d89103228c4448893108b0fcc8a2481387660edca8286b92892363c45e84f509ee22bc45b91eb0a9622ec40988451182494c98281491101206e179881a8a471f0c3b78522905f0ecc1db84df03260ed4a8286c908ba062c360851f1b1e13dc42e88b7126624140d0814706fa53042ad87270ebe0294055876f105e225c925922f11a523de47b89ab87660edc26f8193076a5414364845d03161b0428f86b92892008c00984f509e624e4485894323d604644318837022202641f98e5c91ef0ecc1db84df03160ed4a8286c10a3e064c35c94491b1e22bc48e891306fa505c2ad891723d6214441181a1028e222c393479d8f3a226ea24887d8d3610ea3cec89b10fa23dc48e89110f3a0ecc1db9417122e52b44288823021e026472f84d71cb523de44d887d09de2442477c3b5076e46c447788cd24822482479c20b03fa3812477c1a5028e059a43ec87d0b2e1a6c475c6570c49239e32e86db0cf9237e0878ee8919f219c497810f11b9232632e93b8918b0ecc1db8f7509ae3dc243ec5970d36189446784ed0f5e21f446288c911bb0ecc1db8f1509ae3c42464c3b5027a232243ec5970d36148401183b5076e0ab4920887d021e215c433885d0cba4ee446e487d876e0ed42cb8023055a490434d83590a4221f442e8933128e0684a7586d7127d21f62cb869b0c4a0ec41da88df0b7a164c43e830b216d237e1ac88dd261a0c1c8d648dda36a05ba467c3590a42) (q (ReplayFast.packedGroup 6 0xe0400890e0837f20142cc81cb038a00740e380111e623c3476b8eed1ae21894616829d05363cac18f8f2707ea0fdc43480390b4206fa395c1530e551d9e3b384ad095e3c623b3cf210976412a3b2c5f32ad51d7e2d5821923291d6600495d08e9306cc23385e50a011d0e0439238852b01542d1820505291cc63d487ee8d5b1ab48d9472b8396072433983568e4b06940d188188e3f571413246b38fbe2a12344c51f0a32199c2aa45979d063fec217900a8b2740947e692db12e516360d5838c8a031b949dd443b83ca56721ebc31f17c90ede2998800876b2f645e743b38c760bba1d8d0150f1240221d3c931013d0c0ea0c907b20e2104c84042f7862a05c60d595de82df043c83741498dda516a011c7a10ede118c1f99567241d00661b291ae80272bdc3de400980460ec400983b7001200640a48b6d282d0526279801987660edc00c84df03060024a8286b90af2512401183b10026250c27a8b6d1aa10466a72876680631bb4648401f8bca05c200cc00900460ec400983b716da0064429800900460ec400983b7122204640888f4d1e7a12ac79d4019801200645b88e050f2a1bbca5695bd02de15e42ba81ab06f206040c2845f25ca13a409388511236244c41188fb287a222c0a394f4803300241d883b700321ebc269401989d222a2004c149003213b4004801f0026027c0188149003213bc4a1893f1c0a0bdc2ee8621128d0bde01881490032002444781a11c0a025429083b5076e0bdc920854911a6251c36b922485ef00c40a480190012223c0d080950a421544a06816f0dca05b2018c0310012007c009809f07620ecc23d82f707dd0abe7f18fe7082a3fba0a4c89b2a0a1b041da83b70766137c0c5851f1b1e002400f8013013e05242a883a7055e0c0a1d3c5970ec90abea248149003e0024009809f2a06117c44d95050d72454c83c816f07660edc26f81831b1e206c04a8521055e1de41c891a309ee458c42e42af8f861c8c2b682ae860751241d983b709be548c17bc0770e910abe42e926311a5052600495050d72007c0098148803300640b782af06ea00640b782af0dda002400f801322a6027a157c009003e004c04f892f05ee249442983b5076e0abc47f855108c2490434442f7803205bc004801f00261bcc0a4d1eb013d00660a480191249052642981ab0012025429086e702d9006600c80318012007c00994ad013d006600480950a4224b4370830900320bdc4299601124100664968009012a1484497885306d20c2437083b5076e069494f86b30286051c32d851f1241002600c84f7006200640a480090026070e2de90d6829313b4496403180620064290859700460ecc1da83b71b1e541426f9449102618b435c86c10d92048c0c581830326147c40d845d09ee1c7c49c82ab06a6235c14c82d30ebe1dbc92540318062221a08fc0b308b900c643e94490012093400c862100620f5a00cc11f0032217408f80190292249401880090386093447b84f90aa1070e08f80190292249434b80308293047c00c83b3076a0edc6c7950509be512440986b90d821b240c581830326250c181851f08ba24cc482814907e6251c42e802300260ed408b8c91021e0c9478e41498cea047c00c83b32a0a0ed41db84df0d82062c28f8550803300642a2854b001214842cb801321ae1894a249507125e2484464816e823f047c00c8149289252b4413889f125211d42c6885282930ecc1da83b702922444a8284df1026502435c86c10d92062c0c1819306fa43948f5851f08ba117c4118913123623ec0d4888b287a0fcc28087a3028e070a0a4c4f5135624b208fc9171c0a2494a2484f51285002600480310d2e164a054c25d04ae0dbc11e40a78dca0a1c300403187620ecc1db8031014e02a420e811f1d6900c61d983b700621d6420b8ecd09ae3afa08fc4d71d5d02a61d883b3076a0edc60f40a7885e105408f403187620ecc1db909509ae421a00cc4ef003252b444f845f08ea00c42a585450b26029c42789090152243a053c0a7105620cc41d83f30bba1d62053c0a707e61d6408f809910c21774433411f87660ed41db8ebb09ae3b0a053c8571276052449b4031824e13a42ae8521076a0edc48d8875104623ec0d18099014a1794018891324820bdc465891f06f6051491388e28063051c1f98c810f450066274891d0a96151449c894f07620ed42c9894b1d96177423a875907e6242a004c3b3023e541436483b5076e137c0c9845d03161b0428f881306fa048ca248d8f003214841d383b1014e540c398843b03421c944a189391216252c236874307e61eec01887ad00111c960d083b5076e147c14b83a7076213dc4998905127e051c1f984630bca00c400487f90f6e0d4c392951a814f047c05381c32a0a1ae41d983b709be060c872845f0d920ed40c9845d03161b0428f881306fa18b48f58857109e218443388090ab60fcc36b85e50cba02943e487a1242514061d995050d920ed41db84df032611740c586c10a3e244c47d891b0e0e247a0e1c54b0e622142053c11f2a0a1ae41d983b709be060c872845f0d920ed40c9845d03161b0428f881306fa048c0d08731014e152c48988fb1236051c1f9943d0f4647ac0528822814f047c00c87312a0a1ae41d983b709be060c872818b076a1b0428f819302461b2440994491b1e) (ReplayFast.packedGroup 6 0x72c0e386f70f5652620d9c1b30252217c2f382870e1105a613281690ab209940e581c702520dfca1585d9065e09fc0d991fb0ef205fc09182e905e218ec195470988da5192197c129109223b40d385e705061cd20b4c12904be21c49ba816884cb1c2429a874481c70fd4071928f0e3d05a641e87ab10f1038e071812904be07140e482550bb205a4424887111d223b40d393c10bce1cd20b4c1c5039209542ec80e3105604a40e38169106606cc1ae885f0efa20f42f3846d1eb23e9c0ff8c1682d3038c415812904be072442d8bc306ba3f1a071c82b0252072407188e910b60d747e382871279038e415871f038a07241328255012a038c42488ed028a069c29c86a70f7a1c741b0816881c7176409481c5038e06cc419835d10be179c143846d065e305c071953690670fd409481c91f8e0a1c42f85390d2e3f4a415c1cb03920fd4259884711a2072c0e483f50966209e46181a7039607241fa84b30252071412a85d911aa14e445e48218ef20e32409c53114d5203e36d958d24c2201a402c1cb038e0c7441f47c98252072c0e381c91f963f641308fb28f3b06ac0d688e88efb04a413f883c8edb0a0c47645358396071c29a43f5838a07241fa47098396071c18c82eb05d21ae40c183a08c670c7c33042d1828a0b4229ac31b107d06fe04a879c825306fc0e381c928aa04a227ec53910bd11a635d929488cf072c0e386f7107e24aa220c275066b1aec0c29124859b3b9415a8f76825304a40df88050f9211f2094c1bf066a04a4a7f8467104e11a44184129866a204c0df81290396071c0e494ff268209d440586c90d8602840c6818503264b841ab82cd265213dc41a42cd90322054408880f03660df440382f505320514a5f92fd0a6a14a4412882125ea20a2094c129066a204c0df81cb038e07249a082750d761b0c0c6818506ae0b34436887107460dd441e949b10f50b360df833502520b3427b85bd11e10b369a081c9038e09d40c286bb07464ca42cc83750c4904a619a8559037e20140e381c90dce1c240948291088247ec3b6934104ea1b242f180a125c20b344554441837e0cd4384812905220cbe0e581c91fba0cbc7e44129904e04a41ae885e825302940d881c703924d0413a86c90bc61b0c0c6819325c222e417f86e706f21df4a5f87790a421e84220843f07820fc4271851d124e24d4319812909f91c260df83350e12072c0e381c9268209d4361955711a9209e40289068e131b9c40282910e1247dc8fd876d118e1cac480852910991db63bb87cf05224792384c805038a07241ac8709118e099412a80950bb24a6219ac7c9037e2014481881310ee24f42f2855f0396071c0e494ff268209d441684670d921aec36180a1031a06149708357116a23441be82cd11d20e8c9948359128206a436e876d05323f3c19a8726859b0df40e581c703920a4437281af1fba3f247d8833105970ccc16582cd2315204e0df880529fe209c4098467106211a44834813839606fc9a086c30392071c13a818d06ae1b2497094ff03f6071400891c32262204c147881510220a644798f729027072c41888d5102622e2413c1bf29fe07ec3e481c5038e0724008893d105a0a3c23391c32261208e0a2875a903f23a440dc4ed11c1204e14c80691c49119e3e481bf100a204c233882c90271f240df880508e611ac481480f903220541ae880688cf119c40e4709839607241a78351031a1b0c384480d903a0264426476b8ed6213443288490bba007e0d7801e8ed702640d1876b0bca02946068c5b11e91dae486925311b513fe1ac876b06e6203c27f80990346203448689011832236a407c81d107220a490688068ed7203c40e8829100e206440a852f0e4a1dac900480f89fe02640d1880d1202236c463852f0dca4352406c5e5014a303406b88e524fe1c3227fc84d10aa21242f280a507e606bc27f92009013118c238881c900b02f42f987088f9307240e381bf04ea4d040c286bb29fe57142bc87c90a9623f23fcc47118b51f260df94ff038e07249a086bb04ea06142bc95c50f92151c47e47c9837e53fc0e381c926821aec13a81850af257142a9957f038a072434e82528f5f0fcc944479d8bb255fa14ec1cb03920dcc25941bf91320a7445081bf110a16640e581c70c4a18a41b4879d112a1bbc42087af0ee21dcc3b187d70f9222443958545110615e499982990306380c43f47c98a62239a3cec79d10811ebe0df930d11091e760df888511421dbe1b487f2853b2264420879d06e61a644418145037e221414e86e50ede0254abf47ab88da14e48fb479d9082072c0e484b31106051444c829d037e221437281c504a602543b7c1bf110a069408781630e3a1dcc946429d837e22140e581c906b212cc1ad8882837f22640df879d0dc606e444a41bf837e220c4208145053a2284a06880d0ede1e740dc875b11291e7614e803111410a7642081a10f3a21fc0df8883053a57aa3d1c1c503920fdcae282528f3b072c0e386f7111a1e7418d84ef11391e760e581c70aaf0bac17486b90aad1dbe0df888306c221021fbc1c5039250341fac73d04a905060d4806902810b4e60482d2853b148429d8795112906fe420810f039607241b784b3069e06040c6819106a21adc1d0829d1142071c0c586c105e221fc420836d0e56224429881be853b)))) (q (q (ReplayFast.packedGroup 6 0x17a60d880d689ff1b8c30044fd8bba305a135c45f0b3213f413586272bce1892135c0e30dde15d434d826a89fb13f4418846f127913f6238846d10590a7609481c7257902ae055829d09fa13fc22f84650afa236a27ec29d02520a1427e80ab00420044ae28465101a045c0878e5289fb0a7427e80aa89ff1194237890289fb119442642cf8346150c471429d90622024055c0e306b204a427e80ab09fe0a2429a82cf053914d614486e30bce1e1a14ec4ff09fa0a74055812905121b8c2f385352415163629c88a28a6b04a40718535121a0dd446d45358362028c144871301ae1b8c3e1856d083647d227fc29d01c620e427f83751031149e24584de89ff02ac09484fd01c60d6414382ce853b02ac27f8807053a526c40a44ff89fa02ac09485e705122f72167d1fb0eee1f3c05340ab815609aeae288fc8157038c1ba80ab109a04a413580a309fa0a2405585e701c60d6442486e52b2648dcac687790f4210748fa426b900e02ae09484fd0bce13fc293881d105a2054055858d10721b5c167833304d50b3e09481b9059e204414c8175266620d43b493290e9a200c40542cf8396071c37b8535104a13bc41a426b828a04a4055855f01c60d640e581c70e4a20641c987790ee231343a5872f024609ac31682cf05e220422c6c1290bce038c1ac8375066644a440c452781c6149c298c01d00221a6446741bf8252028c14485e701c60d640df452789fa149c2988945076e46d2298d3050251149e09484fd0512038c1ac876a837f564c0df923689ff13f439580e306de0ccc27f429d8e5620a414e8527107113f642f8531127a038c1ac85e90b1a253433e88ed09fa47da33ec37501c5163607183590a7647dc476836f0b1917a6071833306ea0dbc4a6858da9362352298c129106216344a6853106660a048da85e910f20c7c18c88d5129205d445c4531929a20c442f85310bd2235404c81a30252028c06b870f0e3a150c68145e986de038a298c94d10be038c1ac837711da1cac36d880f126a1dcc32e85310fae19f22c6c90710be038c1b9837511aa0ccc47681451062217c0d181290bd2038c1ac83070b1a44ec3bc87130f4231343da9245024e049403480ce919f027cabf4061a62a50445cb405d80c20172466c5b70b35232e37192049193026489048c7a6ce101c2e8869e918b02ec01248c388da0b12168c65f05a122f634d860d296612f245dc48b25ea1524a8c48b3843a451a458c4c90c1a22be32b8626915713249a748a9868e0dda453c0fb022d09b62f4826c804714b42f2802291431b5c2ee8a32913f15142bc818325e91d0629b93c2898f012c07f84c70239033e3a080ce913b16ac0e3865321d257cc2e9859a9137183c9e282a9001e078c86b45b18b5a16c244cc3050589002600492d0912f002488b4895801257ba1d5c0090755036e00480da862700241894679801219e2449c0092c690ffe00483fe91230024b16471980121c6231ac0090c69223e0049246911b0024aff488b80124a4a444c00929290a8e00482a2910f0024a054885801250fa441c0092675220600492c890ff002499a41e78012079a43ec009230521de004923c90eb0024873486d8012453a434c0092285219e00490fa8cc70024331486580124372431c0092195218600490c890bb0024866485780124302012c0090049166e004859a85a71dd43b8875d0ec60b4a223d0df088e54a4afa42fd85fa22c427688b49097063c425477d8396071c701443b8dae1df2036c06d087521162968844814f179c053426384c64dd23ecc45f0fb121560fe8bd890a71b445cd471f8b321c7a35ac5990d69214637893ee893b507c614414d829a1272427c6e72aa50ff62f583fc82e705cc663484782e635fa421c17318a521060b98db8907705cc6a0483782e63572419c17319e920ae0b98c86904f05cc6de481b82e6367a402c1731b6d1f260b98d948f57002412f8129236d19fe1b2867e8eab1b6c3aa47a3834e46aa3bec28924d51db61dc93ae8e6b473cb19416d835605b238fc63f2b0d0ce60d083388e1311bca6f46b58c7e441a317c53f29b112ce1ad960c87ef0bfc98b43f5876a3d447ae82071be90ede2cc88ea866704a41998285051223b2199d46702510cc6817822b1d1d0cbe05987ca8597235423688d084cf11bc1db40e38e3e0fd492480e284cb163ca5685be84c704a413f876c83671bac934416983060bc2071c7a301c6072c0e483f5096605a44248361118505a607181cb03920fd4259816906b6211a0b4c36701c705a407181b310861e8c453812904c622e20d9c0e3039607241fa84b30366211c13287a3118509960e581c907ea12cc09488d504c70a1c3d541b385321f22071c16901c6072c0e483f5096604a41bf81c5038e234442d88b5028a1f2438f825507ee1764474893d2462069437285e7050e05cc7d58267059505a607181cb03920fd42598129038a09940b488e911a2216c49e85e7050e1b94684877b16e6072c0e386f7124615740e483f509662344094837f21aa14fc48a8621128218bc35a83330f9105a6132816901c606cc19887c88367072c0e483f5096606ca0b4c0e30252071c0b4826304ce3eaa0d9c827108d05a613281cb038e1bdc0b4942b0bb2206c40282650396071c37b81b3065e04a412f9599050e13ac493432f900a) (ReplayFast.packedGroup 6 0x67601a819c8acf06941ae9643236115962b28ac709da2b0a2b2c4f328d1158e01a90e08ac3016410c91c089430daca5f449f8eaa1f5221cc147242d0ac61f785a90b7d066e8d482f08323162c3134189843a074a01cc201037900d640e82b1094210e40c886c5007234d429886970336132c254818907ca127c2b08035058635b46b58d690f6a1684273456199ee33c467e8cef0f6a167401b84e6856306440c486c5007234d43c393f319b100e625084390336132c26784a903120f940c886c5093e0ac464d8cbf199632ac65d80390b420eec3bf86f90f6a1e1c64f419b8322195c40a41898d8a064415884a1087206246228c39187e0b0c3078c35099e22ba0c4c6c503220ac425084390ac6159c32b818919c214c49838697099633f46778415085e33cc89e8c6a8313064432b84a1087206240fd820b0336133c8d488028337064432b82b1260e345a0c4c1910cae127c15884a1087220640c484cf260e201c6a141898322195c367819b0d7a15842b281891ede085c1d1827b292e34741618ca69033064432b84a1087215842b2882500c2132c6b482c31975201e25692508f0f01643b5c2172141127e250849f08711c0610e86cba1ae003c9e246c5905a06420e1c6570655065e03d81c100a61c020c8c1c3056234c425084390d8a15842b28191106a1b2c9fc80610d2e1a6c2658d631032354c0cb84150f0e0d52365c76b0c4212844038438832f183c0cb86cb278a0aa400782ef1073085486b476b83860ac469888351962183c25084390c521a6c40c94210ed520d60e182b11a62183c0e584a108721b140cb81910d964f7c85c93d9099e0bbc1aa93070c5216ac11a88968563070c25084390ac2159415882b9056e20d46588ce5099e451c2de8060906b195c1ac86bd031220d410e93cc906b195c25084390ac2159464d84cf00c10ac614b81c3056220746a78d35105b195c10e86bd03124f32414c00b21ad207625084390d36201e2b085630aa10ac60e184a108720ac44168cb1103a326c24f95f1199612a42658cbb106a00e42d0829707ca20a44034835986a329c418c20b24a12076367819b0312508410e823f186a092c40e82791946319465380e704c2081406389688e031c04666482d89424f7c21c4829ac464ffa158ccb50386353c25084390ac21594267865700c1070e1589421104a070c41482b128420ad409c8c3e83870ac4367819b038616ac10a90d70016003c0fa922d2789070e30781890562065c17986bd224a1b2c1778b590556003c0e14825894210e426793ca903b1b3c0cd8c9f196a08542d5823f21ae09e400581f485630c2c158423b84760d5240ac5610aca0182158c13d05e61b2c0cb82b105de16aca8882ed0c1e166c25084390d8a064440a8c9b27be4acc9ec481585e61b2c0cb82b105da183c2508439102a18a425484cf0996494465d4815894210e434d935510310ac640a82b1103a1d7c4128829827e30d2412c815056220743af82f30ed5207664f82c119b1205617984a10872065c36581d505de207440c849f0d36209416082b3199632ac3078629055612a42658017197620542d08039197e139c3da4825903a04f464d481d85e61b2c0cb81d505de0ac617984a1087242e49ef93ed19c20ac467448199032207465882bd1969207616082c31a9d20666728c9b057e33a240ac5650ace204a282c5ab0a09204e2d483da9023135c407c7b526d24d32406c25d04ae08d41bb480b85f22d52404c03d022d201e65f82bb1a79200e40182c31a0a08046224803993e080461a47b589ae43e23c3d3c91ab11dae09d813d188512863c387b5100635f420f8da107da3144250813b1989128625087b50f0e200c6be841f1b420f846c88da709ae1dac3da87870ac2200c6be841f1b420f846c88da709ae15942b18c030a5e5002401c7b50f0e15842b2856707be0fac6c88c5107ce36842b5813b198a131c6d384d717ae118c60547b5882610343da83eb07da36023dac4130832106c362819110061ed46c68c7d04a2093c6b4835519de0b0c15b93e519751ed63c383e70f6a106c2068c8910061b3c0cd81891a4e03bc13c8807081a349c20d8c890d7a15840c485630bbe09441d18a6d2905201e85586bd0ac215940c485e104a20e8c31094969007104c20c841b081a1e1c40183e70f6a092464448039b1a092463e4787a7661e1a3dac7b5084a10646d047b59b6610346df47878ac6159c89e87870f6a109421883e719111ed63c38c97084e0f9c6df47878f0e36342188c7c8f0f10ac2168c968ed714e4a00438f88c60e3a3b4c00d22ed1d562b48a0c8e9b06b4087853b23b229aa397c3090bba1d52392c6db0a8619f604c816c8c5b13cc27b8b2c89e34b5c27884f3159514c632b93f886674404920429d8bce1d02135c431200506fe0a388128157038c094859901560ccc1358289050206fc43c426b8666038c094859910620a0c40581bf86ea18b2055c26b0a6219f40558879101606fc43840ab8cfa14c439280e30d3609ac05581290396071c2c7874522461934ade883f053a22d445c88112aaa06c42f383050a0119f633e87258a6209ac09485990396071c3128725076e20fc14e88b9102222fc2f380a30dae18043e9871311591c96405812910f221ec982883c8a631664298862d8b7a1892298c53101c5)) (q (ReplayFast.packedGroup 6 0x256c57688e296db06845b64a6b828a29aa51fcbc706d228fa6d0c30706162aba6cfc42b201d3246176951110c5310e6d08d9e96d7310c0e382e8886710cc5b5856c9913095c6dc823c990332046de8c91040a3222640ce49224e08146404dc99b923a2c8f88e849b9337247fe842f202137262148423200509b63a5879b04d936366c68fe884db09b490d822507e2175a6dfce3104163e026c7cd8f083e10948274dbda58a103c10581fd1c1936e612b833f04b936de86f82569b672b2c18a8aa89b4f16ac1774da186220c5c5e24d9f955e0c545714a3f86da28fa5e3ca7306ce2f1a6cac4ef181d223ea88888e89f70dcc88e84fa9b230c3c5d74d8fa0be4124215905c9b1b3fbc2108fe296f3329c5bc84271d29360611f956c90170c1c4054d7f86e608f26becf791fc2082c7144d6d882a415a6b5d043207e108481d42a581c60a941aa4d69a0ca4134210905c9ac704140ce4d5d99023f12649c8e50bad3236646842b085a324a646cdc9085e32326accd2d1aa710bc6374aed95da08246294d5180de21da438c60f0c5121ae43582f510e1353e715842f1c6d2de6653904c945f28bc1b3836116f128be51f835b145d350e29f854317f935065128a709a7b2a445728ae302ea2a7a69ac14b10ed28965398a2502ea28ba698c6d50c950a9611a82a506a512ce2598fa09a4f16442e98c5b0d79217642e84e09a3b34746ec84151bb9347621784171c950236046823c9a2f28041b58ad69a1f134c3ea93fc9a0b0e041914cfd8a6e14e452240138db2004c2b646418c821af267bc1d50af6016495888b899470ed47ae8df7040a3d4a42ac60d02150ed61da88550416082470348e5811e100a471c8e511c6328a67ac343107933ce416862699e3199c35e4cef8d861a7a674c60f05e1339683f8ea9085e41aa5dac6c11769338e21084291d4530de2bd8ce3040e07fc61b4ce38af631041008ce299c307540f987b58af61ed266cc6f70b6a363a666c48d2b4d332e1508320998f1c6428c4cc5a86e542a65fc5250a72280a658c537196132ee1aa814b11c20d42655c38510c600940ce810505e12496492819c95db2bb46558e6896b72ad41808b5a985330a455745338a7214cc4ff4cb595b214bc5024623905a188a658c543140932ae57694ce994f54f482e84231d3d328e7b38fb103fe3fa264fc3830339326e70e840d1c31325e431832899233f0c7df4c898eda391a643c85d10c6316a640cfbd082a3f0263ec4051d9531e6071802498d73a9c20e90b498cf410c749842f2075319629c880098b7169c3234c5391ae108c2058e8298a34bfc70e4c4d827a04fc6f14c4583522582621c93305d930fe0c990e304f530e649982f0986b092c1114b6f85f22dba5f9c30f2059185e5f98222893750c424d8616985313b45554c1f8ce219b44664c199006448a49dc06f24691b7e36f86d518410d5e1ab866d1275302e4168624981313d45a04bf38b5620925eec0ff21e12f661388222979f49e48764bb58bae22425cbc66d06ad143e3608b96868f0d1c287939697373a6c82a841b20b92e5e2eb8932971f043c5374b738ce651d25b8c14b033a04041ab4925802a24925b6c10f2c092d7e3168b2896ab061c0cc80e695f322e40f84af790da1fba49cd37705551a2e3458938950b039406f819c946711ec2a04a0d92661af24d5c05b03ed25a6374881884df09bc178494f85fe2a5a4a6c7b503ed252e0d381a312f1252616f86bc8c8331e4320859a928f40bc15d8f3e928b24fc4a04943a2162f324a0cba709da2eaa49fc4f309d22ed249ed1fd0d76516a49dc6710b3524e634a86bc926f56ac7a349359cb2398c20a8e5c9267190c31f859a925311b4494492f8dd2097c094864f02fa225a496c5d10d7924a6237946e924f31e48d04925803604d2491c10b0f55245609f89149243061c0cc80ee923f0bfc57c488981c622241aa491d873a0e7c0c29272923704ec71b4917a1be3b2a3fac5b30fe9245609e8de892272fcc7144911862a2e7a344c6890a99243e0ea857b033a218c412490d8dce05b2485c21723510a96152859a92131bb46e249078d1a20b2482c45d08f9240e416859a920306d407648ffaa56221247dc6130b3523de07e802491eb131497948f38226043c4ae440991261022478c2c11ecd23be0c3819901d9145e449851691db05540ce48eb97460bfc5af48e9a66e4dba473c85d09bd23967c08fe903fa3eda471c20304123d52470c613055510262e8840891bf4474904914091bb237416082b31e25237678f82bb2039236e0a7814b004923662bb857503064ce246bce811ffa10447fd48d5a256234e8a8900b0816400a468c891263508e611c814f24b5233e19f911c917f1bac92648b980be016c0ce44a7a65e04ac25348a3899e42a244ec4e1025a047243dc1a5060e528a436c4050806174428d405d80ba04fc09d8ed480bb37dc09e8dde806b00d402e4865806a22722d8c0350b61217e01a92c6909b00d49b54611806a1842349c0350d25212601a8c6682fb00d40be4227806a089a41ec035283920d601a9562905b00d4af94825806a42ba40ec0352af1206601a95fc902b00d4a174803806a50b2309c0350c251f5601a93128f6b00d48c94787806a45223aac03510d91b4e01a90e88d9f00d443246c5806a436a35ec0350da5) (q (ReplayFast.packedGroup 6 0x1a5c9be426b8b2e3a0413590008b2f165c215842d1d15165e80a842f1d11121e15d8fd885ff2d6c2cb42fd896e12ec78340ed87d600fc17e80ed090e456c17f8ec31201121e17f80ed05fa1da4a1083e5090d17462e685d10f0e1f6a404cf9311f239ba358c23f12391a4e479828f29b5121e6ad8f5285fb0bf417982ff0b9203b45f285e085fb0bfc2e480ed1cbe0bfc2e4803f01da35840558e5b05fa3e0440488dd0d263e9c46693f885fb1da405582ff0b9200fc07682fd0bc23e446e242fd8ebe0c6c8d440ed807e0bf41f28d6105fe121c17986b122223b34a908f7504ae09746cd89171d8e443c07696330ac22f0c9b78ad1033e178c471837316ae253c2ee94528d63121c47d82ff05fa172413185b710d1121e2439545090e0f9417f832b064219643288385125a1ac4a90825701223b1c6144d5ba61636da358cf47090f0bfc2e482fd1ac2121c1f285e10d6254849bf95bf0c422502358c7691e9a4e9a349c60f11b9121e19585bf2a1a41246ad85a7194e1a4c2f042fd9b921ac4243952105fe17642e483e511f64dfcadf82fd0b6e0c4c4a246b19ac2070c7f4448785fe121c47d8dc90b923f0c2f044879cb61da46b08ffd1d0a0bfc7f4832b1b9252344e3803f0b92403c27c8f67286a403479d84ad0d62076c782877f01ea0b0c3d284871fea1814a974d6187d63582761c0ad1ea5358678882ff28420f947da8fc71b923584a908ec304ae245c76395af1f653b0eaec87db1d8535867e38dc905fe3c44a108fb507ca1da4766857d12b63584101820926164e642b08f569f8f0bfc7888fb50b9217845f28f9111f53f0e0558fc18c3623327dacb791aca55127d9d63317862b447d5c46d16ad3e9e34c96169f430b0415a8f5a9f231a6430d80e311993dd62ea82569ee33f8c25d8efc9eb33d7477e82bb1fad3d562378bf89ea7095c2ea80a899e31bb46784f118cae3c427a6c3e526161aca79dc03f05fe3cec7a3cdc907ca3b3279dc5c91e4318842f04f1185fe0cac1c08f11287654840da8901283602b486f93a7007e095a788c32b064e15f477283e525d13bbea95882c925b17344964d61a1be4e9c12b4c298ac23c421fcd56b07f12bb69be85e092b75954237846d12f50cd622b833508a923c64788f04929b304c2f048fb86160c1c1878ab285ff0bfc1f58eca85ff0bfc79091e90dd64dfc3f848ef9032253246bc22d06ed0bfe1f582fe903f194412b836f0f3b564475a42ff9d963c8477788ef1e763c841f295a51dde16dc7a38eef0b6e3c8446b952107ca56fc3ce8263284223bc66f881f07662bb44ad82ff1851207e32888fb06411e7679085ab1ac2235c13195211dde0f94adf831312810bf6094879d05fa207c9f185e70bf523ee1d982f10cb2207447d4f3babb2207479d4f478b8a17d472588689ddf0fac7774f3ba81a1782777cf211dde0f948d487db10e61d14a908ecb0b7e22142f095f919be5034a4b4f2187d63c84765499588ae1154985818503262652790cf3b1dde3c842db80ab0c9a194c43483ab109a0e043594f3b9d961d7c79085b70156194c74188689e4300fc777876901563b2c8d48dc520520cac187895a9e2332241784dc587021f6c43985bf0fe2221437683751006094c6e2866904793c366dc82ac9ddf0fac46b4ee990223da2741c3850c76213245ec655117910467748e8308223a2a741c429081e3a0a774ce85200e107480844118822402a772cc5708e252626b0c58925b24862639cc73085e358276dc6ab24ad28361c28a0c9d9b1acc12b8ec7a616245a17fc2ff29113b0e7c889009d5f49547574b5b96b649ec7454ec193b253bc2a84e5f9b3624021fcc3f90d792d6e20a8b5a9c934ea4985427f84fe397c1469564963f2f0c9fa8b9f1c92118458f4ebfaad635c435e4b5b883a3a024a7c94f16b53af604882588fd3513c18b87e8928324fc4a04ebb973e0c449fa4945928a0c442b2493f895224fc2b2828d1d7313a48ff4eb58d7a337c1a24ea9851e3aa24a0d47712820a342b24dcd9b9a5092757d32113b24dba13fc27f148129ee27184dd025a34aa439c58b0b7d0bfe14382ff14f51df6248851684c7392c13142fd903e1df417e88729d57436423e4ea9851a26ea753c2531d4b172c2f0435f945a29741af8a389ce3295c2768a5293df27bc7384ea39d460a0c14789929d4727c41408b469d1b28245718aeb16622a8a4f7c9ef05060a3c4c849ef968a0a044f74e87851e5262738ceb915cd39ae443845a9cd321f413d427faaca09fc50e4e5faaca0a0c5084e5d9266223a72dc00f233122f6327884d06250d8e7f38e7d082e3f8a168c36305a1002672580089143130445e48758a5a228229ac4730a69099613280aa83cf392c0f346df9c9621d211cc6dd0dbd02d605a82388cd711ac8fa414d8cd60532725d4ff01551ed603a807100ee02ac012472783aa1ed21e9c3d32b7d0df61be87269c930a34aa44e258dba479270cd31925d11a0636a8680903b171440e488b8396222a706c4590b69350e53884ef14c1314e9878d4314ad235e62988d7200e105c7424db3861636ca702ccfd0a7214dc1888a0a9b1f363c21092649b1f4164205905e854b052c1524d699b1e35a2701d2812281377677782bb1f6937667808f6105763f6a6dec03b26ca01e242ac60f10a92f1e64088d495db) (ReplayFast.packedGroup 6 0x43c49f080fb069d22f69c3938b117a253284cd0f1212f57a407c80fb15093ac6346862f9dde189a295ceb10a5618ba84ac35b13f13da67b48f269fff2ddc1b08a388177115c22a80bb27092e9e0348a82925324a45d34e85997e28ba740ce8123e6403a740d48d1d02107c74244eb9f4613acacd4edfa6fa30e4192492384ea06340c98922984b12ac7ff434d85b20b6c1a6884b033922f645e8624946b0e041c184b294570ae476f44b3945628d4259405b8b6a07c4a43805b08b9308605b845c974f2e9c4e4846328dd2e4e5c9958a918b27b42388c208ed3200427b8768847308e436c86e318491c9e39386bc816f02dc4624cbf88da55ca424cd63109132d665f8cb4a11706ac60b5087a3764a8282bd05709c105360a682a68e4f1c9c2fa5083936a25741ae89a6a0ff4a041af5077900616fa83ac099218d0d360ce834d1aa1007e52c8a3912ba007c523507390c60bc21a8c351069e1adca23453d8a7e14f4505419b9266066a317ceb10c5d41a635c9068a0df43ac030452b8a5614fc534506d97560d9c52b50698d821b243205067a92611f2083c10729a1035604c80d49ed3395c20b8f2a997732ec154952b10bd32ee1aa8cbb031a54ac7b44a5394a6296a82cc5df1106036a2d8c61f0d0616c444a481d903a178263cc64f18f1415e36086c90d9a1902568cad10555411e048834b047940fe1878b18a05b45bc72384311bad2d9e449851e96a32d4418482f516cd2d465a882fb175d40ae210840f20d140964fd809912dd3a4e7f08e29018e3a4a810c037005e37a280fc0fd107940762a38ab4a0374dbc12c40bf802e02fc6b1500b85f22a421ecc13107b1401e8359075082a41fa757c3811529259e0488eae87b302ec1ec41e192ce07844ac40138a6e004a7e9c30f060e2f127e7cfcf1fa610b421790649fa73a842158e9e9adb401c7e9842b1ad9401e8279065082641627f3cf1905764062493d371124d3f6e30f859a9fb325bca5f89789fa7413420c90469f9f413c82684311d293f3641f8a8c9f970ecc5464e5b9cb63f8a7e4cac309de2b2a7d6d545227a363a5cbcb97048a0d4a705cfad0406083c7054fad9c2e081c7d64fc78412083c6fe4fc396e61542788d2e91e213ed62188e9a9f67415482f841920b9363e6c7904f2a86412226cc48b09b230a27d3ce3102763c7a7cfc4cf1b261b4a7c8cc4d22f93dd6209900a94a713bc5294f699ac60aaa7b1d25120753d5e1f089049be743dc1da4ca38d7a200c2fa43f59ece386c1068fe8876b0fd465183b51be50e968bf83a51fd13d4e401859a817b17cc05e827c9c3b3dac1068e1c9ea324cc1754f4daa4a46327a3c02f006e379a79dc8cd0ba7173c2e986d29b7b4ba46de4d958b6a0fba437c069035221ba611cd9518453c46a4584e29c1b38348dc4ee987e210d2762c1ab1d893ade1ef930a92030c3c48048b9917247026ded0c5291656fa6dac6530c9a1d5441686289b27182c34286288b6743ac86284dd09be16cca4541f3845207c42da81f3026257e26a8cd630559329e99b910113b12de65bc8ca7209134fe36492ce9a4b2b8c239897c9927295c5d5835d17053046211907097cf0aec80f4b81885e39821afcb8106be2ec41b28b769787135c0674945a0420aec79647ff8ffe1f663ec8944974f11c45f34b8186be0dac1ae8b86963f273c27789d4928b2e0484b84291d6d25061188932927f21342f0486b89d23042317c62f14ad203e2318bd090131c64472476997462c645df94f116f91b1636284ef09d22eba362cbb909ea2e9a2cbcbb709de2f222c7c6f9078d053e00d814f033903b6a3e880881c313bc5ff40dd879a324c6d640db8d1a1a0c506406f81da0fb41f2876901ba0e041c386cd030e1afc0cc86d1032a15ec9a390e508b6138c0708dbd00de163c1318bc3127e2c7c06d84ed1a7e364c4078db48b1f0e141c08d251d764e32070c0dd01da02541f5803b21ae076206ec0dd015603b41f6874501c609441f580e104c6089e32b95d881c31d1405581cb038e163c89195d9107e3634185886a81bb03b41138dbd01c203743628d50844f03b43b483ed07ca00ec6de80e101ba35443ea88e70b2e25143298657295a4494113875f1dd218744a04ee99cd639a413f8a8d021e2c7c78f49458b2e03b401d83e50ed236f407080dd1aa21f5447383ed10e646a431286271cd25034af394968b2f03b401d83e50ed236f407080dd1aa21f54473806f07da0fac2cb85b70ca6195c32694ad224a3c447748869128a36322cbc7db10e6189c2cb8e6b080a2352788c64d0ca60c4c774c84d125a23525c9c46d17251da604d87689d9b1c6428f4dbd9b7a03b2761c8930a353ae67b18f511dd23d6a746cf9f0b693a1e1c28d6325e1143e364850e9cdf0ab4a95883c9cbf057c8684e5ba4a23d726b1c1011ac503b61f680ec9b8b2ca42768b249b6f13dc7464a8d86162a3249ac935126f24dc20e842f1e6d358675c947691af095c46b825c9ab70dd412e4c9fa5d2315c7438f6e829f0bc40a793c498f321347904c29925a10025add4a9055a0d2412c4b57ab52183c568c1050202327c1544a9591f634622cbc59709a6557c3ea869918f1253e2a893fc880f24b4203490186160be454a48f98e2a17fa243c2c3090d23b61c0839706de23b246ecf631ed24ffc7ad45979a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c7fa82c31e09234645e849d22c2234245ec49d0d1a0c9c1c288fe913b12742ef80ab117a22748cf894d8b763f6a44ec8bd0b7a12744a69617117a0744127868d0bbe1a5c0558f79042a187c306860f1ea22d645bc889d0af2061c23a8eb0913b2d648a4889d00c145263b395b519633f5c7f082b91df9253610e88bd893a177c45e96170d66585c346868301563f0454a9076917b074c1324679844633041f7449d9d4e253457680ab093a187443e8387230e17822e2c01b054a08f224ec679117a127431586290cc2183c8a486b3151a3f847ae82b71fad12760378679117a02ac2548cb109a22bb4330861d27161acc2cd849d0b8932c645e8aed0cc232c233cc94d048619e457690d70016460c1c380ab062617162e291878b8e1b4a8c1c58b0dbe07bc87b467983a6093c45e958526b2178457685c70cc21acc33c86ef1d060d8e54683628cf319840dd86d30ca619340ca8678a19b42ac8cf82529dc312b47704cb180de1acc7c848f580ea088a45ec0ab04ca253447a935909964e2c2f08aed117a145c327865507020e0c8668cb09adf0bac5ac4cb18966306e0468d6e94db14945e049259962460c505408d983629b4539852d14d1022611e808d01122492219c1b10865460e29c8ae49027204c1f74e6b8b6e0c4a1e7c3cf1cd53aae1f08eaaa2ef1a5c4a64b4f89964e024e3d353238a04844e348eb969e23aa86ad36521a9306e29c8c1a972f19b45cb4e699c9639a267ac6b719e9411e2ea9046847315a411c4cf1870233c28b8c4cf29f90eae72583aa91ef072c47b516f8346487a3a6c36d0e992ed63648bb49a4f173c693490f838e243a0cbc029032d231e04388c699eb1b0c67a516395ba14a4571406587c201925a7c315169d247e48f8b18a2b70e7c933839ca2a74aec4f74bf397e6523c1449490a2a302ac4428f56933311bc4cc514f827a04fc6f651498b1618fca9247ab8f56451643e8278934b0a244d2511191f644445ac514387c211728a0d1a910e61b7a89dc539290144ae8d483b49ef316ec2cd4f639ec63de2888d11125824b4c36086c90b962832894c0991421449e17582e922471ae44f5512185560a94154511780922052864d08321923ffa888d2c103c608bc121822305de01d4431510f83d60bba885c30f1f4543a66b182a6a13f0e041ee847d213e17cc6784ad589ea13a456a4c1b8a86306a873d0e921ce2912866d0cd1099441e1c282db109920be4178376a1f709c48e050ef87ce09924cfc291133d02e62f0938b270e0eac05c800880b7431486c805a817711642da80baa1d314bc2a18bc091b343a425f88d8a1d3137426f86b92955439e2968a3c99f333e496f8ae8984302ac1ee8c2108f9227631e889c920b0f7448250e19786403268dc0ff11cd09961328a35844201ba4f8c36f054919e61c38199146a1acc33c8d1a918b2314236846f13e102de05b845aa1bb0e0c15347198e322d9a3dac0750f6a22a611790c08cf30ddc1c188a888af02dc33c8456a1b751ec845908ca1ab02ac9c8867880ef01dc03745b18d1a16c21a7c34f096543461cc86f4a19f1bac8f64ea39d462a24574828912fd22a60ce88a90d793d0e4b5896d02ea25fa4afc95f1e85432e36f923321810ca6260935c84cb099432b8aec864715fca30870484cb0c8c2ef88172196099432b8853065143360c38578a19716ec866825101c622542de82170646205c37586970c1e18248658324a19b0c8c40b94b50b7602ac44a85bd042e0c8c37585df064a24cc34b860f219727ac17850c9852229641ae8b8490d713d44354ea78bc220762de937c86472074191446984ea11a413b48fd8d760e8a191c8fd06463a9c32c86510b7a0c841c2893e9d4f0c941c2825101c622f247ec8fd103b0e04191881d0bc20c7c9be4c1b8a5e306a199c3330551337610281fd1bf926569b78994892b125449148fd91fa0c8c19083851039325e32b917091fb0c8c66e8b5511fa1964328893e91fb0c8c37a8cdd16aa24fc47e938b2886325c123832506ee0b6c1ab4cdd8b7a02ac64b8247042e0c8c2f083ab26b21bd41bb8383127e0c9416d864516e615448644c97843a3a9c191c3230dda0e0447f832311a30c7c2dd83750dda0e8c0c180e30bbe22547ed88670c1a13840304323a196234466e865704a2038c04e809b235216fc64b85a90b4e56741f780e501be32ac19150cb99ba23445aa868d11ff1a0c60c48d18b7623fc12880e3042e33742de85df11a23f6c490825101c6225412494550bbe432c2fa8906a197548c059920700c123462dd88ff04a2038c66e809d013616f42ef83e111a23f6c0304ce980fa494466d48ff8d323374075847728ba2d542dd85bd042e038c44a8ce911fe241a864d497242133a666f86c919d20c92414c82923813c4e49982a1298612f266ecf130385127603e849d24a23372813d02726dd13ae27594829e274d442dd80ab0bbe3f6c8644945928a0b0c15b8f12a193177c2dd85bd042e4c2403050c389ba01827a4d3891411125636f84952181393e7a48e4f11e543063d582749d930a3c8604e4fa01e3b240638e4ea18328741408a06a16b0a3c1408b3ea15f1634543499b941202644be41e193360782850c1b729411a9635290e4a13f477c99090d88653036c19444a78b1645042534f5b8572121c7ad434f8086) (ReplayFast.packedGroup 6 0x11d41e686bb0d492a46911864980de03aa07dc81f036a01bc6ca80e728ba43fc05680af11ee045c07f80fb19b239fa07dc6490ad23dbc548806f036a365407380b301fe510c05680fb01d621b41cc811b07ce0e0463c87ee9b2b01bc40f81b5070243c487a811b26f2158c07f80b10166037c6ca84d1102536568e98cd9064d2a4640f81b50702158c07186490ad2207c0da80ad015e02c443f88f701fe0e8c3788d95064d192607d8795021a06d43248ae30de20e8c5028a91281a2b92548c1a106362a442a195bb06de2a7a324c81f0c920c9c32481b50702045c2b193e101fe02c46caccd91edd17d603780ee8a47148c37194d28a472b8436e8ae281f7207c0da8381023601bc26693790ac602cc07d80df2012204a07dc81f21e64c0407d831b20a903ee40f8523022e046c193806f036a36541c08563016602c407d93d3099a0e6413285b7116619442fa82568a4706d4291881f260243ac18d91611edd148e2918326a013207c98090eb064e471c08b481f836a416437883a3007a4134021831b1b2a40241c090ff0092003440f5059a09a402401e804321fe012400687db015141568758f6ea09b402401e804321fe0124006932b1ab64df40545009809609927dfd32b0c5539de7de8e771f7d3f36a8882eb0c1e166a651c92d194536be7e688fa972b0a1c5ca80a6990736bc9d58c828beb091c2fa4fd984ae35d4119837683bf168c0ef4fc9a126422420c90908f3b10ac84d45f584ba17d43ce4fc7a17a4134256906099df1aec677490986ea24227e1c07724413f063ea8d2a913f1514245889f0af21b04a65485f8d7a0b6c42f48b7834622da7d2d0c515f2062cadf4949a5c617cc4a44f8d9ede573414194989f1302a41924eb5a1de03aa6dcc4bd13b215422fac2571b7208cc11684850bea3ad27b9c4990aa511e60db80b308f203ba2d6c5ad232d3d8e20790089ebf0b5c5684f4588ee513277dc94d027624d20efc26100ae077a6e8cdd10456389a707c8730c4d337666e8e0e97a72f4c2308bf89a0b0e146824eb1a73a082c4a64eaf8b6e44dc3c34d1da6463e4a4a6cd1d12992fb68b18a088d2b1a54868449f893e2fb202dd32100b5212e34786851095018e0e38063004932aeace8caa811f023c2024eab8cce463a272c89109c932aea988caa9d4f568c5374e938b3a4d0a727c6bf256d2f9e5f38f8891cb14344724e43896631aa6ebc26504ad36fe267928498d731aca224d958702510c87f8af89aab21dca2e4a2b928a3dcc5158f8c99c73e947a782bb207132c643b80e6982306ac0d489ba97af25ec2ee897e94fb2a8453e828912d92de62b08d94969b107c8014ad599c630447564a6d885610547a2494d9c8e390c20e8dd6891f006c247885c927f0adc77d492f83c64b8a491c53714d9121e77f84871ebd238686e88e091a3549c1d1417d8c8605f206dc0db0d3202e675380b8913b0fac70d47e78986046a39bcb4d29362dd231acfc306ed12762ac855d0abe2f5a05cc0db0d3201bc24e87f1017248a437781870c9a24fa24ec7f12b0a17842e380db093a02e431a895b0e6e0d6412893590fce2a341c286d28fcf0e9482a8e9b08363f6239bc5c707021b4a31ac0b9093a036c12683b507ea4d6405d892887eb0fd42f7cfc71b7d0d8e56a8fc88173127406d825101560f9c3f885ef236a1bbc2f093591d0602e41b145ef8fe20f9c24e80db04a24e1c9ac8eab22a206340c28193033222e41d9931f06c71acc1b144eb8a8619fa258d17906ed127606d86990427195c8df40db815612742ef86830d1a13ac1c380db0c6a1cdc44e8627120e084c8cf90cd077e09c40208222842702ac24e8737113a046c10980ab01b612742ef86830d1a13ac31a96170e6e444434b889d0c4e183430787e703f632c446884b1202e0b0c2f748d1a1923d8a109c0ab01b612742ef86830d1a13ac31a96170e6e444444e86270c1a1a5c1c389070be6421c2f1860f0fce1764121824f04262de422f811b11a1084e0e882130236248a468c8d1282623cc74995730522422a468cf231e3222f62098f1c913b177c4a64737815612742ef86830d1a13ac39b8635912e18d40be4737893a13ac1c3868d0d0641da2f7c4b1202e0adc7854169830a1ff206dc49d04ca1a0c27585df125e1a3434b80ab01b605a4192905903c64c1c1f386f70aea01820b4c49d0f5213ac1c3868d0d061a5c8b083a3030206140f3861f0c1a182448390ab077e146c84f85f3008214ac4948e4e81b71a0c2ef892f04ca1a342f780db1266416498390cd065609c40b483a28bdf1a0c2ef892f064d13ae24e85df01563f0445e889d093a177c05588d109d61cdc06d80930bde42ac1df8627001a183c6aa8b6b031612f239bcf790b760fac30f822329ee0efa275c0ab093a22f4468868d0bbe1a5c2758f790c3e183430790eb16d6060c33cc57900c113ae055849d113a22f446896170d1a177c34b8b591ef2187c306860909d60fb41f28575218513ae05586830d1a3de4304860d0c3e176411186790e6e3304393845f120e137423a84eb0bc6436a468c49d117a585c34686830d663abc83b48bd8cae1274132889d0d1a177c34b80ab117a234419280db012617bc85583bf0c4e4c1c006860d1aaa12f40c0857920dd17be24e85df0156036c3d48fdb0bde0f9caf3892911ff)) (q (ReplayFast.packedGroup 6 0x33bc1959169121253bc81e41618276058410e962902be09620b0d421116637c410e96291cc6074c84f800d1e12031c79f842d078e3d3a013c21d2c5222cca1080271be2398c0b080c71e11070610e81c50cae07020b0c8b3004e0874b148e6304263ccc0b08f4f03a650846f8909f001a0ebc77c8f09078f3cfc66989370846437c6b88f4b086e11149b187871e820f1c8d48ef0878f08141e393eb21990ebe10e96290426089412c4213843a58a445980271cc6074c79f94211be2334c84f800d001608fc7848ef9126e108c2168f4b1e9e0f846b88f4104263bc43b587f5238235e48ef87650a1a3afc34583991b01084e06382051d9e4fc4866402782be009a0e0d1bf10a61f6c7a94027843a195c013962903a609648d482970382056c4b38c6a83830ae4756415f843a01ee32b807b06ea0caa03dc21d0425009e84f8027043a58a40e9942102be389c8178e9120aa195c25d815d047e40e47e8869b2be2070403d86250982181481b80f5075e40c41f084232069057e10e8cd7213e003cb14815f278a0dcc298415f82be41de298868f0d0a3062767c0550b4608149db415fa0ee057c0ad8ecea0ef3ab40ae9080a0ab408c0ad8e90a09704ec70a4239847215b203cc07700f1296e29c8a5a8acf05142b384312ae93f9e350949e840f081c7734f9f80de378a426c59b0cc6213434f4f858c1e4f6a7bfd09711453df684b90a89eeb35d404f4f5b8ade1a3c2aa449b8b22126a78ac0e321b932660258c989b2b072483b4cf5835636525b8c38316e11e76210879c891f003c247477d8b161df25f5d3a11e290dc61b88bea8d8f1b1c67a41f183ee162c0e3914503e13b7e9fc8ede869f0d641a7414f870a053a7a2c1fb225517362e691389e27166478944578076115a5adc10516b5126e2cc849a8f57392c3d54ec983f63b227a1c18f21313c861ac8f5a9e2b3e7c8b84ec1a2c23b0205cc47b01713c460db88be9e1f1514ad84ed984ba39a412948b78d321a5c79847c5814a051c1f988b70e361e6c3d6843f0d561f12753cf4312f92f4e2a195ba901f2f4c236880e88c33a9c2368461149d3ad625484f09d4b422c55a83671415331e0e4933726de331a734c0771cd2172c0e48ea50d061a34121824901d62d544018895112e21cc4838f45044539a61248eb49c9f02c4734432f910e0cba6c4c0b103cd35fe9e988f690f706ac1b391e710f513fe06c871509fd341612e8d7f04ad12969b085070b22022c25294270fa9163e01681bd214a1ccc235858e99d313b45704cdb80aa434261dc1fb21ad0cce0fd806e829b4404199924102991c6600680870e3126ae0c982ed135530961ce8d89073d306e2158f7496df0c3c5b74c07896e309254ad1a90fb63d423b4cc070ed11afe520899f12b1063e54a824f0482092c36386bf030e063c1c0804302364d2426785791c9e146c1a78c1a952b33a41c2838127462a5403b80c119d215ec04a87a900fa336cad08c41070a0e045464a9599d20e1c1c08a950cae34143598d19027e30ea682cce900dd2a566748d05070e0e043598a949b8301dc1114ce98f5202540fd8ed900fa33a425b84ad00864d548e28dc09db312a42688ce89d2708bc13886c917b207444474e83a0e60bc404e945c9cfb0e0c0c0818d222d30de05885f4929f09cc12b48df9db20b041598f0f095a3c52382c9d123ee26d2292c525257d0f267338dd3041639f2004c3e707c211dc03b80c10012237c7f1400980ee037c1f084770182002425483e100ee03041e492511bee3df47498f868793037c072809507ce0f8423b847b00ee07ec8958c3721b60ed4aec86210c3a193432981c71e22026c04e8e6b07f2158c2e9905506ee307c2eb8b7110fa21244a74009a7060f240fd912b21b60ed430e8f210ca63a0c004918c879312a49288df71efa3dfc01780550f0201ac2bf87050df20f2426b84131f0613047c248df9ef638ac822820b005a0154a64806b0afe167c382904f0df24e0c1e484d509ae412c9bd84c111be3f9a8a1c3e701d544de5ac88fb141a078ca955131a51e0caa82bd057032a19021a6c6130699444627083da85cf06741aa82e70d79437646d918899cb043ca764ad595aa33924b8c97f12f625c43838976a0d341a426e50db8b560ed2868c20b29910146060887700a253225b3cb670aa1433602a9614a193091413c50c5843201ba191c4d700aa5324191806aa187085441450bd808a427e10e90d6a137141c990509180ee036a845c36d06d227ea736c65f06ca39b2433d2a70c4e219c306885c9a3f0a4468f8170a07f0c1c81f4d91860e3642603c52509ee301a83bc87d2b2141868a187ca9faf11f448b4c119fae3ea47f588111fc917a606b85e9182141660d58394a0ab09540ec85d2a09b036c12e503d8cca08f27a9c68f0d0a20b47a940d1835e0342481cf7f082a3e1a0c8c19112053e5634f81910cc529b6afb8a6d1e7a106479b4ee18702207c2b1484982a62dcc858819c85cf0b9c424434d869a2b42311c6970c453b6676c84bb1dc13b667ca84af1db140ee880933724b931e681e9041082640ea352c6a518f1337666e9130a0130fcc386879b0cd539fe26787949b2b0a34188839499b31b5c2ee85fe84530c6c1144c7988ea0f34af1929708b513f62f2846309f9305e60b87790e261e84a3180d68d4b) (q (ReplayFast.packedGroup 6 0x1dc88692b1012a11b419c9539176232960a293f716ed184631c85f322ae0f3486c812d0c22113a651ca0d11c11c9e50687270b5e513443e82a106ad0cee882833b028a295255bcab715922aa460689729943043c1304c8d991a108c2178fc4991b39ec2108e7880fb01f47bf44a580fa1292426c07d1099070603e81c085cf01f4173481580fa20520c8c07d0321320e03e8f528c4701f43114c7580fa41a2639c07d1945212603e884890bf01f442f434d80fa0d32638c07d1f4931be03e8fc08c5f01f4317494980fa252230bc07d0c2d31ae03e8eae98bb01f4874408980fa0222393c07d0e4d310603e8cba983301f460c4c3d80fa407a615c07d19e522e603e88b889b301f426c4c2980fa36d260bc07d1aa1174e03e85d2880f01f42034c0b80fa358a2e8c07d0ba10fe603e83f8925b01f44964beb80fa30a25aac07d1ddd23be03e88ee95f301f46874aef80fa349a320c07d0c812a1603e8c0a935f01f4542493780fa2be2483c07d120d00d603e803490cb01f4432461180fa184241ec07d107920d603e8834905b01f4416482580fa2092490c07d2835184e03e86128fab01f43ea47fb80fa1fea3c3c07d0f0d1d5603e87548da701f436946cf80fa1b3a2b1c07d0ac51af603e86bc833b01f40ce490980ee469a45bd2f509165382454c1b7036a1bd2138c07d04e22192451c07d03923cea05fc07d1cde006c05f485386c209820b8c1af052217940528c1702e1200e43e91fc8feb38dc1028fb8840f1fd41038de28feb083c1018de08f5f01f47be479d9f763e3c92890708c0b0034302476b862a545a368c07717b1161e3de871d0f761d8c2c38d028d9b186c6c4414b8162392c0a5469d8162392c96081e31d0e08bc66f88571d251a2e1de804e8c0b006c45441ed836a4b9c0f686bb28aa09141d144a18a7612822fac29727a1171618c8be48b63123c7b984e08b0f487492c457b80fa200a21bc25926de0bfa065d58b08e2032a209c17514e90f1ea4c94972b9a179c28087691a990e9e03e86971a7656142e386d315d90e1e44581e903b10e1607e88a286471e7484e8413214509861c28f2707ce3cb41308f330646103c7954323870a3c9c19183812c550c8e72b82611e660c8c2148f2c86470c8c1c2c3851bd2098479983ed070d0e2e071859b047a19b42e243859dfe0e1476b838104c23ccc20a842f1e56395c0438045213e3c5c1d380872c52085492a85bd22150e1677f820b00fa0984799880724a210bc215841508423cbc2548e571e623cac2528f2c87033bfc1c082951e4e098479983851bd254d41c3c4211e590e161c0826104aa0a547938ed71e661674060842104163cb4acb8f2926c6105479543819dfe0e0403b8de907063bb40298205070a087478b893116b20b1c03b8de9052a3c9c06082611e661084796902118560f84794438580ee37a414a8f270182098479984211e5a167423d8eb50f010e0e10a91a8870316f41308f33052a3c9cb14842f1cad0a5614a81d31dae01dc6f482611e66167c06083df1e52336c77f429580ee37a406082611e663bfc1f383df1e5a2a4479485f700aa0a5476b859f21a10a5677f80771bd2030410a82411dda0a5477a432387ce3c9a15cc76523f9098606d807704c203ac1f382611cae3c9c7b4842d116e4d62130c07d01b6030403b8de9049e098479390ab1dfe3b5c105809d01c630b42628f2f05363ca41ee85b11e5a4d64aad429b805a0c8a130c3b904ca04fc78b425380964f820f2c07708f1052e116827904ea0794361814b1a6a0d52126c22d219508ae7f3867a83b308d41198e5c83332ec42ee8bac832f14bc3d7414b81c608b405a835504a6052c0e88025032b0794860406587da01920c7cd752c0e09720c3cf6d081e3d9203ec07d07ce061c03e83df031e0654366838707020fac2de892109c6429a0c3c18f0332061c1c383810bea1aca0c7c18f1a32195c0c78d011a31063e1c2838126962a3203ec261032e01f40c79347194a0ae468a407d832e01f41158d58832f065c03e8383070e0764126901b190509360ec822b878e036a0ecc261012a063c126934703b2161c0c7822b19420ae46854261832e098404a818f268e32cc0ec8d330b0e0ad46a54261832e01f41e38c75085e036c6b9424d812a063c657422b8af609841158cad057234ba115c57b070a0e1c1c0838b057e2bbc1648ca8832f065c11581d9012a0f1c06d807d07060e1c345422b8536092c1e38605086e09349a38c7104563522302c58700fa093463944378af60e141c383810592260214dc197053601f404a84371ab1161e10e8cd6853718146374197831e065c637829b1a5a10de03e842d082e34a4691869d26b10a6e03e8197031e354a0cbc18f078e4bac03e83a90af60e141c38381053609344599421047e26042c38437032e0b2417a8d0b187a09840638984832f15ec6978d0d032e31022c3c57b0b0e31c2345c25726de320a1e3c07716a90a6e0c7807d0da22fac1e38c8d1b521a649ac41978536065a302c24b03b110de2bd93a51a910f1e4d7818f03b10ebe2d58f4c84272154012407b898a4d3a013c21d00f6009a0b0d62904b1009e10e962904b20584a108e1f18ba009c84f800f075e195c10e962904b2427c00681d3116646a40e08212875f41dc9e28531045a0dc413f421399d6) (ReplayFast.packedGroup 6 0x39521eccd4f087a031c1ec85a1085e565c829443d9ef610bc7c343d9a09e41142cf8cda84271b0c6b887ca83db237c3b341719b9a164c12f814a82df269c4cb89d713a214ecadd40c9821e2a6c2248a8e80cb01942de80c900a20194ada8a1502de2cbc1b6811b021e09841b78aff130e2a040378069061630cc6f380c306360494578416f80a2019406495b5130e2f9418f8a81051e2caa064c0c902de0c1c587416f82de0324032830b07ae2a020b7c0c902de05c41858a8082e32854597806502e2541c594417180ca14ec92f87bd0c661c741b78a6b15fd05be032816f161e0c442de8a8082df117c02889870afa07b2064c051130e0324594846f142a01444c3809901922ca429c81a9021e05bc06b8177218e1b8c595416f80a2261c29c81a90e221f043538b2a819303245878051130e06e40b7921502e22cbc50a810f0f2a22fc29087c5164d05c60648b0f02de48540288987014a06e40328b2b0dae17742ff87d326521c4c4568a8082df2c7406494b1161d032603280c900a2261c0d48213071a1de40b783d90a4256f458e817116550f6650a80511192261a0b7c051130e11c459540c980a2261c59481a904260e343bc87a10e461dd43ab80c915fe0e240328051130e04a450a811b09da043c0b78b2504c22c9c31c83770cce1ba435e888d281e2c745788b2b298a501a064cb2900a2261c0d48213071a1de439187750e2e285408d810f04c20dcc59784a10a761d34064890c84270d9c50a417180a205c44c341f384ca09720f6c46f165101960328b0f16562cb40288987062a18b4594847102e213bc58e86a5164901960328b2a82fb14ec2c3406596be01444c38b2d03721bcc8da94b1163a21bc54083a306322bc4018836f165e05d457f40518296084c0be94ad165201940288389064207b41888dcd165604a42768b2503e60f643a48b1c87b301dc23b966307b203a41fbc12d10ed05f60a5862d02fa2ca2109c14b04260fdc596421380ca052c10985b5295a4ba46e243f780ca052c10985b509de4ba4592421380a20e24032814b04262cb419584ef28e62c92109c051071201940a58dcd03da0c445958ec50ef21e84a568b29042620042768521164a524c37b92e9290a43ac58e83c122da179421e838f87e24822109c14b295a2ca42368b2a82fb052c0be94ad165905f60f6805102960c440d5838900ca373459584ef164a49243528b2f09fa2c720a5c14b00ca07b4028838902fa084c23b91df0be601bc32484591c92090499083f50cce25a41954213816217cc91691df00de11e422f864908b2392412282412642199c4b48db3065635f465f8c9282fb0194037945f101e0194037805103da052ca2f838f02fa226452c417d83da0144032806f28be046c0a5838902520a34109852b0cce3e4419583210dd220640be85ed112d0e3e188811b17f2295c5e886e5051a043c1b3838f0702159c1b98b8282970194037945f00a2019408d81ed0aaa314c0a5828d07ee3c1c317c10f14ad052e52c8c0117f20c4425086db02da117c0a543f798a6084e0f68051051a0c44236880083db01940288a8115921b9403789ff04262b1c850809503da2b342a1816c83db01bc8a690a10f5e02540f689ff15921b946728381060e55d41b981451535084e0f689ff03562b24372846d0a7258443e3877b251907b61b389fe82970254324406583da014409483f70712046c058814b03a2079c3178275048201dc30280b1221a5174a218065042518be1c4821502970d640a5835f0d9a3b6404d809d255a219c03043f78b7a01440f6862f03c6075495683f68c5f04a402881ed0712337c30286c90c5e0c9403b93071d0518be0f680b104ea39a402883891b2218bc8cf823f0482319a368c87710ae4282317c0b119be1b4413a43f787122d4483c947b2b5a1de43e1862f16c60fdc5fd462f89ee296c353422b8d7a199c5f541ed83da08ac2de8b5f00a20c1c03b8b2b0dca11e458e8a15023617941b3810f2a5a3c5c23187770f9e0dcc2fc856715fd08ae0288389042e195c9838b2d064a1bdc2778b2483db16f40288b2f261a1dcc3eb87750fba0da41838b2b0dca2cb42ee822a80a32ec402881ed127a3efc376960f0c5d24f6037805115022f4c5958bb1036a24f407792b1016622e458e846319b924f60f68051127a2cb25e9c1ed176206d403b8bd303a6451c3ed96290b7e039ca06938b1b363bea5e9c1ed00a22cb45d8821d236a552a49ec4f708f62ca20f6c05117621bc40da911b07462bc40288a1500a2043c0d08bb1281a0dbc5978bd315fd01465d881b5025202c449e81ed26561bc488d806f0746039c12592bb281a09441228c5d28aa07c400b805129b63394511810f14ba28b42ee82991fbe389c1058f7699531b5c992405180de52b462985551e0e3d3c6f78ee30b3e082c028493d902a00f402180e683db2ec405881b5025201dc07381ed127a091449841ed836a02c40739133281a3efc19381ed10ee1f5423d906e994b44b48558a6c97632c3c5d8811b282601dc65292ad211932966c88aa90656379c77e820523523baa5d8d4ad1952117c5d68bab0dc606b403b8477173228e4a0985390bca58443de87c10e3a1f3c5d88095288629ac5bb93f7033217e2535c36114d52ec619c95391762050c6524ca9975a2eac3718a392826)))) (q (q (ReplayFast.packedGroup 6 0xca01cc4150b3a1764215802f0b261be43bf83bb00520154015806b094a00e2035c5930df21dfc01587c3116204fc6ab40558b261be43bf80010052370c015807d199100e666788b1027e096a019c02918aa31642528c4e800f00b401c40058052011c000800507d257244024005800200a43d490ab098a332409d8c54800300040148007095212ac257800500aa03dc01987a900fa3612003c001000e01540358847197204ec42b406b87ce001c02a81730276090a02ac7a70df600043d4806a800f00042ad855d2c3a03dc24180f3000e015465c83e702e5015626888471a7242e40bc93d8800f00a48548005805242ac65c40018abe156c2ae84ad0002120c2408005000d00062af855d0f4e1bfc37d878307860f142bf8000806700a441d8385108100a602a87490752122401480330abe156c2ae84ad0116120c2408007800e160c27383c4811700a43a483a900aa12b424480330abe15743d386ff0df61e0c93883c280ab0adc04b815d00aa15c40458247199204ec366408b8a0e022c63743a980520adc02a848908f6036c2178d9c82bb015415b847b0bfd03d625d84b7199d025e31184890052105c2178db1056e015434b80b880ab156c2ac805514d2157c5ef82b7091211dc0ae40558912015404c8029085e144c12383b90aba156404b80ab0e16276c06d83cd0946335428383fb096a19244e8409789120154014842f0a26091c03b80971aca2da466a4097891200a420b8247021e330a02ac2b70abe1564526805508ee258202ac48900521564217855f149a21642ae8a610a26091c15b803307720ea406080970946036c1e6850719aa371c6ce84b501ea0154433470b8abe156452680991391144e15b85ff08ee091c01484890abe15645268513085a044466745ff81b617fa289c24700520ee42af85590e9a134c5e842478052122412385130e16105c21786231b621a5c2aa470b848e133c311c0290912105c2168daa8a27091c15b847b094700a42448417085e036c6d8425b896e357a123c24704b617fa020c89f0d720102221c4dd2246137a12dc2470886132412d82b688870adc2e483ad048e110c30684a319fe0f2c288851301c61904222956b2b0a00344e34443856e091c12dc56704b50eb634685e084b7172484385e0848f0adc1238475048e32dc26780290912156c2ae855904b6300c5f7842f07f634ec385425b856e091c2218445196e133c014848914f6113c35c86c122e2188c071842f056e1114014855b0ab2371c256905707f62fd2123ccb7099e0eb43a482470ab2157cb268bd0848f133c65b8749056e0eb486f8a7b089e137c304938122e2064c123825a8e930f8415b43ad856e12241d6849c8e1712b46e34607925a10122ffc029091210bc2168dca82f3157c2ad855d0ab2133c264933721d605e21c3d3d90c1e42e40e59147009218a473e9307063a0e1c998441b8ca618a46c9857b112d0f2e264860d2a5d0ade2448029085e209c15b8697082e4d6440d42b780520ee42ff415d8132278a020c6b7116d00a6244802900820adc1e58cb908361a9423d855f0ab605745258a4f01b6362c21885dd1b0a151c528415d8abe05740ad80991b0a359c4e5869b01b658bc4e6441b8abe156420d8a4d0132272403b813b1891106e23b80ab0ab6156420d8a6914de159c6c584310e9217746c2844507f6142c539868f0c81106e23b855902ba056c04c8d851ace27a434d85672c5e27b21e5c041091215742ac83ad14c2127423b809913b50eb62af855d08f611d4524809913890ade1f3804082f3300c23a8bd4808300a44238173056e1224420815d0abe156c02083ad02f2292a1d6c489108205742ad855d0d4a05e452f404182ba157c2ad855d0ab2293442d8a6914c20f3402083ff077d0ade0b98c2d0083010409d884284870fac42140298052090a123c049099e15c440a402989120f8401487a91aed00a601482438f52211a014c7a900d61e4439c80291b16090c6bd85c926b234ec34186990d1a038c2bd8d87075a421c222890680d70f2c2c98d07218a3122014c7a910ae1ea401480550b261e443858d21018e55c40358ced03f6451a121c78b0f2601fc20d8d111b0a090c12393dd19da359c15b8d388913243463184890f5231ea244c48918fe0f844154489921a318c24484a9096e12b46478c8b0c1a3184642841511bd122624486f90efe1e3437f890d18c6156c2ae81db18d201249a48c8b0902120c2c18005077512264868c630796164c6368c310432242207bc60701ee1222486c82b02760fb4618456f9a6e15bc35e48dfa7363252456c3dd19792246667842b19a9219e1f68c5e90af0fb462447c399aa10546614037805e00dc61947af81fe50ca3abca670bba298a3a6c55f0ab212742458bd08797157c2ae83ca8e9310742178d7a8dfb0f846cb46cd87da3152353ca9101b5192644893108bff20ac420842d108d16d62b3938281eb587407a86fc8b27157c2ae96188b0f082c0de456788ee036a0eeca8d03ba23ea250cc8d1ced0a6e22483a505363fbc7098f5d2322167c1ef94c900aa3f9214dd54507be128414d84fd9c6e38c42148dd289433e0473384291f0d0a6e2509053053601ec83144a18b3e434402a905108523a5a224c3e707c20f668c890b71f9e0f6474a8e6724a2201c25d8e9d196e) (ReplayFast.packedGroup 6 0x1a40d087750ef21c5c389809702ae050207ad2af01e9120649d80eb2a461ae42d88876880f400c3c48ffa870f13441c343f7969e1a5c9c343c78a3604845f08892878b08fc13a43c3816602c436743a9a8ba04c41fb43858a6e2b621bec44f0c1a531a1a6c5530f290d2617e84b91e01000600089fe86470eac72e42d7a6de1fba154c6bd1126101a064c0551bb20324122842b24a20d5c9cf8f6a853f240c7bd4295827a246a129ce73018e3daa102c6131e19073e1918fc8838345b445041bb933e540208fc20b040a3b4206ec0dd13f60d8454c40dd86ce4252014c0bf01ba00a4307866927d2393c156801b24de0954014860f0cd20ab4007909e805302fc94781c10dd20cac10e8077017e4a3c0e086e9005206040dd80eb21ea0cac30781cf1c9e189c34786bb0d7203740db8183033e0bcc0e58f79256a095488e95c728064dbc27083df023e0f1c5cf8461021e0d9c13041c181ba02fc34f81c100ee094c12a41bb81ba02fc0dd869f038200a40c08183135e0d32129c0bf251e183c0e586571832189c2bd8325056e3f6c123c5cf0d7906ee0148181030626bc05f8ed9017e4a3c374814f843a0caa06ec029030202fc30781cb0d1a1a0c7348355110a217a014c0bf0c1e091c014868d0d0639a40dd8c4105b6441cabd86bc8053183c12380bf039600a41298b571816305c7af82db05b219a40ce814f02860d240a9829f288603bc14a809521e20114b148cab063a189c0c382a91096037457c42a98c1e0c74313845f017e4a3c1798cef0126148426090eb293205e43728801253e350a14fc88900dd0a5605f860f04a6305c5ab82d9033a0d2412a42538052183c12380bf251e072c05780ad0166094c85e809d10ee095486f93e10cae0c9416d829f1b2a49bc35e868f1f2e29b4161830284a702bc05f928f1db209641298657064a0cac0e8888a84a702fc3808ed88053183c01482479c9e02c47af4029817e4a3c1548029268a0c9433486e92a7500a61238253017e4a3c17982d706fa4d6c02390ab00ee1ff431084c520f20cac87583df2a9e563c1f38cc711160f1c2308029021e0d9c14a437d85520d3605f8ed88553091c12980bf251e0bcc30781cb0482074c9ea81d128ba2d6c8cf80e701d6248431084cb098a21fc22f8325024243ac3fe829f292e1da43568d42848f062405f82548377072c44380b30699061e37595fa817f02fc1b99344817f0dd4154817f0c421a6c348818703760df41b98247223a02fc87591ed1e8a3dba1bec17f0c420caa0c3c2a902fe1884307869b0d221a6434381cb03f60dcc123911d055a500c05f83bd21d6006c00b91ed1b1241e41be82f305b60b5c42f84070bc6221c04995a72286092c0bc9499078e17ec2ed818719363ebcb09437d8c1e05fc12380bf1b120dcc15493d922860aa40bf862104960adc03f80931f210ade16d82e504450aa60bf8077017e091a12dd02d1bdd092679e8f3f086239620bfc60f06e60ab400783bf0c1e0dcc15486910d0e05fc40c862682ff183c1b982ad00361a6c88e94a90d32072c4438af70c1e0ab408080170552447487594a902fe26bc03b8812848f0dcc9ec84fa8377451c0e984fa817f183c1b986910396091c43e8887017e0f9c348869b0aea0dd40dd42478c1e0dcc154911d21d61a1c348857b06b2206403f885f00d616fc17283eb07ce579c111823f0dbe0dd4aa895cd02f2526462b84711729090e2de862682ff0dcc30795c08253097c094887c82f3353427684f7177103267ef8f6d05763c22000c001019105ce000837c82bb000497d40f780024a2a061c001018503d6000872881e700043964097800205fa045c0010e0501fe34886870d7901ae3698c2a80ab121c790893f1da500e601c9011169a405201cc0391ffa109480040398842367a01bcf011e061054784403391ee3242014cfc3173d0016416859a80030004014800507c2210a014c3e5000300040028c4b07da1f22002c13b000200140148173115a32e2014c0050f5200cc4234005800a01540028001005205cc65e803701ca037c3ea847b007212a407a8c9d230a142426d89ae807311dc3a69626806f05cc00280db19aa00e429084c1006d00e606d8890806f105401b4005800a000465e83e102e5001601c800503b61dfc3d280290ab615740358805090603cc878406b807200040ed877f0f4a1bf42ad855d090603cc87880288073000401987c910660f944598843027e20dc019cf430051001625684b726aa370a000c005078200cc000882721220fba000c00100660fb401c8c5f00aa04ec66a405597ba00a201cc0010abe156c2ac80db0ace11ec24e8bdf09161f8a000c033000200a44028dc7007231542c9878b0f2601546d2807f0492344a02ac5b5005100e600083ed100900ce01980050072211c20a881b005201dc86a403987da00ca01bc029198612946674033800a000401c8033006e360c62484c9027632e201bc59d085612a40008055006e0eec3bf86f90b2631542608c5880ab133c2648dc2807300140008847100a210c2ce84150c1a164c40d86f90efe00ac215817318c22102019c005000200a40198d83189218342c9878b0f2600e46c284a51af601fc68888a30c4d00e600280290002360c09d8419197235eca20860d19fe144436986268067000420a80390856)) (q (ReplayFast.packedGroup 6 0x2c400b90f70ebe14140f640b1802e43dc2d581f90162079c257876683cf18340f344af8952351a171d5cf236a429a07cc4750add017e87180f9095e326448481930306017c024804301ce036c484820b84ae07de8c890b72a8a4d8c1ec83c91a9e082c21e405f81f2017c87184af0b5607dc17181930306470444085ed038e16ac0fb8a9506262052288c08701b6363a257c4af01f2017c0e3804327a60092081c1830326040c1718b5689f721dca5044af830608640c984fa820712bc0c182190326040c27dc0e7042a438c0f6c1fb0b7a036c14d4103a1c613ec00785ab0306064c0c5801b121e040c892839d0d764322081c4af0b7a062c27d800f0b56060c0c9801b121e438c10a80f91eb2072c08185110326079c2c8825f0432085487181830b56071c7ed941329b60a44479913300a20f9c0f644fb895e085402f90e30326060c0c581c70b7a21dc87881cb1eb213ec28885190a4b23cca09829129b514662de87fd0c3e079caeb45118c4a2e5c2598377202d13ee87184af042a071c02f90f11eb221dc2de81930306062c2d59125236a0e7435d824504f2209409995ce895f13ec08d85110b56017c0fb812b0266438c0c181cb0a323d7464e85131f061aec89284af02e114662d5806f00be07dc09581332382438c0c1962903a6528464e85130d76449406d876702e24642289c5ab038e30a4707451189f607342d5805f03ee0b8c871806f0236072c7ac82bb1c42082c67244fb80be47040c985ab0b7e09c430e84e7825209e2227c31506222ffc2de8ac88887110c273844307c215dc26090eb0afa0c942bb84c121d615f4221844f00821a9405c8b591f59139e1f0922889b33fcc7f884151ff1113e26583dd0aed110e26c84430192113a26cd4fb01921304ad88624889f1304a7d844f0c490326273854b09f6134c3fe8183234a02e492480ab0cc6061c05f86210302550437580410d4a12a428892e90c8a43b41788c2f09b21af419582110fde024c0fd80c88a232d6419284ff9f9e44f46b644fbabce152c1ee84c50885139eaf3854b00821a9405c8f4327a6100c39844db96b20c940e540418a8a010225cd4db02360982233c7b90d39115604c9236885b146c28c86c3010e58cc43643858a4a0e1456f441f8d7a0d0c41e441782964e1c206873d0bc222142e386d2881b2bb40a5d0ef02950eb60958d5482971a641f3841701c6177c06d940d1cd2159c1d383ad0d06103444a88970c1a2d5412f9455226e3f1c0a5441781c6177c7ed840d875a1a0c2bd43f79fb6046a156c2ad03b902e620686b90dde1bac06d80b911521cf420b807708f203aca91893b10ee16c41fb8812882f036c05c8540881b47ac06d43ff90e646a472743fb808e027c06d8d74878b05e4a4c829118ad0cf69858994859727f4501833d13f1081e0d884fe83fb028c06c91e12435072e0e582071e31072e0e58f2503fa395416584171aca3c720fec1cb1e4a0f1476a90911bce3bf40fe81cb1e4a0b2c92884a922ed0f1625c81cb87f63d1c6f381cb1e3e10bc72a83af1dfa20c476a83c50efe1cec1f08f1b2c5208547758ecf08a90b2e1658e551e46072c78f842d07ce3c621fdc1cb07da3c7a165cf23040e3c6416582071e323c8c0e58f1f0ace4e0c45e42cb88563c92103c2070397117c20f8f1909b639542068f1d0a223c8c2b5851309ce0fec0e58467116a1cac785829905950fee22f841f1e32136c72a840d1e3a144428984e709f60fec79183df2616472c02383ff0ab2109479285e117ca525c77e455987f639aa289c5111e46136c72a840d1e3a4d9c2128f248a23136c72a841f26b63c6227dc4db1caa107c78c935b09b639542068f1d27063c942128f2289cf1504b15440d883e3c6426d8e55081a4d6c79144db812a117c35384291e49122612786a6884716fc3298488883f136c76a84231caa0ee477e84211e4a42446f381fd24a2102c20f8f1d1e4617249b0876689b7108c72a84210973093c79244b58d1a1af2251c60524a911561208ef288130d9c78b43c58b3a0eec1d7c4a9075e3c6421784150856108472a8f1d1e463c7c2528766875f42ac72a8429040f0f9c78f42038c9e01fc30d887c83fb082c1078ed4823f0f1405581fd03f601bc2db840908aa1b242f588870be6036c32b83130c1e1a4c08d83af023e080c10381d32c52551a22ac5b7078a02ac378848908120f140fe81fb00de115405d83df01b63b2cb148c80881316dc0fe83c501561bc432b9125030a102483084898c9a24b400244098cae07ec0378be5078a036c1f381fd296202ac36485eb110e11142f98e6b0c1e1554349811b075e081c6b643c583fa07ec03780b3036a515a0fec65703fa07ec03786f128b646d4494847d0bdd07f624481fb00de1bc40fe8829078a009c101c7f50406083c70843c583f620a486b800d2c5216dc0e983c50812382c715865107f22532204c1fb105258a40e28409085e373a204c20316aa193432b88cd125a105471743c583f6435c00685b7038a0f1489784090da50f1610781fb2c52074c32b90b683fb1bc40fe8657224a0e7c0c283c483fb07ec95d90d70016141444d93d0823f047c6ef81fd1bc112762be8928891312240fd806f01b6447c12887ea89131bc4877945b01b5121e1878ba289071a1434786bc82af247c18a935e812f) (q (ReplayFast.packedGroup 6 0x12c02f8265018a010c024825704ba017c1058011063a0c6c01e800d11ae0d1435980eb08ee31aa062c0110153188408d401180be082c024804b0086004405480c50632078c2dd83ab04ca0fdc46b40c580be0cac02f81f501b6010c024904d0416046c25483991ab602a412b822d044a0d6401e804b001a031436086c905be252413d80a1031a041429084c324aa147c758894d273a0b2c4b880cd24a204dc0fb410580be082c02181f501b6012c3ca81050ffd031602f8049008607d4826839701b602a412b822d0416012c007800d018a1b0c36381f302460d1c0aa85150fdd07ce0c9826e824709ec16e819c818b017c0fa80db00860124826820b073202a412b8231009600344a486bd18fa017c0fa80db0092010c054894f209a046c2548d5b04ae08b41128359007a012c007800d03e61e542a28f9d0a4223b4758894d273a0b2c0918971018a033492881f7818e2a7463b80f483e7017c0fa820b020b0f8464f40a980be01240258043001a09940f98dd7068a07dc08281f50d6602a41cc8246820b07dc02f80430092012c0f9800d1bae0d14105803d0632024c35e810501d611ec03f86f4820b017c021804900960034132820b001e041418c82170dee429a0fbc04b0086012402f82651bae082c31f86430236468426787ee83eb207c19541059e1a1644644405f8086042c0258043020a017c9aa87fe820b010c024820b001e162c3218f0d0b560baa02fc0430092095c082820b007a003c006800b054e07d428990fb00be0d0c2df405f80160034021803d0092082c082800f054e07d4289825721f607dc02f886511f507de005800d008600f4024820b020a003c15381f50a26081412b822d05da18fc0fb82ad089107de18580430092095c01e804b03ed081600581050086012412b90fb045a003c9eb820510e61ba437888d68a27010c0248257045a0414105803d001e0ed422493c50aae36ba0fac1f501523224174945d0d650a9e12b859104623c340fa883f0fb504161058049007a012c0218011001a088c0f185bd01260a9c082825d04ae144c2ea91710fdd144e12e8257068a02a45068d050de913ae2ea8eca820b16f408242a7841646d401e80490b7a088c0f181fb0096010c006811b020a095c14d82a70baa20342a587ee854f32245b5945d2215082e024803d00860044007800d001613ac1058513054e088c8da85ab16b207e436881ec854f082c28983251cfe046a129cbf905222eaa105c0430096082c02484eb1bae09941298217054e4b8c7eb445da8da117453880c317211176a368a2509de030c5c442a78416010c024804b09d607cc6eb82650a26094c04982a70baa1fbc76583e10d2a2bbc08d84c309be064c22e8fd6854f012c105826500860124289800d1f11094e40f8ce6841713ac024803d0096010c00582230b5607e4289825321fe2d64082820a84a7144c01e804909d6010c0f6949109d600f4024804301b607b428982531ab62d62129c03d009213ac28980db008641340f6800b044616ac0fc8257045a003c15384eb03f600f402580430c5612a42ad91710952012401e804b008615641298dfe8ab749441598e23018e3a3a2acc559018e0f2c2158dfa8ab351c473a45138b7a13ae024803d0096010c00584eb0a2646d46f98be50ab2097412b836f044a156caec895b03ee402c17c8a9715162cc44fb455b97ca46d4480855b08be45fc88f8ea68ab736dc69e455989d6144c2ac8be50fe11566aec80da8a27195c19344eb86422a34024804b09d6010c12b803d03ed13ae021810a86871bc442893d110320d0c61e42a9888a0aa2257c63b111d122630e88870da5113649881b5226a488ca9192b128b630d435c82ed10490f2e70092511c8d0e1e942884c85931b5c2ee84ea8033197c3fb801883b7177436b82c90fc217e435481da85931abc35594bd1a61076e8ae867a82ff0514976410d9f6a417a07ec60f02fe18a2003c0fd113a001c09f8fe8800f001c78280fd0312043207ec00703b603f40ed8007021a3c120edc1db0d4e37220edc0071e0a0114125909f1fea0afc7f440fd91e23fa2003c0fd000e4d5401c4007800e49f47d888b31fd2451c0fd838709a23f741ef87af200a0b2487040fd8912001e1e5900d000e12b425584af1ff9001e7b380fd201e001c7f482b3057a3f747fa84cf1f09001e2ac8a3501fa403c1e583ef000e133c22640079ffa3d9c0ed87850e7216840038e1a889b085c2d9832d1c1a1134289455981fa12be8e6900e81fb03f43d48521095e00e207ecf670f523ff407e83f524a103f67f483cb201a3d9c01e82b3057a3f747fa80fd0c1e42e48ce87ab058e15841f28fb111c62f0c8024007800e3ec21e5c3cb0fce131c01c43cb91623fa47b382bd07963fd2086cf67021a23fc15d8fdd017e14c228cd14f1f4d12d634184b48a0b4ffc8eb81da895f1ea4132440d8236504c0e5423b8236072a0f3c9310cc224745f9410b882e1a9a082c40d0d4d03a643b80e88163005c28280b10ebe0172058c0b1002e43dc0fd9251021616f42d581f90396071c15d81052031042e00795c9001e0efc08183df0b56005c0fc83e72616003c3af81c70996079c0858181256220242bb939112522e6a0f3c01721ee16f42d581f9038e041630781051ef24fe49a28663017e08ea058c0b12722) (ReplayFast.packedGroup 6 0x15a45198a070ab62b241c4806f0ad2156423c854b0a8a1fa455e8ae915b61f44a5388448ad32b8427b855901f5156e2ac84f501f51566a568ae128fe1b9c0d588790ab22b4c2ad80f70ada1f1c310877b261a2ba22adc56908be04b49fa4559a95a33a22abc1a30132029a0ddc6bf03764a8a142d0b3160e0a144d6453d922e095a21dc43b18f914ce9618941258114b674992c08a5751442368fd28a3711c4af244178216036a191d5e126ae11ac475422fa58208bc19143c784ea34fc13b427f821e09fa0a5c9151225042e085814b0d32325a0a5c10b0cae2bb40a580e30216195c57683c700524a3c19280772a46177c28a43c7a262042e1e3810b2b090f1e0858417078d12d68e0936d16f1105e2e385910da618921e3c5e1021701dc20b923f0bbe042c28d84b4821701dc20b923f1cd2042c95891890136027434b90cf0bbe24c407186bb0b4a22147ed8869077e16fc306871f02360f1c26d8b59118e31e429594db20ba11b4517451b81c61ae42d3800489f3043c520448b914a0352205c6392a25076e0ed81b9265201bca6d86f3102e439423d88f3022604ec672828f021e29742ee80db1c3d076ea6d91b522c20d640dc86f3102e439422f811305e6043ca0a81db14b907de0d1809903ed0566803902b20f6102c838412189de2aaa07bc52101ee2494519848b01ee24942908121141614b40ac8a028243122c07b85430a5e048456f448b81ee14f44ff85431599048607b89250a4204840acc79513f615642e1830712a2281c9de847513f9048607b89250a42150c4bf80990f2a3a9455a84f90aae25fc27780fb2b7a2b046068ae881ef1484299855b0a7e03dc65a8ac702b22abc1b38aaf024225e404c894b15c2256c91b8291240605dc3bc872302a105662ad853301ee148465a853f158e0484333856e824350340904151821e058a090c1a10c4203ec621848b02a20564090415195764fd45708aaf0dca054c0a891ef07221de43d08159275a0fc486f956b243647f4541448b80ee188407d866708ee0564958851a82b3122ca9f40f78ab61bac297853f0a42157c56281a12a820324af391eb15b62ab4567845f08ea25dc1488379024e2ae404c80a5181a056407b455f9e22157a2b7c0db2bb9157e3758795117e15d405c818108ea06cc09083590abe188426488fb0656159e08781ca8abf25cc04c8ab68ab714cc2908a050ab656f4a56879513fa25444fd8a070abb0c1c9de455b8a662814375852101f647b43ca857508ea281c4fd895113fa0c5618a93bc8ab313e42ac84ef01f514ce2b485390a6618847cd455994020104501455795be010456b454f89ee03ea29bc6850a9d148e7e588fa8a2b085c61c419b8fb6066a289c8e9264114168fc95d689d7006c68d44c38a62015224dc47d1252001a247d14707690bd64a182f506122dd2224cbf917a24ef45d5417f86c205fa21dc5cb09d506fe1b681be886712b428241c1898207020cac00b03290d0e725880285bf11941a1401d803a0b7a20fc5911e25102631e849a805b00b42c343f7817e4fe21e7c1ab0ed50e063728cf480430084247436b8b321df21b1cb550b350d760e28f94868f1d1454a4191838a06421a2c46f08650d0e29787c485bf005438c42cb860e21ea164c2f31b5d0a1e0da8ee084df162c1e7426591c20b9420f41a78306064c60b405ba3be016c97140fb834e03ec5718265150e0a1c879897c84cb28240d0826504de2bac0d392bb15ce0b245514287941209bc575930515cd09be07d8ae3102e069e07d8ae315662b9c37281a720520a1c0db8a87141209bc03794a1012a0b2c1b98aa311f609940a2957485972b9c55981a7050e2a1c81480fb15c606dc03794a1186e282447d832b04ca3d0c20441a784de28245598367156603ec5718a09034a069c57386e507261de4165897d13362324606853f157e2b2c16ec4752bcd0b2e07d924915c5079676d9464834f03ec5718ae708e2118c4be81e5157d03ee573846d14120b2c57580fb15462b9c32f8365034e0ab207dc2cb05ba0d0c16f80fb04dd0d0e1658aeb14121c244be42df859609bc1b782cb15d62824132836d07010b7616582dd12fa09bc1b7893085bb0b2c575870914110b2e504856915ce0b2c1b982dd1a4a0b7c1a18ab3068a50a45f6836723ed0d1616e8ae712fa42bc504434385ba25f41658ae714124aec85742dfa2a640a216ec2dd281a2acc57388c314110b76a0688fa85972a8c2b482cb156650344be8a09028a148c5f442cb941205142b4852315ce0d74236853904ca1e8a156c53725ed0a9e36c89a084df2bac50482cb054e2b9c559807704de0a1ca2f8a8684df0a9c5738aeb156628241b581a5055a150c2ee826e85972b9c1658ab2855b2acc15682cba4a625f2156cab306d6498422f87730fae150443a846315ba2afc2a286a506c50a9e5738a0915662bac3b78ae284df3b6c9154265821e2822098d379020a35fa096c0770166481c096813101d1091e1e6820a846304a49c2420b910e1602102c3eb0a3107de2ee8ca883eb494425d81ca83e7301c80984ad200104de8b39154814f179c23880a30876035c38987d3014e180436e8bcc82470c1c5214105a6aa00440258043001a3a0413592110ace4e9a066c61d114503162de88ee80bf3b64826403d92da2a641488aa08023))))) (q (q (q (ReplayFast.packedGroup 6 0x2782070c0011756274418392b9089103465f79493000211244e840018002034473880010542057406881250236043c0288141063e13b40708ac28283072c0a0830b0ac905060e5814100ca4b540b741418396056c3a7814102df13b417c8b6082b7028c14484730e2604fc06c41418512179c37887ed03aa0ecc41f818301fa0e82092c11b0249034608d815d00020344092ca57021e04940e5830b0b7a2b1a092c10f063e038456340d182ba000415086f100a20504068863313fe05c4034812500ca1844523818f0e1a1e6ca0383c12c0656fa092c0a30512179c2398069040d03460ae805101a2163403240d181a205040ae811b07ae4aec0928ce510a62a6a092c06f00a205c403480e11c2a056c72f40d18282046c0ae80010542014431980d100ca4aec09281c101c22b32068c11b0c6611cc17e811b03822b34034830b17b603440e5414182ba0004150836f06b20144239811b028228b41ba8a5d0cbe0ab20a0c051024a05041ba8b8682830144371835910450496239925f0f7e1c5c11491131696043c17c81250282072c18f8a9a82bb000415089d112ba076c4eb811b11e6057413084ed139e0dbc0b782298636543a0edc1db0cd21bc408d88f307ae4aec4b9806502e20c2c12d831b132e3384ae541db934e257408d88f306c20dd413041d791f2063a000c1db000107060878a5c800346d4000916082bb0db44ae4001863e046c40b80510002275c4b9817102b9000618d831f05e6046c40b805101c22b340ae836f0001057620b85dd1e1103860b8822881a30c6c18f8997151e0a3c1144051858a0144068862b082e0dd40d9947a80a3075c07a82c517fe0c3406880e114b22fdc0a3805113a6068ca6d82cb00d2105c193837509720d845c292bb06e20704032837f0146057409390eb17e10b160eb80f500a2274c0b894db023608a60348f9e81c32fdc52c8c0106da08a45fc86d901c2536c21c40e181c20342114c34d01a301445d681d701a203d20ebc1d7175a08a45ff82c51802205ca6a42c5864608a60eb8bad01c229641eb95070c6630045fc836f29362e120ebc44f03ae0c8c0eb8bff0dc201444e98a591802536c1b384b906e62e140a282d283af075c60082cb14b20c7408d94db16ca0d9c08c826106e62e120ebca5900a21c944e940e1a42a01447aa89d280a30144070844f17590386028830b061e0e32028c0e1175a43cc0708bad036a014412f947b1ac24cac11480f518e22d940b881d729b6046c77340e1858a2fc492194ad01c10b1652c845317f2246422b880f0589115e23b812c88a701dc48c81b708f615048f5924909010e3607a932b17fd0b2e08d94db0395034652c89d301320c444e9828b035e0344388877706ce0e32068c9d3051601a4068817b05950b4e04c95748233051418381a506ce049414c82d307221a84351811902fd10ee35086ab0c0105c608f8170880f422474c8fbc87633db47b0842b1ed50d2603f8376864719d431542fd86da3282150c1a1035a311212dc11b11e6072a101c373097907fe0dc9124831f11ac89f415785fa0d2480041119252073a05bcfcf027a04fc12d40a7a2024474a398e0280e300d422983da80b304441d8401d80ee0fac055801d21220fb41f2857d00ea016403782210b7a01c4b03939121aa115c28880a70aee073c2ba8183250e0c8a053c07700de424410f818f0d3601dc1f583ed00ea007402c806f0442424410f85bd2c0e4354288808501064e443da818f0afa554404a80ab016e03b40ff81572bc24d5c14480a683ff0fdc17540ed976a143c62d40b786ee2d641508b9680b300ec02c821900f101d6037801d07da0f94848807707d6087c2de91730afa372412b8ec708761a94853401da12202dc03a83ed01da01bc1f580770076088404f8087039e2f942a88555098216ec00e40eda18a03b405b83ed00ea01dcb038505000d03b62de806e816f01bc2de807701b60fb403a806f000e088410c821f00ee0fac765917324aa5514ae7947317e501d61f6807707d624a41f2930b0ac228d4203820301b6128403a895b03fe5084076407580ee0fb449483e501b6101c98580ab07d601d42de821f0b7637242798093016d13ce00d89292616423c3ec8dc91ae2573c04982572bc6249a203c3ed00ee24a41f280ab00de01c49c884568407036caa241119836101a07ac0f5159213cc57081111562156c5034111822215644bd8725140d04462b480f515d2046c5648a0702222ac418381cb06560c842b7887906e613a45698203290915be2b48ab1140e03d41b384b88ad3281c07a855b28fd149e0a985270ce64a0491d83cd21bd157e2f685f1062503d62af8ae90ab225ec07a8ae10e12281a2afc62101f6533407ac0f7140e15bc2ac879515620de44bd81a9095215a404c95e70abe032423a8adb15a62af40a38127014a0d9c07a456f8a96281c2b4cae90ab225ec2ad87251561156e8b083750ab6043c1b78aa115d206e42ac897b034656c429095ed0c0617d4549455b95d203ec3158b6d09de2b6c0208ad28ab31564558855b15d2281c0d085690ade2b84a5692f922c203ec55083590ae600622b7c559156215a4503855b15d215bc1b78aa12bda13dc549938f01f515be2ac8ab10fd6153a2b4ca070ab62ba42ac8ab10a4214ec96e8ae08ab71564a068ab08ab3) (ReplayFast.packedGroup 6 0x4a3c8ac818500da0ac410e85bb06323de40c786632342173c267906112523474890894480db00a401c804f251e06241fd805e809f015401c8657082e14c404491bd0c4a242c2df821d01da259c02787a907be0f9c26594fb06d652640468a2b098617dc671404f826a0f8401c85310cae46f42df890b01da259c10e86250c1600749be808900aa00a4071805f01e23d0c02792e319d611f46dd81b500da13ea09ac0390a62195c8de890b01da259c00e862526fa0154014841707de3b2c078804f226a12349b292e307b503c6042937307163b04878955e81db195c8de80390b7e08740ed4089805200e48b040558cae18ac32b862700521bb401c8657082e1834305860922d205c44688060805300e4071865700524c1c02a808901da03c42c8832b064a14548378183255103c601488ae81db195c014934e8113195c014862a80ab00a432b862b0cae00a407686c50112242c23d9307029e00e419583250486046c20f80550a4a0984ab982912c1503b632b95d481130f8401486572ba60182014c657064a00e40e18155042e02240148967146a038c32b84170dee03b4a9182f11dbe1b24942924919be132ca4b88d481db070c10b808900521bdc32b814f146a00e4071841707c211ecac780ed05e23b7c3648dbf19be525c02a40ed81c60eb2044c03901c6195c20b81550112183c298832b064a08742dd8f7905b6468433185cf030e1af434780ed249e575a076c41701e20ef402c40898cae0cac01c8417043a022432b890b007205544b380ed0b76087451a8011077a07ec25480e3082e0c9437b90a7249e08b47ed84b304c21e745f3841524a23e2a076c21d03f612a451a841701e200341de813500b2235491c84c107c203b20aac039082e094c0e14135877a1a2c267826a81e300e420b909f01133dd402f407193da13dc4f9404f830623f461f403982be195c01c839706ea0e641db91bd0c4a18ac9be8a850c1618240278077078647ac07782870b7e039c1f384772882557c10b8245013a0d8c6dd90c0809f195c01c83750c4a18348de8399150a18ac1db836f06b2105c17985bf042e0c6403883df07ce132c2be94fb1dca001c049804f0946145a038c0390cae0dd48de85bf042e08840fd8399150a18ac25486250c1218349be83b7072e0fdc20b8089031a064c270807107de1734225836308fa09cc73f80ed026a3b749288ddd1e6e3cd40788ef6826b04d409d810f079629e42ee8a74826b043c09d84ef0eae0f2a076ceb924a23762044c0390cae0dd48de85bf0632085c0fd8399150a178c31584a90c4a1824306937d076e0dbc1cb83f7082e04acaaf852102de05f4044809304ae4e449b28135033a20d40aa94050a8a526462b803722ca03b20bec4a304ea09149ce893505764944198416f98ea13844d484430316128c5b3412b820a158a027c04f01da13dc27693ce81db043c6a0404f809e06b427b8c1d09da08e45328c1502fa2e2a027c45d18ad00e632b832507ee0cac10b804f048a0f1c2dd86f7146a00e4178818b0306064c097812b01da0d5c658837706921a44049816f0d3619e20b7c7fd1fb617ac24d40ed8b2a02ac1db954f2af601fa01cc6570656085c19283f70dee1ae43648a850d3600e40558a33125500e632b86b90d922a141b9869b0d8201ac19282e10c1228d41958217009e0b4c1fb8245078e1bdc20b80ed00720f7c1f3962b00f64ac4083c42d02dd00e625481fb09a6041c01c89af214e0702172c145148500e62ba803885a70c941fb8245078e1bdc20b935502361344af48f430a8200e6a4b8038809f105c32b8325146a0cac10b804f04ae0fdc37b82e505a61a441b990270fde0f9c54884110aea0f12172c657082e1ea445593d30fde495428942d3aafe18943158fd90c121a2c839404faafe0fdc668869b22e2013c3128fd90c1241ca163d491291e11cc5b742c586ea2f94129c21d04a908a67a88b58840f1acc00341db882e09520e0cdd924a20ec2014c0290a6106fe2838d2b0036100a0c7c0ab082e16ec33195dc82e357c48b0416f8e6a44f20aed0bb1ca1056e72281391e7103e61da93f4819f105c71b815b07ce0f847158d4f1c5a10ac20a8dd31c6a38bc04394411ae21b4c0ae8e3302de135c06780f90d7a1a3ca4c85dd182a13dc60740cf882e056c1f08e2d07ce353c6e98e371c5610ac71a84151c5e0574719816f2882021c6b886d30c12316c06782e51c4210cc6fb80451071033e20b815b07ce353c6e98e371c5610547179441085638d40438d710da618240b78c5b058e169c1f08e2d02ba38cc26b8e07019e07ec2df416f882e056c1f38e2b1a9e374c71b842b1c6a1054717815d1c6612b4a2080871ae21b4c1f08e2d14f61ae42d3892709be062c0c181930206381c4088e2107ee0b9a0aec4c10949056e7188e3709fa10942108e3526b638aa0a8c8e5135d050686f811188fa0442092c10305d903861b9928281a32b5488a8158812f01444e88001012e2e0c52b8c9304a602645d58d090ef21c8c0a289d1035e054204bc00100a227445d586e504a60c1c82c87710e960384032915f044a41b405187790e460de452b811b021e072c130837317fa06fc5fa8b73024a034418e8127012e2b1a092ca5700a200045d586e513a2094c18390590ef21c8c5fe81bf17ea046c08782612202)) (q (ReplayFast.packedGroup 6 0xe408583e7101a435c06f83770fde175412c40df801e002c2c8858900ee00d4a21945d046a12141a192cd055500d60148039000a05441bb824501be03940a4859109ce16543388b7110ee00d49be812b0ca624b201ac039000a0ddc23d80770aa218d40a9884915a200d4ac7414982a2091401c800506ee037c072847b00ee06342a8863502a61cac4d7814916ad06360a88245007200141bb822700520632113c07702a61cac5b989af029240ea0c6d1150257054412580df01ca04ac08583e714da3e5c1608d6c82a3037c072812b000a042c1f3847b02a2089c0c68551222a29b4014813d1ad9063601c80050966039406f818d02a627644d782d916ad089e01480df01ca04ac03b814a8443154488a8302831b00e400284b300ee054ca1489d9250226bc12090b104460ed47524151800a042c9be81510ba605820a8c005103900262eb83030cde1542002c029000a00240a885a70b7d05460a8800500120ffa0a8c0050072002447d81510906088413f818d047508860028039001223ec08583e72af9063601c88fb08f609fc13181cb09924f4c008885d1f19054600480052a190026002803908f641e422f86210c36046c00485e3025205440e582cb081a09fc28041518c36002409486c9000a00e40858077151a031ca8880bf111a05240b0944d0a45031e54686c92a4a16bc16440098c9a1884374800502160f9c23d807f0d7a058433286670cd214dc004886519bd00269b982d6800b16f400280770ea600e423d907908be0f84004806102f2526430f8d892b9a031ca4b85e706ce048c280400989c601dc1d440058c9a00e4002945116b2119c81f85e70c8a11ec7e981230a7241e422f9497252100163048d890c9a11dc35c80770d8215ec30486c90ea6042c004822307c200140e8818d0136092c1208c870d3e05442eb418d8072042c1f3847b00ee517485b8fcf232206fc26f949680131934304810b00ee090c1c1800903b5052609783ac81ff046c0e581130c5d039e18388c2811f00bc1dd4039844e06d403b808f0fb60f8401c945d01ce43fc6cd8149064e516c35c84e301fd05260da80770072023c87f87db01ce366c1f092e901ff042c1f3847b1f1a0bfa01cc0ff011e0f9c0c68039029246fa0c6d629064e240400440ff9c1e023e014847702160f9c23d807702921d4c14d80ff031a1544269808f1e861fba0c6c3e128b61ae407f84dd05361adc0a4893103f606d403b818d28ba510c3fd851f029211dc9be8404831b12a408583e708f6092c7a183f7293208842ee818d24a2251a07fc29b28b61aec35b80770ea60524498810b01fe124c2488f79058a142428385d7119e0914a2d86b900ee1d4c0da945d01ce43fc176887f03a2185a162c1b507ce01dcaaf8f4301ce041443040ff80ee1d4c0a481b507ce0b14aaf8f4301fe039c082887e858b052423d85508537052431542938be648ba143c5dd1799088698e8c22811f4df48de8401011e3b0a056c09b015a43f47ec42198bba07920efc9330e4d056e3d48002818f52640bc8b952b99015e00193e7066600fe01483f4805b041447b4003800600a4824400380060f9409f8e4480070b141f7800304424122001c3ef0006087c7c9856105e60a1c00382c11e7204149f081170b7a4bc45f940038052000c016803f2092451c0ad403f805a00fc001402da092000c985825f210a001c0fd8215043e3ef41d58e4527621cfc3a38751005a09048968406805b001c75980c7060e0a4a001c2c51f26097c00384172126167c0019049044207ec8428e45005a085c39994af1f79000e7c98003057a41aa001cf93082e424c2cf82c503f60a6c12f9085000e09147ea85c1059a391410c8fbd0b46015c0ef80030c290b3603383ee858b01bc1f7429ba616105c29e428780ee3914014813f20910a1695891330c2d09ce03b80290445094e232929a8473146ca2841eb9fa65144091903f0b1a5792086c4fd021a07ac114c2290852109c83242299d42109474f410d821a41740f5d1cd0111076e7a2829a824b049417541c98aea15dc35c954c838723eca28875316b216ec05c81c90a96070c0ed8c4c839302e447d94510ea6557c2a281230392076c0a741c991f62d640e4903f125e111c0f192c105fe090411141db96b223ec0f1903f03d60a2402795e4839351442ab95e508f211ec46a913d01d5070eaaf91270c3e1bac05f838683830a1457e89a5050a2dea0cec6612b9d066e1d3818f882e3f3a0c6c2cd1f0d06261168b7282c3058412a417d805219820b8c44104ed048e187812282df189c953860d18e9057e21e8e6682ab1d942d6414fa7f24df4114413589d213d44ef40f19222127a076c5750aee1ae4ae1408d8b7207242e98312811304ec0e5406d8c3604a43aa405591922082027c47b249211e48f48541036e0fbca9186b9065224ec88840398cae242c3ed8e190b7e169ca86803901c646fc7078c8319e23d0c25384d2805301b432b890b0052013c37680552a82187c01c80e3251e456423e818103060614443906101124624046821d0d96066c193408d80720154027861f00521bb432b890b01c601b4aa0928f08fa221c8ac818520c2076c044d1a112ce409c1a5857a80db0074014804f0cae105c044806d058a0ac2044c657003a00a402a804f2a82187c01c80e3082e) (q (ReplayFast.packedGroup 6 0x1449881b52bb244d48848375223e094407592b1224a02b405980af013a1ae4230810f00c600cc0e5830f093d018e027800300ee185c49b80f8806b013c001810b00e600d404e809b00c603ac12080b701760b2c07481cb09f255bc5c780eb038a042c0028d6b03a616f407140e9800600141a78d6b208613342129040817711b451f94791fc102de0278003016e3eac40540b7809e02ec07480b7095d02ee0018307173d02de8ef90c280c700d403980b7009e03a400185bd1d76026c04e8a8d095e368423680f5000a02ec70280ef038e013c03b8e1d0aaa018c24440ef8216013c0018077000a548c07485bd1b423aec0ee846d026203d410782091c02377c210827f1d6e37ea074c52b000502de01a80730216013c0018077000a03a407780f1256235a46c780ff04aa35ac86f8b93052602dc6dc40ff8136013c1228635057202de09880b681e303a408580051b1903be0748035013601cc02785bd0dea042c0028d8f01de055454240ef80ee00141f740e9806a042c855800300ee13449ad81cb02760a542128e3480e701cc02780030a5616f4374804f000600145468ebb0c76544407480b304de02ec496889681c7013c0018005293204b427b849e80e7013c001807301fe11b416540738c3e1884027800300e60d6474280e301de0d9c5cf824702f103be33480e3000601dc002812b08c20cbc105826f054a46841e8918910ee3662039c61f0c42042c027800500e61ea426280f12cb624ac1ef820a80e735ac34d8d68809f01cc03b800507de01cca5680770b52013a039c07303a601cc02680eb22d607140db8077000a467c07785bb0a824aac8f484cd10fe1adc15284b3011a036e09d80da80e700d40978101036e01dc0029229255601cc04d828519ee1ad4312412f820206dc03b8005256230dc45c40e9aa2203a2080c035000a04049ad8540820300149bf80771b820ac2074c077000a0bac177812f020203a205cd5db162d018603080b900c211d48da818d02ba0fa43d4917c82bb05748c8418d8d8a001409a829110d601420aecfef1fc60abc215913d225a3fb42a39394826b04d458f412b800602cc23040df837656d40e0811510a5036e095800501be37e40ae80291c520b0413080db1aea48e20aec15d0255037e095800501be57a40aecdd507ce105c0ae8e3881bf06340c8812b07c238ec20b8e41043a098470a82151c1207ec00283e71c72408425d859d07761dfc37c873b01bd06462de818d83a658a471c8dd5082e05762178e4082a309c40b0412b825638e471e841708423902095c15102561a9c720412b9c7a04ac0a8c4171c8238f4212935b1c7d04ae2148dd482270c1418480fa81d7001403b824b01d503c600180f10ace1182078c0f10005041e20b825881cb4a9c0c8407580ea00a474d4075827e01d46ed40dfa1f24ec426a825f05c5030e04c82528183026409140638a161542029c1d103c608ba01fc10f06c2030a001c005021601dc01a809d00a600fc6fe824b1c7a037c001815d00c64d546f64063a13e0afc718403f806a0014029809b00ee042c0e6803f00c607ec02b83f50eda044c0ae4063807e00d4002809d00c65724001406380a601dc002803f039a042c928876d02ba12a484d8507037e095423c93c6807f07340028077007e01dc02980051c9a201c00187a91bda0b040148e3080a7037c002805300c60394095800300ee042c06083ef020e347474685a1214a3572083c00500ee037c1f785a900c6039401a812b020e026c6b8815502931b4c2df4107800a01dc9588007006a026c08581cf10da02cc884826304de041c0aa8422820f0014083412b97ba00d2089c5d128690396002807700521462031c053000a01dc01a85bd0b7600a40728063221206d4a06844d015e0a149be82a281cb00a402981fb006a001406f8003013a4d2409f80e480c7014c1398077005216ec2de80052562548c00380df006a026c04e804f07de018c42a8d8919822f3ca4b4053806a09041258005000e01dca9180df0006026c04e810b213e24c409590d7042a16f4a2a805316b21c7ca3982e90262597c6c881c3292d014e00280c120be3edc2ce80530f0212a4089811b075d04ae01a809d1875039682d88071f01037e3d480050052081201ac07701d6001601a864d006a1b2400286b9150902de13f81ca8123162c2d593be811b0ddc25982608073043c5084035811a11ec002855507ce042c01c8035016e130404840b78072001401a810b08ee437c12c808d08f618d469b860f0c4a0d0c3298c728123154441792411c85023601a810b07ce1fbc05b80350072037c072808d012204ac546810b07ce3f3a095c077006a51746d34091800a162c3129321012200d403b945d00721954190812b1c9e0bc4823857a825716bc0f79103047902362c580050c4a023431440e581be162c01a810b04ae096401c800506ee03945b9903b016e01dca2e862502560c74887412ba1ae003423b840481cb02dc23b840081bf02dc08580352afe01dca2180050072166c3068ec3264212c412c40b7806a001401c847b016e037c49686590de9037e08583e70fdd02de01a80df046a01dca2184850216095c9da83e7016d037e0858035000a00e406f837704b1037e2c880df1b12001401c847b0b9e08dc93786bd0b7a1bd206fc035000a) (ReplayFast.packedGroup 6 0x6520c5c03d05c1054620b95dc804f105c0134093812600620a5c2a907f1006e00d838a829308042c7414188da0ab2096c4010c4d04ae17981dc823f118c0cb411d86463f3207ec45f080903be1a4809d000d03a6032924517310316155825a817b041408e408583aa02f2016cd75005901b631c829a80bf18e4adf82cb031614741be401980da0064140805e8033006401e808501f60b248b08412810b0b6c0368283003200f48b082e7065d01ce27b80fe80db01b400c82c922c201cc85a81c480e700f427b832e80db00f4036933d150501b600c91610591017e14480f4803300641ac82c906ea0dbc1bf805f00da07bc14180e880db00f419786d500da0a0c113865f028a13dc5b6951f025601cc2778051008204b2036c23d0cbe051436a84f716da547c0e2820509de0194020810080bf00f419786d5051e0a0476481a3160e0b4402884f716da13bc85a8b3b00822cca00cc05f007a03ec1ac82c906ea0dbc1bf83bb09ee043c0d08379293a006201ec03d05921bc408f80f500da043c0d0802917ca0e7c8da837f06de0de436b83bb0a7619fc2fb949a80db00f4164811f00bf03d44fa8289046d00f6014803c807f118c0df403d80be0eac01e86f1023e46d48928183030a09ec2d282d90626159201ec05f075600f436485a51f9a0b64546811b0822072a01ec05f04ee09ec112822d03260ecc29180ef01ea037401e80f1010a00fc14894e680bf09c403691b5023e01bc8ef80c500224de49e9805e818b4fd404e851880db03142d5864d00da09c40a58377064e0524219812901fa45e40c5841103ba072a062c27123be16ac326806d0ca6052c008837726f20c9c1e990f7018a17b40ef405f8b56017c87b802d0281052e20b8150828318ec4d54133a726042a086c10d015e0a34096410d85160a3c5db40f1846e0a444fd40ef80de123c065c1cb0276033a042c237045e08ec0a286e5034a0e4414c833680bf09d413c81f10d9200ca023c5bd082e011c02f821f07060b8ca3983a9021a5512023c417010a027c02181d1008e0952042c4170b7a024cb0f8085010e35d41c182e328e60cc41d4841507be467c26e88d9069212fc7d9404780be105c2dd85bd003a088c04f800b008e07e41f780cb2c2e15f40ce83cd02661914579814081970e9c20d83b10a32052c17595e7046a032a03bc6050dbe10240e888f480e303bc1e787b701e201c427a857d0f2a064423a85210a8a070c03b924b06de0872078c0ef01e20bec1e7809b0fca1b84318864a879f03bc1ac877b088e0f3c04d44478ec203c407794c106de0a6410e42fb85f603ba221cf991a39104e27b8378858b504c7ff8260838307041c6829502ea0b12103ca2714ee104c51840df87ce001c2128f628007000c06f40538006081a01ac03500a501b601a806c8473000c11c4071800601c20a7c035029d05be01a816e8883000c7ba41eb800607aa0e0c00303810b8e00182e2833b000c0ce43c580060f1221ec0030b090b1e00182c68873000c7ab4433806a157a150c0030541025e00180968283000c0a0425b8006096a000c003000110b601a84ea86c700d41b1442b806a14ca211c00320cd107e01a8488807b000c01e42a9806a0aa220dc00320650fee00183fa882b000c2884411800614920f6c00303d9101e0018ee4880b000c24e4401806a106a0efc03503bd0ffe01a8ca283b300d40ec40cb8006032a1fac0032aa10fa6001945887cb00d47bc43db806a30e21e9c03511b506ee00181ba87a3000c67c43cb80061c121e3c0030bd10f0e01a8c82877b00d427243bb800629f21dbc00317ad0ec600195d6875f00d476643ad800626621d4c00317e50e9e00190a68743000c4824399800630821cbc0032215007e001801e871b000c4af43878006581a1bfc0031d450de6001897486e3000c462436b8006420a0f0c00303c10d5e00195e8869f000c812434d806a3f6a1a5c03506ad04d600181348693000c4944343806a239a199c0031d510cc601a8bb4865f000c4f74329806a1902193c035183d0c8e01a8932863f000c479431d80061d0a189c03507a50bae01a8dac85cf000c6d142e1800640a216dc0030fbd0b6601a831285af000cb1542d3806a224a166c00312b50b2e01a87588593000c35942c58006260215cc0032b690aae00195e4854b000c9b242a38006520a14dc03526350a560018fa2852700d444342858006535a13fc003272109ce01a888284df00d43314263806a218a04fc003013d091e00190ac847b000c4c14025806a009211dc00312d508de0018950845f000c4b74227800626b210ec0031361082e001896c841300d42cd42058006262a0f7c00312a5073e0018992838f000c4c241c5800626320e1c003139906fe00189b2836f000c4e141b5800625720c8c00313ad0636001899682f3000c4ea415d800626d2098c003134d04be00189ce825b000c4ee412b800627a2088c0031379042e00189788203000c4c440ff8006264207cc00312fd03c600189a281df000c4f940eb80062562074c00312c5038e00189568177000c4aa40b780062592059c003131d02be00189b6815b000c4dd40ab800626fa04ec00308f9026e00189c080ef000c4f3407380062792031c0031371013e0018110806b02ac001c029000500161838486800700d4027800300ee)))) (q (q (ReplayFast.packedGroup 6 0x11413f82152181005e1ab9629049618cc0278261006e043c0dd4009809e00dc00b9629008a092c12783570012025c01a8047072e020a04bc2610436036a004c045213e025c0278017008a092c12780a7001202d42ee948f010502d65ac9042814f025c0278017008a092c1278083291e1774127824b008a005c027808306ae0984054814d056a408a04bc04f002e0114125824f217a020c02382f4810702a4b044009809e00dc00b962904820114125824f22c2046404f8093010e0024110404f806e0114125809f009e12cc05a81e0809f42f4023c24b073e1ae41ce8183006e0904b1481190c66024c8b08045013e02040548017042a10e417781e7082900de1278017008a092c095824f002e00be0228357213e00bc0548036805f0afc05482ae802f005c1f38007005e093c01383eb04960d5c023804f0cee0dc2027c01707d60d5c9ad8c50808f412c130402f87ce092c8b0824f002e009cb148241008a001c16b809f010600bc1aa926d0cda0f92017c4b3081e3fca00bd629002e0114125909f07ce011a00bd62900060904022824b06ae477c08c8017213e08541f384950dbe029c1d5827704ea162c35d8185032633341de82d921ca0f12015c26305d1000e08f8241008a092c1278357013e02a413f8083012e00ac00081252c52189c30686090c16000c24186890126458486081e3005d000e34f9169217e000a015d19f10e2351425991610aaa00ac063804e812f0114054811f233e0904125824f06ae09840ac8303012e4584208411f808a02a409490ab023e093c120804500b2025e2aa854d1eb61a1404e827f054a0ebc04b8c9d0c1a0a4c1944129a156093c46a4125800245d208fc24b02520004438812522c20904022824f023e0d441af919f025702a426c411f849604a4000812522c2093c120804526b6047a094c12500a2092c8b08241008a093c1ab80950c56467c15280a9006e3c5426c88d306d604f409d8d1f033904961ab8125233e055a092c35704964d6c8b08045213e3dc486b845101ca085412185bd0d92183c6b7411f8152154c83f84d8823311a4108915a80fb16f401e402f8822136a015c6330c561bb41ae4027804e007470f4027804e00ac1ab83e7239a3a2c0038427202900ae014801d1c3e3c2409c8fee804f400c0138f6d0b4201f4784802b0f0a1ce47b685a1005e06f410680291fdd01f608c831d11aa01f402c4119a6aa09aa013c027027e3fba072c82d01ca000431440c18a72122a05ec0c10555003e00780bc81af046406b83e700ea105c11491cd230104660cd954507c204641e483d88233019c1f680ce81d3007406740d787d6033a063d1df0031007e043801e8153021c04f40978bd6175a046c001011a56f4254811b2826105c37784a918262f846528097233e235c1b14097849212dc5c08f4e811b12a405486ef012e11d487281830b6e16f4254811b2826151c169808d018e1034438812a818f16f4328878706420a4c2f98ccb096a0bc204bc5bd007a12a404b830b00521032054c0010aa5025e1178aa7069e03d44fd80a50bca068c08a87f905be4074556407f814a047a02fc255003f011404f40018dd2007c20b800105961a7a000c0290c9a007400f80010c36188437480bf0d0e01fc2bd8129012e16f401e952519c202a40ab805f03a60ed204bc02917c9017e67280c70395007e30d8621025a186c00f86970d3618842e7824302c1007e34286d28003049436986210c360144000801f02ba0a4c5cc8129057228e406b852108d6025c386879b0cd60fc407483c1024a017c8c7852f1751025e00080c302b9007e310800101ae148404b83f50c360a4c20b81250dd21a7c05f835902520ae402880650d921b941c987710e96007c0da81b70c6e09a40ea82250af206040c191dd05e204c408c818c803f188406b85210c36105c09286e90d3e0d64028812900ca028c00f847108a9007e30d8293082e049437480d70a421a7c1ac862100a20004523801f0862303204bc61b0526105c09286e901ae148434f83590c420004094805100ca41e44078b950c42186c028809701ae1484000812900ca0a4c0ae8cc5173214d4335940707e20f0402f8eaa81af1884000861b02520ae402882930bc605fc06b880f012e45941e540d7832e05fc31080010c3604a415c805100ca0a4c0a1815d1732068c051846b02ce035c8b7870d028a051c3cd8b77175219ac2a3838e82cf1884000814302ba02640cb4143832e05fc31080010c3604a415c805100ca0a4c0d292030ef21dc4391874b034206dc134822502360c7c1308167236202fc0a191dd026106860cb862100a21b9433e419782fe1884000861b02520ae40288293036a28e4523801f035e1b941c98c0d0ef21e8420e866a82ff188430d8051052600040bf81b5147215745234195a2ce15b20bfc3590c42000430d8129057201440328293082e0d9c0ae8b9908d606540bf8096832b05740d98ba92012030a0bfd1671195049609287630ee219a434386210002046c1fa819d00a20654372826108220e4a092c6670cd21a1c32d86c10c42000408d819d032a09840cb817f06760a5c15a8a23005204920cec11b0589065e0878a2c832b0d6c1b38a2c82ff05fc9778a5483232e9c0e24133866604ca061c1a30185033e01480ce801f003c2164017802e) (ReplayFast.packedGroup 6 0xfe435e807901164ba419083b4811700741f083df178d01e62db8dbd065a125c118401580861a94020801500db01b40454015808601041df803d002a0f8420b85c32c8a141c46a4015801601e402180410d4a4ba400a935300da062c1908f9080db036c06b4015804a12641a1400b8086010435280d7001600541ea806d01b6022a01fc471007d014604d80931749010e06b83f501ba00f4021811114822edc03480e109d20142070c0051796044437785451e1e56f42e181851742117c05280c30e1a1c3c3cd871d059e2dec904933707e2437c24981fd087e4a045b98b170bc6099413e404381ba00f41fa800501ae038404d8a45177601a4238812701aa1c34388879b008613a40cc854501ca56f45d240e58136029433583f124122dfc1bd814501e5010e01e804281c3037406fc03d0099037600284170116035c06e83410bba009c277810c81bb13bc5db40db89ea01440ae886f1731035e4fd80d701ba048406d8aaf000a2ad411780f50d4a01045538aad00ff197403f40dd81ae13d455440db81be037406d40df81b60d6420b80e1002d036e06f8417002e036c070c22f01ea08b453f80f7026d037e07a80db06e627ec3f98ab481b72a6407a822f0dc6208c4fd40d781f6035c0008ab481af105c0c5804f01e9008e0118cd881a30c64a39402ba76a4f4c01540c985820982011c0230fa503162bd834c8127030c38a8e2480fb197c1b2814080c3152494288ba80ab199c2a48150809b1774021403b83721bcc0149124800b013401d85710f1e001200fc04705fd001601d801f0052000434d800504c1007e0308029009a0f8401d8521003e000434d800522d605bc02a40618052013401d83e700c2000434d80051719018600f8001269d001600f916b018a013423a803b0a8e0184a0a81cb024600141b382df177d0186030830f0395018600f916b28260c24017c02f0276033a02fc03d008d00ee20b803b0dd633bc000801f1855005e00b82588077105c00087950076017c10b832a80bf00043ca803b0dd6007c192857903064a9c05f83da80770004375804d08ea00ec00f806100be07fc5ac4061803e01341ee879502de2d64030403b8dd627ac01d80bf05d9017e9538d6d225a063a01dc63b0c7e189c00fc04d08be152c00082dd0ffa550420b819f0306007c1798b59055623ec05e800500761a1c05f912716d60bb40ea81e30d9240fc1cb826d0e1a094a01dd5410002007c47d8b5905e61ff40c184170a96061c942910f04dd007e014801f07ce013200fc6eb082e550406482dd0c3e00042a584a9009a13fc6b6818f0cce510400f822b21be00ec2bd8647258207ec1d38e5a809b105caf38c272c4a0134855869b00bd01566c8805107ea036c3628a5308e20a4402a406b80fa011a026d625082e013476596250d0a013434d80012bce4a9c375811b184e007420b800301a2110c06b806b0052383c12a88d317b2024a06dc17909de04ba02fc25d233e017c76540d785865622045c0d7179a02ac5e48a4301164c1458c408b81b6035c5e680ab1792022c5e284731486497c3de87970a761bd414381f7013210d45be807507e219cc0a99303031202741f48a1904ca4b8a06dc0d7179a02ac5e4808b178a11cc52180950671035e0458bc501562f24521858d1632035c0a993f681af2f2437180ab16fa56e4411408b81ae2df45e480ab148607dc5e68547013256e40458baf0a7e045408d8e6104c209141288f07254e0a548ef8ca48117290c06b95b916fa2f2405581f7179a02640d180db06f601045dc8127021e058c38d808b014a0b745d140db81ae0b945be40d782a619cc06b818b052a4c0c0c480db0a3a40ec0f184a281b71514a7e40d781ae054c3398b5d0dd6151ca5d80e104064cc42ef86190212437c14983fe81af2f241438042818f2dbc17c8737145102d61dc815f063a0a7a054c6b102e1029e12f83a8813f2e842328110812f011c6e4408388be347c034808280b3011c02c40838b7a03da040c04704d5019e07a8a0508e608da027c5dd004d0136027854900024a9c347869b0a1a01343428697003a189c035860f00ce3af43b2957680cf4d6c043815507dd013e990869b0d2e0964043804e80bf4c84083404d80be013434d869704aa17541e1405f803e017c34d869704b1017e026868f26421524072404f80be0962026c445133a151c04e40478086011c8e683e7000e10a49ad8e53009a3994160802901ad01360268c2c808f0f9c06f80070852109416b8e888087105c013403789e200260048375000601bc000832b1e8a00241ba8001007603d407d803709ee04ca01bc00906ea000447d832b0d3600da01dc00906ea0914001800100de0cac7a288fb0656152c01b801904e605a413c403781ee3fb2017c06701d1005e001825480130024021803b00522f9400088fb0195002620b8441000758a412580090006093c00b81870c3e19941f24017849e092c02280030012005c054827f013e020401b802f000e0d2402387ca805f0114054809f0102027402383a1005d00de7f980371fe6009c20784d9000e0e6407780478c3e0a4a01bc0270a9610647fb4017801209fc02282410152000c12780370002005c30f87aa802f024c30f8016806f0904022827f0b161eac2dd8018802f09bc2eb82088013002400b96290482)) (q (ReplayFast.packedGroup 6 0x11e02784f7008d00fe028803f00b201840318b491686073c0d48009003e28848da814506322bec14c8173014a15f423a8b2280c700fc02c806100a2002400f8005082e2d042e2837515ea005c14c8a1b044a53041b09327188d0186004801f00760f5c5a14059809e014e27b8045008d00fe028803b00a6197c004801f0542016450d803f0c660d640a0405980a200ec029807d03ee0712029c0b3167e2f8c50e4051941e013c584805109ee2c145858b6d09de2c0c27a8b0100820192028c04f000a0114582404f801216f400f4047807e2d22022c4f7143e2d143718047163201140398417021e13b459a83750c5a018459e8529028e41d2023c4f7143e0e245a2903f118501162378072807f01cc38484f7143d00260fd800900320144023803b000200fc5a38045168644ec510403f83f6006420b805100d2013c004803b00322cfc36c846f007e2872023c051008e07ec0048019168a01a40d48053168200145a486d70bba075ca588b2080a707ec0238051168a01a400c913b143d01460fd8009007607140d6804701fe07ec0048001039e00ec0e280b300321d04355814106b205f2023c051008e07ec00c8417004e1774022800509ee0642028c30d01d1012e5a1836d1435011e03480b2808b01a40e74009803200240028417004e011c0058045003e0e0403487790e2611c42ee80d51441011e0048005001601140d7801f00322d1c20b80470db6009c037831100d20e5470b8779084210bca5240098016007c182804500122cfc237800b0032319450e40098032105c01385dd0012002c00c8045003e0dc45a1805309ee2d241888b4306e2105c01388010862020a004c04508e2002c20b801f00320c140258a1b04ce200403285210011012e0058045035e1b9400c801f060a0e543bc871308e231940c880d4808b002c00f80190166105c01385dd039e00140e281ef08da226200fc01f1506001454480f50032013200fc54f0032105c01380f500021774544400d803a01141ab800d082e095c066811a801b16dc2de84170c9a58a401e90d7001a194c04b814b003d01162de803d1f21003e01483e707d60ee4007815b0a31003e1f583e707be00a402c80510b7a003c1b7857d082e03f419a833d05ae095c1c1804501960b1c0688406808b15f407e84c72cb6101a007c0510b7a003c0228397008d011600780510b7a016401483df07d601141258c35020601ec1fb84df074e1ea47ac40458052003c02885bd0b7601641ef83e707d60ee406581ed0096056c11f84c7239a0e0c02292e901da101a022c8a727c20d2c0318fed1fd612ac0224063838200141d8400f805201442de83eb00be2d6402c83df07ce01ec668800f048a30d493a810309be101c1e28006801f032c1d284d1001e04d202fc52d08550146014841707be0f9c1f5805100be46a48a08019000e009c031800b0226074c0678f5d1fca3ea47a2859f029203d2031c05f0b7e00a45f291bc80a3017c1f5802900b208fc2df8245082e076c4398901068e0cfc028405980d61ea401483eb082e016412e838307be0f9c0658063236a0e7c1ce891d0d721aec0c1818509c6116c17180ee80c702f411c8074806b2d6401a81ea80b3000c1fd4057827e0222028c5a7034e0242022cb591821008e0e78369038d0056023919080270edc013400b80a2002c036907d00c6005402c81b1109e008c01e80d7075a248c02b82a70f821c4403484ed21a603645d98bb7012a004c05080a30bba0d1458883f1008901b6031801500b20144011803d0016035c02b801500b206c40288923109e0eb42b687c10f9e1c443dd87ad0f7e1d74011803d0016035c03490d301b20254050817702f6028c03c847f00da2f045de8b1329261d040228b530d5e4c84180808505a901e6205802280db4754281843b1795015e1d681b11246213c2b687c10e22027402b806921a644fc5ce80131749018e011803d00a2005402c80d7075a213c67e80630132434a031c1b1109e33f42b68a41148a177488c874114221aac8e88359285212ca02cc05100b1004e32e842f0025016604d811101be008a00ac00b1b4202b400a80d680a30004011c00b01ae008c0568c430029008e27b800b0046035c0c580ab00d22f14055913b148501162f9841708b243641d083e3129900260048080808744a40e3403f83620302011cbc90222035c18b801580d203a2005c0150016001406b90e70086011402c8023007e2f345df80ab00fe2e8a01fc03f00a217742fe87cd0fae1a0202cc0d707a20a3c0df870700c5011601f811114822f2c5d08bbd179202640d186d5014a21141f987b10f661f74388879f0186034c21f820f0d5e192a021c0150d4a11d40218597008a02ac27780ae808b11c403a8099147613bc521404388ea005420b80432c3e021c2f98019008e2352021c475087a0e1c158401580160014377801508ea56cc9148553030a58f420f82d907fa084a00ac03d008e007400a8005082e00f4014800b227a01641578553099e313201fc03f013d005601e8417002a11d404b402381d629045228a37004628f200ac00b007a001420b801f082e100c00690d71fb1002e20b80430d4a010400a800d00da1bbc31c800b2842467c02280490c0e3bea005c0430d4a010403686390dde0054006800b082e035c00e85b705a6) (q (ReplayFast.packedGroup 6 0x142dd862526fa1834003838300a6000c00b8c250036013c8bd8f9080070004002802917ca0034003838300a616ec9be811d03a2000c3158625082e0dbc00484cf27a6102402780808013007c7c84007800a16ec014800d00022f94312860b0082041408b89f126f24f4c3048033236a001c163830f018d001e014801500810016014800117ca00348df4001803a00140009147005200341c18003020a105c0038017001e00245ac9451055601540ec828900990026014800d00020e0c0018005082e001c00b800f276a259c85b4001800a04140038029001a105c6ba8f450002088c0048b5903d21c7c01986271b7e1892004c005082e00a40078012800b105c014800d0082000c1c180090016053c0028034801700a40114009801a003c47d87db2a1a46fc1e18fce800f0024003800b0022229c86b823f24fa00a40068019008e001401040198052003401f803d00a2061435d91710af20f12005c0070052003400c80450016009411140198052002400ac00f082e004e009803a800f0024003841724fa000c014800d002a2d64024802a800f0024014800d001e105c455917107ee009c016802f007207cc018859d011e1dfc3d2804307c2001c2b58b5903923f4a004c041006e08fc00481d1005200341c1801900a2012c1e2800506ed00660228022801300a40068019001101060148040806f00dc014800d0706105c00180570d36020202bc029001a003c20b814f00ad00de014800d07ee00dc016401f803e029c0e5401f80b2043c144801e80b3043c10340379f4200da005c0010622002a012c8fb004a2d6202bc02d00064642004d1410011015602f80088027004c05a40538152002200cc25f0031014603b8008809f097c171404d84be10da025c24d0011006e12f801a808f097c1d8404584be0e5a021c01311b90106009805c807f09d4004403d84ee002201dc0131ef500e60098f60806f004c769403180263daa017c0131be900b60098f5c804b078c0044023805e072a010d55906ed004e0108029082e0d5c009801d00460acc6e8813f004700740e6800d03b5008601480570042004c00e80cf05823792010c2b30576072a009c00f005200940e680210046007411181e3217256a400980b0804700a401281cd0042007420b82230b5607ec3078939056e508c016801303ea008a010c0290041009600e81cd00020ed400691a8804700748a580cf027a37aa010c0bf0c1e00343124013857a0322000c013006200042a7831b00190006000803d01ea013401240018042008c0008f488043004c95d800906de00c407a80250dae008c0108285000208dc03381950a42329c1c240318046008450240258002282c011c0010046009455283610002008c0128aa5028a008407c80f515ca1b8c3ad40258002008c01080f901ea2b9400992bb0b1a0022011c0f50dae17740098021050a0b3401188c1001207dc95d8709153d008e07a85dd021639b410592bb0012006414e40218076004e0098021007a002c0d5800101ea009490087790046002c0d58021007a009400980f501ee11c410c402580023a92011ca0b01ea03dc23888c88027008420b8001007a004a010c021000203e400580fb076e03dca7140218002002c01080fb004a03d417b8779052200c407b8471062a23240118ac080630004005802101f6009492980f4804b03d414881ab141603dc23883150bba27f40f280238d4a13bc68b4021859a0082000c005059a0004010c00b060e03d437280f7004205b407380990215008600580f5140a03c44004001800a0b34142800101f600847cd8f6f09e213dc087805501ee042c56c8099028e0b7c03a81651576108c390805b0e22002400c8c04804300040028036803f01c405b80bb02ea038a004c009003e4be401f401f8046007c58c802109ea0192010c023003e2c64004800516362c5c2778b1100821a94010401f8046071c58b84710012001405c801f16361b5c0d48a11008602340fb854306da0094032805119f61c8458987990a8a3ba490440258132150c1b6816a80432c4c3838b0c803f008c01c40098012011c01040098042008c00f81c7162e1b8c004835906e628444118050803f0094004c02100c2008401180091636000402240098012007c319802109ee01a2010c031004201940118b150012007c3198c088063008c58a802586de00fa010c023162a00fc1b78009003e012c1d186b900622d0c3198417002e08cc50d82fd26f20414ae680210049012e0118b15007e0dbc0258417002e08d41cd804f0cd20312027c023162a286c0c18009003e00fc1b7863300d22d0c5b68b390a4e5732025c009003e008c58a803f06de18cc034830f082e005c1199617073a0e7c50d804b1686060435b8fe105fa0d4c008937911ed008e0358389009e014c1518005071a0164123930d09de1dcc3eb8291004613d443a806300c901ae027805900d601b40f78a1f09de285c3528315142501b60278053143601ae027830700b23b143bc87130e46014c0d5838906ce043c03581c508e202648e483c680d7013c02c800500da01ac07f406d800a0c1c02c84ef00da073c59b86a5277a2c8a036c72f00b101ae9298b4880d3014c5a0406382020104102405980b22d1c0008059168e00140228b3e80b3016450e40618cea011a02cc7250165) (ReplayFast.packedGroup 0 0x1d000200a4006841717ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35153 : (runProg 6 (evenMask 217) (s35153,get4 s35153 0) p35153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h12 h26 h38 h44 h76 h78 h86 h88 h90 h100 h102 h108 h116 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7527 u88 88),(R u1 Z3 1)⟩,⟨Z973,(R Z5067 u78 78),Z973,Z973⟩,⟨(R Z1918 u102 102),(R Z5851 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2884 u52 52),Z6762,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z221 65),Z4320,Z7728,(R u65 Z221 65)⟩,⟨Z1188,Z5215,Z1188,Z1188⟩,⟨Z2104,Z6069,Z2104,Z2104⟩,⟨(R Z3203 u58 58),(R Z6949 u88 88),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4630,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1402 12),Z5448,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2317,Z6246,Z2317,Z2317⟩,⟨Z3325,(R Z7085 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4800,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5683,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z6544,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,Z7231,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4022,Z7581,(R u65 Z31 65)⟩,⟨(R u116 Z1016 116),(R Z5101 u78 78),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1936 38),(R Z5870 u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u122 Z3003 122),Z6806,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z300,Z4366,Z7813,Z300⟩,⟨Z1274,(R Z5255 u120 120),Z1274,Z1274⟩,⟨Z2131,Z6110,Z2131,Z2131⟩,⟨(R u63 Z3232 63),Z6980,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4676,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5486,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2348,(R Z6363 u88 88),Z2348,Z2348⟩,⟨Z3455,Z7112,Z3455,Z3455⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4836,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1655,(R Z5729 u120 120),Z1655,Z1655⟩,⟨(R u49 Z2551 49),Z6604,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3686,Z7276,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u78 78),Z7639,(R u65 Z65 65)⟩,⟨(R u86 Z1108 86),(R (R Z5145 u78 78) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2002,Z5982,Z2002,Z2002⟩,⟨(R u127 Z3061 127),Z6837,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4468,Z353,Z353⟩,⟨(R u26 Z1302 26),Z5291,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u122 Z2168 122),Z6138,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3253 127),Z7009,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u12 Z586 12),Z4714,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1479,Z5504,Z1479,Z1479⟩,⟨Z2367,Z6423,Z2367,Z2367⟩,⟨Z3505,Z7143,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4858,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6658,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3761,Z7370,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4180 u78 78) u120 120),Z7674,(R u65 Z129 65)⟩,⟨Z1130,(R Z5179 u78 78),Z1130,Z1130⟩,⟨(R u38 Z2032 38),Z6030,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3140 63),Z6897,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z390,Z4530,Z390,Z390⟩,⟨Z1377,(R Z5307 u120 120),Z1377,Z1377⟩,⟨(R Z2238 u108 108),Z6184,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3271 63),Z7047,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R Z4764 u78 78),Z691,Z691⟩,⟨(R u26 Z1506 26),Z5632,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6486,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3579,(R Z7205 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z941,Z4893,Z941,Z941⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5829 u120 120),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6732,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,⟨Z3862,(R Z7501 u88 88),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u78 78),(R Z7542 u88 88),(R u1 Z18 1)⟩,⟨Z981,(R Z5071 u78 78),Z981,Z981⟩,⟨Z1923,Z5856,Z1923,Z1923⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6768,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4340,Z7741,(R u65 Z232 65)⟩,⟨Z1192,Z5221,Z1192,Z1192⟩,⟨Z2109,Z6076,Z2109,Z2109⟩,⟨Z3211,(R Z6955 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),(R Z4640 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1407 26),Z5452,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2328,Z6280,Z2328,Z2328⟩,⟨Z3357,(R Z7093 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),Z4807,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6562,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3644,Z7238,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,Z7590,(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R Z5125 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1940 38),Z5907,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),Z6818,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4428,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1283 u90 90),Z5261,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u63 Z3237 63),Z6985,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4684 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1445 u76 76),Z5490,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2352,(R Z6386 u88 88),Z2352,Z2352⟩,⟨Z3462,Z7119,Z3462,Z3462⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4844,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5733,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6614,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3703,(R Z7308 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u78 78),Z7645,(R u65 Z69 65)⟩,⟨(R u86 Z1112 86),(R Z5166 u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2009,Z5991,Z2009,Z2009⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨Z366,Z4484,Z366,Z366⟩,⟨Z1343,(R Z5295 u120 120),Z1343,Z1343⟩,⟨(R u122 Z2172 122),Z6147,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3257 127),Z7018,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4722 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z5508,Z1490,Z1490⟩,⟨Z2380,Z6442,Z2380,Z2380⟩,⟨Z3524,Z7154,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4879,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5750 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6694,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3773,(R Z7404 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4194,Z7689,(R u12 Z158 12)⟩,⟨Z1153,(R Z5183 u78 78),Z1153,Z1153⟩,⟨Z2039,Z6035,Z2039,Z2039⟩,⟨(R u127 Z3154 127),Z6907,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z401,Z4538,Z401,Z401⟩,⟨Z1388,(R Z5311 u120 120),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6192,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3291 127),Z7055,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z695,Z4769,Z695,Z695⟩,⟨(R u26 Z1513 26),Z5639,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2454,Z6496,Z2454,Z2454⟩,⟨Z3594,(R Z7209 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z951,(R Z4898 u120 120),Z951,Z951⟩,⟨(R u100 Z1857 100),Z5833,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2826 63),Z6737,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3868,(R Z7505 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R Z7550 u88 88),(R u65 Z22 65)⟩,⟨Z998,(R Z5091 u78 78),Z998,Z998⟩,⟨(R u38 Z1928 38),(R Z5860 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2952 113),Z6777,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4350,Z7750,(R u65 Z239 65)⟩,⟨Z1202,Z5243,Z1202,Z1202⟩,⟨Z2115,Z6088,Z2115,Z2115⟩,⟨(R u122 Z3216 122),Z6969,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u12 Z472 12),Z4652,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1411 12),Z5458,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2338,Z6311,Z2338,Z2338⟩,⟨Z3395,Z7098,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),Z4811,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,Z5703,Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6572,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3651,Z7249,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4038 u120 120),Z7603,(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R (R Z5135 u78 78) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z1944 38),Z5955,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3025 63),Z6822,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4446,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),(R Z5265 u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2141,Z6124,Z2141,Z2141⟩,⟨(R u63 Z3242 63),Z6993,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4694,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨Z3467,Z7124,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),Z4848,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6623,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3737,(R Z7313 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R Z4164 u78 78),Z7653,Z88⟩,⟨(R u86 Z1122 86),(R Z5171 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2019,Z6000,Z2019,Z2019⟩,⟨(R u116 Z3106 116),Z6867,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z374,Z4498,Z374,Z374⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨(R u122 Z2182 122),Z6156,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3261 127),Z7037,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5601,Z1495,Z1495⟩,⟨(R (R Z2398 u78 78) u102 102),Z6454,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3547,(R Z7174 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u86 Z902 86),Z4885,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u100 Z1798 100),Z5819,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),Z6718,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3830,Z7421,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4210,Z7695,(R u100 Z177 100)⟩,⟨Z1168,(R Z5188 u78 78),Z1168,Z1168⟩,⟨(R u38 Z2046 38),Z6050,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3165 127),Z6911,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4546,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,Z5436,Z1393,Z1393⟩,⟨(R u44 Z2254 44),Z6200,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3297 127),Z7066,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4776,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1530,(R Z5650 u120 120),Z1530,Z1530⟩,⟨Z2495,Z6519,Z2495,Z2495⟩,⟨Z3614,Z7218,Z3614,Z3614⟩⟩,⟨⟨Z964,(R Z4902 u120 120),Z964,Z964⟩,⟨Z1871,(R Z5840 u120 120),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6746,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3876,(R Z7512 u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,Z7568,(R u65 Z27 65)⟩,⟨(R u116 Z1006 116),(R Z5097 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1932 38),Z5864,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2958 113),(R Z6798 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4358 u120 120),Z7774,(R u38 Z262 38)⟩,⟨(R u26 Z1236 26),Z5247,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2122,Z6102,Z2122,Z2122⟩,⟨(R u122 Z3221 122),Z6974,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4662 u120 120),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1425,Z5462,Z1425,Z1425⟩,⟨Z2343,(R Z6354 u88 88),Z2343,Z2343⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),Z4832,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,Z5725,Z1645,Z1645⟩,⟨(R u113 Z2538 113),Z6586,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3675,Z7255,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,Z7628,(R u1 Z45 1)⟩,⟨Z1063,(R Z5141 u78 78),Z1063,Z1063⟩,⟨Z1978,Z5964,Z1978,Z1978⟩,⟨(R u127 Z3050 127),Z6829,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4458 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),Z5287,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2149 44),Z6131,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3249 127),Z6999,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4704,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1469,Z5499,Z1469,Z1469⟩,⟨(R u38 Z2363 38),Z6411,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3496,Z7130,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z794 79),Z4854,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u116 Z2682 116),Z6639,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3756,Z7341,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4173 u78 78),Z7665,(R u65 Z117 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5175 u78 78) u120 120),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2027,Z6015,Z2027,Z2027⟩,⟨(R u116 Z3115 116),Z6891,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z378,Z4512,Z378,Z378⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨Z2229,Z6172,Z2229,Z2229⟩,⟨(R u63 Z3267 63),Z7043,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z681,(R Z4757 u78 78),Z681,Z681⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6464,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3572,(R Z7188 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z925,Z4889,Z925,Z925⟩,⟨Z1809,(R Z5825 u120 120),Z1809,Z1809⟩,⟨Z2753,Z6723,Z2753,Z2753⟩,⟨Z3858,(R Z7490 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4242 u120 120),Z7708,(R Z188 u76 76)⟩,⟨(R Z1179 u88 88),(R Z5192 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2065,Z6062,Z2065,Z2065⟩,⟨(R Z3198 u58 58),Z6925,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4622,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z5441,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2295,Z6218,Z2295,Z2295⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),Z4780,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5659,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),Z6538,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3618,Z7227,Z3618,Z3618⟩⟩,⟨⟨Z969,(R Z5061 u78 78),Z969,Z969⟩,⟨Z1897,(R Z5847 u120 120),Z1897,Z1897⟩,⟨(R Z2880 u52 52),Z6753,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3880,(R Z7520 u88 88),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7529 u88 88),(R u1 Z4 1)⟩,⟨Z975,(R Z5068 u78 78),Z975,Z975⟩,⟨(R Z1919 u102 102),Z5853,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2885 u52 52),(R Z6765 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u65 Z225 65),Z4322,Z7733,(R u65 Z225 65)⟩,⟨Z1189,Z5218,Z1189,Z1189⟩,⟨Z2105,Z6070,Z2105,Z2105⟩,⟨(R u122 Z3208 122),(R Z6951 u88 88),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4634,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1404 12),Z5449,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2318,Z6247,Z2318,Z2318⟩,⟨Z3327,(R Z7087 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4801,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5689,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6547,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3637,Z7232,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4024,Z7586,(R u65 Z32 65)⟩,⟨(R Z1017 u88 88),(R Z5120 u78 78),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1937 38),Z5871,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u122 (R Z3012 u114 114) 122),Z6808,(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4368,Z7828,(R u15 Z308 15)⟩,⟨Z1277,Z5256,Z1277,Z1277⟩,⟨Z2133,Z6112,Z2133,Z2133⟩,⟨(R u63 Z3233 63),Z6982,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4678,Z512,Z512⟩,⟨(R Z1442 u90 90),Z5487,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2349,(R Z6370 u88 88),Z2349,Z2349⟩,⟨Z3456,Z7114,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),Z4837,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),Z5730,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6606,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3688,Z7279,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u78 78),Z7641,(R u65 Z66 65)⟩,⟨(R u86 Z1109 86),(R Z5146 u78 78),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2004,Z5984,Z2004,Z2004⟩,⟨(R u127 Z3062 127),Z6840,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z356,Z4470,Z356,Z356⟩,⟨(R u26 Z1305 26),Z5292,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2169,Z6139,Z2169,Z2169⟩,⟨(R u127 Z3254 127),Z7010,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨Z1480,Z5505,Z1480,Z1480⟩,⟨(R u38 Z2368 38),Z6428,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3517,Z7145,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4876,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5747 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3762,Z7375,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4184 u78 78),Z7676,(R u65 Z130 65)⟩,⟨Z1132,(R (R Z5180 u78 78) u120 120),Z1132,Z1132⟩,⟨(R u38 Z2033 38),Z6031,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3151 127),Z6899,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z392,Z4532,Z392,Z392⟩,⟨Z1381,Z5308,Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z6186,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3272 63),Z7049,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,(R (R Z4765 u78 78) u120 120),Z692,Z692⟩,⟨(R u26 Z1507 26),Z5634,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6488,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3589,(R Z7206 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z948,Z4894,Z948,Z948⟩,⟨(R u100 Z1851 100),Z5830,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2806,(R Z6734 u88 88),Z2806,Z2806⟩,⟨Z3863,(R Z7502 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R Z7544 u88 88),(R u65 Z19 65)⟩,⟨Z982,(R Z5072 u78 78),Z982,Z982⟩,⟨(R u38 Z1925 38),(R Z5857 u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6769,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z233 65),Z4344,Z7742,(R u65 Z233 65)⟩,⟨Z1199,Z5235,Z1199,Z1199⟩,⟨Z2110,Z6079,Z2110,Z2110⟩,⟨Z3213,(R Z6957 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z455,Z4644,Z455,Z455⟩,⟨(R u26 (R u12 Z1408 12) 26),Z5453,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨Z2329,Z6298,Z2329,Z2329⟩,⟨Z3359,Z7095,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),Z4808,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1617,Z5696,Z1617,Z1617⟩,⟨(R u113 Z2531 113),Z6563,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3645,Z7240,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,Z7591,(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z5127 u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z1941 38),Z5915,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),Z6819,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4438,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),Z5262,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),Z6120,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3238 63),Z6986,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4686,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5491 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2353 38),(R Z6388 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3463,Z7120,Z3463,Z3463⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4845,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5734,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6615,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3706,(R Z7309 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u78 78),Z7646,(R u65 Z70 65)⟩,⟨(R u86 Z1119 86),(R Z5167 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2013,Z5995,Z2013,Z2013⟩,⟨(R (R Z3093 u52 52) u58 58),Z6861,(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨Z369,Z4488,Z369,Z369⟩,⟨Z1355,Z5296,Z1355,Z1355⟩,⟨(R u122 Z2179 122),Z6148,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3258 127),Z7020,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4724 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z5591,Z1491,Z1491⟩,⟨Z2386,Z6450,Z2386,Z2386⟩,⟨Z3536,Z7156,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4880 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,(R Z5751 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z6695,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3826,Z7412,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4202,Z7690,(R Z164 u36 36)⟩,⟨Z1154,(R Z5185 u78 78),Z1154,Z1154⟩,⟨Z2040,Z6036,Z2040,Z2040⟩,⟨(R u127 Z3162 127),Z6908,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4540,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1389,Z5312,Z1389,Z1389⟩,⟨(R u44 Z2248 44),Z6194,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3293 127),Z7056,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z696,Z4771,Z696,Z696⟩,⟨Z1516,(R Z5644 u120 120),Z1516,Z1516⟩,⟨(R u44 Z2465 44),Z6500,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3595,(R Z7211 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z952,Z4899,Z952,Z952⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5834,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2846 127),Z6738,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3873,(R Z7506 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R Z7553 u88 88),(R u65 Z23 65)⟩,⟨Z999,(R Z5094 u78 78),Z999,Z999⟩,⟨(R u38 Z1929 38),(R Z5861 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2953 113),(R Z6794 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,Z4352,Z7752,Z244⟩,⟨(R Z1203 u22 22),(R Z5244 u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2116,Z6094,Z2116,Z2116⟩,⟨Z3217,Z6971,Z3217,Z3217⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4656,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1412,Z5459,Z1412,Z1412⟩,⟨Z2339,Z6327,Z2339,Z2339⟩,⟨Z3397,Z7100,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),Z4812,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1630,Z5704,Z1630,Z1630⟩,⟨(R u113 Z2535 113),Z6574,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3665,Z7250,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4040 u120 120),Z7614,(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),(R Z5136 u78 78),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z1945 38),Z5959,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z3037 63),Z6823,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4448,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1290 26),Z5266,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2143,Z6126,Z2143,Z2143⟩,⟨(R u63 Z3244 63),Z6994,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4696,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5496 u120 120),Z1465,Z1465⟩,⟨(R u38 Z2359 38),Z6406,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3488,Z7126,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),Z4851,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6624,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3738,Z7321,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4168 u78 78),Z7658,(R u1 Z91 1)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5172 u78 78),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2022,Z6003,Z2022,Z2022⟩,⟨(R u122 (R u116 Z3108 116) 122),(R Z6887 u88 88),(R u122 (R u116 Z3108 116) 122),(R u122 (R u116 Z3108 116) 122)⟩⟩,⟨⟨Z375,Z4500,Z375,Z375⟩,⟨Z1364,(R Z5300 u120 120),Z1364,Z1364⟩,⟨(R Z2184 u108 108),Z6162,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7039 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4753 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z5603,Z1496,Z1496⟩,⟨(R (R Z2399 u78 78) u102 102),Z6456,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3563,Z7176,Z3563,Z3563⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4886 u120 120),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u100 Z1799 100),(R Z5820 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),Z6719,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3831,Z7440,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,Z4230,Z7697,Z179⟩,⟨Z1171,(R Z5189 u78 78),Z1171,Z1171⟩,⟨Z2050,Z6054,Z2050,Z2050⟩,⟨(R u127 Z3166 127),Z6913,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,Z4548,Z406,Z406⟩,⟨Z1394,Z5438,Z1394,Z1394⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6204,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3300 127),Z7070,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4777,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u86 Z1535 86),(R Z5651 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2496,Z6526,Z2496,Z2496⟩,⟨Z3615,Z7220,Z3615,Z3615⟩⟩,⟨⟨Z965,Z4903,Z965,Z965⟩,⟨(R u38 Z1873 38),Z5841,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),Z6748,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3877,(R Z7514 u88 88),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,Z7570,(R u65 Z28 65)⟩,⟨Z1010,(R Z5098 u78 78),Z1010,Z1010⟩,⟨(R u38 Z1933 38),Z5865,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u122 Z2992 122),(R Z6799 u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4360 u120 120),Z7799,(R u86 Z276 86)⟩,⟨(R u26 Z1238 26),Z5251,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2125,Z6104,Z2125,Z2125⟩,⟨(R u122 Z3222 122),Z6975,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4664 u120 120),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1427,Z5463,Z1427,Z1427⟩,⟨Z2344,(R Z6358 u88 88),Z2344,Z2344⟩,⟨Z3451,Z7109,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),Z4833,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1651,Z5726,Z1651,Z1651⟩,⟨(R (R u113 Z2540 113) u114 114),Z6588,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3680,Z7265,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,Z7633,(R u65 Z62 65)⟩,⟨Z1064,(R Z5142 u78 78),Z1064,Z1064⟩,⟨Z1989,(R Z5974 u88 88),Z1989,Z1989⟩,⟨(R u127 Z3051 127),Z6830,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4460 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1296 26),Z5288,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2151 44),Z6132,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3250 127),Z7001,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4708,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1470,(R Z5500 u120 120),Z1470,Z1470⟩,⟨Z2364,Z6412,Z2364,Z2364⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4855,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1736 u36 36),Z5742,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6640,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3758,Z7351,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4174 u78 78),Z7667,(R u65 Z126 65)⟩,⟨(R u86 Z1127 86),(R Z5176 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2028,Z6016,Z2028,Z2028⟩,⟨Z3124,Z6892,Z3124,Z3124⟩⟩,⟨⟨Z379,Z4522,Z379,Z379⟩,⟨Z1371,(R Z5304 u120 120),Z1371,Z1371⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R u63 Z3268 63),Z7044,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,(R Z4760 u78 78),Z688,Z688⟩,⟨(R u26 Z1501 26),Z5607,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6466,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3574,(R Z7202 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z926,Z4890,Z926,Z926⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R u38 Z2765 38),Z6724,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3859,(R Z7491 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4250,Z7710,(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z5209,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2074 100),Z6063,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3199 u58 58),Z6930,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4624,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),Z5442,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2300,Z6220,Z2300,Z2300⟩,⟨Z3320,(R Z7082 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R Z4781 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5660 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2504,Z6539,Z2504,Z2504⟩,⟨Z3619,Z7228,Z3619,Z3619⟩⟩,⟨⟨Z970,(R Z5062 u78 78),Z970,Z970⟩,⟨Z1911,Z5848,Z1911,Z1911⟩,⟨(R Z2881 u52 52),Z6754,(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3881,(R Z7523 u88 88),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R Z7532 u88 88),(R u1 Z5 1)⟩,⟨Z976,(R Z5069 u78 78),Z976,Z976⟩,⟨(R Z1920 u102 102),(R Z5854 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6766,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),Z4326,Z7734,(R u65 Z226 65)⟩,⟨Z1190,(R Z5219 u120 120),Z1190,Z1190⟩,⟨Z2107,Z6071,Z2107,Z2107⟩,⟨(R u122 Z3209 122),(R Z6952 u88 88),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1405 26),Z5450,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨Z3351,(R Z7088 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4802,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5690 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6555,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3641,Z7234,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4026,Z7588,(R u65 Z34 65)⟩,⟨Z1023,(R Z5123 u78 78),Z1023,Z1023⟩,⟨(R u38 Z1938 38),(R Z5872 u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),Z6811,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,Z5257,Z1280,Z1280⟩,⟨Z2134,(R Z6114 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3234 63),Z6983,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4680,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5488,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2350 38),(R Z6374 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3458,Z7116,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4838,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),Z5731,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6607,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3697,Z7288,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4140 u78 78),Z7643,(R u65 Z67 65)⟩,⟨(R u86 Z1110 86),(R Z5147 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2006,Z5988,Z2006,Z2006⟩,⟨(R u127 Z3063 127),Z6841,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z359,Z4472,Z359,Z359⟩,⟨(R (R u26 Z1311 26) u58 58),Z5293,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u122 Z2170 122),Z6140,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3255 127),Z7012,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4718,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z5506 u120 120),Z1482,Z1482⟩,⟨Z2375,Z6434,Z2375,Z2375⟩,⟨Z3519,Z7148,Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4877,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1787 u36 36),Z5748,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6660,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3763,Z7381,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z139,(R Z4186 u78 78),Z7683,Z139⟩,⟨Z1135,(R Z5181 u78 78),Z1135,Z1135⟩,⟨(R u38 Z2034 38),Z6032,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3152 127),(R Z6903 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z394,Z4534,Z394,Z394⟩,⟨Z1382,Z5309,Z1382,Z1382⟩,⟨Z2241,Z6188,Z2241,Z2241⟩,⟨(R u63 Z3273 63),Z7051,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,(R Z4766 u78 78),Z693,Z693⟩,⟨Z1510,(R Z5635 u120 120),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6494,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3591,(R Z7207 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z949,(R Z4895 u120 120),Z949,Z949⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5831,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3864,(R Z7503 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R Z7546 u88 88),(R u65 Z20 65)⟩,⟨Z984,(R Z5089 u78 78),Z984,Z984⟩,⟨(R u38 Z1926 38),Z5858,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6771,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z237 65),Z4346,Z7744,(R u65 Z237 65)⟩,⟨Z1200,Z5236,Z1200,Z1200⟩,⟨Z2112,Z6086,Z2112,Z2112⟩,⟨(R u122 Z3214 122),Z6959,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z459,Z4646,Z459,Z459⟩,⟨(R u26 Z1409 26),Z5456,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2330,Z6302,Z2330,Z2330⟩,⟨Z3392,Z7096,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),Z4809,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1627,(R Z5699 u120 120),Z1627,Z1627⟩,⟨(R u113 Z2532 113),Z6564,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3647,Z7241,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,Z7593,(R u1 Z38 1)⟩,⟨(R u86 Z1051 86),(R Z5131 u78 78),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z1942 38),Z5947,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3018,Z6820,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z4440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),Z5263,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),Z6122,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3239 63),Z6990,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4688,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5492,Z1447,Z1447⟩,⟨(R u38 Z2356 38),(R Z6394 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3464,Z7121,Z3464,Z3464⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4846 u120 120),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5735 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3733,(R Z7310 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4158 u78 78),Z7648,(R u65 Z71 65)⟩,⟨(R u86 Z1120 86),(R Z5168 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2015,Z5998,Z2015,Z2015⟩,⟨(R u122 (R u116 Z3099 116) 122),Z6863,(R u122 (R u116 Z3099 116) 122),(R u122 (R u116 Z3099 116) 122)⟩⟩,⟨⟨Z370,Z4492,Z370,Z370⟩,⟨Z1356,Z5297,Z1356,Z1356⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨(R u127 Z3259 127),Z7025,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4726 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z5596,Z1492,Z1492⟩,⟨(R (R Z2396 u78 78) u102 102),Z6451,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3540,Z7159,Z3540,Z3540⟩⟩,⟨⟨Z864,Z4882,Z864,Z864⟩,⟨(R u100 Z1796 100),Z5752,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),Z6696,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3827,Z7413,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z173,Z4206,Z7691,Z173⟩,⟨Z1155,(R Z5186 u78 78),Z1155,Z1155⟩,⟨(R u38 Z2044 38),Z6039,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3163 127),Z6909,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4542 u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1390,Z5431,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6195,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3294 127),Z7057,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z697,Z4772,Z697,Z697⟩,⟨(R u26 Z1519 26),(R Z5647 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2478,Z6512,Z2478,Z2478⟩,⟨Z3596,(R Z7213 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z960,Z4900,Z960,Z960⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5835 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u127 Z2847 127),Z6741,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3874,(R Z7508 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R Z7562 u88 88),(R u65 Z24 65)⟩,⟨(R u116 Z1000 116),(R Z5095 u78 78),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1930 38),Z5862,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2955 113),(R Z6795 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4354,Z7757,Z247⟩,⟨(R Z1205 u22 22),Z5245,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2119,Z6095,Z2119,Z2119⟩,⟨Z3219,Z6972,Z3219,Z3219⟩⟩,⟨⟨(R u26 Z478 26),Z4658,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u12 Z1413 12),Z5460,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2341,(R Z6350 u88 88),Z2341,Z2341⟩,⟨Z3399,Z7101,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),Z4827,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1631,(R Z5705 u120 120),Z1631,Z1631⟩,⟨(R u113 Z2536 113),Z6575,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3671,Z7251,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,Z7616,(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),(R Z5137 u78 78),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z1948 38),Z5960,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z3045 127),Z6825,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4454,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1291 26),Z5267,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨(R u63 Z3247 63),Z6995,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4698 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1467,Z5497,Z1467,Z1467⟩,⟨Z2361,Z6408,Z2361,Z2361⟩,⟨Z3489,Z7128,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),Z4852,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5739,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6630,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3739,Z7322,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4170 u78 78),Z7660,(R u1 Z92 1)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z5173 u78 78),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2024,Z6007,Z2024,Z2024⟩,⟨(R u122 Z3110 122),Z6889,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z376,(R Z4502 u120 120),Z376,Z376⟩,⟨Z1366,Z5301,Z1366,Z1366⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨(R u63 Z3265 63),Z7041,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4755 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1497,Z5604,Z1497,Z1497⟩,⟨(R (R Z2400 u78 78) u102 102),Z6458,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3564,Z7181,Z3564,Z3564⟩⟩,⟨⟨Z917,Z4887,Z917,Z917⟩,⟨(R u100 Z1800 100),Z5823,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z6720,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3832,Z7446,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4232,Z7705,(R u100 Z183 100)⟩,⟨(R Z1176 u88 88),(R (R Z5190 u78 78) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2061 100),Z6058,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3177,Z6915,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),Z4550,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),Z5439,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6207,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3316 u120 120),Z7071,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u15 Z731 15),Z4778,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1541 86),Z5652,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2501 u108 108),Z6534,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3616,Z7221,Z3616,Z3616⟩⟩,⟨⟨Z966,(R Z5058 u78 78),Z966,Z966⟩,⟨(R u38 Z1879 38),Z5843,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2855 u120 120),(R Z6750 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3878,(R Z7515 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,Z7571,(R u65 Z29 65)⟩,⟨(R u116 Z1011 116),(R (R Z5099 u78 78) u120 120),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1934 38),Z5868,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u122 Z2994 122),(R Z6802 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u86 Z285 86),Z4362,Z7801,(R u86 Z285 86)⟩,⟨(R u26 Z1239 26),Z5253,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2128,Z6106,Z2128,Z2128⟩,⟨Z3223,Z6976,Z3223,Z3223⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4668,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1429,Z5481,Z1429,Z1429⟩,⟨Z2345,(R Z6360 u88 88),Z2345,Z2345⟩,⟨Z3452,Z7110,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),Z4834,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),Z5727,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2547 49),Z6595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3682,Z7268,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4122 u78 78),Z7635,(R u65 Z63 65)⟩,⟨Z1075,(R Z5143 u78 78),Z1075,Z1075⟩,⟨Z1998,Z5978,Z1998,Z1998⟩,⟨(R u127 Z3056 127),Z6832,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4464,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1299 26),(R Z5289 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2154,Z6135,Z2154,Z2154⟩,⟨(R u127 Z3251 127),Z7002,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4710 u120 120),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1471,Z5501,Z1471,Z1471⟩,⟨(R u38 Z2365 38),Z6416,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3500,Z7133,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4856 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1753 100),(R Z5744 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6647,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3759,Z7355,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u78 78),Z7669,(R u65 Z127 65)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z5177 u78 78),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2029,Z6022,Z2029,Z2029⟩,⟨(R u63 Z3127 63),Z6893,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,Z4524,Z380,Z380⟩,⟨Z1375,Z5305,Z1375,Z1375⟩,⟨(R Z2236 u108 108),(R Z6178 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3269 63),Z7045,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4761 u78 78),Z689,Z689⟩,⟨Z1503,Z5628,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6467,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3575,(R Z7203 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z938,(R Z4891 u120 120),Z938,Z938⟩,⟨(R u100 Z1845 100),Z5827,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u38 Z2767 38),Z6729,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3860,(R Z7494 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4252,Z7714,(R u1 Z201 1)⟩,⟨Z1181,Z5210,Z1181,Z1181⟩,⟨(R (R Z2080 u102 102) u120 120),Z6064,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3200 u58 58),(R Z6947 u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4626,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z5443,Z1399,Z1399⟩,⟨Z2303,Z6228,Z2303,Z2303⟩,⟨Z3323,(R Z7083 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),Z4782,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5661,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u108 108),Z6540,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3620,Z7229,Z3620,Z3620⟩⟩,⟨⟨Z971,(R Z5065 u78 78),Z971,Z971⟩,⟨Z1913,Z5849,Z1913,Z1913⟩,⟨(R Z2882 u52 52),Z6757,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3882,(R Z7524 u88 88),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3978 u78 78),(R Z7539 u88 88),(R u1 Z9 1)⟩,⟨Z978,(R (R Z5070 u78 78) u120 120),Z978,Z978⟩,⟨(R Z1922 u102 102),Z5855,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),Z6767,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4328,Z7739,(R u65 Z227 65)⟩,⟨Z1191,Z5220,Z1191,Z1191⟩,⟨Z2108,Z6075,Z2108,Z2108⟩,⟨(R u122 Z3210 122),(R Z6953 u88 88),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4638 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 (R u12 Z1406 12) 26),(R Z5451 u120 120),(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨Z2326,Z6255,Z2326,Z2326⟩,⟨Z3352,(R Z7091 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4806,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5692,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,Z7236,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4028,Z7589,Z35⟩,⟨(R Z1045 u22 22),(R (R Z5124 u78 78) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1939 38),Z5883,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z6816,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4426,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1282 u90 90),Z5260,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R Z6116 u88 88),Z2135,Z2135⟩,⟨(R u63 Z3235 63),Z6984,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4682 u120 120),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5489,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2351,(R Z6376 u88 88),Z2351,Z2351⟩,⟨Z3460,Z7118,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z4842,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6608,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3699,(R Z7293 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u78 78),Z7644,(R u65 Z68 65)⟩,⟨(R u86 Z1111 86),(R Z5165 u78 78),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2007,Z5990,Z2007,Z2007⟩,⟨Z3068,Z6846,Z3068,Z3068⟩⟩,⟨⟨Z365,Z4482,Z365,Z365⟩,⟨Z1341,Z5294,Z1341,Z1341⟩,⟨Z2171,Z6143,Z2171,Z2171⟩,⟨(R u127 Z3256 127),Z7014,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4720,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R Z5507 u120 120),Z1483,Z1483⟩,⟨Z2377,Z6435,Z2377,Z2377⟩,⟨Z3521,Z7150,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4878,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),Z5749,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6667,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3764,(R Z7400 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R Z4188 u78 78),Z7688,Z141⟩,⟨Z1141,(R Z5182 u78 78),Z1141,Z1141⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨(R u127 Z3153 127),Z6905,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4536,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1383,(R Z5310 u120 120),Z1383,Z1383⟩,⟨(R u44 Z2243 44),Z6190,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3274 63),(R Z7054 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,(R Z4767 u78 78),Z694,Z694⟩,⟨(R u26 Z1512 26),Z5636,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6495,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3593,(R Z7208 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z950,Z4897,Z950,Z950⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5832 u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3866,(R Z7504 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R Z7548 u88 88),(R u65 Z21 65)⟩,⟨Z987,(R Z5090 u78 78),Z987,Z987⟩,⟨(R u38 Z1927 38),Z5859,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6772,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z238 65),Z4348,Z7746,(R u65 Z238 65)⟩,⟨Z1201,Z5240,Z1201,Z1201⟩,⟨Z2113,Z6087,Z2113,Z2113⟩,⟨(R u122 Z3215 122),Z6961,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z4648,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z5457,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨Z2331,Z6310,Z2331,Z2331⟩,⟨Z3393,Z7097,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z4810 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1628,(R Z5702 u120 120),Z1628,Z1628⟩,⟨(R u113 Z2533 113),Z6570,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3649,Z7246,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,Z7595,(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),(R Z5134 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z1943 38),Z5954,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3024 63),Z6821,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4444,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,Z5264,Z1287,Z1287⟩,⟨(R u44 Z2140 44),Z6123,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3241 63),Z6992,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4692,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5493,Z1452,Z1452⟩,⟨(R u38 Z2357 38),Z6402,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3465,Z7122,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5736,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6622,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3735,(R Z7311 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R Z4160 u78 78),Z7650,Z87⟩,⟨(R u86 Z1121 86),(R (R Z5169 u78 78) u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2016,Z5999,Z2016,Z2016⟩,⟨(R u122 Z3101 122),Z6865,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z372,Z4496,Z372,Z372⟩,⟨Z1361,Z5298,Z1361,Z1361⟩,⟨(R u122 Z2181 122),Z6155,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3260 127),Z7032,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4732,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z5600,Z1494,Z1494⟩,⟨(R Z2397 u78 78),Z6452,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3542,Z7168,Z3542,Z3542⟩⟩,⟨⟨(R Z887 u22 22),Z4883,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1797 100),Z5817,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),Z6715,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3829,Z7416,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4208,Z7693,(R u100 Z174 100)⟩,⟨Z1167,(R (R Z5187 u78 78) u120 120),Z1167,Z1167⟩,⟨(R u38 Z2045 38),(R Z6046 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3164 127),Z6910,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4544 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6196,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3296 127),Z7058,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4773,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1528 86),Z5648,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2494,Z6518,Z2494,Z2494⟩,⟨Z3613,Z7217,Z3613,Z3613⟩⟩,⟨⟨Z961,(R Z4901 u120 120),Z961,Z961⟩,⟨(R (R u100 Z1866 100) u108 108),Z5839,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u127 Z2849 127),Z6744,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3875,(R Z7510 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,Z7567,(R u65 Z25 65)⟩,⟨(R u116 Z1005 116),(R Z5096 u78 78),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1931 38),(R Z5863 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),(R Z6796 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4356,Z7764,(R u38 Z251 38)⟩,⟨Z1235,Z5246,Z1235,Z1235⟩,⟨Z2121,Z6096,Z2121,Z2121⟩,⟨(R u122 Z3220 122),Z6973,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4660,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u12 Z1414 12),(R Z5461 u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2342,(R Z6352 u88 88),Z2342,Z2342⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),Z4831,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,(R Z5706 u120 120),Z1644,Z1644⟩,⟨(R u113 Z2537 113),Z6579,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3672,Z7253,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,Z7621,(R u1 Z44 1)⟩,⟨(R u86 Z1059 86),(R Z5140 u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u127 Z3049 127),Z6827,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4456,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1293 26),Z5285,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 Z2147 44),Z6130,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3248 127),Z6997,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4700 u120 120),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1468,Z5498,Z1468,Z1468⟩,⟨(R u38 Z2362 38),Z6410,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3495,Z7129,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z793 79),Z4853,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5740 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6631,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3741,Z7336,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4172 u78 78),Z7663,(R u1 Z104 1)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5174 u78 78),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2025,Z6014,Z2025,Z2025⟩,⟨(R u122 (R u116 Z3112 116) 122),Z6890,(R u122 (R u116 Z3112 116) 122),(R u122 (R u116 Z3112 116) 122)⟩⟩,⟨⟨Z377,Z4508,Z377,Z377⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨(R u44 Z2191 44),Z6170,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3266 63),Z7042,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,(R Z4756 u78 78),Z676,Z676⟩,⟨Z1499,(R Z5605 u120 120),Z1499,Z1499⟩,⟨Z2401,Z6463,Z2401,Z2401⟩,⟨Z3566,Z7186,Z3566,Z3566⟩⟩,⟨⟨Z922,Z4888,Z922,Z922⟩,⟨Z1808,Z5824,Z1808,Z1808⟩,⟨Z2750,Z6721,Z2750,Z2750⟩,⟨Z3854,(R Z7489 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4238,Z7706,(R u100 Z186 100)⟩,⟨(R Z1177 u88 88),(R (R Z5191 u78 78) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2063 100),Z6061,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3197,Z6922,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),Z4552,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),(R Z5440 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6212,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3317,Z7072,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4779,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5656,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R Z2502 u108 108),Z6535,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3617,Z7225,Z3617,Z3617⟩⟩,⟨⟨Z967,(R Z5060 u78 78),Z967,Z967⟩,⟨(R u38 Z1880 38),(R Z5844 u120 120),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2875,Z6752,Z2875,Z2875⟩,⟨Z3879,(R Z7518 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4020,Z7578,(R u65 Z30 65)⟩,⟨(R u116 Z1012 116),(R Z5100 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u38 Z1935 38),(R Z5869 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u122 Z2997 122),(R Z6804 u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4364,Z7806,(R (R Z295 u78 78) u102 102)⟩,⟨Z1273,Z5254,Z1273,Z1273⟩,⟨Z2130,Z6108,Z2130,Z2130⟩,⟨Z3227,Z6978,Z3227,Z3227⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4672,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1438,(R Z5485 u120 120),Z1438,Z1438⟩,⟨Z2347,(R Z6362 u88 88),Z2347,Z2347⟩,⟨Z3454,Z7111,Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4835 u120 120),Z758,Z758⟩,⟨(R Z1654 u88 88),Z5728,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2548 49),Z6603,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3684,Z7270,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4124 u78 78),Z7636,(R u65 Z64 65)⟩,⟨(R u86 Z1107 86),(R Z5144 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2001,Z5980,Z2001,Z2001⟩,⟨(R u127 Z3057 127),Z6835,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4466,Z349,Z349⟩,⟨(R u26 Z1300 26),Z5290,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2167,Z6136,Z2167,Z2167⟩,⟨(R u127 Z3252 127),Z7007,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4712 u120 120),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1478,(R Z5503 u120 120),Z1478,Z1478⟩,⟨(R u38 Z2366 38),Z6422,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3501,Z7135,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4857,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5745,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),Z6648,(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,⟨Z3760,Z7360,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4178 u78 78) u120 120),Z7671,(R u65 Z128 65)⟩,⟨Z1129,(R Z5178 u78 78),Z1129,Z1129⟩,⟨Z2030,Z6023,Z2030,Z2030⟩,⟨(R u63 Z3128 63),Z6895,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z383,Z4528,Z383,Z383⟩,⟨Z1376,Z5306,Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z6182,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3270 63),Z7046,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z4763 u78 78),Z690,Z690⟩,⟨Z1504,Z5630,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6479,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3578,(R Z7204 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z940,Z4892,Z940,Z940⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5828,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u86 Z2788 86),Z6731,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3861,(R Z7499 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4318,Z7716,(R u1 Z213 1)⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨Z2083,Z6067,Z2083,Z2083⟩,⟨Z3201,(R Z6948 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),Z4628,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1400 12),Z5447,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2304,Z6242,Z2304,Z2304⟩,⟨Z3324,(R Z7084 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4783,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6543,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,Z7230,Z3632,Z3632⟩⟩,⟨⟨Z972,(R Z5066 u78 78),Z972,Z972⟩,⟨Z1917,(R Z5850 u120 120),Z1917,Z1917⟩,⟨Z2883,Z6760,Z2883,Z2883⟩,⟨Z3883,(R Z7525 u88 88),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35153 ok35153)
